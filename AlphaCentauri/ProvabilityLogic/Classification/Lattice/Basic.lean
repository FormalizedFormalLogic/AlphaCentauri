module

public import AlphaCentauri.Logic.LogicSymbol
public import AlphaCentauri.ProvabilityLogic.Arithmetic.Letterless
public import AlphaCentauri.ProvabilityLogic.Classification.Sigma1.Realization
public import AlphaCentauri.ProvabilityLogic.DRfn.Basic
public import AlphaCentauri.ProvabilityLogic.Trace
public import Foundation.ProvabilityLogic.Classification.General

/-!
# Provability logics of realizations in a lattice class

A lattice class contains the `𝚺ᴬ₁` and the `𝚷ᴬ₁` sentences and is closed under conjunction and
disjunction, such as the class of the `𝚺ᴬ_[n]` sentences for `2 ≤ n`.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic Formula
open Kripke

universe u

/-! ### Lattice classes -/

/-- `C` contains the `𝚺ᴬ₁` and the `𝚷ᴬ₁` sentences, and is closed under conjunction and
disjunction. -/
class IsLatticeClass (C : ArithmeticSentence → Prop) : Prop where
  of_hierarchy : ∀ {Γ : Polarity} {σ}, ℬ[<, ℒₒᵣ].Hierarchy Γ 1 σ → C σ
  and : ∀ {σ π}, C σ → C π → C (σ ⋏ π)
  or : ∀ {σ π}, C σ → C π → C (σ ⋎ π)

section

variable {C : ArithmeticSentence → Prop} {Γ : Polarity} {σ π : ArithmeticSentence}

/-- `C` for `𝚺`, and the class of the sentences with negation in `C` for `𝚷`. -/
def PolarClass (C : ArithmeticSentence → Prop) : Polarity → ArithmeticSentence → Prop
  | 𝚺, σ => C σ
  | 𝚷, σ => C (∼σ)

@[simp]
lemma polarClass_sigma : PolarClass C 𝚺 = C := rfl

@[simp]
lemma polarClass_pi_iff : PolarClass C 𝚷 σ ↔ C (∼σ) := Iff.rfl

lemma polarClass_neg_iff : PolarClass C Γ (∼σ) ↔ PolarClass C Γ.alt σ := by
  cases Γ <;> simp

@[simp]
lemma polarClass_hierarchy {n : ℕ} :
    PolarClass (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) Γ = ℬ[<, ℒₒᵣ].Hierarchy Γ n := by
  ext σ
  cases Γ <;> simp

/-- `σ` is equivalent in `𝗜𝚺₁` to a sentence of `C`. -/
def EquivClosure (C : ArithmeticSentence → Prop) (σ : ArithmeticSentence) : Prop :=
  ∃ π, C π ∧ 𝗜𝚺₁ ⊢ σ 🡘 π

namespace IsLatticeClass

instance {Γ : Polarity} {n : ℕ} : IsLatticeClass (ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)) where
  of_hierarchy h := h.strict_mono _ (by omega)
  and h₁ h₂ := by simp [h₁, h₂]
  or h₁ h₂ := by simp [h₁, h₂]

instance : IsLatticeClass fun _ ↦ True where
  of_hierarchy _ := trivial
  and _ _ := trivial
  or _ _ := trivial

variable [IsLatticeClass C]

instance : IsLatticeClass (PolarClass C Γ) := by
  rcases Γ with _ | _
  · assumption
  constructor
  · intro Γ σ h
    exact of_hierarchy (C := C) (Γ := Γ.alt) (by simpa using h)
  · intro σ π h₁ h₂
    simpa using or (C := C) h₁ h₂
  · intro σ π h₁ h₂
    simpa using and (C := C) h₁ h₂

instance : IsLatticeClass (EquivClosure C) where
  of_hierarchy h := ⟨_, of_hierarchy h, E_id⟩
  and := by
    rintro σ π ⟨σ', hσ, h₁⟩ ⟨π', hπ, h₂⟩
    exact ⟨_, and hσ hπ, by cl_prover [h₁, h₂]⟩
  or := by
    rintro σ π ⟨σ', hσ, h₁⟩ ⟨π', hπ, h₂⟩
    exact ⟨_, or hσ hπ, by cl_prover [h₁, h₂]⟩

lemma verum : C ⊤ := of_hierarchy (Γ := 𝚺) (by simp)

lemma falsum : C ⊥ := of_hierarchy (Γ := 𝚺) (by simp)

lemma fconj' {ι : Type*} {s : Finset ι} {σ : ι → ArithmeticSentence} (h : ∀ i ∈ s, C (σ i)) :
    C (⩕ i ∈ s, σ i) := Finset.conj'_induction verum (fun _ _ ↦ and) h

lemma fdisj' {ι : Type*} {s : Finset ι} {σ : ι → ArithmeticSentence} (h : ∀ i ∈ s, C (σ i)) :
    C (⩖ i ∈ s, σ i) := Finset.disj'_induction falsum (fun _ _ ↦ or) h

end IsLatticeClass

end

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] {C : ArithmeticSentence → Prop}

lemma provable_localReflectionOn_Sigma1_of_isLatticeClass [IsLatticeClass C]
    (h : U ⊢* 𝗥𝗳𝗻[C] T) : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := fun hσ ↦
  h <| T.standardProvability.localReflectionOn_mono (fun _ ↦ IsLatticeClass.of_hierarchy) hσ

/-! ### Realizations in a lattice class -/

section

variable {κ α : Type*} [Nonempty κ] {A : Formula α}

variable (T) in
lemma polarClass_interpret [IsLatticeClass C] {Γ : Polarity} (f : RealizationOn α C)
    (hA : A.Polarized Γ) : PolarClass C Γ (f.toRealization T A) := by
  induction A generalizing Γ with
  | atom a =>
    obtain rfl := hA
    exact f.mem a
  | falsum => exact IsLatticeClass.falsum
  | imp A B ihA ihB =>
    exact IsLatticeClass.or (polarClass_neg_iff.mpr <| ihA hA.1) (ihB hA.2)
  | box A =>
    apply IsLatticeClass.of_hierarchy (Γ := 𝚺)
    simp [standardInterpret, standardProvability_def]

open Bootstrapping.SolovaySentences in
lemma equivClosure_solovay [IsLatticeClass C] {M : RootedModel κ α} [Fintype M.World] [M.IsGL]
    (x : M.World) : EquivClosure C (T.solovay M x) := by
  classical
  exact ⟨_, IsLatticeClass.and (IsLatticeClass.of_hierarchy (θ_sigma1 T M x))
    (IsLatticeClass.fconj' fun _ _ ↦ IsLatticeClass.of_hierarchy (Γ := 𝚷) (by simp)),
    solovay_diag T M x⟩

variable [𝗜𝚺₁ ⪯ T]

lemma exists_realizationOn_provable_iff {g : Realization α ℒₒᵣ}
    (hg : ∀ a, EquivClosure C (g.val a)) :
    ∃ f : RealizationOn α C, ∀ A, 𝗜𝚺₁ ⊢ f.toRealization T A 🡘 g T A := by
  classical
  choose σ hσ h using hg
  exact ⟨⟨⟨σ⟩, hσ⟩, fun A ↦ interpret_iff_of_atoms fun a _ ↦ E_symm (h a)⟩

variable (T C) [IsLatticeClass C]

lemma exists_realizationOn_provable_iff_solovay (M : RootedModel κ α) [Fintype M.World] [M.IsGL] :
    ∃ f : RealizationOn α C, ∀ A, 𝗜𝚺₁ ⊢ f.toRealization T A 🡘 T.solovayRealization M T A :=
  exists_realizationOn_provable_iff fun _ ↦ IsLatticeClass.fdisj' fun x _ ↦ equivClosure_solovay x

open Bootstrapping.ModifiedSolovaySentences in
lemma exists_realizationOn_provable_iff_modifiedSolovay [DecidableEq α]
    (M : StrongReflexiveCountermodel κ A) [Fintype M.World] [M.IsGL] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) (θ : ℬ[<, ℒₒᵣ].Semisentence 1) :
    ∃ f : RealizationOn α C, ∀ B,
      𝗜𝚺₁ ⊢ f.toRealization T B 🡘 T.modifiedSolovayRealization M σ θ T B := by
  classical
  apply exists_realizationOn_provable_iff
  intro a
  apply IsLatticeClass.fdisj'
  intro x _
  have h (z) : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 (notPayable T M σ θ z) := by
    unfold notPayable notPayableAux
    split_ifs <;> simp [hσ]
  exact ⟨_, IsLatticeClass.and (IsLatticeClass.of_hierarchy (H_sigma_one T M σ θ x))
    (IsLatticeClass.fconj' fun z _ ↦ IsLatticeClass.of_hierarchy (h z)),
    modifiedSolovay_diag T M σ θ x⟩

end

/-! ### The trace -/

section

variable [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U] [IsLatticeClass C] {α : Type u} {A : Formula α} {n : ℕ}

theorem trace_provabilityLogicRelativeToOn_eq :
    (T.provabilityLogicRelativeToOn U C (α := α)).trace =
      {n | U ⊢ T.letterlessInterpret (alpha n)} := by
  apply subset_antisymm
  · intro n h
    obtain ⟨A, hA, κ, _, M, _, _, rfl, hM⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨f, hf⟩ := exists_realizationOn_provable_iff_solovay T C M.extendRoot
    exact provable_letterlessInterpret_alpha_of_solovay M hM (hf A) (hA f)
  · rw [← trace_provabilityLogicRelativeTo_eq (α := α)]
    exact Logic.trace_mono provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn

/-- The provability logic for realizations in a lattice class has the same trace as the one for
arbitrary realizations. -/
lemma trace_provabilityLogicRelativeToOn_eq_trace :
    (T.provabilityLogicRelativeToOn U C (α := α)).trace =
      (T.provabilityLogicRelativeTo U (α := α)).trace :=
  trace_provabilityLogicRelativeToOn_eq.trans trace_provabilityLogicRelativeTo_eq.symm

lemma trace_provabilityLogicRelativeToOn_eq_of_le {C' : ArithmeticSentence → Prop} (h : C ≤ C') :
    (T.provabilityLogicRelativeToOn U C' (α := α)).trace =
      (T.provabilityLogicRelativeToOn U C (α := α)).trace := by
  apply (Logic.trace_mono <| provabilityLogicRelativeToOn_weakerThan_of_le h).antisymm
  rw [trace_provabilityLogicRelativeToOn_eq_trace]
  exact Logic.trace_mono provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn

theorem mem_trace_provabilityLogicRelativeToOn_iff :
    n ∈ (T.provabilityLogicRelativeToOn U C (α := α)).trace ↔
      alpha n ∈ T.provabilityLogicRelativeToOn U C (α := α) := by
  simp [trace_provabilityLogicRelativeToOn_eq,
    alpha_mem_provabilityLogicRelativeToOn_iff IsLatticeClass.verum]

lemma GLAlpha_trace_weakerThan_provabilityLogicRelativeToOn :
    𝐆𝐋α (T.provabilityLogicRelativeToOn U C (α := α)).trace ⪯
      T.provabilityLogicRelativeToOn U C (α := α) := by
  apply WeakerThan.trans _ provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn
  apply sumQuasiNormal_weakerThan_provabilityLogic
  rintro _ ⟨n, hn, rfl⟩
  exact mem_trace_provabilityLogic_iff.mp <| trace_provabilityLogicRelativeToOn_eq_trace.subset hn

theorem provabilityLogicRelativeToOn_eq_GLAlpha
    (h : (T.provabilityLogicRelativeToOn U C (α := α)).traceᶜ.Infinite) :
    T.provabilityLogicRelativeToOn U C (α := α) =
      𝐆𝐋α (T.provabilityLogicRelativeToOn U C (α := α)).trace :=
  Logic.weakerThan_antisymm (Logic.weakerThan_GLAlpha_trace h)
    GLAlpha_trace_weakerThan_provabilityLogicRelativeToOn

/-! ### Provability logics not contained in `𝐒` -/

/-- The provability logic for realizations in a lattice class is contained in `𝐒` if and only if
the one for arbitrary realizations is. -/
theorem provabilityLogicRelativeToOn_weakerThan_S_iff :
    T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒 ↔
      T.provabilityLogicRelativeTo U (α := α) ⪯ 𝐒 := by
  classical
  constructor
  · exact provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn.trans
  · intro h
    by_contra hS
    obtain ⟨A, hA, hAS⟩ := not_weakerThan_iff.mp hS
    obtain ⟨κ, _, M, _, hM, hr⟩ := Logic.S.exists_countermodel hAS
    have : Fintype M.World := Fintype.ofFinite _
    obtain ⟨f, hf⟩ := exists_realizationOn_provable_iff_solovay T C M.extendRoot
    apply Logic.SV.unprovable_lift_neg_conj_alpha (α := α) (s := Finset.range M.height)
    apply (h.trans (inferInstance : 𝐒 ⪯ 𝐒𝐕)).pbl
    intro g
    rw [standardInterpret_lift]
    exact provable_letterlessInterpret_neg_conj_alpha_of_solovay M hM (hf A) (hA f) hr

theorem trace_provabilityLogicRelativeToOn_compl_finite
    (h : ¬T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒) :
    (T.provabilityLogicRelativeToOn U C (α := α)).traceᶜ.Finite := by
  rw [trace_provabilityLogicRelativeToOn_eq_trace]
  exact provabilityLogic_trace_compl_finite <|
    provabilityLogicRelativeToOn_weakerThan_S_iff.not.mp h

theorem provabilityLogicRelativeToOn_eq_GLBeta
    (h : ¬T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒) :
    T.provabilityLogicRelativeToOn U C (α := α) =
      𝐆𝐋β _ (trace_provabilityLogicRelativeToOn_compl_finite h) := by
  apply Logic.weakerThan_antisymm (Logic.weakerThan_GLBeta_trace _)
  apply WeakerThan.trans _ provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn
  rw [provabilityLogic_eq_GLBeta <| provabilityLogicRelativeToOn_weakerThan_S_iff.not.mp h]
  simp only [trace_provabilityLogicRelativeToOn_eq_trace]
  exact .refl _

lemma provabilityLogicRelativeToOn_weakerThan_S_iff_consistent
    (hT : (T.provabilityLogicRelativeToOn U C (α := α)).trace = .univ) :
    T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒 ↔ Consistent U := by
  constructor
  · intro h
    by_contra hU
    exact unprovable_bot (𝓢 := (𝐒 : Logic α)) <| h.pbl fun _ ↦
      not_consistent_iff_inconsistent.mp hU _
  · intro hU
    by_contra hS
    have h : (⊥ : Formula α) ∈ T.provabilityLogicRelativeToOn U C := by
      rw [provabilityLogicRelativeToOn_eq_GLBeta hS]
      exact Logic.GLBeta.mem_iff.mpr <| hT ▸ Set.subset_univ _
    exact unprovable_bot <| h ⟨⟨fun _ ↦ ⊥⟩, fun _ ↦ IsLatticeClass.falsum⟩

/-! ### Local reflection for `𝚺ᴬ₁` sentences -/

/-- A provability logic of trace `ω` other than `𝐀` requires local reflection for `𝚺ᴬ₁`
sentences. -/
theorem provable_localReflectionOn_Sigma1_of_ne_A
    (hT : (T.provabilityLogicRelativeToOn U C (α := α)).trace = .univ)
    (h : T.provabilityLogicRelativeToOn U C (α := α) ≠ 𝐀) :
    U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
  classical
  have hA : 𝐀 ⪯ T.provabilityLogicRelativeToOn U C (α := α) := by
    simpa only [hT] using GLAlpha_trace_weakerThan_provabilityLogicRelativeToOn (T := T) (U := U)
      (C := C) (α := α)
  obtain ⟨A, hAL, hAA⟩ := not_weakerThan_iff.mp fun h' ↦ h (Logic.weakerThan_antisymm h' hA)
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨κ, _, N, _, v, hN, Rv, hv⟩ := Logic.A.exists_countermodel hAA
  let M := StrongReflexiveCountermodel.ofReflexive N hN Rv hv
  have : Fintype M.World := Fintype.ofFinite _
  have : M.IsGL := inferInstanceAs (N.graft _ (Fin 1)).IsGL
  obtain ⟨θ, hθ⟩ := Arithmetic.ISigma1.exists_matrix_provable_of_sentence hσ
  obtain ⟨f, hf⟩ := exists_realizationOn_provable_iff_modifiedSolovay T C M hσ θ
  apply provable_refl_of_modifiedSolovay hθ (hf A) (hAL f)
  have h₁ : U ⊢ f.toRealization T (∼□^[M.height]⊥) := hA.subset Logic.A.neg_boxItr_bot f
  simp only [standardInterpret, interpret, interpret_boxItr] at h₁
  cl_prover [h₁]

omit [IsLatticeClass C] in
lemma D_weakerThan_provabilityLogicRelativeToOn (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) :
    𝐃 ⪯ T.provabilityLogicRelativeToOn U C (α := α) :=
  (D_weakerThan_provabilityLogic_of_provable_localReflectionOn_Sigma1 h).trans
    provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn

theorem D_weakerThan_provabilityLogicRelativeToOn_iff [Nonempty α] :
    𝐃 ⪯ T.provabilityLogicRelativeToOn U C (α := α) ↔
      U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
  apply Iff.intro _ D_weakerThan_provabilityLogicRelativeToOn
  intro h
  apply provable_localReflectionOn_Sigma1_of_ne_A
    (Logic.trace_eq_univ_of_A_weakerThan <| (inferInstance : 𝐀 ⪯ 𝐃).trans h)
  intro h₁
  inhabit α
  exact (inferInstance : (𝐀 : Logic α) ⪱ 𝐃).notWT <| h₁ ▸ h

theorem provabilityLogicRelativeToOn_eq_A_iff [Nonempty α] :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐀 ↔
      (∀ n, U ⊢ T.letterlessInterpret (alpha n)) ∧ ¬U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
  have h : (∀ n, U ⊢ T.letterlessInterpret (alpha n)) ↔
      (T.provabilityLogicRelativeToOn U C (α := α)).trace = .univ := by
    simp [trace_provabilityLogicRelativeToOn_eq, Set.eq_univ_iff_forall]
  rw [h, ← D_weakerThan_provabilityLogicRelativeToOn_iff (C := C) (α := α)]
  constructor
  · intro h
    inhabit α
    rw [h]
    exact ⟨Logic.trace_eq_univ_of_A_weakerThan (.refl _), (inferInstance : 𝐀 ⪱ 𝐃).notWT⟩
  · rintro ⟨hT, h⟩
    contrapose! h
    exact D_weakerThan_provabilityLogicRelativeToOn <|
      provable_localReflectionOn_Sigma1_of_ne_A hT h

/-- The provability logic for realizations in a lattice class is `𝐀` if and only if the one for
arbitrary realizations is. -/
theorem provabilityLogicRelativeToOn_eq_A_iff_provabilityLogicRelativeTo_eq_A :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐀 ↔
      T.provabilityLogicRelativeTo U (α := α) = 𝐀 := by
  rcases isEmpty_or_nonempty α with _ | _
  · rw [provabilityLogicRelativeToOn_eq_provabilityLogicRelativeTo]
  · rw [← provabilityLogicRelativeToOn_true, provabilityLogicRelativeToOn_eq_A_iff,
      provabilityLogicRelativeToOn_eq_A_iff]

end

end FFL.ProvabilityLogic
