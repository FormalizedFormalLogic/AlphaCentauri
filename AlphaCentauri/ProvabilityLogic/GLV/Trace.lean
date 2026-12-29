module

public import AlphaCentauri.ProvabilityLogic.GLBeta.Basic
public import AlphaCentauri.ProvabilityLogic.Logic
public import Foundation.ProvabilityLogic.SV.Arithmetic

/-!
# Traces over persistent models

The logics `𝐆𝐋𝐕α X`, `𝐆𝐋𝐕β X` and `𝐒𝐕` in terms of finite models in which the truth of atoms is
preserved upwards.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

universe u

/-- Atoms stay true along the accessibility relation. -/
def Kripke.Model.IsPersistent {κ α : Type*} [Nonempty κ] (M : Model κ α) : Prop :=
  ∀ a, ∀ {x y : M.World}, x ≺ y → x ⊩ #a → y ⊩ #a

namespace Formula

variable {α : Type u} {A B : Formula α} {n : ℕ}

/-- The heights of the finite rooted persistent `GL` models whose root does not force `A`. -/
def persistentTrace (A : Formula α) : Set ℕ :=
  {n | ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α) (_ : Fintype M.World) (_ : M.IsGL),
    M.toModel.IsPersistent ∧ M.height = n ∧ M.root ⊮ A}

lemma persistentTrace_subset_trace : A.persistentTrace ⊆ A.trace :=
  fun _ ⟨κ, _, M, _, _, _, h⟩ ↦ ⟨κ, _, M, _, _, h⟩

lemma _root_.FFL.ProvabilityLogic.LetterlessFormula.lift_subst {s : Substitution α α}
    (B : LetterlessFormula) : (B.lift : Formula α)⟦s⟧ = B.lift := by
  induction B with
  | atom a => exact a.elim
  | _ => simp_all [LetterlessFormula.lift]

@[simp] lemma persistentTrace_lift (B : LetterlessFormula) :
    (B.lift : Formula α).persistentTrace = B.trace := by
  rw [← trace_lift (α := α)]
  apply persistentTrace_subset_trace.antisymm
  rintro n ⟨κ, _, M, _, _, hn, hB⟩
  exact ⟨κ, inferInstance,
    { M.toModel.subst fun _ ↦ ⊥ with root := M.root, root_rel := M.root_rel },
    inferInstance, inferInstance, fun a x _ _ hx ↦ (forces_subst (A := #a) |>.mp hx).elim, hn,
    fun h ↦ hB <| B.lift_subst ▸ forces_subst.mp h⟩

@[simp] lemma persistentTrace_alpha : (alpha n : Formula α).persistentTrace = {n} := by
  simpa using persistentTrace_lift (alpha n)

@[simp] lemma persistentTrace_beta {X : Set ℕ} {hX : Xᶜ.Finite} :
    (beta X hX : Formula α).persistentTrace = X := by
  simpa using persistentTrace_lift (beta X hX)

lemma persistentTrace_subset_union :
    B.persistentTrace ⊆ (A 🡒 B).persistentTrace ∪ A.persistentTrace := by
  rintro n ⟨κ, _, M, _, _, hM, hn, hB⟩
  by_cases hA : M.root ⊩ A
  · exact .inl ⟨κ, _, M, _, _, hM, hn, fun h ↦ hB (h hA)⟩
  · exact .inr ⟨κ, _, M, _, _, hM, hn, hA⟩

@[simp] lemma persistentTrace_axiomT {a : α} :
    (□#a 🡒 #a : Formula α).persistentTrace = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  obtain ⟨κ, _, M, _, _, -, hn, h⟩ : n ∈ (alpha n : Formula α).persistentTrace := by simp
  refine ⟨κ, inferInstance,
    { M.toModel.subst fun _ ↦ □^[n]⊥ with root := M.root, root_rel := M.root_rel },
    inferInstance, inferInstance, ?_, hn, ?_⟩
  · intro b x y hxy hx
    replace hx : x ⊩[M.toModel] □^[n]⊥ := forces_subst (A := #b) |>.mp hx
    apply forces_subst (A := #b) |>.mpr
    change y ⊩[M.toModel] □^[n]⊥
    exact (forces_boxItr_bot_iff (M := M.toModel)).mpr <|
      (rank_lt_of_rel (M := M.toModel) hxy).trans <|
        (forces_boxItr_bot_iff (M := M.toModel)).mp hx
  · intro h'
    apply h
    have : M.root ⊩[M.toModel] (□#a 🡒 #a)⟦fun _ ↦ □^[n]⊥⟧ := forces_subst.mp h'
    simpa [alpha] using this

variable [DecidableEq α]

lemma atoms_persistenceAxiom_subset : A.persistenceAxiom.atoms ⊆ A.atoms := by
  apply (FormulaFinset.atoms_conj_subset _).trans
  simp [FormulaFinset.atoms]

lemma _root_.FFL.ProvabilityLogic.Kripke.Model.IsPersistent.forces_boxdot_persistenceAxiom
    {κ : Type*} [Nonempty κ] {M : Model κ α} (hM : M.IsPersistent) (x : M.World) :
    x ⊩ ⊡A.persistenceAxiom := by
  have (y : M.World) : y ⊩ A.persistenceAxiom := by
    apply forces_conj.mpr
    intro B hB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hB
    exact fun hy z Ryz ↦ hM a Ryz hy
  exact forces_boxdot.mpr ⟨this x, fun y _ ↦ this y⟩

lemma persistentTrace_eq : A.persistentTrace = (⊡A.persistenceAxiom 🡒 A).trace := by
  ext n
  constructor
  · rintro ⟨κ, _, M, _, _, hM, hn, hA⟩
    exact ⟨κ, _, M, _, _, hn, fun h ↦ hA (h (hM.forces_boxdot_persistenceAxiom _))⟩
  · rintro ⟨κ, _, M, _, _, rfl, h⟩
    obtain ⟨hp, hA⟩ := not_forces_imp.mp h
    let N : RootedModel κ α := { M with Val' := fun x a ↦ a ∈ A.atoms ∧ M x a }
    have : N.IsGL := {
      toIsTrans := inferInstanceAs (IsTrans _ M.Rel)
      toIsConverseWellFounded := inferInstanceAs (IsConverseWellFounded _ M.Rel) }
    refine ⟨κ, inferInstance, N, inferInstance, inferInstance, ?_, rfl, ?_⟩
    · exact fun a x y hxy hx ↦
        ⟨hx.1, Logic.GLV.persistent_of_forces_boxdot_persistenceAxiom hp hx.1 hxy hx.2⟩
    · exact (forces_congr_of_atoms (M := M.toModel) (N := N.toModel) rfl
        fun _ _ ha ↦ (and_iff_right ha).symm).not.mp hA

omit [DecidableEq α] in
theorem persistentTrace_finite_or_compl_finite (A : Formula α) :
    A.persistentTrace.Finite ∨ A.persistentTraceᶜ.Finite := by
  classical
  rw [persistentTrace_eq]
  exact trace_finite_or_compl_finite _

end Formula

namespace Logic

variable {α : Type u} {A B : Formula α} {X Y : Set ℕ}

namespace GLV

theorem iff_persistentTrace_eq_empty : 𝐆𝐋𝐕 ⊢ A ↔ A.persistentTrace = ∅ := by
  classical
  rw [iff_provable_GL_boxdot_persistenceAxiom, persistentTrace_eq]
  constructor
  · intro h
    ext n
    simpa using fun ⟨_, _, M, _, _, _, hA⟩ ↦ hA (GL.sound M.toModel h M.root)
  · intro h
    exact GL.iff_root_forces.mpr fun M _ ↦ by
      have : Fintype M.World := Fintype.ofFinite _
      by_contra hA
      exact Set.eq_empty_iff_forall_notMem.mp h M.height ⟨_, _, M, _, _, rfl, hA⟩

lemma imp_of_height_not_mem_persistentTrace
    (h : ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [Fintype M.World] [M.IsGL],
      M.root ⊩ B → M.height ∉ A.persistentTrace) : 𝐆𝐋𝐕 ⊢ B 🡒 A := by
  apply iff_persistentTrace_eq_empty.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨κ, _, M, _, _, hM, rfl, hBA⟩
  obtain ⟨hB, hA⟩ := not_forces_imp.mp hBA
  exact h M hB ⟨κ, _, M, _, _, hM, rfl, hA⟩

end GLV

/-! ### The logics `𝐆𝐋𝐕α X` and `𝐆𝐋𝐕β X` -/

/-- `𝐆𝐋𝐕` extended by `alpha n` for `n ∈ X`. -/
abbrev GLVAlpha {α : Type*} (X : Set ℕ) : Logic α := 𝐆𝐋𝐕.sumMdp (alpha '' X)

/-- `𝐆𝐋𝐕` extended by `beta X`, for a cofinite `X`. -/
noncomputable abbrev GLVBeta {α : Type*} (X : Set ℕ) (hX : Xᶜ.Finite) : Logic α :=
  𝐆𝐋𝐕.sumMdp {beta X hX}

@[inherit_doc] notation "𝐆𝐋𝐕α" => GLVAlpha

@[inherit_doc] notation "𝐆𝐋𝐕β" => GLVBeta

/-- The analogue of `𝐀` over `𝐆𝐋𝐕`: `𝐆𝐋𝐕` extended by `alpha n` for every `n`. -/
abbrev AV {α : Type*} : Logic α := 𝐆𝐋𝐕α Set.univ

@[inherit_doc] notation "𝐀𝐕" => AV

@[simp, grind =] theorem GLVAlpha.mem_iff :
    A ∈ 𝐆𝐋𝐕α X ↔ A.persistentTrace.Finite ∧ A.persistentTrace ⊆ X := by
  classical
  constructor
  · intro h
    induction (h : SumMdp _ _ A) with
    | mem₁ h => simp [GLV.iff_persistentTrace_eq_empty.mp h]
    | mem₂ h =>
      obtain ⟨n, hn, rfl⟩ := h
      simpa
    | mdp _ _ ih₁ ih₂ =>
      exact ⟨(ih₁.1.union ih₂.1).subset persistentTrace_subset_union,
        persistentTrace_subset_union.trans (Set.union_subset ih₁.2 ih₂.2)⟩
  · rintro ⟨hfin, hX⟩
    have h₁ : 𝐆𝐋𝐕 ⊢ (hfin.toFinset.image alpha).conj 🡒 A :=
      GLV.imp_of_height_not_mem_persistentTrace fun M _ _ hM hn ↦ forces_alpha_iff.mp
        (forces_conj.mp hM _ <| Finset.mem_image_of_mem _ <| hfin.mem_toFinset.mpr hn) rfl
    have h₂ : 𝐆𝐋𝐕α X ⊢ (hfin.toFinset.image (alpha (α := α))).conj :=
      FConj_iff_forall_provable.mpr <| Finset.forall_mem_image.mpr fun n hn ↦
        sumMdp.mem₂ ⟨n, hX (hfin.mem_toFinset.mp hn), rfl⟩
    exact sumMdp.mem₁ h₁ ⨀ h₂

private lemma provable_GLV_beta_imp {hX : Xᶜ.Finite} (h : A.persistentTrace ⊆ X) :
    𝐆𝐋𝐕 ⊢ beta X hX 🡒 A :=
  GLV.imp_of_height_not_mem_persistentTrace fun _ _ _ hM hn ↦ forces_beta_iff.mp hM <| h hn

@[simp, grind =] theorem GLVBeta.mem_iff {hX : Xᶜ.Finite} :
    A ∈ 𝐆𝐋𝐕β X hX ↔ A.persistentTrace ⊆ X := by
  constructor
  · intro h
    induction (h : SumMdp _ _ A) with
    | mem₁ h => simp [GLV.iff_persistentTrace_eq_empty.mp h]
    | mem₂ h => simp [h ▸ persistentTrace_beta]
    | mdp _ _ ih₁ ih₂ => exact persistentTrace_subset_union.trans (Set.union_subset ih₁ ih₂)
  · exact fun h ↦ sumMdp.mem₁ (provable_GLV_beta_imp h) ⨀ sumMdp.mem₂ rfl

lemma GLVBeta.iff_provable_GLV {hX : Xᶜ.Finite} : 𝐆𝐋𝐕β X hX ⊢ A ↔ 𝐆𝐋𝐕 ⊢ beta X hX 🡒 A :=
  ⟨fun h ↦ provable_GLV_beta_imp <| mem_iff.mp h, fun h ↦ sumMdp.mem₁ h ⨀ sumMdp.mem₂ rfl⟩

instance GLAlpha.weakerThan_GLVAlpha : (𝐆𝐋α X : Logic α) ⪯ 𝐆𝐋𝐕α X :=
  ⟨fun _ hA ↦
    have h := GLAlpha.mem_iff.mp hA
    GLVAlpha.mem_iff.mpr ⟨h.1.subset persistentTrace_subset_trace,
      persistentTrace_subset_trace.trans h.2⟩⟩

lemma GLVAlpha.eq_inter_GLVBeta (hX : Xᶜ.Finite) :
    (𝐆𝐋𝐕α X : Logic α) = 𝐀𝐕 ∩ 𝐆𝐋𝐕β X hX := by grind

/-! ### Persistent traces of logics -/

variable {L : Logic α}

def persistentTrace (L : Logic α) : Set ℕ := ⋃ A ∈ L, A.persistentTrace

lemma persistentTrace_subset_of_mem (h : A ∈ L) : A.persistentTrace ⊆ L.persistentTrace :=
  Set.subset_biUnion_of_mem h

lemma persistentTrace_mono {L₁ L₂ : Logic α} (h : L₁ ⪯ L₂) :
    L₁.persistentTrace ⊆ L₂.persistentTrace :=
  Set.biUnion_subset_biUnion_left h.subset

theorem weakerThan_GLVAlpha_persistentTrace (hL : L.persistentTraceᶜ.Infinite) :
    L ⪯ 𝐆𝐋𝐕α L.persistentTrace := by
  apply weakerThan_iff.mpr
  intro A hA
  have h := persistentTrace_subset_of_mem hA
  exact GLVAlpha.mem_iff.mpr ⟨A.persistentTrace_finite_or_compl_finite.resolve_right fun hA ↦
    hL <| hA.subset <| Set.compl_subset_compl.mpr h, h⟩

theorem weakerThan_GLVBeta_persistentTrace (hL : L.persistentTraceᶜ.Finite) :
    L ⪯ 𝐆𝐋𝐕β L.persistentTrace hL :=
  ⟨fun _ hA ↦ GLVBeta.mem_iff.mpr (persistentTrace_subset_of_mem hA)⟩

/-! ### Countermodels for `𝐒𝐕` -/

namespace SV

lemma provable_alpha {n : ℕ} : 𝐒𝐕 ⊢ alpha n (α := α) := by
  simpa [alpha] using axiomT

instance : (𝐆𝐋𝐕α X : Logic α) ⪯ 𝐒𝐕 := by
  apply sumMdp.weakerThan_iff.mpr ⟨inferInstance, _⟩
  rintro _ ⟨n, -, rfl⟩
  exact provable_alpha

instance [Nonempty α] : (𝐆𝐋𝐕α X : Logic α) ⪱ 𝐒𝐕 :=
  .of_unprovable_provable (φ := □#(Classical.arbitrary α) 🡒 #(Classical.arbitrary α))
    (fun h ↦ Set.infinite_univ (by simpa using (GLVAlpha.mem_iff.mp h).1)) axiomT

lemma exists_countermodel [DecidableEq α] (h : 𝐒𝐕 ⊬ A) :
    ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α) (_ : Fintype M.World) (_ : M.IsGL),
      M.toModel.IsPersistent ∧ M.root ⊮ A ∧ ∀ B, □B ∈ A.subfmls → M.root ⊩ □B 🡒 B := by
  have := mt of_GLV_rflSubfmls h
  rw [GLV.iff_persistentTrace_eq_empty] at this
  obtain ⟨_, κ, _, M, _, _, hM, -, hA⟩ := Set.ne_empty_iff_nonempty.mp this
  obtain ⟨h₁, h₂⟩ := not_forces_imp.mp hA
  exact ⟨κ, inferInstance, M, inferInstance, inferInstance, hM, h₂, fun B hB ↦
    forces_conj.mp h₁ _ (Finset.mem_image.mpr ⟨B, FormulaFinset.mem_prebox.mpr hB, rfl⟩)⟩

instance : Consistent (𝐒𝐕 : Logic α) := by
  apply consistent_iff_exists_unprovable.mpr ⟨⊥, _⟩
  intro h
  simpa [standardInterpret] using
    Logic.SV.arithmetical_soundness (T := 𝗜𝚺₁) h ⟨⟨fun _ ↦ ⊥⟩, by simp⟩

lemma unprovable_lift_neg_conj_alpha {s : Finset ℕ} :
    𝐒𝐕 ⊬ LetterlessFormula.lift (∼⩕ n ∈ s, alpha n) (α := α) := by
  intro h
  rw [LetterlessFormula.lift_neg, LetterlessFormula.lift_conj'] at h
  apply unprovable_bot <| h ⨀ FConj'_iff_forall_provable.mpr _
  intro n _
  simpa using provable_alpha

end SV

end Logic

end FFL.ProvabilityLogic

end
