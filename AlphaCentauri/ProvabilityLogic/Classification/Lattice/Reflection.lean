module

public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Realization
public import Foundation.ProvabilityLogic.Classification.General

/-!
# Provability logics of realizations in a lattice class

If `U` proves local reflection for `𝚺ᴬ₁` sentences, then the provability logic of `T` relative to
`U` for realizations in a class closed under conjunction and disjunction is one of six logics
between `𝐃` and `𝐒`, determined by the forms of local reflection that `U` proves for the class.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula
open Kripke Kripke.Model Kripke.Model.World
open Bootstrapping.SolovaySentences

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U]
  {C : ArithmeticSentence → Prop}

section

variable {α : Type*} {A B : Formula α}

lemma GL_weakerThan_provabilityLogicRelativeToOn :
    𝐆𝐋 ⪯ T.provabilityLogicRelativeToOn U C (α := α) :=
  ⟨fun _ h _ ↦ WeakerThan.pbl (𝓢 := 𝗜𝚺₁) <| Logic.GL.arithmetical_soundness h⟩

omit [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U] in
lemma provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn :
    T.provabilityLogicRelativeTo U (α := α) ⪯ T.provabilityLogicRelativeToOn U C :=
  ⟨fun _ h f ↦ h f.toRealization⟩

instance : ModusPonens (T.provabilityLogicRelativeToOn U C (α := α)) :=
  ⟨provabilityLogicRelativeToOn_mdp⟩

instance : Entailment.Cl (T.provabilityLogicRelativeToOn U C (α := α)) :=
  have h {A : Formula α} (h : 𝐆𝐋 ⊢ A) : T.provabilityLogicRelativeToOn U C ⊢ A :=
    GL_weakerThan_provabilityLogicRelativeToOn.pbl h
  { implyK := h implyK
    implyS := h implyS
    and₃ := h and₃
    verum := h verum
    and₁ := h and₁
    and₂ := h and₂
    or₁ := h or₁
    or₂ := h or₂
    or₃ := h or₃
    neg_equiv := h neg_equiv
    dne := h dne }

variable [IsLatticeClass C] {Γ : Polarity}

omit [𝗜𝚺₁ ⪯ T] in
/-- A realization in `C` interprets the polarized formulas in the corresponding polar class. -/
lemma polarClass_interpret (f : RealizationOn α C) (hA : A.Polarized Γ) :
    polarClass C Γ (f.toRealization T A) := by
  induction A generalizing Γ with
  | atom a =>
    obtain rfl := hA
    exact f.mem a
  | falsum => exact IsLatticeClass.falsum
  | imp A B ihA ihB =>
    have h₁ := ihA hA.1
    have h₂ := ihB hA.2
    rcases Γ with _ | _
    · exact IsLatticeClass.or (C := C) h₁ h₂
    · have : ∼(f.toRealization T A 🡒 f.toRealization T B) =
          f.toRealization T A ⋏ ∼f.toRealization T B := by
        rw [show f.toRealization T A 🡒 f.toRealization T B =
          ∼f.toRealization T A ⋎ f.toRealization T B from rfl]
        simp
      change C (∼(f.toRealization T A 🡒 f.toRealization T B))
      exact this ▸ IsLatticeClass.and (C := C) h₁ h₂
  | box A =>
    exact IsLatticeClass.of_hierarchy_one (C := polarClass C Γ) (Γ := 𝚺) <| by
      dsimp only [standardInterpret, interpret]
      simp [standardProvability_def]

end

/-! ### Forms of local reflection -/

section

variable {α : Type*} {A B : Formula α} [IsLatticeClass C] {Γ : Polarity} {P : Set Polarity}

omit [IsLatticeClass C] in
lemma D_weakerThan_provabilityLogicRelativeToOn (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) :
    𝐃 ⪯ T.provabilityLogicRelativeToOn U C (α := α) :=
  (D_weakerThan_provabilityLogic_of_provable_localReflectionOn_Sigma1 h).trans
    provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn

lemma provable_neg_iterate_of_provable_localReflectionOn_Sigma1
    (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) (n : ℕ) :
    U ⊢ ∼T.standardProvability^[n] ⊥ := by
  have := (A_weakerThan_provabilityLogic (α := Empty)
    (trace_provabilityLogic_eq_univ_of_provable_localReflectionOn_Sigma1 h)).pbl
    (Logic.A.neg_boxItr_bot (n := n)) ⟨Empty.elim⟩
  simp only [standardInterpret, interpret, interpret_boxItr] at this
  cl_prover [this]

/-- Reflection for the polar class of every `Γ ∈ P` puts `𝐃𝐑 P` into the provability logic. -/
lemma DRfn_weakerThan_provabilityLogicRelativeToOn (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)
    (hP : ∀ Γ ∈ P, U ⊢* 𝗥𝗳𝗻[polarClass C Γ] T) :
    𝐃𝐑 P ⪯ T.provabilityLogicRelativeToOn U C (α := α) :=
  Logic.DRfn.weakerThan_of (D_weakerThan_provabilityLogicRelativeToOn h) fun Γ hΓ _ hA f ↦
    hP Γ hΓ ⟨_, polarClass_interpret f hA, rfl⟩

lemma DRfnOr_weakerThan_provabilityLogicRelativeToOn
    (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)
    (hC : ∀ σ π, C σ → C (∼π) →
      U ⊢ T.standardProvability.refl σ ⋎ T.standardProvability.refl π) :
    𝐃𝐑∨ ⪯ T.provabilityLogicRelativeToOn U C (α := α) :=
  Logic.DRfnOr.weakerThan_of (D_weakerThan_provabilityLogicRelativeToOn h) fun A B hA hB f ↦ by
    have := hC _ _ (polarClass_interpret (T := T) f hA) (polarClass_interpret (T := T) f hB)
    simp only [Provability.refl] at this
    simp only [standardInterpret, interpret]
    cl_prover [this]

lemma S_weakerThan_provabilityLogicRelativeToOn (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)
    (hC : ∀ σ π, C σ → C (∼π) → U ⊢ T.standardProvability.refl (σ ⋎ π)) :
    𝐒 ⪯ T.provabilityLogicRelativeToOn U C (α := α) :=
  Logic.S_weakerThan_of (D_weakerThan_provabilityLogicRelativeToOn h) fun A B hA hB f ↦ by
    have := hC _ _ (polarClass_interpret (T := T) f hA) (polarClass_interpret (T := T) f hB)
    exact provable_refl_congr (by simp only [standardInterpret, interpret]; cl_prover) this

end

/-! ### Upper bounds -/

section

variable {α : Type u} {A : Formula α} [IsLatticeClass C] {Γ : Polarity}

lemma provable_neg_of_mem_of_reflects [DecidableEq α] {κ : Type*} [Nonempty κ]
    {M : RootedModel κ α} [Finite M.World] [M.IsGL] {w : Polarity → α → Prop}
    (hA : A ∈ T.provabilityLogicRelativeToOn U C) (hM : M.root ⊮ A)
    (hr : ∀ Γ, M.Reflects (w Γ) A) (hU : ∀ n, U ⊢ ∼T.standardProvability^[n] ⊥)
    {σ π η ξ : ArithmeticSentence} {ζ : Polarity → ArithmeticSentence} (hσ : C σ) (hπ : C (∼π))
    (hη : 𝗜𝚺₁ ⊢ η 🡒 T.standardProvability η)
    (hζ : 𝗜𝚺₁ ⊢ η 🡒 T.standardProvability (ζ 𝚺 ⋎ ζ 𝚷))
    (hσζ : ∀ a, ¬M M.root a → (∃ Γ, w Γ a) → 𝗜𝚺₁ ⊢ ξ 🡒 ∼σ ∧
      ∀ Γ, (w Γ a → 𝗜𝚺₁ ⊢ ζ Γ 🡒 σ) ∧ (¬w Γ a → 𝗜𝚺₁ ⊢ ζ Γ 🡒 ∼σ))
    (hπζ : ∀ a, M M.root a → (∃ Γ, ¬w Γ a) → 𝗜𝚺₁ ⊢ ξ 🡒 ∼π ∧
      ∀ Γ, (w Γ a → 𝗜𝚺₁ ⊢ ζ Γ 🡒 ∼π) ∧ (¬w Γ a → 𝗜𝚺₁ ⊢ ζ Γ 🡒 π)) :
    U ⊢ ∼(η ⋏ ξ) := by
  have : Fintype M.World := Fintype.ofFinite _
  have h : ∀ a, ∃ θ : ArithmeticSentence, C θ ∧
      (∀ Γ, (w Γ a → 𝗜𝚺₁ ⊢ ζ Γ 🡒 θ) ∧ (¬w Γ a → 𝗜𝚺₁ ⊢ ζ Γ 🡒 ∼θ)) ∧
      (M M.root a → 𝗜𝚺₁ ⊢ ξ 🡒 θ) ∧ (¬M M.root a → 𝗜𝚺₁ ⊢ ξ 🡒 ∼θ) := by
    intro a
    by_cases ho : M M.root a
    · by_cases hw : ∃ Γ, ¬w Γ a
      · exact ⟨∼π, hπ, fun Γ ↦ ⟨((hπζ a ho hw).2 Γ).1, by simpa using ((hπζ a ho hw).2 Γ).2⟩,
          fun _ ↦ (hπζ a ho hw).1, fun h ↦ absurd ho h⟩
      · push Not at hw
        exact ⟨⊤, IsLatticeClass.verum, fun Γ ↦ ⟨fun _ ↦ by cl_prover, fun h ↦ absurd (hw Γ) h⟩,
          fun _ ↦ by cl_prover, fun h ↦ absurd ho h⟩
    · by_cases hw : ∃ Γ, w Γ a
      · exact ⟨σ, hσ, (hσζ a ho hw).2, fun h ↦ absurd h ho, fun _ ↦ (hσζ a ho hw).1⟩
      · push Not at hw
        exact ⟨⊥, IsLatticeClass.falsum, fun Γ ↦ ⟨fun h ↦ absurd h (hw Γ), fun _ ↦ by cl_prover⟩,
          fun h ↦ absurd h ho, fun _ ↦ by cl_prover⟩
  choose θ hθ h₁ h₂ using h
  obtain ⟨f, hf⟩ := exists_realizationOn_isRealizedBy (T := T) (M := M) hθ
  have h₃ := (hf.provable_root hr hη hζ (fun Γ a ↦ h₁ a Γ) mem_subfmls_self
    (v := M M.root) (ξ := ξ) h₂).2 (by rwa [RootedModel.withRoot.eq_self])
  have h₄ : U ⊢ T.solovay M M.root ⋏ η ⋏ ξ 🡒 ∼f.toRealization T A := WeakerThan.pbl h₃
  have h₅ : U ⊢ T.solovay M M.root := WeakerThan.pbl provable_solovay_root ⨀ hU M.height
  have h₆ := hA f
  cl_prover [h₄, h₅, h₆]

lemma provabilityLogicRelativeToOn_weakerThan_S (hU : ∀ n, U ⊢ ∼T.standardProvability^[n] ⊥)
    (hUC : Consistent U) : T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒 := by
  classical
  by_contra h
  obtain ⟨A, hA, hAS⟩ := not_weakerThan_iff.mp h
  obtain ⟨κ, _, M, _, hM, hr⟩ := Logic.S.exists_countermodel hAS
  have h₁ := provable_neg_of_mem_of_reflects (M := M) (w := fun _ ↦ M M.root) (σ := ⊤) (π := ⊥)
    (η := ⊤) (ξ := ⊤) (ζ := fun _ ↦ ⊤) hA hM
    (fun _ B hB h ↦ by rw [RootedModel.withRoot.eq_self]; exact hr B hB h) hU
    IsLatticeClass.verum (by simpa using IsLatticeClass.verum (C := C))
    (C_of_conseq <| T.standardProvability.D1 <| by cl_prover)
    (C_of_conseq <| T.standardProvability.D1 <| by cl_prover)
    (fun a h ⟨_, h'⟩ ↦ absurd h' h) (fun a h ⟨_, h'⟩ ↦ absurd h h')
  exact hUC.not_bot (by cl_prover [h₁])

/-- A formula outside `𝐃` gives reflection for `C` or for its dual. -/
lemma provable_refl_or_of_not_weakerThan_D (hU : ∀ n, U ⊢ ∼T.standardProvability^[n] ⊥)
    (h : ¬T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐃) {σ π : ArithmeticSentence}
    (hσ : C σ) (hπ : C (∼π)) :
    U ⊢ T.standardProvability.refl σ ⋎ T.standardProvability.refl π := by
  classical
  obtain ⟨A, hA, hAD⟩ := not_weakerThan_iff.mp h
  rw [← Logic.DRfn.empty_eq] at hAD
  obtain ⟨κ, _, M, _, w, -, hr, hM⟩ := Logic.DRfn.exists_countermodel hAD
  have h₁ := provable_neg_of_mem_of_reflects (M := M) (w := fun _ ↦ w 𝚺) (σ := σ) (π := π)
    (η := T.standardProvability (σ ⋏ π)) (ξ := ∼σ ⋏ ∼π) (ζ := fun _ ↦ σ ⋏ π) hA hM
    (fun _ ↦ hr 𝚺) hU hσ hπ (provable_sigma_one_complete (by simp [standardProvability_def]))
    (T.standardProvability.mono' (by cl_prover))
    (fun a h ⟨_, h'⟩ ↦ ⟨by cl_prover, fun _ ↦ ⟨fun _ ↦ by cl_prover, fun h ↦ absurd h' h⟩⟩)
    (fun a h ⟨_, h'⟩ ↦ ⟨by cl_prover, fun _ ↦ ⟨fun h ↦ absurd h h', fun _ ↦ by cl_prover⟩⟩)
  have h₂ : U ⊢ T.standardProvability σ 🡒 T.standardProvability π 🡒
      T.standardProvability (σ ⋏ π) := WeakerThan.pbl <|
    C_trans (T.standardProvability.mono' and₃) T.standardProvability.D2
  simp only [Provability.refl]
  generalize T.standardProvability σ = φ₁, T.standardProvability π = φ₂,
    T.standardProvability (σ ⋏ π) = φ₃ at h₁ h₂ ⊢
  cl_prover [h₁, h₂]

/-- A formula outside `𝐃𝐑 {Γ}` gives reflection for the polar class of the other polarity. -/
lemma provable_localReflectionOn_of_not_weakerThan_DRfn
    (hU : ∀ n, U ⊢ ∼T.standardProvability^[n] ⊥)
    (h : ¬T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐃𝐑 {Γ}) :
    U ⊢* 𝗥𝗳𝗻[polarClass C Γ.alt] T := by
  classical
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨A, hA, hAD⟩ := not_weakerThan_iff.mp h
  obtain ⟨κ, _, M, _, w, hw, hr, hM⟩ := Logic.DRfn.exists_countermodel hAD
  replace hw := hw Γ rfl
  suffices U ⊢ ∼(T.standardProvability σ ⋏ ∼σ) by
    simp only [Provability.refl]
    cl_prover [this]
  have hη : 𝗜𝚺₁ ⊢ T.standardProvability σ 🡒 T.standardProvability (T.standardProvability σ) :=
    provable_sigma_one_complete (by simp [standardProvability_def])
  rcases Γ with _ | _
  · exact provable_neg_of_mem_of_reflects (M := M) (w := fun _ ↦ w 𝚺) (σ := ⊥) (π := σ)
      (ζ := fun _ ↦ σ) hA hM (fun _ ↦ hr 𝚺) hU IsLatticeClass.falsum hσ hη
      (T.standardProvability.mono' (by cl_prover)) (fun a h ⟨_, h'⟩ ↦ absurd (hw a h') h)
      (fun a h ⟨_, h'⟩ ↦ ⟨by cl_prover, fun _ ↦ ⟨fun h ↦ absurd h h', fun _ ↦ by cl_prover⟩⟩)
  · exact provable_neg_of_mem_of_reflects (M := M) (w := fun _ ↦ w 𝚷) (σ := σ) (π := ⊤)
      (ζ := fun _ ↦ σ) hA hM (fun _ ↦ hr 𝚷) hU hσ (by simpa using IsLatticeClass.falsum (C := C))
      hη (T.standardProvability.mono' (by cl_prover))
      (fun a h ⟨_, h'⟩ ↦ ⟨by cl_prover, fun _ ↦ ⟨fun _ ↦ by cl_prover, fun h ↦ absurd h' h⟩⟩)
      (fun a h ⟨_, h'⟩ ↦ absurd (hw a h) h')

/-- A formula outside `𝐃𝐑 Set.univ` gives reflection for the disjunctions. -/
lemma provable_refl_of_not_weakerThan_DRfn_univ (hU : ∀ n, U ⊢ ∼T.standardProvability^[n] ⊥)
    (h : ¬T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐃𝐑 .univ) {σ π : ArithmeticSentence}
    (hσ : C σ) (hπ : C (∼π)) : U ⊢ T.standardProvability.refl (σ ⋎ π) := by
  classical
  obtain ⟨A, hA, hAD⟩ := not_weakerThan_iff.mp h
  obtain ⟨κ, _, M, _, w, hw, hr, hM⟩ := Logic.DRfn.exists_countermodel hAD
  have hw₁ : w 𝚺 ≤ M M.root := hw 𝚺 trivial
  have hw₂ : M M.root ≤ w 𝚷 := hw 𝚷 trivial
  let π' := π ⋏ ∼σ
  have h₁ := provable_neg_of_mem_of_reflects (M := M) (w := w) (σ := σ) (π := π')
    (η := T.standardProvability (σ ⋎ π)) (ξ := ∼(σ ⋎ π))
    (ζ := fun | 𝚺 => π' | 𝚷 => σ) hA hM hr hU hσ
    (by simpa [π'] using IsLatticeClass.or (C := C) hπ hσ)
    (provable_sigma_one_complete (by simp [standardProvability_def]))
    (T.standardProvability.mono' (by dsimp only [π']; cl_prover)) (fun a h h' ↦ ?_)
    (fun a h h' ↦ ?_)
  · simp only [Provability.refl]
    cl_prover [h₁]
  · have hw₃ : ¬w 𝚺 a := fun h' ↦ h (hw₁ a h')
    have hw₄ : w 𝚷 a := by
      obtain ⟨_ | _, h'⟩ := h'
      exacts [absurd h' hw₃, h']
    refine ⟨by cl_prover, ?_⟩
    rintro (_ | _)
    · exact ⟨fun h ↦ absurd h hw₃, fun _ ↦ and₂⟩
    · exact ⟨fun _ ↦ C_id, fun h ↦ absurd hw₄ h⟩
  · have hw₃ : w 𝚷 a := hw₂ a h
    have hw₄ : ¬w 𝚺 a := by
      obtain ⟨_ | _, h'⟩ := h'
      exacts [h', absurd hw₃ h']
    refine ⟨by dsimp only [π']; cl_prover, ?_⟩
    rintro (_ | _)
    · exact ⟨fun h ↦ absurd h hw₄, fun _ ↦ C_id⟩
    · exact ⟨fun _ ↦ by dsimp only [π']; cl_prover, fun h ↦ absurd hw₃ h⟩

end

/-! ### The six logics -/

section

variable {α : Type u} [IsLatticeClass C] {Γ : Polarity} {P : Set Polarity}
  (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)

include h

lemma DRfn_weakerThan_provabilityLogicRelativeToOn_iff [Nonempty α] :
    𝐃𝐑 P ⪯ T.provabilityLogicRelativeToOn U C (α := α) ↔
      ∀ Γ ∈ P, U ⊢* 𝗥𝗳𝗻[polarClass C Γ] T := by
  refine ⟨fun h₁ Γ hΓ ↦ ?_, DRfn_weakerThan_provabilityLogicRelativeToOn h⟩
  rw [← Γ.alt_alt]
  refine provable_localReflectionOn_of_not_weakerThan_DRfn (α := α)
    (provable_neg_iterate_of_provable_localReflectionOn_Sigma1 h) fun h₂ ↦ ?_
  have h₃ := Logic.DRfn.weakerThan_iff_subset.mp (h₁.trans h₂) hΓ
  rcases Γ with _ | _ <;> simp at h₃

lemma DRfnOr_weakerThan_provabilityLogicRelativeToOn_iff [Nontrivial α] :
    𝐃𝐑∨ ⪯ T.provabilityLogicRelativeToOn U C (α := α) ↔ ∀ σ π, C σ → C (∼π) →
      U ⊢ T.standardProvability.refl σ ⋎ T.standardProvability.refl π :=
  ⟨fun h₁ _ _ ↦ provable_refl_or_of_not_weakerThan_D (α := α)
    (provable_neg_iterate_of_provable_localReflectionOn_Sigma1 h)
    fun h₂ ↦ Logic.DRfnOr.D_strictlyWeakerThan.notWT (h₁.trans h₂),
    DRfnOr_weakerThan_provabilityLogicRelativeToOn h⟩

lemma S_weakerThan_provabilityLogicRelativeToOn_iff [Nontrivial α] :
    𝐒 ⪯ T.provabilityLogicRelativeToOn U C (α := α) ↔
      ∀ σ π, C σ → C (∼π) → U ⊢ T.standardProvability.refl (σ ⋎ π) :=
  ⟨fun h₁ _ _ ↦ provable_refl_of_not_weakerThan_DRfn_univ (α := α)
    (provable_neg_iterate_of_provable_localReflectionOn_Sigma1 h)
    fun h₂ ↦ Logic.DRfn.univ_strictlyWeakerThan_S.notWT (h₁.trans h₂),
    S_weakerThan_provabilityLogicRelativeToOn h⟩

lemma provabilityLogicRelativeToOn_eq_D (h₁ : ¬∀ σ π, C σ → C (∼π) →
      U ⊢ T.standardProvability.refl σ ⋎ T.standardProvability.refl π) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐃 :=
  Logic.weakerThan_antisymm
    (by_contra fun h₂ ↦ h₁ fun _ _ ↦ provable_refl_or_of_not_weakerThan_D
      (provable_neg_iterate_of_provable_localReflectionOn_Sigma1 h) h₂)
    (D_weakerThan_provabilityLogicRelativeToOn h)

lemma provabilityLogicRelativeToOn_weakerThan_DRfn (h₁ : ¬U ⊢* 𝗥𝗳𝗻[polarClass C Γ.alt] T) :
    T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐃𝐑 {Γ} :=
  by_contra fun h₂ ↦ h₁ <| provable_localReflectionOn_of_not_weakerThan_DRfn
    (provable_neg_iterate_of_provable_localReflectionOn_Sigma1 h) h₂

lemma provabilityLogicRelativeToOn_eq_DRfnOr (h₁ : ∀ σ π, C σ → C (∼π) →
      U ⊢ T.standardProvability.refl σ ⋎ T.standardProvability.refl π)
    (h₂ : ∀ Γ, ¬U ⊢* 𝗥𝗳𝗻[polarClass C Γ] T) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐃𝐑∨ :=
  Logic.weakerThan_antisymm
    (Logic.weakerThan_iff.mpr <| Logic.DRfnOr.eq_inter ▸ Set.subset_inter
      (provabilityLogicRelativeToOn_weakerThan_DRfn h (h₂ _)).subset
      (provabilityLogicRelativeToOn_weakerThan_DRfn h (h₂ _)).subset)
    (DRfnOr_weakerThan_provabilityLogicRelativeToOn h h₁)

lemma provabilityLogicRelativeToOn_eq_DRfn (h₁ : U ⊢* 𝗥𝗳𝗻[polarClass C Γ] T)
    (h₂ : ¬U ⊢* 𝗥𝗳𝗻[polarClass C Γ.alt] T) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐃𝐑 {Γ} :=
  Logic.weakerThan_antisymm (provabilityLogicRelativeToOn_weakerThan_DRfn h h₂)
    (DRfn_weakerThan_provabilityLogicRelativeToOn h fun _ hΓ ↦ hΓ ▸ h₁)

lemma provabilityLogicRelativeToOn_eq_DRfn_univ (h₁ : ∀ Γ, U ⊢* 𝗥𝗳𝗻[polarClass C Γ] T)
    (h₂ : ¬∀ σ π, C σ → C (∼π) → U ⊢ T.standardProvability.refl (σ ⋎ π)) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐃𝐑 .univ :=
  Logic.weakerThan_antisymm
    (by_contra fun h₃ ↦ h₂ fun _ _ ↦ provable_refl_of_not_weakerThan_DRfn_univ
      (provable_neg_iterate_of_provable_localReflectionOn_Sigma1 h) h₃)
    (DRfn_weakerThan_provabilityLogicRelativeToOn h fun Γ _ ↦ h₁ Γ)

lemma provabilityLogicRelativeToOn_eq_S (hU : Consistent U)
    (h₁ : ∀ σ π, C σ → C (∼π) → U ⊢ T.standardProvability.refl (σ ⋎ π)) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐒 :=
  Logic.weakerThan_antisymm (provabilityLogicRelativeToOn_weakerThan_S
    (provable_neg_iterate_of_provable_localReflectionOn_Sigma1 h) hU)
    (S_weakerThan_provabilityLogicRelativeToOn h h₁)

/-- If the consistent theory `U` proves local reflection of `T` for `𝚺ᴬ₁` sentences, then the
provability logic of `T` relative to `U` for realizations in a class `C` closed under conjunction
and disjunction is one of six logics. -/
theorem provabilityLogicRelativeToOn_mem_of_localReflectionOn_Sigma1 (hU : Consistent U) :
    T.provabilityLogicRelativeToOn U C (α := α) ∈
      ({𝐃, 𝐃𝐑∨, 𝐃𝐑 {𝚺}, 𝐃𝐑 {𝚷}, 𝐃𝐑 .univ, 𝐒} : Set (Logic α)) := by
  by_cases h₁ : ∀ σ π, C σ → C (∼π) →
      U ⊢ T.standardProvability.refl σ ⋎ T.standardProvability.refl π
  swap
  · simp [provabilityLogicRelativeToOn_eq_D h h₁]
  by_cases h₂ : U ⊢* 𝗥𝗳𝗻[polarClass C 𝚺] T <;> by_cases h₃ : U ⊢* 𝗥𝗳𝗻[polarClass C 𝚷] T
  · by_cases h₄ : ∀ σ π, C σ → C (∼π) → U ⊢ T.standardProvability.refl (σ ⋎ π)
    · simp [provabilityLogicRelativeToOn_eq_S h hU h₄]
    · have : ∀ Γ, U ⊢* 𝗥𝗳𝗻[polarClass C Γ] T := by rintro (_ | _) <;> assumption
      simp [provabilityLogicRelativeToOn_eq_DRfn_univ h this h₄]
  · simp [provabilityLogicRelativeToOn_eq_DRfn (Γ := 𝚺) h h₂ h₃]
  · simp [provabilityLogicRelativeToOn_eq_DRfn (Γ := 𝚷) h h₃ h₂]
  · have : ∀ Γ, ¬U ⊢* 𝗥𝗳𝗻[polarClass C Γ] T := by rintro (_ | _) <;> assumption
    simp [provabilityLogicRelativeToOn_eq_DRfnOr h h₁ this]

/-- For a class closed under negation as well, only `𝐃` and `𝐒` remain. -/
theorem provabilityLogicRelativeToOn_eq_D_or_eq_S_of_neg (hU : Consistent U)
    (hC : ∀ σ, C σ → C (∼σ)) :
    letI L := T.provabilityLogicRelativeToOn U C (α := α)
    (U ⊢* 𝗥𝗳𝗻[C] T ∧ L = 𝐒) ∨ (¬U ⊢* 𝗥𝗳𝗻[C] T ∧ L = 𝐃) := by
  by_cases h₁ : U ⊢* 𝗥𝗳𝗻[C] T
  · exact .inl ⟨h₁, provabilityLogicRelativeToOn_eq_S h hU fun σ π hσ hπ ↦
      h₁ ⟨_, IsLatticeClass.or hσ (by simpa using hC _ hπ), rfl⟩⟩
  · refine .inr ⟨h₁, provabilityLogicRelativeToOn_eq_D h fun h₂ ↦ h₁ ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    have := h₂ σ σ hσ (hC σ hσ)
    cl_prover [this]

end

end FFL.ProvabilityLogic

end
