module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.NNIL
public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.SelfCompleteNNIL
public import AlphaCentauri.IntuitionisticProvabilityLogic.Projective

/-!
# Soundness of the calculi for preservativity

Conditions on a logic and a set of formulas under which the axioms and rules of the calculi for
preservativity are sound for preservativity and for admissibility.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

universe w

variable {ν π : Type*}

namespace Logic

/-! ### Preservativity -/

section

variable {α : Type*} {T : Logic α} {Γ Δ : Set (Formula α)} {𝔸 : Set (Formula α × Formula α)}
  {A B : Formula α}

/-- - [Moj22] -/
theorem preserves_box [Entailment.Minimal T] (hT : ∀ {A B}, T ⊢ A 🡒 B → T ⊢ □A 🡒 □B)
    (hΓ : ∀ E ∈ Γ, T ⊢ E 🡒 □E) : Preserves T Γ A (□A) :=
  fun E hE hA ↦ C_trans (hΓ E hE) (hT hA)

/-- If `Γ` has prime factorization and is closed under conjunctions with formulas in `Δ` up to
equivalence in `T`, the calculus is sound for preservativity whenever its axioms are.

- [Moj22] -/
theorem PreservativityDerivable.preserves [Entailment.Int T] (hΓ : HasPrimeFactorization T Γ)
    (hΔ : ∀ E ∈ Γ, ∀ C ∈ Δ, ∃ E' ∈ Γ, T ⊢ E' 🡘 E ⋏ C)
    (h𝔸 : ∀ A B, (A, B) ∈ 𝔸 → Preserves T Γ A B) (h : T.PreservativityDerivable Δ 𝔸 A B) :
    Preserves T Γ A B := by
  induction h with
  | imp h => exact .of_provable h
  | axm h => exact h𝔸 _ _ h
  | conj _ _ ih₁ ih₂ => exact ih₁.and_intro ih₂
  | cut _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | disj _ _ ih₁ ih₂ => exact ih₁.or_elim hΓ ih₂
  | mont hC _ ih => exact ih.imp_imp fun E hE ↦ hΔ E hE _ hC

end

section

variable {T : Logic (ν ⊕ π)} {Γ Δ : Set (Formula (ν ⊕ π))}
  {𝔸 : Set (Formula (ν ⊕ π) × Formula (ν ⊕ π))} {A B : Formula (ν ⊕ π)}
  {𝓜 : ModelClass.{w} (ν ⊕ π)}

/-- - [Moj22] -/
theorem preserves_substOuter {θ : VarSubstitution ν π}
    (hT : ∀ A, T ⊢ A → T ⊢ A.substOuter θ) (hΓ : ∀ E ∈ Γ, E.OuterClosed) :
    Preserves T Γ A (A.substOuter θ) := by
  intro E hE hA
  simpa [(hΓ E hE).substOuter_eq] using hT _ hA

/-- Visser's scheme for atoms, boxed formulas and `⊥` is sound for preservativity relative to `NNIL`
formulas in a logic of a class of good models with the intuitionistic submodel property.

- [Moj22] -/
theorem IsCharacterizedBy.preserves_of_mem_visserAxioms (hT : T.IsCharacterizedBy 𝓜)
    (h𝓜 : ∀ {κ} {K : Model κ (ν ⊕ π)}, 𝓜 K → K.IsGood)
    (h𝓜' : 𝓜.HasIntuitionisticSubmodelProperty) (hΓ : ∀ E ∈ Γ, E.IsNNIL)
    (hΔ : Δ ⊆ atomsOrBoxes) (h : (A, B) ∈ visserAxioms Δ) : Preserves T Γ A B := by
  obtain ⟨X, Y, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  set B := ⋀(X.map fun p ↦ p.1 🡒 p.2)
  intro E hE hB
  apply (hT _).mpr
  intro κ K hK _ x _ hx
  by_contra hx'
  have := h𝓜 hK
  let Z : Set K.World := {z | x ≼ z ∧ z ⊩ B}
  have hZ : ∀ z ∈ Z, x ≼ z := fun _ ↦ And.left
  let r : (K.intuitionisticSubmodel x Z).World := ⟨x, .inl rfl⟩
  have h₁ : ∀ C ∈ X.map Prod.fst ++ Y, r ⊮ C := by
    intro C hC hr
    have hC' : x ⊮ impUnlessMem Δ B C :=
      fun h ↦ hx' <| forces_disj₂.mpr ⟨_, List.mem_map_of_mem hC, h⟩
    by_cases hCΔ : C ∈ Δ
    · rw [impUnlessMem_of_mem hCΔ] at hC'
      exact hC' <| (forces_intuitionisticSubmodel_iff_of_impModalized <|
        impModalized_of_mem_atomsOrBoxes <| hΔ hCΔ).mp hr
    · rw [impUnlessMem_of_notMem hCΔ] at hC'
      apply hC'
      intro z Rxz hz
      exact (forces_intuitionisticSubmodel_of_mem (X := Z) ⟨Rxz, hz⟩).mp <| hr.mono Rxz
  have h₂ : r ⊩ B := by
    apply forces_conj₂.mpr
    intro D hD
    obtain ⟨⟨C, D⟩, hp, rfl⟩ := List.mem_map.mp hD
    intro z Rrz hz
    rcases eq_or_exists_iRel_of_mem_submodelWorlds hZ z.prop Rrz with h | ⟨y, hy, Ryz⟩
    · obtain rfl : z = r := Subtype.ext h
      exact (h₁ C (List.mem_append_left _ <| List.mem_map_of_mem hp) hz).elim
    · have h₃ := (forces_intuitionisticSubmodel_of_mem (x := x) hy).mpr hy.2
      exact forces_conj₂.mp h₃ _ (List.mem_map_of_mem hp) z Ryz hz
  have h₃ : r ⊩ E := forces_intuitionisticSubmodel_of_isNNIL (hΓ E hE) hx
  obtain ⟨C, hC, h₄⟩ := forces_disj₂.mp <|
    (hT _).mp hB _ (h𝓜' hK hZ) r r (Model.iRel_refl _ r) h₃ r (Model.iRel_refl _ r) h₂
  exact h₁ C (List.mem_append_right _ hC) h₄

/-! ### Admissibility -/

/-- - [Moj22] -/
theorem admissible_box [Entailment.Minimal T] (hT : ∀ {A B}, T ⊢ A 🡒 B → T ⊢ □A 🡒 □B)
    (hT' : ∀ A, T ⊢ A → ∀ θ : VarSubstitution ν π, T ⊢ A.substVar θ)
    (hΓ : ∀ E ∈ Γ, E.OuterClosed → T ⊢ E 🡒 □E) : T.Admissible Γ A (□A) := by
  apply admissible_iff_forall_preserves.mpr
  intro θ
  apply preserves_box hT
  rintro _ ⟨E, hE, rfl⟩
  exact hT' _ (hΓ E hE.1 hE.2) θ

/-- Visser's scheme for parameters, boxed formulas and `⊥` is sound for admissibility relative to
`NNIL` formulas in a logic of a class of good models with the intuitionistic submodel property.

- [Moj22] -/
theorem IsCharacterizedBy.admissible_of_mem_visserAxioms (hT : T.IsCharacterizedBy 𝓜)
    (h𝓜 : ∀ {κ} {K : Model κ (ν ⊕ π)}, 𝓜 K → K.IsGood)
    (h𝓜' : 𝓜.HasIntuitionisticSubmodelProperty) (hΓ : ∀ E ∈ Γ, E.OuterClosed → E.IsNNIL)
    (hΔ : Δ ⊆ parametersOrBoxes) (h : (A, B) ∈ visserAxioms Δ) : T.Admissible Γ A B := by
  have := hT.int
  apply admissible_iff_forall_preserves.mpr
  intro θ
  obtain ⟨C, hC, h₁⟩ := PreservativityDerivable.exists_mem_visserAxioms_map (T' := T)
    (f := substHom _)
    (fun C hC ↦ substVar_mem_parametersOrBoxes (θ := θ) <| hΔ hC) h
  have h₂ : Preserves T (substVar θ '' {E ∈ Γ | E.OuterClosed}) (A.substVar θ) C := by
    apply hT.preserves_of_mem_visserAxioms h𝓜 h𝓜' _
      (fun _ h ↦ (mem_parametersOrBoxes_iff.mp h).1) hC
    rintro _ ⟨E, hE, rfl⟩
    exact hE.2.isNNIL_substVar.mpr <| hΓ E hE.1 hE.2
  exact h₂.trans <| .of_provable h₁

/-- If the formulas in `Γ` in which no variable occurs outside of boxes have substitutional prime
factorization and are closed under conjunctions with formulas in `Δ` up to equivalence in `T`, the
calculus is sound for admissibility whenever its axioms are.

- [Moj22] -/
theorem PreservativityDerivable.admissible [Entailment.Int T]
    (hT : ∀ A, T ⊢ A → ∀ θ : VarSubstitution ν π, T ⊢ A.substVar θ)
    (hΓ : T.HasSubstitutionalPrimeFactorization {E ∈ Γ | E.OuterClosed})
    (hΔ : ∀ E ∈ Γ, E.OuterClosed → ∀ C ∈ Δ, ∃ E' ∈ Γ, E'.OuterClosed ∧ T ⊢ E' 🡘 E ⋏ C)
    (h𝔸 : ∀ A B, (A, B) ∈ 𝔸 → T.Admissible Γ A B) (h : T.PreservativityDerivable Δ 𝔸 A B) :
    T.Admissible Γ A B := by
  apply admissible_iff_forall_preserves.mpr
  intro θ
  have hΓ' := hasSubstitutionalPrimeFactorization_iff_forall_image.mp hΓ θ
  induction h with
  | imp h => exact .of_provable <| hT _ h θ
  | axm h => exact admissible_iff_forall_preserves.mp (h𝔸 _ _ h) θ
  | conj _ _ ih₁ ih₂ => exact ih₁.and_intro ih₂
  | cut _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | disj _ _ ih₁ ih₂ => exact ih₁.or_elim hΓ' ih₂
  | mont hC _ ih =>
    apply ih.imp_imp
    rintro _ ⟨E, hE, rfl⟩
    obtain ⟨E', hE', h₁, h₂⟩ := hΔ E hE.1 hE.2 _ hC
    exact ⟨_, Set.mem_image_of_mem _ ⟨hE', h₁⟩, hT _ h₂ θ⟩

/-! ### Self-complete `NNIL` formulas -/

namespace GoodCompleteCp

variable (hT : T.GoodCompleteCp 𝓜)

include hT

/-- The calculus with Visser's scheme for the parameters, the boxed formulas and `⊥` and the axioms
from `A` to `□A` is sound for admissibility relative to the self-complete `NNIL` formulas.

- [Moj22] -/
theorem admissible_of_preservativityDerivable
    (h : T.PreservativityDerivable parametersOrBoxes
      (visserAxioms parametersOrBoxes ∪ leAxioms) A B) : T.Admissible selfCompleteNNIL A B := by
  have h₁ := hT.extensiblyComplete
  have := hT.isCharacterizedBy.int
  apply h.admissible (fun _ ↦ hT.substVar)
    h₁.hasSubstitutionalPrimeFactorization_outerClosedSelfCompleteNNIL
  · intro E hE hE' C hC
    obtain ⟨hC, hC'⟩ := mem_parametersOrBoxes_iff.mp hC
    replace hC := impModalized_of_mem_atomsOrBoxes hC
    have h₂ : C ∈ selfComplete := ⟨C, gödelTranslation_eq_self_iff.mpr ⟨hC, hC'⟩⟩
    exact ⟨E ⋏ C, and_mem_selfCompleteNNIL hE ⟨h₂, hC.isNNIL⟩, ⟨hE', hC'⟩, E_id⟩
  · rintro C D (hC | hC)
    · exact hT.isCharacterizedBy.admissible_of_mem_visserAxioms hT.isGood
        hT.hasIntuitionisticSubmodelProperty (fun _ hE _ ↦ hE.2) subset_rfl hC
    · obtain rfl := mem_leAxioms_iff.mp hC
      exact admissible_box hT.isCharacterizedBy.box_mono (fun _ ↦ hT.substVar)
        fun _ hE _ ↦ selfComplete_subset_selfProvable h₁.iK4Cp_subset hE.1

/-- - [Moj22] -/
theorem preserves_relativelyProjective_of_admissible (h : T.Admissible Γ A B) :
    Preserves T (T.relativelyProjective Γ) A B :=
  have := hT.isCharacterizedBy.int
  h.preserves_relativelyProjective hT.extensiblyComplete.iK4Cp_subset
    (fun _ ↦ hT.isCharacterizedBy.nec) fun _ ↦ hT.substVar

end GoodCompleteCp

end

end Logic

end FFL.IntuitionisticProvabilityLogic

end
