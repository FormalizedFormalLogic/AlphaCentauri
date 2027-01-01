module

public import AlphaCentauri.Propositional.Kripke.Subsimulation

/-!
# Interpolation for `NNIL` formulas

What an `NNIL` formula implies in `𝐈𝐧𝐭` follows from an `NNIL` formula in the common atoms.
-/

@[expose] public section

namespace FFL.Propositional

open Entailment Formula Kripke Kripke.Model Kripke.Model.World Kripke.PointedModel

variable {α : Type*} {A B : Formula α} {X : Finset α}

/-- If `P'` is subsimulated by a model of the `NNIL` formula `A`, then it forces what `A` implies,
as long as the atoms common to both formulas are in `X`. -/
private lemma models_of_subsimulatedBy {P P' : PointedModel α} (hA : A.IsNNIL)
    (h : 𝐈𝐧𝐭 ⊢ A 🡒 B) (hX : ∀ a ∈ A.atoms, a ∈ B.atoms → a ∈ X) (hPA : P ⊧ A)
    (hP : P'.SubsimulatedBy X P) : P' ⊧ B := by
  classical
  obtain ⟨R, ⟨x₀, Rx₀, hx₀⟩, hR, hR'⟩ := hP
  let K : Model {x : P'.model.World × P.model.World // R x.1 x.2} α :=
    { Rel' := fun x y ↦ x.val.1 ≼ y.val.1 ∧ x.val.2 ≼ y.val.2
      Val' := fun x a ↦ if a ∈ A.atoms then x.val.2 ⊩ #a else x.val.1 ⊩ #a
      rel_refl := fun _ ↦ ⟨P'.model.rel_refl _, P.model.rel_refl _⟩
      rel_trans := fun h₁ h₂ ↦
        ⟨P'.model.rel_trans h₁.left h₂.left, P.model.rel_trans h₁.right h₂.right⟩
      val_persistent := by grind }
  have h₁ : PointedModel.SubsimulatedBy A.atoms.toFinset ⟨K, ⟨(P'.point, x₀), hx₀⟩⟩ P := by
    use fun x y ↦ x.val.2 = y
    and_intros
    · exact ⟨x₀, Rx₀, rfl⟩
    · rintro x _ rfl a ha
      simp [K, Val, Multiset.mem_toFinset.mp ha]
    · rintro x _ y rfl Rxy
      exact ⟨_, Rxy.right, rfl⟩
  have h₂ : ∀ C : Formula α, (∀ a ∈ C.atoms, a ∈ B.atoms) → ∀ x, x ⊩[K] C ↔ x.val.1 ⊩ C := by
    intro C hC x
    induction C generalizing x with
    | atom a =>
      by_cases ha : a ∈ A.atoms
      · simpa [K, Val, ha] using (hR _ _ x.prop a <| hX a ha <| hC a <| by simp).symm
      · simp [K, Val, ha]
    | falsum => rfl
    | and C D ihC ihD => exact and_congr (ihC (by grind) x) (ihD (by grind) x)
    | or C D ihC ihD => exact or_congr (ihC (by grind) x) (ihD (by grind) x)
    | imp C D ihC ihD =>
      constructor
      · intro h y' Rxy hy'
        obtain ⟨y, Rxy', hy⟩ := hR' _ _ _ x.prop Rxy
        let z : K.World := ⟨(y', y), hy⟩
        exact (ihD (by grind) z).mp <| h z ⟨Rxy, Rxy'⟩ <| (ihC (by grind) z).mpr hy'
      · intro h y Rxy hy
        exact (ihD (by grind) y).mpr <| h _ Rxy.left <| (ihC (by grind) y).mp hy
  exact (h₂ B (by simp) _).mp <| models_of_provable_imp h <|
    subsimulatedBy_iff.mp h₁ ⟨A, hA⟩ (by simp) hPA

namespace Logic.Int

/-- For an `NNIL` formula `A` and a finite set `X` of atoms there is an `NNIL` formula with atoms in
`X` which implies the same formulas as `A`, among those which have only atoms in `X` in common with
`A`. -/
theorem exists_nnil_uniform_interpolant (X : Finset α) (A : Formula.NNIL α) :
    ∃ C : Formula.NNIL α, (∀ a ∈ C.val.atoms, a ∈ X) ∧ ∀ B : Formula α,
      (∀ a ∈ A.val.atoms, a ∈ B.atoms → a ∈ X) → (𝐈𝐧𝐭 ⊢ A.val 🡒 B ↔ 𝐈𝐧𝐭 ⊢ C.val 🡒 B) := by
  obtain ⟨C, hCX, hAC, h⟩ := exists_nnil_models_iff.{0} X A.val
  use C, hCX
  intro B hX
  constructor
  · intro hAB
    apply provable_iff_forall_kripke.mpr
    intro κ M x y _ hy
    obtain ⟨P, -, hPA, hP⟩ := (h ⟨M, y⟩).mp hy
    exact models_of_subsimulatedBy A.prop hAB hX hPA hP
  · exact C_trans hAC

/-- If an `NNIL` formula `A` implies `B`, then there is an interpolant in `NNIL`, with atoms in any
given finite set that contains the common atoms. -/
theorem exists_nnil_interpolant (A : Formula.NNIL α) (h : 𝐈𝐧𝐭 ⊢ A.val 🡒 B)
    (hX : ∀ a ∈ A.val.atoms, a ∈ B.atoms → a ∈ X) :
    ∃ C : Formula.NNIL α, (∀ a ∈ C.val.atoms, a ∈ X) ∧ 𝐈𝐧𝐭 ⊢ A.val 🡒 C.val ∧ 𝐈𝐧𝐭 ⊢ C.val 🡒 B := by
  obtain ⟨C, hCX, h₁⟩ := exists_nnil_uniform_interpolant X A
  exact ⟨C, hCX, (h₁ C.val fun a _ ↦ hCX a).mpr C_id, (h₁ B hX).mp h⟩

end Logic.Int

end FFL.Propositional

end
