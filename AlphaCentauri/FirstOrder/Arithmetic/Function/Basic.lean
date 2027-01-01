module

public import Foundation.FirstOrder.Arithmetic.Function.Basic

/-!
# The minimal graph of a `𝚺ᴬ₁` formula

In every model of `𝗕𝚺₁` the minimal graph of a `𝚺ᴬ₁` formula is a partial function that selects one
of the values allowed by the formula.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁] {k : ℕ} {φ : 𝚺ᴬ₁.Semisentence (k + 1)}
  {v : Fin k → V} {y z : V}

@[grind →]
lemma evalb_of_evalb_minimalGraph (h : (minimalGraph φ).val.Evalb (y :> v)) :
    φ.val.Evalb (y :> v) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_provably_subtheory V 𝗣𝗔⁻ 𝗕𝚺₁ inferInstance
  obtain ⟨_, ⟨w, _, _, hw⟩, _, _⟩ := (eval_minimalPairGraph _ _).mp h
  exact (evalb_iff_exists_minimalGraphMatrix φ (y :> v)).mpr ⟨w, by simpa using hw⟩

lemma eq_of_evalb_minimalGraph (hy : (minimalGraph φ).val.Evalb (y :> v))
    (hz : (minimalGraph φ).val.Evalb (z :> v)) : y = z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_provably_subtheory V 𝗣𝗔⁻ 𝗕𝚺₁ inferInstance
  obtain ⟨n, ⟨w, hw, e, h⟩, hn, hy⟩ := (eval_minimalPairGraph _ _).mp hy
  obtain ⟨n', ⟨w', hw', e', h'⟩, hn', hz⟩ := (eval_minimalPairGraph _ _).mp hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at *
  obtain rfl : n = n' := by
    rcases lt_trichotomy n n' with hlt | rfl | hlt
    · exact (hn' n hlt ⟨y, e ▸ le_add_self, w, hw, e, h⟩).elim
    · rfl
    · exact (hn n' hlt ⟨z, e' ▸ le_add_self, w', hw', e', h'⟩).elim
  rcases lt_trichotomy y z with hlt | rfl | hlt
  · exact (hz y hlt ⟨w, hw, e, h⟩).elim
  · rfl
  · exact (hy z hlt ⟨w', hw', e', h'⟩).elim

/-- In a model of `𝗕𝚺₁` the minimal graph of a `𝚺ᴬ₁` formula is a function where the formula has a
value. -/
theorem existsUnique_evalb_minimalGraph (h : ∃ y, φ.val.Evalb (y :> v)) :
    ∃! y, (minimalGraph φ).val.Evalb (y :> v) := by
  obtain ⟨y, hy⟩ := ArithmeticTheory.IsProvablyTotalFunctionVia.exists_minimalGraph h
  exact ⟨y, hy, fun _ hz ↦ eq_of_evalb_minimalGraph hz hy⟩

end FFL.FirstOrder.Arithmetic
