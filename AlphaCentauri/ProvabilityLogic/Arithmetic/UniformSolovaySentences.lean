module

public import Foundation.ProvabilityLogic.Arithmetic.UniformSolovaySentences

/-!
# A flexible formula

The formula `atomDef T` of the uniform Solovay sentences defines, in a suitable model of `T`, any
prescribed finite set of standard numbers.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping.UniformSolovaySentences

open Arithmetic CodedKripkeModel

lemma exists_model_atomDef_iff (T : ArithmeticTheory) [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T]
    [T.SoundOnHierarchy 𝚺 1] (S : Finset ℕ) :
    ∃ (M : Type*) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* T ∧
      ∀ a : M, M ⊧/![a] (atomDef T) ↔ ∃ n ∈ S, a = ORingStructure.numeral n := by
  let v : ℕ := (S.image fun n ↦ ⟪0, n⟫).arithmetize
  let x : ℕ := ⟪0, v, 0⟫ + 1
  have hx : IsWorld x := by
    constructor
    · simp [x]
    · constructor <;> simp [x]
  by_contra! h
  apply unprovable_neg_uniformSolovay T hx
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗜𝚺₁) inferInstance inferInstance
  apply complete
  intro M _ hM
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := T) hM
  suffices ¬IsLimit T (⌜T.uniformSolovay⌝ : M) x by
    simpa [models_iff, Semiformula.eval_substs, numeral_eq_natCast]
  intro hlim
  obtain ⟨a, ha⟩ := h M inferInstance hM
  have hatom : M ⊧/![a] (atomDef T) ↔ IsTrue (x : M) a := by
    suffices (∃ z, IsTrue z a ∧ IsLimit T (⌜T.uniformSolovay⌝ : M) z) ↔ IsTrue (x : M) a by
      simpa [atomDef]
    constructor
    · rintro ⟨z, hz, hl⟩
      exact IsLimit.unique T hl hlim ▸ hz
    · intro ht
      exact ⟨x, ht, hlim⟩
  have hmem : IsTrue (x : M) a ↔ ⟪0, a⟫ ∈ (v : M) := by
    have e : (x : M) = ⟪0, (v : M), 0⟫ + 1 := by
      simp [x, nat_cast_pair]
    simp [IsTrue, e]
  have hiff : ⟪0, a⟫ ∈ (v : M) ↔ ∃ n ∈ S, a = ORingStructure.numeral n := by
    have hcoe (n : ℕ) : ⟪0, (n : M)⟫ = ((⟪0, n⟫ : ℕ) : M) := by
      simp [nat_cast_pair]
    have hv (n : ℕ) : ⟪0, (n : M)⟫ ∈ (v : M) ↔ n ∈ S := by
      rw [hcoe, ← mem_absolute]
      simp [v]
    simp only [numeral_eq_natCast]
    constructor
    · intro ht
      obtain ⟨n, rfl⟩ := eq_nat_of_lt_nat <| lt_of_le_of_lt (le_pair_right 0 a) (lt_of_mem ht)
      exact ⟨n, (hv n).mp ht, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact (hv n).mpr hn
  grind

end FFL.FirstOrder.Arithmetic.Bootstrapping.UniformSolovaySentences

end
