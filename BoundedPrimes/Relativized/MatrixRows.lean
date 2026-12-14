import BoundedPrimes.Relativized.Totals

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] {U : V → V → V}

noncomputable def tally (n : V) (P : V → Prop) := total n (fun i => (truthBit (P i) : V))

lemma matrix_row (du : Graph₂ U) (i : V) :
    Graph₁ (U i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  exact show Graph₁ (fun j => U i j) by definability

lemma matrix_flip (du : Graph₂ U) :
    Graph₂ (fun j i => U i j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

lemma square_function {f : V → V} (df : Graph₁ f) :
    Graph₁ (fun i => f i*f i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
