module

public import Foundation.FirstOrder.Arithmetic.HFS.Basic

/-!
# Images of coded finite sets

The graph of the image of a coded finite set, from which its definability follows also when the
function has parameters.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma eq_hfsImage_iff {f : V → V} [𝚺ᴬ₁-Function₁ f] {s t : V} :
    t = hfsImage f s ↔ (∀ y ∈ t, ∃ x ∈ s, y = f x) ∧ ∀ x ∈ s, f x ∈ t := by
  rw [mem_ext_iff]
  simp only [mem_hfsImage_iff]
  grind

end FFL.FirstOrder.Arithmetic
