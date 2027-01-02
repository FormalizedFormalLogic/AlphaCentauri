module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration

/-!
# The complexity of universal closures on codes
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

@[simp, grind =]
lemma formulaComplexity_qqAlls {p : V} (hp : IsUFormula L p) (k : V) :
    formulaComplexity L (qqAlls p k) = formulaComplexity L p + k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [hp, ih, add_assoc]

end FFL.FirstOrder.Arithmetic.Bootstrapping
