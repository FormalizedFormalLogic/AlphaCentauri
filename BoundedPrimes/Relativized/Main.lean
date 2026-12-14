import BoundedPrimes.Relativized.Targets
import BoundedPrimes.Relativized.Pigeonhole

/-!
The unrestricted conclusions. This module has no import of the arithmetic
pigeonhole proof. The relation below is the interpretation of the extra
symbol itself. Its definability in the expansion is witnessed by an atom.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

/-- All three sizes range over the model independently. -/
theorem oracle_bound {m b : V} (total : Total m b) (no : ¬Collision m b)
    (X : V) (a : ℕ) : (log X)^a*m ≤ ((log X)^a+1)*b := by
  apply Proof.relational_weak_pigeonhole query_defined total _ X a
  intro x hx z hz y hy p q
  exact Classical.byContradiction fun ne => no ⟨x,hx,z,hz,y,hy,p,q,ne⟩

/-- The factor 2 is obtained by setting X = 4 and a = 1. -/
theorem oracle_collision {b : V} (pos : 0 < b) (total : Total (b+b) b) :
    Collision (b+b) b := by
  by_contra no
  have bound := oracle_bound total no (2*2) 1
  rw [log_two_mul_of_pos zero_lt_two, log_two, one_add_one_eq_two, pow_one] at bound
  exact (lt_add_of_pos_right ((2+1)*b) pos).not_ge
    ((show (2+1)*b+b = 2*(b+b) by grind only).le.trans bound)

/-- Theorem 1 of the draft, a single first-order proof goal. -/
theorem doubling_provable : theory ⊢ doubling := by
  apply doubling_iff.mpr
  intro M _ _ _ _ b pos total
  exact oracle_collision pos total

/-- Theorem 2 of the draft, one first-order conclusion per fixed exponent. -/
theorem quantitative_provable (a : ℕ) : theory ⊢ quantitative a := by
  apply (quantitative_iff a).mpr
  intro M _ _ _ _ m b X _ total no
  exact oracle_bound total no X a

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
