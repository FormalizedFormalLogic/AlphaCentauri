import BoundedPrimes.FourSquares.Modular
import BoundedPrimes.FourSquares.Descent
import BoundedPrimes.Schema

/-! Lagrange's four-square theorem over Foundation's IΔ₀. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {p a b c d x y z u v w i j k m n r s t : V}


lemma first_bound (odd : 2 < p) (h : x+x ≤ p) (k : y+y ≤ p) :
    x*x+y*y+1 < p*p := by
  have two : 2 < p*p := odd.trans_le (by simp)
  have f : (4:V) < 2*(p*p) := by
    rw [show (4:V)=2*2 by grind only]
    exact mul_lt_mul_of_pos_left two zero_lt_two
  apply Arithmetic.lt_of_mul_lt_mul_left (a := 4)
  calc
    _ = 4*(x*x)+4*(y*y)+4 := by grind only
    _ < p*p+p*p+2*(p*p) :=
      add_lt_add_of_le_of_lt (add_le_add (square_bound h) (square_bound k)) f
    _ = _ := by grind only

theorem first_multiple (hp : IsPrime p) (odd : 2 < p) :
    ∃ m < p, 0 < m ∧ Rep (m*p) := by
  have pos := zero_lt_one.trans hp.1
  obtain ⟨x,y,dv⟩ := minus_one hp odd
  obtain ⟨_,a,_,ha,ea,_⟩ := nearest pos x
  obtain ⟨_,b,_,hb,eb,_⟩ := nearest pos y
  have d : p ∣ a*a+b*b+1 := mod_eq_zero_iff_dvd.mp
    ((add_mod_eq pos (sum_mod_eq pos ea eb) 1).trans (mod_eq_zero_iff_dvd.mpr dv))
  obtain ⟨m,e⟩ := d
  rw [mul_comm p m] at e
  have top := first_bound odd ha hb
  rw [e] at top
  refine ⟨m,Arithmetic.lt_of_mul_lt_mul_right top,?_,?_⟩
  · apply pos_of_ne_zero
    rintro rfl
    rw [zero_mul] at e
    exact (pos_iff_one_le.mpr le_add_self).ne' e
  · exact rep_of_eq (a := a) (b := b) (c := 1) (d := 0)
      (by rw [← e,one_mul,zero_mul,add_zero])

theorem prime_rep (hp : IsPrime p) : Rep p := by
  rcases (one_lt_iff_two_le.mp hp.1).eq_or_lt with e|odd
  · exact rep_of_eq (a := 1) (b := 1) (c := 0) (d := 0) (by rw [← e]; grind only)
  obtain ⟨_,lt,pos,r⟩ := first_multiple hp odd
  exact remove_multiplier hp pos lt r

/-- A least failure would be a product of a prime and a smaller number. -/
theorem all_rep (n : V) : Rep n := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := rep_def (V := V)
  have df : 𝚺ᴬ₀.DefinablePred (fun k : V => ¬Rep k) := by definability
  by_contra fail
  obtain ⟨k,bad,small⟩ := ISigma0.least_number df fail
  apply bad
  rcases le_or_gt k 1 with l|gt
  · rcases le_one_iff_eq_zero_or_one.mp l with rfl|rfl
    · exact rep_of_eq (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
    · exact rep_of_eq (a := 1) (b := 0) (c := 0) (d := 0) (by simp)
  obtain ⟨p,_,hp,q,rfl⟩ := exists_prime_divisor gt
  have pq : 0 < q := by
    apply pos_of_ne_zero
    rintro rfl
    rw [mul_zero] at gt
    exact zero_lt_one.not_gt gt
  have lt : q < p*q := by simpa using mul_lt_mul_of_pos_right hp.1 pq
  exact (prime_rep hp).mul (not_not.mp (small q lt))

end FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FourSquares

theorem four_squares_in_every_model {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (n : V) :
    ∃ a b c d : V, n=a*a+b*b+c*c+d*d := by
  obtain ⟨a,_,b,_,c,_,d,_,e⟩ := all_rep n
  exact ⟨a,b,c,d,e⟩

theorem four_squares_bounded_idelta0 :
    𝗜𝚫₀ ⊢ “∀ n, ∃ a < n+1, ∃ b < n+1, ∃ c < n+1, ∃ d < n+1,
      n = a*a + b*b + c*c + d*d” := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro V _ _
  simpa [models_iff, Rep, le_iff_lt_succ] using (fun n : V => all_rep n)

theorem four_squares_idelta0 :
    𝗜𝚫₀ ⊢ “∀ n, ∃ a, ∃ b, ∃ c, ∃ d, n = a*a + b*b + c*c + d*d” := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro V _ _
  simpa [models_iff] using (fun n : V => four_squares_in_every_model n)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
