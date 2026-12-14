import BoundedPrimes.LeastResidue

/-! Arithmetic of square roots modulo a prime in models of bounded induction. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {p a b c d x y z u v w i j k m n r s t : V}


/-- The hypothesis to be refuted by weak pigeonhole. -/
def Missing (p : V) : Prop := ∀ x y, ¬p ∣ x*x + y*y + 1

lemma add_mod_eq (hp : 0 < p) (e : a%p = b%p) (c : V) :
    (a+c)%p = (b+c)%p := by rw [mod_add hp,e,← mod_add hp]

lemma sum_mod_eq (hp : 0 < p) (e : a%p = b%p) (f : x%p = y%p) :
    (a+x)%p = (b+y)%p := by rw [mod_add hp,e,f,← mod_add hp]

lemma square_mod (hp : 0 < p) (e : a%p = b%p) :
    a*a%p = b*b%p := by rw [mod_mul hp,e,← mod_mul hp]

lemma cancel_add_mod (hp : 0 < p) (e : (a+x)%p = (b+x)%p) : a%p = b%p := by
  have h := add_mod_eq hp e (p-x%p)
  have f : x+(p-x%p) = p*(x/p)+p := by
    conv => lhs; lhs; rw [← div_add_mod x p]
    rw [add_assoc,add_tsub_cancel_of_le (mod_lt _ hp).le]
  rw [add_assoc,add_assoc,f,← add_assoc,← add_assoc,mod_add_remove_right hp,
      mod_add_remove_right hp,mod_add_mul' _ _ hp,mod_add_mul' _ _ hp] at h
  exact h

lemma cancel_product (hp : IsPrime p) (hx : ¬p ∣ x)
    (e : a*x%p = b*x%p) : a%p = b%p := by
  have pos := zero_lt_one.trans hp.1
  obtain ⟨t,_,ht⟩ := prime_inverse hp hx
  have h := congruent_product pos e t
  rw [show a*x*t=t*x*a by ac_rfl,show b*x*t=t*x*b by ac_rfl,
    ← mul_reduce_left pos (t*x) a,← mul_reduce_left pos (t*x) b,ht,one_mul,one_mul] at h
  exact h

lemma square_alt (hp : IsPrime p) (lx : x < p) (ly : y < p)
    (e : x*x%p = y*y%p) : x=y ∨ x+y=p := by
  have pos := zero_lt_one.trans hp.1
  by_cases d : p ∣ x+y
  · rcases eq_or_ne (x+y) 0 with hz|hz
    · exact .inl (by simp at hz; exact hz.1.trans hz.2.symm)
    have lo := Arithmetic.le_of_dvd (pos_of_ne_zero hz) d
    obtain ⟨k,hk⟩ := d
    have h : p*k < p*2 := by rw [← hk,mul_two]; exact (add_lt_add_left lx y).trans (add_lt_add_right ly p)
    have l := lt_two_iff_le_one.mp (Arithmetic.lt_of_mul_lt_mul_left h)
    exact .inr (le_antisymm (by rw [hk]; simpa using
      (Arithmetic.mul_le_mul_left (a := p) l)) lo)
  left
  have h : x*(x+y)%p = y*(x+y)%p := by
    rw [mul_add,mul_add,add_comm (y*x),mul_comm y x]
    exact add_mod_eq pos e _
  simpa only [mod_eq_self_of_lt lx,mod_eq_self_of_lt ly] using cancel_product hp d h

lemma reflected_square (hp : 0 < p) (l : x ≤ p) :
    (p-x)*(p-x)%p = x*x%p := by
  have e : (p-x)*(p-x)+x*p = x*x+(p-x)*p := by
    generalize h : p-x = r
    have f : r+x=p := h ▸ sub_add_self_of_le l
    rw [← f]
    grind only
  exact (mod_add_mul _ _ hp).symm.trans ((congrArg (· % p) e).trans (mod_add_mul _ _ hp))

/-- If -1 is not a sum of two squares, opposite nonzero squares cannot coincide. -/
lemma no_opposites (hp : IsPrime p) (bad : Missing p) (ly : y < p) (hy : 0 < y)
    (e : (x*x+y*y)%p=0) : False := by
  have pos := zero_lt_one.trans hp.1
  obtain ⟨t,_,ht⟩ := prime_inverse hp (not_dvd_of_lt hy ly)
  have f : ((t*x)*(t*x)+(t*y)*(t*y))%p=0 := by
    rw [show (t*x)*(t*x)+(t*y)*(t*y)=(x*x+y*y)*(t*t) by grind only]
    exact mod_eq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (mod_eq_zero_iff_dvd.mp e) _)
  have g := square_mod pos (ht.trans (mod_eq_self_of_lt hp.1).symm)
  apply bad (t*x) 0
  rw [zero_mul,add_zero]
  apply mod_eq_zero_iff_dvd.mp
  rw [one_mul] at g
  exact (sum_mod_eq pos rfl g.symm).trans f

end FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares
