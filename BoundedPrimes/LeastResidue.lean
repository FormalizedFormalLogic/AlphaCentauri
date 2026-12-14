import BoundedPrimes.Divisor
import BoundedPrimes.Level

/-! A modular inverse from the least positive residue in the image of multiplication. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma congruent_product (pos : 0 < p) (e : x%p = y%p) (z : V) :
    x*z%p = y*z%p := by rw [mod_mul pos, e, ← mod_mul pos]

lemma mul_reduce_left (pos : 0 < p) (x y : V) : (x%p)*y%p = x*y%p :=
  congruent_product pos (mod_eq_self_of_lt (mod_lt _ pos)) _

lemma reverse_residue (pos : 0 < p) (hr : 0 < r) (lt : r < p) :
    r*(p-p/r)%p = p%r := by
  have e : r*(p-p/r) = p*(r-1) + p%r := by
    apply add_right_cancel (b := r*(p/r))
    calc
      _ = r*p := by rw [← mul_add,sub_add_self_of_le (div_le _ _)]
      _ = p*((r-1)+1) := by rw [sub_add_self_of_le (pos_iff_one_le.mp hr),mul_comm]
      _ = p*(r-1)+p%r+r*(p/r) := by
        rw [mul_add,mul_one,add_assoc,add_comm (p%r),div_add_mod]
  rw [e,mod_mul_add' _ _ pos,mod_eq_self_of_lt ((mod_lt _ hr).trans lt)]

theorem prime_inverse (hp : IsPrime p) (hx : ¬p ∣ x) : ∃ t < p, t*x%p = 1 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have pos := zero_lt_one.trans hp.1
  have hn : 0 < x%p := lt_of_le_of_ne (Arithmetic.zero_le _)
    (fun e => hx (mod_eq_zero_iff_dvd.mp e.symm))
  have df : 𝚺ᴬ₀.DefinablePred (fun r => 0 < r ∧ ∃ i < p, i*x%p = r) := by definability
  obtain ⟨r,⟨hr,i,hi,e⟩,small⟩ := ISigma0.least_number df (x := x%p)
    ⟨hn,1,hp.1,by rw [one_mul]⟩
  have rp : r < p := e ▸ mod_lt (i*x) pos
  have dvd : r ∣ p := by
    apply mod_eq_zero_iff_dvd.mp
    apply le_antisymm _ (Arithmetic.zero_le _)
    apply le_of_not_gt
    intro gt
    let z := p-p/r
    apply small _ (mod_lt _ hr)
    refine ⟨gt,(i*z)%p,mod_lt _ pos,?_⟩
    rw [mul_reduce_left pos,mul_right_comm i z x,← mul_reduce_left pos (i*x),e]
    exact reverse_residue pos hr rp
  exact ⟨i,hi,e.trans ((hp.2 r rp.le dvd).resolve_right rp.ne)⟩

theorem prime_product (hp : IsPrime p) (h : p ∣ x*y) : p ∣ x ∨ p ∣ y := by
  by_cases hx : p ∣ x
  · exact Or.inl hx
  obtain ⟨t,_,ht⟩ := prime_inverse hp hx
  have pos := zero_lt_one.trans hp.1
  right
  apply mod_eq_zero_iff_dvd.mp
  calc
    y%p = (t*x%p)*y%p := by rw [ht,one_mul]
    _ = (t*(x*y))%p := by rw [mul_reduce_left pos,mul_assoc]
    _ = 0 := mod_eq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h t)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
