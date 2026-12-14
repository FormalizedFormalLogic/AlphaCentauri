import BoundedPrimes.FourSquares.Residues

/-! The two halves of the residue interval and the parameter on y² = 1 + x². -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {p a b c d x y z u v w i j k m n r s t : V}


def Side (p x i : V) : Prop :=
  (x+x < p ∧ i=0) ∨ (p < x+x ∧ i=1)

lemma halves (hp : IsPrime p) (odd : 2 < p) (x : V) : x+x < p ∨ p < x+x := by
  apply lt_or_gt_of_ne
  intro h
  have dv : 2 ∣ p := ⟨x, by rw [two_mul,h]⟩
  exact one_lt_two.ne' ((hp.2 2 odd.le dv).resolve_right odd.ne)

lemma Side.lt (h : Side p x i) : i < 2 := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact zero_lt_two
  · exact one_lt_two

lemma Side.unique (h : Side p x i) (k : Side p x j) : i = j := by
  rcases h with ⟨l,rfl⟩|⟨l,rfl⟩ <;> rcases k with ⟨r,rfl⟩|⟨r,rfl⟩
  · rfl
  · exact (l.not_ge r.le).elim
  · exact (l.not_ge r.le).elim
  · rfl

lemma side_exists (hp : IsPrime p) (odd : 2 < p) (x : V) : ∃ i, Side p x i := by
  rcases halves hp odd x with l|r
  · exact ⟨0,.inl ⟨l,rfl⟩⟩
  · exact ⟨1,.inr ⟨r,rfl⟩⟩

lemma lower_unique (hp : IsPrime p) (lx : x < p) (ly : y < p)
    (sx : x+x < p) (sy : y+y < p) (e : x*x%p=y*y%p) : x=y := by
  apply (square_alt hp lx ly e).resolve_right
  intro h
  rcases le_total x y with l|l
  · exact (show x+y < p from (add_le_add_left l _).trans_lt sy).ne h
  · exact (show x+y < p from (add_le_add_right l _).trans_lt sx).ne h

lemma upper_unique (hp : IsPrime p) (lx : x < p) (ly : y < p)
    (sx : p < x+x) (sy : p < y+y) (e : x*x%p=y*y%p) : x=y := by
  apply (square_alt hp lx ly e).resolve_right
  intro h
  rcases le_total x y with l|l
  · exact (show p < x+y from sx.trans_le (add_le_add_right l _)).ne' h
  · exact (show p < x+y from sy.trans_le (add_le_add_left l _)).ne' h

lemma Side.root (hp : IsPrime p) (lx : x < p) (ly : y < p)
    (sx : Side p x i) (sy : Side p y i) (e : x*x%p=y*y%p) : x=y := by
  rcases sx with ⟨l,rfl⟩|⟨l,rfl⟩ <;> rcases sy with ⟨r,h⟩|⟨r,h⟩
  · exact lower_unique hp lx ly l r e
  · exact (zero_ne_one h).elim
  · exact (one_ne_zero h).elim
  · exact upper_unique hp lx ly l r e

lemma high_pos (h : p < y+y) : 0 < y := by
  apply pos_of_ne_zero
  rintro rfl
  simp at h

lemma choose_sign (hp : IsPrime p) (odd : 2 < p) (ly : y < p) (hy : 0 < y)
    (hi : i < 2) : ∃ v < p, Side p v i ∧ v*v%p = y*y%p := by
  have pos := zero_lt_one.trans hp.1
  have e := sub_add_self_of_le ly.le
  have l : p-y < p := (lt_add_of_pos_right _ hy).trans_eq e
  have sqr := reflected_square pos ly.le
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hi) with rfl|rfl <;>
      rcases halves hp odd y with low|high
  · exact ⟨y,ly,.inl ⟨low,rfl⟩,rfl⟩
  · have a : p-y < y := (add_lt_add_iff_right y).mp (e.trans_lt high)
    exact ⟨p-y,l,.inl ⟨(add_lt_add_right a _).trans_eq e,rfl⟩,sqr⟩
  · have a : y < p-y := (add_lt_add_iff_right y).mp (low.trans_eq e.symm)
    exact ⟨p-y,l,.inr ⟨e.symm.trans_lt (add_lt_add_right a _),rfl⟩,sqr⟩
  · exact ⟨y,ly,.inr ⟨high,rfl⟩,rfl⟩

/-- On the hyperbola, the parameter z = x + y satisfies z² = 2xz + 1. -/
lemma hyperbola_eq (pos : 0 < p) (h : y*y%p=(x*x+1)%p) (e : (x+y)%p=z%p) :
    z*z%p = (x*(2*z)+1)%p := by
  calc
    _ = (x+y)*(x+y)%p := square_mod pos e.symm
    _ = (y*y+(x*x+2*x*y))%p := by congr 1; grind only
    _ = (x*x+1+(x*x+2*x*y))%p := add_mod_eq pos h _
    _ = ((x+y)*(2*x)+1)%p := by congr 1; grind only
    _ = (z*(2*x)+1)%p := add_mod_eq pos (congruent_product pos e _) _
    _ = _ := by congr 1; ac_rfl

lemma hyperbola_unique (hp : IsPrime p) (odd : 2 < p)
    (lx : x < p) (ly : y < p) (lu : u < p) (lv : v < p)
    (h : y*y%p=(x*x+1)%p) (k : v*v%p=(u*u+1)%p)
    (e : (x+y)%p=(u+v)%p) : x=u ∧ y=v := by
  have pos := zero_lt_one.trans hp.1
  have f := hyperbola_eq pos h e
  have g := hyperbola_eq pos k (z := u+v) rfl
  have nz : ¬p ∣ u+v := by
    intro dv
    have d := dvd_mul_of_dvd_right dv (2 : V)
    rw [mod_eq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dv (u+v)),
        mod_add_remove_left_of_dvd (dvd_mul_of_dvd_right d u) pos,
        mod_eq_self_of_lt hp.1] at g
    exact zero_ne_one g
  have ne : ¬p ∣ 2*(u+v) := fun dv =>
    nz ((prime_product hp dv).resolve_left (not_dvd_of_lt zero_lt_two odd))
  have a := cancel_product hp ne (cancel_add_mod pos (f.symm.trans g))
  rw [mod_eq_self_of_lt lx,mod_eq_self_of_lt lu] at a
  subst u
  rw [add_comm x y,add_comm x v] at e
  have b := cancel_add_mod pos e
  rw [mod_eq_self_of_lt ly,mod_eq_self_of_lt lv] at b
  exact ⟨rfl,b⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares
