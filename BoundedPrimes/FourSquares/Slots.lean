import BoundedPrimes.FourSquares.Signs
import BoundedPrimes.SlotTransport

/-!
Four copies of the signed square map occupy four rows of p slots.
A nonsquare of the form 1+x² would leave a hole in each row.
Square values are handled in a fifth row by the hyperbola parameter.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {p a b c d x y z u v w i j k m n r s t : V}


def Signed (p x s : V) : Prop :=
  (x+x < p ∧ s=x*x%p) ∨ (p < x+x ∧ (s+x*x)%p=0)

lemma signed_exists (hp : IsPrime p) (odd : 2 < p) (x : V) :
    ∃ s < p, Signed p x s := by
  have pos := zero_lt_one.trans hp.1
  rcases halves hp odd x with l|h
  · exact ⟨_,mod_lt _ pos,.inl ⟨l,rfl⟩⟩
  let r := x*x%p
  refine ⟨(p-r)%p,mod_lt _ pos,.inr ⟨h,?_⟩⟩
  have e := sum_mod_eq pos (mod_eq_self_of_lt (mod_lt (p-r) pos))
    (mod_eq_self_of_lt (mod_lt (x*x) pos)).symm
  exact e.trans (by rw [sub_add_self_of_le (mod_lt _ pos).le,mod_self])

lemma signed_cross (hp : IsPrime p) (bad : Missing p) (ly : y < p)
    (hi : p < y+y) (eq : (x*x%p+y*y)%p=0) : False := by
  apply no_opposites (x := x) hp bad ly (high_pos hi)
  have pos := zero_lt_one.trans hp.1
  exact (add_mod_eq pos (mod_eq_self_of_lt (mod_lt (x*x) pos)) _).symm.trans eq

lemma Signed.unique (hp : IsPrime p) (bad : Missing p) (lx : x < p) (ly : y < p)
    (f : Signed p x s) (g : Signed p y s) : x=y := by
  rcases f with ⟨l,e⟩|⟨l,e⟩ <;> rcases g with ⟨r,h⟩|⟨r,h⟩
  · exact lower_unique hp lx ly l r (e.symm.trans h)
  · exact (signed_cross hp bad ly r (e ▸ h)).elim
  · exact (signed_cross hp bad lx l (h ▸ e)).elim
  · rw [add_comm s] at e h
    exact upper_unique hp lx ly l r (cancel_add_mod (zero_lt_one.trans hp.1) (e.trans h.symm))

def Hole (p x : V) : Prop := ¬∃ y < p, y*y%p=(x*x+1)%p

lemma hole_free (hp : IsPrime p) (bad : Missing p) (lx : x < p)
    (f : Signed p x ((u*u+1)%p)) (g : Hole p u) : False := by
  rcases f with ⟨_,e⟩|⟨_,e⟩
  · exact g ⟨x,lx,e.symm⟩
  have pos := zero_lt_one.trans hp.1
  apply bad u x
  apply mod_eq_zero_iff_dvd.mp
  rw [add_right_comm]
  exact (add_mod_eq pos (mod_eq_self_of_lt (mod_lt (u*u+1) pos)) _).symm.trans e

def Extra (p i x z : V) : Prop :=
  (∃ j < 2, Side p x j ∧ Hole p x ∧ z=(i*2+j)*p+(x*x+1)%p) ∨
  (∃ y < p, Side p y i ∧ y*y%p=(x*x+1)%p ∧ z=4*p+(x+y)%p)

lemma row4 (hi : i < (2:V)) (hj : j < (2:V)) : i*2+j < 4 :=
  (stripe_lt hi hj).trans_eq (by grind only)

lemma extra_total (hp : IsPrime p) (odd : 2 < p) (bad : Missing p)
    (hi : i < 2) (x : V) : ∃ z < 5*p, Extra p i x z := by
  have pos := zero_lt_one.trans hp.1
  have lim : (5:V)*p=4*p+p := by grind only
  by_cases h : ∃ y < p, y*y%p=(x*x+1)%p
  · obtain ⟨y,ly,f⟩ := h
    have py : 0 < y := by
      apply pos_of_ne_zero
      rintro rfl
      apply bad x 0
      apply mod_eq_zero_iff_dvd.mp
      rw [zero_mul,add_zero,← f,zero_mul,zero_mod]
    obtain ⟨v,lv,side,e⟩ := choose_sign hp odd ly py hi
    exact ⟨_,(add_lt_add_right (mod_lt (x+v) pos) _).trans_eq lim.symm,
      .inr ⟨v,lv,side,e.trans f,rfl⟩⟩
  · obtain ⟨j,sj⟩ := side_exists hp odd x
    exact ⟨_,(stripe_lt (row4 hi sj.lt) (mod_lt (x*x+1) pos)).trans_le
      (le_self_add.trans_eq lim.symm),.inl ⟨j,sj.lt,sj,h,rfl⟩⟩

lemma extra_unique (hp : IsPrime p) (odd : 2 < p)
    (hi : i < 2) (hk : k < 2) (lx : x < p) (lu : u < p)
    (f : Extra p i x z) (g : Extra p k u z) : i=k ∧ x=u := by
  have pos := zero_lt_one.trans hp.1
  rcases f with ⟨j,lj,sx,_,rfl⟩|⟨y,ly,sy,hy,rfl⟩ <;>
      rcases g with ⟨r,lr,su,_,e⟩|⟨v,lv,sv,hv,e⟩
  · obtain ⟨a,b⟩ := stripe_unique (mod_lt _ pos) (mod_lt _ pos) e
    obtain ⟨rfl,rfl⟩ := stripe_unique lj lr a
    exact ⟨rfl,Side.root hp lx lu sx su (cancel_add_mod pos b)⟩
  · exact ((row4 hi lj).ne (stripe_unique (mod_lt _ pos) (mod_lt _ pos) e).1).elim
  · exact ((row4 hk lr).ne' (stripe_unique (mod_lt _ pos) (mod_lt _ pos) e).1).elim
  · obtain ⟨rfl,rfl⟩ := hyperbola_unique hp odd lx ly lu lv hy hv (add_left_cancel e)
    exact ⟨sy.unique sv,rfl⟩

lemma base_extra (hp : IsPrime p) (bad : Missing p)
    (hi : i < 4) (lx : x < p) (ls : s < p)
    (f : Signed p x s) (g : Extra p k u (i*p+s)) : False := by
  have pos := zero_lt_one.trans hp.1
  rcases g with ⟨j,_,_,hole,e⟩|⟨v,_,_,_,e⟩
  · have eq := (stripe_unique ls (mod_lt _ pos) e).2
    exact hole_free hp bad lx (eq ▸ f) hole
  · exact hi.ne (stripe_unique ls (mod_lt _ pos) e).1

end FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares
