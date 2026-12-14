import AlphaCentauri.FirstOrder.Arithmetic.IDelta.MissingMessage
import AlphaCentauri.FirstOrder.Arithmetic.NumberTheory.UnboundedPrimes
import AlphaCentauri.FirstOrder.Arithmetic.Pigeonhole.Relativized

/-! # Four squares

Lagrange's four-square theorem over `𝗜𝚺₀`. -/

/-! ## Norm -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {p a b c d x y z u v w i j k m n r s t : V}

variable {e f g h q : V}

def Rep (n : V) : Prop :=
  ∃ a ≤ n, ∃ b ≤ n, ∃ c ≤ n, ∃ d ≤ n, n=a*a+b*b+c*c+d*d

lemma rep_def : 𝚺ᴬ₀.DefinablePred (Rep (V := V)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Rep
  definability

lemma rep_of_eq (e : n=a*a+b*b+c*c+d*d) : Rep n := by
  have le (x : V) : x ≤ x*x := by simp
  subst n
  exact ⟨a,(le a).trans ((le_self_add.trans le_self_add).trans le_self_add),
    b,(le b).trans ((le_add_self.trans le_self_add).trans le_self_add),
    c,(le c).trans (le_add_self.trans le_self_add),d,(le d).trans le_add_self,rfl⟩

noncomputable def gap (x y : V) := x-y+(y-x)

lemma gap_of_le (l : x ≤ y) : gap x y = y-x := by
  rw [gap,sub_spec_of_le l,zero_add]

lemma gap_of_ge (l : y ≤ x) : gap x y = x-y := by
  rw [gap,sub_spec_of_le l,add_zero]

lemma gap_sq (x y : V) : gap x y * gap x y + 2*x*y = x*x+y*y := by
  rcases le_total x y with l|l
  · rw [gap_of_le l]
    obtain ⟨u,rfl⟩ := le_iff_exists_add.mp l
    rw [add_sub_self']
    grind only
  · rw [gap_of_ge l]
    obtain ⟨u,rfl⟩ := le_iff_exists_add.mp l
    rw [add_sub_self']
    grind only

lemma four_differences (a b c d e f g h : V) :
    ∃ n, Rep n ∧ n + 2*(a*b+c*d+e*f+g*h) =
      a*a+b*b+(c*c+d*d)+(e*e+f*f)+(g*g+h*h) := by
  refine ⟨_,rep_of_eq (a := gap a b) (b := gap c d) (c := gap e f) (d := gap g h)
    rfl,?_⟩
  rw [← gap_sq a b,← gap_sq c d,← gap_sq e f,← gap_sq g h]
  grind only

set_option maxHeartbeats 1500000 in
theorem shifted_euler (a b c d x y z w t : V) :
    ∃ n, Rep n ∧ n + 2*t*(a*x+b*y+c*z+d*w) =
      (a*a+b*b+c*c+d*d)*(x*x+y*y+z*z+w*w)+t*t := by
  obtain ⟨n,rep,eq⟩ := four_differences (a*x+b*y+c*z+d*w) t
    (a*y+c*w) (b*x+d*z) (a*z+d*y) (c*x+b*w) (a*w+b*z) (d*x+c*y)
  refine ⟨n,rep,?_⟩
  apply add_right_cancel (b := 2*((a*y+c*w)*(b*x+d*z) +
    (a*z+d*y)*(c*x+b*w) + (a*w+b*z)*(d*x+c*y)))
  rw [add_assoc,show 2*t*(a*x+b*y+c*z+d*w) +
    2*((a*y+c*w)*(b*x+d*z)+(a*z+d*y)*(c*x+b*w)+(a*w+b*z)*(d*x+c*y)) =
    2*((a*x+b*y+c*z+d*w)*t+(a*y+c*w)*(b*x+d*z)+
       (a*z+d*y)*(c*x+b*w)+(a*w+b*z)*(d*x+c*y)) by
      grind only,eq]
  grind only

theorem Rep.mul (r : Rep m) (s : Rep n) : Rep (m*n) := by
  obtain ⟨a,_,b,_,c,_,d,_,rfl⟩ := r
  obtain ⟨x,_,y,_,z,_,w,_,rfl⟩ := s
  obtain ⟨u,rep,eq⟩ := shifted_euler a b c d x y z w 0
  rw [mul_zero,zero_mul,add_zero,zero_mul,add_zero] at eq
  exact eq ▸ rep

end FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

/-! ## Residues -/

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

/-! ## Signs -/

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

/-! ## Slots -/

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

/-! ## Modular contradiction -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {p a b c d x y z u v w i j k m n r s t : V}


def Routing (p a z : V) : Prop :=
  (∃ i < 4, ∃ x < p, ∃ s < p, a=i*p+x ∧ Signed p x s ∧ z=i*p+s) ∨
  (∃ i < 2, ∃ x < p, a=4*p+(i*p+x) ∧ Extra p i x z)

lemma routing_defined (p : V) : 𝚺ᴬ₀.DefinableRel (Routing p) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : 𝚺ᴬ₀.DefinableRel₃ (Extra p) := by
    unfold Extra Side Hole
    definability
  unfold Routing Signed
  definability

lemma routing_total (hp : IsPrime p) (odd : 2 < p) (bad : Missing p)
    (la : a < 6*p) : ∃ z < 5*p, Routing p a z := by
  have pos := zero_lt_one.trans hp.1
  rcases lt_or_ge a (4*p) with lt|le
  · have l := mod_lt a pos
    obtain ⟨s,ls,h⟩ := signed_exists hp odd (a%p)
    have r := div_lt_of_lt_mul lt
    have lim : 4*p ≤ 5*p := by rw [show 5*p=4*p+p by grind only]; exact le_self_add
    exact ⟨_,(stripe_lt r ls).trans_le lim,
      .inl ⟨a/p,r,a%p,l,s,ls,by rw [mul_comm,div_add_mod],h,rfl⟩⟩
  obtain ⟨b,rfl⟩ := le_iff_exists_add.mp le
  rw [show 6*p=4*p+2*p by grind only] at la
  have lb := (add_lt_add_iff_left _).mp la
  have r := div_lt_of_lt_mul lb
  obtain ⟨z,lz,h⟩ := extra_total hp odd bad r (b%p)
  exact ⟨z,lz,.inr ⟨b/p,r,b%p,mod_lt b pos,by rw [mul_comm (b/p),div_add_mod],h⟩⟩

lemma routing_disjoint (hp : IsPrime p) (odd : 2 < p) (bad : Missing p)
    (f : Routing p a z) (g : Routing p b z) : a=b := by
  rcases f with ⟨i,hi,x,lx,s,ls,rfl,h,eq⟩|⟨i,hi,x,lx,rfl,h⟩ <;>
      rcases g with ⟨k,hk,y,ly,t,lt,rfl,w,et⟩|⟨k,hk,y,ly,rfl,w⟩
  · obtain ⟨rfl,rfl⟩ := stripe_unique ls lt (eq.symm.trans et)
    rw [Signed.unique hp bad lx ly h w]
  · exact (base_extra hp bad hi lx ls h (eq ▸ w)).elim
  · exact (base_extra hp bad hk ly lt w (et ▸ h)).elim
  · obtain ⟨rfl,rfl⟩ := extra_unique hp odd hi hk lx ly h w
    rfl

theorem six_into_five (hp : IsPrime p) (odd : 2 < p) (bad : Missing p) :
    ∃ f, Compression (6*p) (5*p) f :=
  relational_compression (routing_defined p) (fun _ l => routing_total hp odd bad l)
    (fun _ _ _ _ _ _ => routing_disjoint hp odd bad)

theorem minus_one (hp : IsPrime p) (odd : 2 < p) :
    ∃ x y : V, p ∣ x*x+y*y+1 := by
  by_contra fail
  have bad : Missing p := fun x y h => fail ⟨x,y,h⟩
  obtain ⟨_,cf⟩ := six_into_five hp odd bad
  have h := weak_pigeonhole cf (standard_brief 6)
  rw [Nat.cast_ofNat] at h
  have impossible : (6+1)*(5*p) < 6*(6*p) := calc
    _ < (6+1)*(5*p)+p := lt_add_of_pos_right _ (zero_lt_one.trans hp.1)
    _ = _ := by grind only
  exact impossible.not_ge h

end FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

/-! ## Rounding -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {p a b c d x y z u v w i j k m n r s t : V}


/-- A block of k coordinates with original squared norm n and squared error s. -/
def Window (m k n s : V) : Prop :=
  4*s ≤ k*(m*m) ∧ ((s=0 ∨ 4*s=k*(m*m)) → ∃ t, n=m*m*t+s)

lemma Window.add (h : Window m i a r) (g : Window m j b s) :
    Window m (i+j) (a+b) (r+s) := by
  unfold Window
  rw [mul_add,add_mul]
  refine ⟨add_le_add h.1 g.1,fun e => ?_⟩
  have ends : (r=0 ∨ 4*r=i*(m*m)) ∧ (s=0 ∨ 4*s=j*(m*m)) := by
    rcases e with z|eq
    · exact ⟨.inl (add_eq_zero.mp z).1,.inl (add_eq_zero.mp z).2⟩
    · have ha := h.1
      have hb := g.1
      have both : 4*r=i*(m*m) ∧ 4*s=j*(m*m) := by grind only
      exact ⟨.inr both.1,.inr both.2⟩
  obtain ⟨u,eu⟩ := h.2 ends.1
  obtain ⟨v,ev⟩ := g.2 ends.2
  exact ⟨u+v,by rw [eu,ev,mul_add]; ac_rfl⟩

lemma square_bound (l : r+r ≤ m) : 4*(r*r) ≤ m*m := by
  rw [show 4*(r*r)=(r+r)^2 by rw [sq]; grind only,← sq]
  exact sq_le_sq.mpr l

lemma window_down (l : r+r ≤ m) (e : a=m*x+r) : Window m 1 (a*a) (r*r) := by
  unfold Window
  rw [one_mul]
  refine ⟨square_bound l,?_⟩
  rintro (z|full)
  · have zr := (mul_eq_zero.mp z).elim id id
    exact ⟨x*x,by rw [e,zr]; grind only⟩
  have eq : r+r=m := le_antisymm l (le_of_not_gt fun lt =>
    (sq_lt_sq.mpr lt).ne (by rw [sq,sq,← full]; grind only))
  refine ⟨x*x+x,?_⟩
  rw [e,← eq]
  grind only

lemma window_up (pos : 0 < r) (l : r+r < m) : Window m 1 (a*a) (r*r) := by
  have h : 4*(r*r) < m*m := by
    rw [show 4*(r*r)=(r+r)^2 by rw [sq]; grind only,← sq]
    exact sq_lt_sq.mpr l
  unfold Window
  rw [one_mul]
  refine ⟨h.le,?_⟩
  intro e
  have z := (mul_eq_zero.mp (e.resolve_right h.ne)).elim id id
  exact (pos.ne' z).elim

theorem nearest (pos : 0 < m) (a : V) :
    ∃ x r, r=gap a (m*x) ∧ r+r ≤ m ∧ r*r%m=a*a%m ∧ Window m 1 (a*a) (r*r) := by
  let r := a%m
  have lt : r < m := mod_lt _ pos
  have de : a=m*(a/m)+r := (div_add_mod a m).symm
  have cong : r*r%m=a*a%m := square_mod pos (mod_eq_self_of_lt lt)
  rcases le_or_gt (r+r) m with l|l
  · have g : gap a (m*(a/m)) = r := by
      rw [gap_of_ge (mul_div_le_pos a pos)]
      exact (mod_def a m).symm
    exact ⟨a/m,r,g.symm,l,cong,window_down l de⟩
  · have f := sub_add_self_of_le lt.le
    have lp : m-r < r := (add_lt_add_iff_right r).mp (f.trans_lt l)
    have sm : m-r+(m-r) < m := (add_lt_add_right lp _).trans_eq f
    have g : gap a (m*(a/m+1)) = m-r := by
      rw [gap_of_le (lt_mul_div a pos).le]
      apply add_right_cancel (b := a)
      rw [sub_add_self_of_le (lt_mul_div a pos).le,mul_add,mul_one]
      calc
        _ = m*(a/m)+(m-r+r) := by rw [f]
        _ = _ := by rw [← add_assoc,add_comm (m*(a/m)),add_assoc,← de]
    exact ⟨a/m+1,m-r,g.symm,sm.le,(reflected_square pos lt.le).trans cong,
      window_up (pos_sub_iff_lt.mpr lt) sm⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

/-! ## Descent -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {p a b c d x y z u v w i j k m n r s t : V}

variable {e f g h q : V}

/-- Squared distance to a multiple of the vector (x,y,z,w). -/
lemma norm_balance (a b c d x y z w m : V) :
    gap a (m*x)*gap a (m*x) + gap b (m*y)*gap b (m*y) +
    gap c (m*z)*gap c (m*z) + gap d (m*w)*gap d (m*w) +
    2*m*(a*x+b*y+c*z+d*w) =
    a*a+b*b+c*c+d*d + m*m*(x*x+y*y+z*z+w*w) := by
  calc
    _ = (gap a (m*x)*gap a (m*x) + 2*a*(m*x)) +
        (gap b (m*y)*gap b (m*y) + 2*b*(m*y)) +
        (gap c (m*z)*gap c (m*z) + 2*c*(m*z)) +
        (gap d (m*w)*gap d (m*w) + 2*d*(m*w)) := by grind only
    _ = _ := by rw [gap_sq,gap_sq,gap_sq,gap_sq]; grind only

lemma scale_balance (e : n+2*p*t=m*p*q+p*p)
    (f : s+2*m*t=m*p+m*m*q) : m*n=p*s := by
  apply add_right_cancel (b := m*(2*p*t))
  calc
    _ = m*(m*p*q+p*p) := by rw [← mul_add,e]
    _ = p*(m*p+m*m*q) := by grind only
    _ = _ := by rw [← f,mul_add]; congr 1; grind only

theorem rounded_product (hm : 0 < m) (rep : Rep (m*p)) :
    ∃ n s, Rep n ∧ m*n=p*s ∧ Window m 4 (m*p) s := by
  obtain ⟨a,_,b,_,c,_,d,_,eq⟩ := rep
  obtain ⟨x,r,er,_,_,ha⟩ := nearest hm a
  obtain ⟨y,u,eu,_,_,hb⟩ := nearest hm b
  obtain ⟨z,v,ev,_,_,hc⟩ := nearest hm c
  obtain ⟨w,t,et,_,_,hd⟩ := nearest hm d
  have limit := ((ha.add hb).add hc).add hd
  rw [← eq,show (1:V)+1+1+1=4 by grind only] at limit
  have bal := norm_balance a b c d x y z w m
  rw [← eq,← er,← eu,← ev,← et] at bal
  obtain ⟨n,rn,h⟩ := shifted_euler a b c d x y z w p
  rw [← eq] at h
  exact ⟨n,_,rn,scale_balance h bal,limit⟩

lemma window_strict (hp : IsPrime p) (lo : 1 < m) (hi : m < p)
    (win : Window m 4 (m*p) s) : 0 < s ∧ s < m*m := by
  have pos := zero_lt_one.trans lo
  have bad (d : m*m ∣ m*p) : False := by
    obtain ⟨u,h⟩ := d
    rw [mul_assoc] at h
    have dv : m ∣ p := ⟨u,mul_left_cancel₀ pos.ne' h⟩
    exact lo.ne' ((hp.2 m hi.le dv).resolve_right hi.ne)
  constructor
  · apply pos_of_ne_zero
    intro z
    obtain ⟨t,h⟩ := win.2 (.inl z)
    rw [z,add_zero] at h
    exact bad ⟨t,h⟩
  · apply Arithmetic.lt_of_mul_lt_mul_left (a := 4)
    apply lt_of_le_of_ne win.1
    intro eq
    obtain ⟨t,h⟩ := win.2 (.inr eq)
    have e := mul_left_cancel₀ (show (4:V) ≠ 0 by simp) eq
    exact bad ⟨t+1,by rw [mul_add,mul_one,h,e]⟩

theorem descend (hp : IsPrime p) (lo : 1 < m) (hi : m < p) (rep : Rep (m*p)) :
    ∃ k < m, 0 < k ∧ Rep (k*p) := by
  have pm := zero_lt_one.trans lo
  have pp := zero_lt_one.trans hp.1
  obtain ⟨n,s,r,eq,win⟩ := rounded_product pm rep
  obtain ⟨ls,hs⟩ := window_strict hp lo hi win
  have dn : p ∣ n := (prime_product hp (show p ∣ m*n from ⟨s,eq⟩)).resolve_left
    (not_dvd_of_lt pm hi)
  obtain ⟨k,rfl⟩ := dn
  rw [mul_left_comm m p k] at eq
  have e := mul_left_cancel₀ pp.ne' eq
  rw [← e] at ls hs
  refine ⟨k,Arithmetic.lt_of_mul_lt_mul_left hs,?_,by rw [mul_comm]; exact r⟩
  exact pos_of_ne_zero fun h => ls.ne' (by rw [h,mul_zero])

/-- Only the bounded predicate 0 < k ∧ Rep (k*p) occurs in minimization. -/
theorem remove_multiplier (hp : IsPrime p) (hm : 0 < m) (lt : m < p)
    (rep : Rep (m*p)) : Rep p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := rep_def (V := V)
  have df : 𝚺ᴬ₀.DefinablePred (fun k => 0 < k ∧ Rep (k*p)) := by definability
  obtain ⟨k,⟨pk,rk⟩,minimal⟩ := ISigma0.least_number df (x := m) ⟨hm,rep⟩
  have km : k ≤ m := le_of_not_gt fun h => minimal m h ⟨hm,rep⟩
  rcases (pos_iff_one_le.mp pk).eq_or_lt with e|lo
  · rwa [← e,one_mul] at rk
  obtain ⟨l,hl,pl,rl⟩ := descend hp lo (km.trans_lt lt) rk
  exact (minimal l hl ⟨pl,rl⟩).elim

end FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

/-! ## Main theorem -/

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
