import BoundedPrimes.Divisor

/-!
Euler's four-square identity with a shift in the first coordinate.
We use nonnegative absolute differences throughout. The shift will let us
divide the quaternion in the descent without introducing signed integers.
-/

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
