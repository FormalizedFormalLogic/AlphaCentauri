import BoundedPrimes.FourSquares.Norm
import BoundedPrimes.FourSquares.Residues

/-!
A nearest multiple is chosen by division, rounding half-way cases down.
At either extreme of the four-dimensional distance bound, the original
norm would be divisible by the square of the modulus.
-/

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
