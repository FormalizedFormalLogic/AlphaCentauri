import BoundedPrimes.FourSquares.Rounding

/-!
Descent on the least positive multiplier m for which mp is a sum of four squares.
If A has norm mp and X is obtained by rounding A/m, the new quaternion
has norm p times the squared rounding error divided by m. All divisions
in this account are justified by identities in the nonnegative semiring.
-/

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
