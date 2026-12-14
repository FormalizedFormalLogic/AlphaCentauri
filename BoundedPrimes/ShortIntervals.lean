import BoundedPrimes.PolySum

/-! Arithmetic bounds used to specialize the quantitative theorem and to
state the short-target lemma. No counting trees are needed here. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y : V} {d : ℕ}

structure CountRoom (X : V) (a : ℕ) : Prop where
  large : 1 < X
  cutoff_le : (cutoff a 1 : V) ≤ log X

lemma times_le {x y u v : V} (h : x ≤ u) (k : y ≤ v) : x*y ≤ u*v :=
  (Arithmetic.mul_le_mul_right h).trans (Arithmetic.mul_le_mul_left k)

lemma le_of_balance {a b x y : V} (h : x ≤ y) (e : a+y = b+x) : a ≤ b := by
  apply (add_le_add_iff_right x).mp
  exact (add_le_add_right h _).trans_eq e

lemma standard_power (k : ℕ) : Exponential (k : V) ((2^k : ℕ) : V) := by
  simpa using power_scale (V := V) Exponential.exponential_one_two k

lemma cutoff_step {a c : ℕ} (h : (cutoff a (c + 1) : V) ≤ log X) : (cutoff a c : V) ≤ log X := by
  have hc : cutoff a c ≤ cutoff a (c + 1) := by simp only [cutoff]; omega
  exact le_trans (Nat.cast_le.mpr hc) h

def Brief (n : V) : Prop := ∃ X d, CountRoom X d ∧ n ≤ (log X)^d

lemma CountRoom.enlarge (room : CountRoom X d) (le : X ≤ Y) : CountRoom Y d :=
  ⟨room.large.trans_le le, room.cutoff_le.trans (log_monotone le)⟩

lemma Brief.mono (h : Brief n) (le : m ≤ n) : Brief m := by
  obtain ⟨X,d,room,bound⟩ := h
  exact ⟨X,d,room,le.trans bound⟩

lemma brief_of_bound (h : n ≤ (log X)^d) : Brief n := by
  let L : V := ((2^cutoff d 1 : ℕ) : V)
  let Y := 2+X+L
  have two : (2 : V) ≤ Y := le_trans le_self_add le_self_add
  have xl : X ≤ Y := le_trans le_add_self le_self_add
  have lim : (cutoff d 1 : V) ≤ log Y :=
    (standard_power (V := V) (cutoff d 1)).log_eq_of_exp.ge.trans
      (log_monotone (show L ≤ Y from le_add_self))
  exact ⟨Y,d,⟨one_lt_two.trans_le two,lim⟩,
    h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone xl) d)⟩

lemma Brief.mul (l : Brief m) (r : Brief n) : Brief (m*n) := by
  obtain ⟨X,d,_,hm⟩ := l
  obtain ⟨Y,e,_,hn⟩ := r
  apply brief_of_bound (X := X+Y) (d := d+e)
  rw [pow_add]
  exact times_le (hm.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le_self_add) d))
    (hn.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le_add_self) e))

lemma standard_brief (m : ℕ) : Brief (m : V) := by
  apply brief_of_bound (d := 1) (X := ((2^m : ℕ) : V))
  rw [pow_one,(standard_power (V := V) m).log_eq_of_exp]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
