import BoundedPrimes.Relativized.Recovery

/-! Arithmetic WPHP for bounded-definable functions. The coefficient is
short, while the domain and codomain may have arbitrary size. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m r : V} {f : V → V} {p x : V}

theorem weak_pigeonhole (cf : Compression m p f) (short : Brief r) : r*m ≤ (r+1)*p :=
  Relativized.recovered_weak_pigeonhole cf short

theorem no_nine_into_eight (hx : 0 < x) (cf : Compression (9*x) (8*x) f) : False := by
  have h := weak_pigeonhole cf (standard_brief 9)
  rw [Nat.cast_ofNat] at h
  have bad : (9+1)*(8*x) < 9*(9*x) := calc
    _ < (9+1)*(8*x)+x := lt_add_of_pos_right _ hx
    _ = _ := by grind only
  exact bad.not_ge h

end FFL.FirstOrder.Arithmetic.BoundedPrimes
