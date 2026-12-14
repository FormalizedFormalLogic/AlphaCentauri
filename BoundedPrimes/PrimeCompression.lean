import BoundedPrimes.GapCapacity
import BoundedPrimes.RelationalPigeonhole

/-! A prime gap gives the forbidden bounded-definable compression in the very same model. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


def GapRoute (a z y : V) : Prop :=
  ∃ i < a, ∃ j < 9*log a, z = i*(9*log a)+j ∧ Route a (a^10) i j y

theorem gap_route_defined (a : V) : 𝚺ᴬ₀.DefinableRel (GapRoute a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := route_defined a (a^10)
  unfold GapRoute
  definability

theorem gap_route_total (ha : 6 ≤ a) (gap : ∀ p ≤ a^11, IsPrime p → p ≤ a)
    (lz : z < 9*(a*log a)) : ∃ y < 8*(a*log a), GapRoute a z y := by
  obtain ⟨i,li,j,lj,eq⟩ := split_input ha lz
  have pos := pow_pos (gap_positive ha).1 10
  obtain ⟨y,ly,hit⟩ := route_exists pos li lj (row_room ha i)
    (fun p lp => gap p (lp.trans (row_high ha li)))
  exact ⟨y,ly.trans_le (gap_capacity ha),i,li,j,lj,eq,hit⟩

theorem gap_route_disjoint (ha : 6 ≤ a) (hz : GapRoute a z y) (hw : GapRoute a w y) : z=w := by
  obtain ⟨i,li,j,lj,ez,u⟩ := hz
  obtain ⟨r,lr,s,ls,ew,v⟩ := hw
  obtain ⟨rfl,rfl⟩ := route_unique (pow_pos (gap_positive ha).1 10) li lr lj ls u v
  exact ez.trans ew.symm

theorem prime_gap_compression (ha : 6 ≤ a) (gap : ∀ p ≤ a^11, IsPrime p → p ≤ a) :
    ∃ f : V → V, Compression (9*(a*log a)) (8*(a*log a)) f :=
  relational_compression (gap_route_defined a) (fun _ l => gap_route_total ha gap l)
    (fun _ _ _ _ _ _ => gap_route_disjoint ha)

theorem prime_above_six (ha : 6 ≤ a) : ∃ p ≤ a^11, a < p ∧ IsPrime p := by
  by_contra bad
  have gap : ∀ p ≤ a^11, IsPrime p → p ≤ a :=
    fun p lp hp => le_of_not_gt fun gt => bad ⟨p,lp,gt,hp⟩
  obtain ⟨f,cf⟩ := prime_gap_compression ha gap
  exact no_nine_into_eight (mul_pos (gap_positive ha).1 (gap_positive ha).2.1) cf

end FFL.FirstOrder.Arithmetic.BoundedPrimes
