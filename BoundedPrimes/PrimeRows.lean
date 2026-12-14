import BoundedPrimes.RowDistance

/-! Row selection by a bounded maximum over prime powers and a bounded minimum over rows. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


def TopRow (a x p k : V) : Prop :=
  k < a ∧ ∀ i < a, ∀ u ≤ x+a, PurePower p u → u ∣ x+i → u ∣ x+k

def FirstRow (a x p k : V) : Prop := TopRow a x p k ∧ ∀ j < k, ¬TopRow a x p j

def MarkedRow (a x k : V) : Prop := ∃ p ≤ a, IsPrime p ∧ FirstRow a x p k

lemma top_defined (a x : V) : 𝚺ᴬ₀.DefinableRel (TopRow a x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold TopRow PurePower
  definability

lemma first_defined (a x : V) : 𝚺ᴬ₀.DefinableRel (FirstRow a x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := top_defined a x
  unfold FirstRow
  definability

lemma marked_defined (a x : V) : 𝚺ᴬ₀.DefinablePred (MarkedRow a x) := by
  have := first_defined a x
  unfold MarkedRow
  definability

lemma first_row (ha : 0 < a) (x : V) (hp : IsPrime p) : ∃ k < a, FirstRow a x p k := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun u => PurePower p u ∧ ∃ i < a, u ∣ x+i) := by
    unfold PurePower
    definability
  obtain ⟨v,_,⟨hv,i,li,di⟩,max⟩ := greatest_below d
    ((pos_iff_one_le.mp ha).trans (le_add_self : a ≤ x+a)) ⟨pure_one p,0,ha,one_dvd _⟩
  have hi : TopRow a x p i := by
    refine ⟨li,?_⟩
    intro j lj u lu hu du
    exact dvd_trans (hu.chain hp hv (max u lu ⟨hu,j,lj,du⟩)) di
  have := top_defined a x
  obtain ⟨k,hk,e⟩ := ISigma0.least_number (show 𝚺ᴬ₀.DefinablePred (TopRow a x p) by definability) hi
  exact ⟨k,hk.1,hk,e⟩

lemma FirstRow.unique (c : FirstRow a x p i) (e : FirstRow a x p j) : i=j :=
  le_antisymm (le_of_not_gt fun l => c.2 _ l e.1) (le_of_not_gt fun l => e.2 _ l c.1)

def PrimeCode (p c : V) : Prop := (c=0 ∧ p=2) ∨ (0 < c ∧ p=2*c+1)

lemma prime_code (hp : IsPrime p) (le : p ≤ a) :
    ∃ c ≤ a/2, PrimeCode p c := by
  rcases mod_two p with e|e
  · have d : 2 ∣ p := mod_eq_zero_iff_dvd.mp e
    have l := Arithmetic.le_of_dvd (zero_lt_one.trans hp.1) d
    exact ⟨0,Arithmetic.zero_le _,.inl ⟨rfl,((hp.2 2 l d).resolve_left one_lt_two.ne').symm⟩⟩
  · have eq := div_add_mod p 2
    rw [e] at eq
    have pos : 0 < p/2 := by
      rcases (Arithmetic.zero_le (p/2)).eq_or_lt with l|l
      · rw [← l,mul_zero,zero_add] at eq
        exact (hp.1.ne eq).elim
      · exact l
    refine ⟨p/2,?_,.inr ⟨pos,eq.symm⟩⟩
    apply le_of_not_gt
    intro gt
    exact (lt_mul_div a zero_lt_two).not_ge
      ((Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr gt)).trans ((mul_div_le p 2).trans le))

lemma PrimeCode.unique (u : PrimeCode p c) (v : PrimeCode q c) : p=q := by
  rcases u with ⟨l,h⟩|⟨l,h⟩ <;> rcases v with ⟨r,g⟩|⟨r,g⟩
  · exact h.trans g.symm
  · exact (r.ne' l).elim
  · exact (l.ne' r).elim
  · exact h.trans g.symm

end FFL.FirstOrder.Arithmetic.BoundedPrimes
