import BoundedPrimes.PrimeRows

/-! A single bounded relation transports a slot from a row to a block indexed by a distance. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma prior_defined : 𝚺ᴬ₀.DefinableRel₃ (PriorPart : V → V → V → Prop) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : 𝚺ᴬ₀.DefinableRel (BelowPrime : V → V → Prop) := by
    unfold BelowPrime
    definability
  unfold PriorPart
  definability

lemma prime_step_defined : 𝚺ᴬ₀.DefinableRel₄ (PrimeStep : V → V → V → V → Prop) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := prior_defined (V := V)
  unfold PrimeStep PurePower
  definability

def Transport (a x i j z : V) : Prop :=
  ∃ p ≤ a, ∃ v ≤ x+i, ∃ M ≤ x+i, ∃ h ≤ log p, ∃ k < a, ∃ d ≤ a, ∃ N ≤ d,
    PrimeStep (x+i) p v M ∧ j=log (M*v)+h ∧ FirstRow a x p k ∧
    Wrapped a (p*v) i k d ∧ PrimeStep d p v N ∧
    z=(d-1)*(2*log a)+(2*log (N*v)+h)

lemma transport_defined (a x : V) : 𝚺ᴬ₀.DefinableRel₃ (Transport a x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := prime_step_defined (V := V)
  have := first_defined a x
  have : 𝚺ᴬ₀.DefinableRel₄ (Wrapped a) := by unfold Wrapped; definability
  unfold Transport
  definability

lemma stripe_lt (li : i < a) (lj : j < w) : i*w+j < a*w := by
  apply (add_lt_add_right lj (i*w)).trans_le
  rw [← add_one_mul]
  exact Arithmetic.mul_le_mul_right (succ_le_iff_lt.mpr li)

lemma stripe_unique (lj : j < w) (lh : h < w) (e : i*w+j=k*w+h) : i=k ∧ j=h := by
  have d := congrArg (fun n => n/w) e
  have m := congrArg (fun n => n%w) e
  rw [div_mul_add _ _ lj,div_mul_add _ _ lh] at d
  rw [mod_mul_add_of_lt _ _ lj,mod_mul_add_of_lt _ _ lh] at m
  exact ⟨d,m⟩

lemma carried_bound (s : PrimeStep d p v N) (pos : 0 < d) (le : d ≤ a) (lh : h ≤ log p) :
    2*log (N*v)+h < 2*log a :=
  (s.slot_bound lh).trans_le (Arithmetic.mul_le_mul_left (log_monotone ((s.end_le pos).trans le)))

lemma dist_index (pos : 0 < d) (le : d ≤ a) : d-1 < a :=
  lt_of_lt_of_le ((lt_add_one _).trans_eq (sub_add_self_of_le (pos_iff_one_le.mp pos))) le

theorem transport_exists (pos : 0 < x) (li : i < a) (lj : j < log (x+i))
    (size : ∀ p ≤ x+i, IsPrime p → p ≤ a) (free : ¬MarkedRow a x i) :
    ∃ z < a*(2*log a), Transport a x i j z := by
  have row := pos.trans_le (le_self_add : x ≤ x+i)
  obtain ⟨p,lp,v,lv,M,lM,h,lh,s,e⟩ := slot_cover row lj
  have small := size p lp s.1
  obtain ⟨k,lk,first⟩ := first_row ((Arithmetic.zero_le _).trans_lt li) x s.1
  have ne : i ≠ k := fun eq => free ⟨p,small,s.1,eq.symm ▸ first⟩
  have divi := s.2.2.2
  have divk := first.1.2 i li _ ((Arithmetic.le_of_dvd row divi).trans
    (add_le_add_right li.le x)) (s.2.2.1.step s.1) divi
  obtain ⟨d,wrap⟩ := wrap_exists (s.2.2.1.step s.1).1 li lk ne divi divk
  obtain ⟨N,lN,prior⟩ := prior_exists wrap.1 p
  have t : PrimeStep d p v N := ⟨s.1,prior,s.2.2.1,wrap.2.2.1⟩
  exact ⟨_,stripe_lt (dist_index wrap.1 wrap.2.1) (carried_bound t wrap.1 wrap.2.1 lh),
    p,small,v,lv,M,lM,h,lh,k,lk,d,wrap.2.1,N,lN,s,e,first,wrap,t,rfl⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
