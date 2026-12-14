import BoundedPrimes.LeastResidue

/-! Represent a positive prime power, including one, by a bounded condition on its prime divisors. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma greatest_below {S : V → Prop} (dS : 𝚺ᴬ₀.DefinablePred S) (hi : i ≤ n) (h : S i) :
    ∃ v ≤ n, S v ∧ ∀ t ≤ n, S t → t ≤ v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun z => ∃ t ≤ n, S t ∧ t+z=n) := by definability
  obtain ⟨z,⟨v,hv,hit,e⟩,l⟩ := ISigma0.least_number d (x := n-i)
    ⟨i,hi,h,add_tsub_self_of_le hi⟩
  refine ⟨v,hv,hit,?_⟩
  intro t ht st
  have f := add_tsub_self_of_le ht
  have le : z ≤ n-t := le_of_not_gt fun lt => l _ lt ⟨t,ht,st,f⟩
  exact (add_le_add_iff_right z).mp ((add_le_add_right le t).trans_eq (f.trans e.symm))

def PurePower (p u : V) : Prop := 0 < u ∧ ∀ r ≤ u, IsPrime r → r ∣ u → r = p

lemma pure_one (p : V) : PurePower p 1 :=
  ⟨zero_lt_one,fun _ le hp => (hp.1.not_ge le).elim⟩

lemma PurePower.dvd (hu : PurePower p u) (high : 1 < u) : p ∣ u := by
  obtain ⟨s,l,prime,dvd⟩ := exists_prime_divisor high
  rwa [hu.2 s l prime dvd] at dvd

lemma PurePower.factor (hu : PurePower p u) (dv : v ∣ u) : PurePower p v := by
  have lv := Arithmetic.le_of_dvd hu.1 dv
  have pos := lt_of_le_of_ne (Arithmetic.zero_le v) (by
    intro eq
    rw [← eq,zero_dvd_iff] at dv
    exact hu.1.ne' dv)
  exact ⟨pos,fun r l hr d => hu.2 r (l.trans lv) hr (dvd_trans d dv)⟩

lemma PurePower.peel (hp : IsPrime p) (hu : PurePower p u) (high : 1 < u) :
    ∃ v, u=p*v ∧ PurePower p v ∧ v < u := by
  obtain ⟨v,e⟩ := hu.dvd high
  have hv := hu.factor (show v ∣ u by rw [e]; exact dvd_mul_left _ _)
  exact ⟨v,e,hv,(lt_mul_of_one_lt_left hv.1 hp.1).trans_eq e.symm⟩

lemma prime_dvd_prime (hp : IsPrime p) (hq : IsPrime q) (d : p ∣ q) : p=q :=
  (hq.2 _ (Arithmetic.le_of_dvd (zero_lt_one.trans hq.1) d) d).resolve_left hp.1.ne'

lemma PurePower.step (hp : IsPrime p) (hu : PurePower p u) : PurePower p (p*u) := by
  refine ⟨mul_pos (zero_lt_one.trans hp.1) hu.1,?_⟩
  intro r _ hr d
  rcases prime_product hr d with e|e
  · exact prime_dvd_prime hr hp e
  · exact hu.2 _ (Arithmetic.le_of_dvd hu.1 e) hr e

lemma cancel_divisor (hp : 0 < p) (h : p*u ∣ p*v) : u ∣ v := by
  obtain ⟨t,e⟩ := h
  rw [mul_assoc] at e
  exact ⟨t,mul_left_cancel₀ hp.ne' e⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
