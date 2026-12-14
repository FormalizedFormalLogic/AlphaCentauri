import BoundedPrimes.SmoothPart

/-! Cover every bit position by one prime step in a chain of divisors. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma positive_factor (pos : 0 < y) (d : x ∣ y) : 0 < x := by
  rcases (Arithmetic.zero_le x).eq_or_lt with e|e
  · rw [← e,zero_dvd_iff] at d
    exact (pos.ne' d).elim
  · exact e

lemma prime_cross (pos : 0 < y) (low : j < log y) :
    ∃ p ≤ y, IsPrime p ∧ ∃ M ≤ y, PriorPart y p M ∧ log M ≤ j ∧
      ∃ u ≤ y, PurePower p u ∧ u ∣ y ∧ j < log (M*u) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let S := fun p => ∃ x ≤ y, x ∣ y ∧ BelowPrime (p+1) x ∧ j < log x
  have ds : 𝚺ᴬ₀.DefinablePred S := by unfold S BelowPrime; definability
  have sy : S y := ⟨y,le_rfl,dvd_refl _,fun _ h _ _ => lt_succ_iff_le.mpr h,low⟩
  obtain ⟨p,⟨x,lx,dx,bx,jx⟩,min⟩ := ISigma0.least_number ds sy
  have py : p ≤ y := le_of_not_gt fun l => min y l sy
  have xp := positive_factor pos dx
  have hi : 1 < x := by
    rcases (pos_iff_one_le.mp xp).eq_or_lt with e|h
    · rw [← e,log_one] at jx
      exact ((Arithmetic.zero_le j).not_gt jx).elim
    · exact h
  obtain ⟨r,lr,hr,dr⟩ := exists_prime_divisor hi
  have pp := (zero_lt_one.trans hr.1).trans_le (lt_succ_iff_le.mp (bx _ lr hr dr))
  have small (z : V) (lz : z ≤ y) (dz : z ∣ y) (bz : BelowPrime p z) : log z ≤ j := by
    apply le_of_not_gt
    intro gt
    have e := sub_add_self_of_le (pos_iff_one_le.mp pp)
    exact min (p-1) ((lt_add_one _).trans_eq e) ⟨z,lz,dz,by rwa [e],gt⟩
  have prime : IsPrime p := by
    by_contra bad
    apply jx.not_ge
    apply small x lx dx
    intro q l h d
    exact lt_of_le_of_ne (lt_succ_iff_le.mp (bx _ l h d)) (fun e => bad (e ▸ h))
  obtain ⟨M,lM,pre⟩ := prior_exists pos p
  obtain ⟨u,lu,hu,du,t,e,bt⟩ := strip_prime xp prime bx
  have dt : t ∣ y := dvd_trans (show t ∣ x by rw [e]; exact dvd_mul_right _ _) dx
  have tM := pre.2.2.2 t (Arithmetic.le_of_dvd pos dt) dt bt
  refine ⟨p,py,prime,M,lM,pre,small M lM pre.2.1 pre.2.2.1,
    u,lu.trans lx,hu,dvd_trans du dx,jx.trans_le (log_monotone ?_)⟩
  rw [e]
  exact Arithmetic.mul_le_mul_right tM

def PrimeStep (y p v M : V) : Prop :=
  IsPrime p ∧ PriorPart y p M ∧ PurePower p v ∧ p*v ∣ y

lemma step_cover (pos : 0 < y) (low : j < log y) :
    ∃ p ≤ y, ∃ v ≤ y, ∃ M ≤ y, PrimeStep y p v M ∧
      log (M*v) ≤ j ∧ j < log (M*(p*v)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨p,lp,hp,M,lM,pre,base,u,lu,hu,du,ju⟩ := prime_cross pos low
  have d : 𝚺ᴬ₀.DefinablePred (fun z => PurePower p z ∧ z ∣ y ∧ j < log (M*z)) := by
    unfold PurePower
    definability
  obtain ⟨z,⟨hz,dz,jz⟩,min⟩ := ISigma0.least_number d (x := u) ⟨hu,du,ju⟩
  rcases (pos_iff_one_le.mp hz.1).eq_or_lt with e|high
  · rw [← e,mul_one] at jz
    exact (jz.not_ge base).elim
  obtain ⟨v,e,hv,lt⟩ := hz.peel hp high
  have dv := dvd_trans (show v ∣ z by rw [e]; exact dvd_mul_left _ _) dz
  rw [e] at dz jz
  exact ⟨p,lp,v,Arithmetic.le_of_dvd pos dv,M,lM,⟨hp,pre,hv,dz⟩,
    le_of_not_gt fun h => min v lt ⟨hv,dv,h⟩,jz⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
