import AlphaCentauri.FirstOrder.Arithmetic.IDelta.MissingMessage
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.ShortSum
import AlphaCentauri.FirstOrder.Arithmetic.Pigeonhole.Relativized
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.ShortIteration

/-! # Unbounded primes

The existence of a prime above any given element in models of `𝗜𝚺₀`, by a compression argument. -/

/-! ## Least residue -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma congruent_product (pos : 0 < p) (e : x%p = y%p) (z : V) :
    x*z%p = y*z%p := by rw [mod_mul pos, e, ← mod_mul pos]

lemma mul_reduce_left (pos : 0 < p) (x y : V) : (x%p)*y%p = x*y%p :=
  congruent_product pos (mod_eq_self_of_lt (mod_lt _ pos)) _

lemma reverse_residue (pos : 0 < p) (hr : 0 < r) (lt : r < p) :
    r*(p-p/r)%p = p%r := by
  have e : r*(p-p/r) = p*(r-1) + p%r := by
    apply add_right_cancel (b := r*(p/r))
    calc
      _ = r*p := by rw [← mul_add,sub_add_self_of_le (div_le _ _)]
      _ = p*((r-1)+1) := by rw [sub_add_self_of_le (pos_iff_one_le.mp hr),mul_comm]
      _ = p*(r-1)+p%r+r*(p/r) := by
        rw [mul_add,mul_one,add_assoc,add_comm (p%r),div_add_mod]
  rw [e,mod_mul_add' _ _ pos,mod_eq_self_of_lt ((mod_lt _ hr).trans lt)]

theorem prime_inverse (hp : IsPrime p) (hx : ¬p ∣ x) : ∃ t < p, t*x%p = 1 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have pos := zero_lt_one.trans hp.1
  have hn : 0 < x%p := lt_of_le_of_ne (Arithmetic.zero_le _)
    (fun e => hx (mod_eq_zero_iff_dvd.mp e.symm))
  have df : 𝚺ᴬ₀.DefinablePred (fun r => 0 < r ∧ ∃ i < p, i*x%p = r) := by definability
  obtain ⟨r,⟨hr,i,hi,e⟩,small⟩ := ISigma0.least_number df (x := x%p)
    ⟨hn,1,hp.1,by rw [one_mul]⟩
  have rp : r < p := e ▸ mod_lt (i*x) pos
  have dvd : r ∣ p := by
    apply mod_eq_zero_iff_dvd.mp
    apply le_antisymm _ (Arithmetic.zero_le _)
    apply le_of_not_gt
    intro gt
    let z := p-p/r
    apply small _ (mod_lt _ hr)
    refine ⟨gt,(i*z)%p,mod_lt _ pos,?_⟩
    rw [mul_reduce_left pos,mul_right_comm i z x,← mul_reduce_left pos (i*x),e]
    exact reverse_residue pos hr rp
  exact ⟨i,hi,e.trans ((hp.2 r rp.le dvd).resolve_right rp.ne)⟩

theorem prime_product (hp : IsPrime p) (h : p ∣ x*y) : p ∣ x ∨ p ∣ y := by
  by_cases hx : p ∣ x
  · exact Or.inl hx
  obtain ⟨t,_,ht⟩ := prime_inverse hp hx
  have pos := zero_lt_one.trans hp.1
  right
  apply mod_eq_zero_iff_dvd.mp
  calc
    y%p = (t*x%p)*y%p := by rw [ht,one_mul]
    _ = (t*(x*y))%p := by rw [mul_reduce_left pos,mul_assoc]
    _ = 0 := mod_eq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h t)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Prime powers -/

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

/-! ## Order of prime powers -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma PurePower.chain (hp : IsPrime p) (hu : PurePower p u) (hv : PurePower p v)
    (h : u ≤ v) : u ∣ v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices PurePower p u → ∀ w ≤ v, PurePower p w → u ≤ w → u ∣ w from
    this hu v le_rfl hv h
  clear h hu
  induction u using ISigma0.order_induction
  · unfold PurePower
    definability
  case ind u ih =>
    intro pu w lw pw l
    rcases (pos_iff_one_le.mp pu.1).eq_or_lt with e|high
    · rw [← e]; exact one_dvd _
    obtain ⟨s,es,ps,ls⟩ := pu.peel hp high
    obtain ⟨t,et,pt,lt⟩ := pw.peel hp (high.trans_le l)
    rw [es,et] at l ⊢
    have st := (mul_le_mul_iff_right₀ (zero_lt_one.trans hp.1)).mp l
    exact mul_dvd_mul_left p (ih _ ls ps _ (lt.le.trans lw) pt st)

lemma PurePower.remove (hp : IsPrime p) (hu : PurePower p u)
    (nx : ¬p ∣ x) (d : u ∣ x*y) : u ∣ y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices PurePower p u → ∀ z ≤ y, u ∣ x*z → u ∣ z from this hu y le_rfl d
  clear d hu
  induction u using ISigma0.order_induction
  · unfold PurePower
    definability
  case ind u ih =>
    intro pu z lz h
    rcases (pos_iff_one_le.mp pu.1).eq_or_lt with e|high
    · rw [← e]; exact one_dvd _
    obtain ⟨s,es,ps,ls⟩ := pu.peel hp high
    have dz := (prime_product hp (dvd_trans (pu.dvd high) h)).resolve_left nx
    obtain ⟨t,et⟩ := dz
    have lt : t ≤ z := by
      rw [et]; exact le_mul_of_one_le_left (Arithmetic.zero_le _) hp.1.le
    rw [es,et,mul_left_comm x p] at h
    rw [es,et]
    exact mul_dvd_mul_left p (ih _ ls ps _ (lt.trans lz)
      (cancel_divisor (zero_lt_one.trans hp.1) h))

lemma PurePower.combine (hp : IsPrime p) (hu : PurePower p u)
    (nx : ¬p ∣ x) (dx : x ∣ y) (du : u ∣ y) : x*u ∣ y := by
  obtain ⟨z,rfl⟩ := dx
  exact mul_dvd_mul_left x (hu.remove hp nx du)

lemma PurePower.grow (hp : IsPrime p) (hu : PurePower p u) (hv : PurePower p v)
    (h : u < v) : p*u ≤ v := by
  obtain ⟨w,e⟩ := hu.chain hp hv h.le
  have l : 1 < w := (mul_lt_mul_iff_right₀ hu.1).mp (by rw [mul_one,← e]; exact h)
  have ds : w ∣ v := by rw [e]; exact dvd_mul_left _ _
  have pw := (hv.factor ds).dvd l
  exact Arithmetic.le_of_dvd hv.1 (by rw [mul_comm,e]; exact mul_dvd_mul_left _ pw)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Smooth part -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


def BelowPrime (p x : V) : Prop := ∀ r ≤ x, IsPrime r → r ∣ x → r < p

def PriorPart (y p M : V) : Prop :=
  0 < M ∧ M ∣ y ∧ BelowPrime p M ∧ ∀ x ≤ y, x ∣ y → BelowPrime p x → x ≤ M

lemma prior_exists (pos : 0 < y) (p : V) : ∃ M ≤ y, PriorPart y p M := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun x => x ∣ y ∧ BelowPrime p x) := by
    unfold BelowPrime
    definability
  have h : BelowPrime p 1 := fun _ le hp => (hp.1.not_ge le).elim
  obtain ⟨M,l,⟨dv,b⟩,max⟩ := greatest_below d (pos_iff_one_le.mp pos) ⟨one_dvd _,h⟩
  exact ⟨M,l,pos_iff_one_le.mpr (max 1 (pos_iff_one_le.mp pos) ⟨one_dvd _,h⟩),dv,b,
    fun x lx dx bx => max x lx ⟨dx,bx⟩⟩

lemma PriorPart.unique (pos : 0 < y) (a : PriorPart y p M) (b : PriorPart y p N) : M=N :=
  le_antisymm (b.2.2.2 _ (Arithmetic.le_of_dvd pos a.2.1) a.2.1 a.2.2.1)
    (a.2.2.2 _ (Arithmetic.le_of_dvd pos b.2.1) b.2.1 b.2.2.1)

lemma PriorPart.avoids (a : PriorPart y p M) (hp : IsPrime p) : ¬p ∣ M :=
  fun d => (lt_irrefl p) (a.2.2.1 p (Arithmetic.le_of_dvd a.1 d) hp d)

lemma prior_extend (hp : IsPrime p) (a : PriorPart y p M) (hu : PurePower p u)
    (du : u ∣ y) : M*u ∣ y :=
  hu.combine hp (a.avoids hp) a.2.1 du

lemma prior_before (pos : 0 < y) (hp : IsPrime p) (a : PriorPart y p M)
    (b : PriorPart y q N) (lt : p < q) (hu : PurePower p u) (du : u ∣ y) :
    M*u ≤ N := by
  have dv := prior_extend hp a hu du
  apply b.2.2.2 _ (Arithmetic.le_of_dvd pos dv) dv
  intro r _ hr dr
  rcases prime_product hr dr with e|e
  · exact (a.2.2.1 _ (Arithmetic.le_of_dvd a.1 e) hr e).trans lt
  · rwa [hu.2 _ (Arithmetic.le_of_dvd hu.1 e) hr e]

lemma strip_prime (pos : 0 < x) (hp : IsPrime p) (b : BelowPrime (p+1) x) :
    ∃ u ≤ x, PurePower p u ∧ u ∣ x ∧ ∃ t, x=t*u ∧ BelowPrime p t := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun u => PurePower p u ∧ u ∣ x) := by
    unfold PurePower
    definability
  obtain ⟨u,l,⟨hu,du⟩,max⟩ := greatest_below d (pos_iff_one_le.mp pos) ⟨pure_one p,one_dvd _⟩
  obtain ⟨t,e⟩ := du
  refine ⟨u,l,hu,⟨t,e⟩,t,e.trans (mul_comm _ _),?_⟩
  have dt : t ∣ x := by rw [e]; exact dvd_mul_left _ _
  intro r _ hr dr
  have dx := dvd_trans dr dt
  have le := lt_succ_iff_le.mp (b r (Arithmetic.le_of_dvd pos dx) hr dx)
  apply lt_of_le_of_ne le
  intro eq
  rw [eq] at dr
  have d' : p*u ∣ x := by rw [e,mul_comm p]; exact mul_dvd_mul_left _ dr
  exact (lt_mul_of_one_lt_left hu.1 hp.1).not_ge
    (max _ (Arithmetic.le_of_dvd pos d') ⟨hu.step hp,d'⟩)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Prime cut -/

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

/-! ## Prime slots -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma log_product_low (hx : 0 < x) (hy : 0 < y) : log x+log y ≤ log (x*y) := by
  have e := (level_pow x).add_mul (level_pow y)
  exact e.le_log.trans (log_monotone ((Arithmetic.mul_le_mul_right (level_spec hx).1).trans (Arithmetic.mul_le_mul_left (level_spec hy).1)))

lemma log_product_high (hx : 0 < x) (hy : 0 < y) : log (x*y) ≤ log x+log y+1 := by
  have e := (level_pow x).succ.add_mul (level_pow y).succ
  have lt : x*y < (2*level x)*(2*level y) :=
    (mul_lt_mul_of_pos_right (level_spec hx).2 hy).trans
      (mul_lt_mul_of_pos_left (level_spec hy).2 (level_pow x).succ.range_pos)
  have l := (e.lt_iff_log_lt (mul_pos hx hy)).mp lt
  rw [show log x+1+(log y+1) = log x+log y+1+1 by ac_rfl] at l
  exact lt_succ_iff_le.mp l

lemma slot_cover (pos : 0 < y) (low : j < log y) :
    ∃ p ≤ y, ∃ v ≤ y, ∃ M ≤ y, ∃ h ≤ log p, PrimeStep y p v M ∧ j = log (M*v)+h := by
  obtain ⟨p,lp,v,lv,M,lM,s,lo,hi⟩ := step_cover pos low
  have e := add_tsub_self_of_le lo
  rw [mul_comm p v,← mul_assoc] at hi
  have cap := hi.trans_le (log_product_high (mul_pos s.2.1.1 s.2.2.1.1) (zero_lt_one.trans s.1.1))
  refine ⟨p,lp,v,lv,M,lM,j-log (M*v),?_,s,e.symm⟩
  apply (add_le_add_iff_left (log (M*v))).mp
  rw [e]
  exact lt_succ_iff_le.mp cap

lemma PrimeStep.end_le (s : PrimeStep y p v M) (pos : 0 < y) : M*(p*v) ≤ y :=
  Arithmetic.le_of_dvd pos (prior_extend s.1 s.2.1 (s.2.2.1.step s.1) s.2.2.2)

lemma PrimeStep.slot_bound (s : PrimeStep y p v M) (lh : h ≤ log p) :
    2*log (M*v)+h < 2*log (M*(p*v)) := by
  have pos : 0 < log p := lt_of_lt_of_le zero_lt_one
    (Exponential.exponential_one_two.le_log.trans (log_monotone (by
      simpa only [one_add_one_eq_two] using succ_le_iff_lt.mpr s.1.1)))
  have low := log_product_low (mul_pos s.2.1.1 s.2.2.1.1) (zero_lt_one.trans s.1.1)
  rw [mul_assoc,mul_comm v] at low
  calc
    _ ≤ 2*log (M*v)+log p := add_le_add_right lh _
    _ < 2*log (M*v)+log p+log p := lt_add_of_pos_right _ pos
    _ = 2*(log (M*v)+log p) := by grind only
    _ ≤ _ := Arithmetic.mul_le_mul_left low

lemma PrimeStep.ordered (a : PrimeStep y p v M) (b : PrimeStep y q w N)
    (pos : 0 < y) (earlier : p < q ∨ p=q ∧ v < w) : M*(p*v) ≤ N*w := by
  rcases earlier with lt|⟨rfl,lt⟩
  · exact (prior_before pos a.1 a.2.1 b.2.1 lt (a.2.2.1.step a.1) a.2.2.2).trans
      (le_mul_of_one_le_right (Arithmetic.zero_le _) (pos_iff_one_le.mp b.2.2.1.1))
  · rw [a.2.1.unique pos b.2.1]
    exact Arithmetic.mul_le_mul_left (a.2.2.1.grow a.1 b.2.2.1 lt)

theorem prime_slot_injective (pos : 0 < y)
    (a : PrimeStep y p v M) (b : PrimeStep y q w N) (lh : h ≤ log p) (lk : k ≤ log q)
    (e : 2*log (M*v)+h = 2*log (N*w)+k) : p=q ∧ v=w ∧ h=k := by
  have f (l : p < q ∨ p=q ∧ v < w) : False :=
    (a.slot_bound lh).not_ge ((Arithmetic.mul_le_mul_left (log_monotone (a.ordered b pos l))).trans
      (le_self_add.trans_eq e.symm))
  have g (l : q < p ∨ q=p ∧ w < v) : False := by
    apply (b.slot_bound lk).not_ge
    exact (Arithmetic.mul_le_mul_left (log_monotone (b.ordered a pos l))).trans
      (le_self_add.trans_eq e)
  have ep : p=q := le_antisymm (le_of_not_gt fun l => g (.inl l))
    (le_of_not_gt fun l => f (.inl l))
  have ev : v=w := le_antisymm (le_of_not_gt fun l => g (.inr ⟨ep.symm,l⟩))
    (le_of_not_gt fun l => f (.inr ⟨ep,l⟩))
  subst q w
  rw [a.2.1.unique pos b.2.1] at e
  exact ⟨rfl,rfl,add_left_cancel e⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Row distance -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


def Wrapped (a u i k d : V) : Prop :=
  0 < d ∧ d ≤ a ∧ u ∣ d ∧ (i=k+d ∨ u*(a/u+1)+i=k+d)

lemma divisor_offset (pos : 0 < u) (l : i ≤ k) (hi : u ∣ x+i) (hk : u ∣ x+k) :
    u ∣ k-i := by
  apply mod_eq_zero_iff_dvd.mp
  rw [← mod_add_remove_left_of_dvd hi pos,add_assoc,add_tsub_self_of_le l]
  exact mod_eq_zero_iff_dvd.mpr hk

lemma difference_pos (lt : x < y) : 0 < y-x := by
  apply (add_lt_add_iff_left x).mp
  rw [add_zero,add_tsub_self_of_le lt.le]
  exact lt

lemma wrap_exists (pos : 0 < u) (li : i < a) (lk : k < a) (ne : i ≠ k)
    (di : u ∣ x+i) (dk : u ∣ x+k) : ∃ d, Wrapped a u i k d := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · let t := u*(a/u+1)
    have at' : a < t := lt_mul_div a pos
    have bottom : k < t+i := ((lk.trans at').trans_le le_self_add)
    have diff : 0 < k-i := difference_pos lt
    have dv := divisor_offset pos lt.le di dk
    have low : u ≤ k-i := Arithmetic.le_of_dvd diff dv
    have ui : u+i ≤ k := (add_le_add_left low i).trans_eq (sub_add_self_of_le lt.le)
    have eq := add_tsub_self_of_le bottom.le
    refine ⟨t+i-k,difference_pos bottom,?_,?_,.inr eq.symm⟩
    · apply (add_le_add_iff_left k).mp
      rw [eq]
      calc
        _ = u*(a/u)+u+i := by rw [show t = u*(a/u+1) from rfl,mul_add,mul_one]
        _ ≤ a+k := by rw [add_assoc]; exact add_le_add (mul_div_le _ _) ui
        _ = k+a := add_comm _ _
    · have de : k-i+(t+i-k) = t := by
        apply add_left_cancel (a := i)
        rw [← add_assoc,add_tsub_self_of_le lt.le,eq,add_comm]
      apply mod_eq_zero_iff_dvd.mp
      rw [← mod_add_remove_left_of_dvd dv pos,de]
      exact mod_eq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  · exact ⟨i-k,difference_pos lt,(sub_le_self _ _).trans li.le,divisor_offset pos lt.le dk di,
      .inl (add_tsub_self_of_le lt.le).symm⟩

theorem Wrapped.unique (pos : 0 < u) (li : i < a) (lj : j < a)
    (hi : Wrapped a u i k d) (hj : Wrapped a u j k d) : i=j := by
  have large := lt_mul_div a pos
  rcases hi.2.2.2 with e|e <;> rcases hj.2.2.2 with f|f
  · exact e.trans f.symm
  · exact ((li.trans_le (large.le.trans le_self_add)).ne (e.trans f.symm)).elim
  · exact ((lj.trans_le (large.le.trans le_self_add)).ne (f.trans e.symm)).elim
  · exact add_left_cancel (e.trans f.symm)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Prime rows -/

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

/-! ## Slot transport -/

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

/-! ## Prime routing -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


theorem transport_unique (pos : 0 < x) (li : i < a) (lr : r < a)
    (c : Transport a x i j z) (c' : Transport a x r s z) : i=r ∧ j=s := by
  obtain ⟨p,_,v,_,M,_,h,lh,k,_,d,ld,N,_,t,e,f,w,u,g⟩ := c
  obtain ⟨q,_,v',_,M',_,h',lh',k',_,d',ld',N',_,t',e',f',w',u',g'⟩ := c'
  obtain ⟨eq,slot⟩ := stripe_unique (carried_bound u w.1 ld lh) (carried_bound u' w'.1 ld' lh')
    (g.symm.trans g')
  have ed : d=d' := by
    rw [← sub_add_self_of_le (pos_iff_one_le.mp w.1),eq,sub_add_self_of_le (pos_iff_one_le.mp w'.1)]
  subst d'
  obtain ⟨rfl,rfl,rfl⟩ := prime_slot_injective w.1 u u' lh lh' slot
  have ek := f.unique f'
  subst k'
  have ei := w.unique (t.2.2.1.step t.1).1 li lr w'
  subst r
  have em := t.2.1.unique (pos.trans_le le_self_add) t'.2.1
  subst M'
  exact ⟨rfl,e.trans e'.symm⟩

noncomputable def boundary (a : V) : V := (a/2+1)*(9*log a)

def MarkCode (a x i j y : V) : Prop :=
  ∃ p ≤ a, IsPrime p ∧ FirstRow a x p i ∧
    ∃ c ≤ a/2, PrimeCode p c ∧ y=c*(9*log a)+j

def Route (a x i j y : V) : Prop :=
  MarkCode a x i j y ∨ ∃ z < a*(2*log a), Transport a x i j z ∧ y=boundary a+z

lemma route_defined (a x : V) : 𝚺ᴬ₀.DefinableRel₃ (Route a x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := first_defined a x
  have := transport_defined a x
  unfold Route MarkCode PrimeCode boundary
  definability

lemma MarkCode.lt (m : MarkCode a x i j y) (l : j < 9*log a) : y < boundary a := by
  obtain ⟨_,_,_,_,_,lc,_,rfl⟩ := m
  exact stripe_lt (lt_succ_iff_le.mpr lc) l

lemma MarkCode.unique (m : MarkCode a x i j y) (n : MarkCode a x r s y)
    (lj : j < 9*log a) (ls : s < 9*log a) : i=r ∧ j=s := by
  obtain ⟨p,_,_,fp,c,_,pc,eq⟩ := m
  obtain ⟨q,_,_,fq,t,_,qt,et⟩ := n
  obtain ⟨ec,ej⟩ := stripe_unique lj ls (eq.symm.trans et)
  subst t
  have ep := pc.unique qt
  subst q
  exact ⟨fp.unique fq,ej⟩

theorem route_unique (pos : 0 < x) (li : i < a) (lr : r < a)
    (lj : j < 9*log a) (ls : s < 9*log a)
    (m : Route a x i j y) (n : Route a x r s y) : i=r ∧ j=s := by
  rcases m with m|⟨z,_,u,e⟩ <;> rcases n with n|⟨z',_,v,e'⟩
  · exact m.unique n lj ls
  · exact (m.lt lj).not_ge (le_self_add.trans_eq e'.symm) |>.elim
  · exact (n.lt ls).not_ge (le_self_add.trans_eq e.symm) |>.elim
  · have eq := add_left_cancel (e.symm.trans e')
    subst z'
    exact transport_unique pos li lr u v

theorem route_exists (pos : 0 < x) (li : i < a) (lj : j < 9*log a)
    (room : 9*log a ≤ log (x+i)) (size : ∀ p ≤ x+i, IsPrime p → p ≤ a) :
    ∃ y < boundary a + a*(2*log a), Route a x i j y := by
  by_cases mark : MarkedRow a x i
  · obtain ⟨p,lp,hp,f⟩ := mark
    obtain ⟨c,lc,pc⟩ := prime_code hp lp
    have h : MarkCode a x i j (c*(9*log a)+j) := ⟨p,lp,hp,f,c,lc,pc,rfl⟩
    exact ⟨_,(h.lt lj).trans_le le_self_add,.inl h⟩
  obtain ⟨z,lz,t⟩ := transport_exists pos li (lj.trans_le room) size mark
  exact ⟨boundary a+z,add_lt_add_right lz _,.inr ⟨z,lz,t,rfl⟩⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Gap capacity -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


lemma six_two (ha : 6 ≤ a) : 2 ≤ a := by
  exact le_trans (by simpa only [Nat.cast_ofNat] using
    (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 6)) ha

lemma gap_positive (ha : 6 ≤ a) : 0 < a ∧ 0 < log a ∧ 0 < 9*log a := by
  have two := six_two ha
  have pos := zero_lt_two.trans_le two
  have lp := zero_lt_one.trans_le (Exponential.exponential_one_two.le_log.trans (log_monotone two))
  have pp : (0 : V) < 9 := pos_iff_one_le.mpr (by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using (Nat.cast_le (α := V)).mpr (by decide : 1 ≤ 9))
  exact ⟨pos,lp,mul_pos pp lp⟩

theorem gap_capacity (ha : 6 ≤ a) : boundary a + a*(2*log a) ≤ 8*(a*log a) := by
  apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : V) < 2)).mp
  calc
    _ = (9*(2*(a/2))+3*6+4*a)*log a := by unfold boundary; grind only
    _ ≤ (9*a+3*a+4*a)*log a := Arithmetic.mul_le_mul_right
      (add_le_add_left (add_le_add (Arithmetic.mul_le_mul_left (mul_div_le a 2))
        (Arithmetic.mul_le_mul_left ha)) _)
    _ = 2*(8*(a*log a)) := by grind only

lemma row_room (ha : 6 ≤ a) (i : V) : 9*log a ≤ log (a^10+i) := by
  have hp := (gap_positive ha).1
  have low := (power_scale (level_pow a) 9).le_log
  rw [Nat.cast_ofNat,mul_comm] at low
  have top : level a^9 ≤ a^10+i :=
    (pow_le_pow_left₀ (Arithmetic.zero_le _) (level_spec hp).1 9).trans
      ((pow_le_pow_right₀ (pos_iff_one_le.mp hp) (by decide : 9 ≤ 10)).trans le_self_add)
  exact low.trans (log_monotone top)

lemma row_high (ha : 6 ≤ a) (li : i < a) : a^10+i ≤ a^11 := by
  have one := one_lt_two.le.trans (six_two ha)
  have l : a ≤ a^10 := by simpa only [pow_one] using pow_le_pow_right₀ one (by decide : 1 ≤ 10)
  calc
    _ ≤ a^10+a^10 := add_le_add_right (li.le.trans l) _
    _ = 2*a^10 := (two_mul _).symm
    _ ≤ a*a^10 := Arithmetic.mul_le_mul_right (six_two ha)
    _ = a^11 := by rw [mul_comm,pow_succ a 10]

lemma split_input (ha : 6 ≤ a) (lz : z < 9*(a*log a)) :
    ∃ i < a, ∃ j < 9*log a, z = i*(9*log a)+j := by
  rw [mul_left_comm] at lz
  exact ⟨z/(9*log a),div_lt_of_lt_mul lz,z%(9*log a),mod_lt _ (gap_positive ha).2.2,
    by rw [mul_comm,div_add_mod]⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Prime compression -/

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

/-! ## Unbounded primes -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]


theorem primes_in_every_model (x : V) : ∃ p : V, x < p ∧ IsPrime p := by
  obtain ⟨p,_,l,hp⟩ := prime_above_six (show (6 : V) ≤ x+6 from le_add_self)
  exact ⟨p,le_self_add.trans_lt l,hp⟩

theorem all_models_primes : AllModels := by
  intro V _ _ x
  exact primes_in_every_model x

theorem primes_target : Target :=
  target_iff_allModels.mpr all_models_primes

theorem unbounded_primes_idelta0 : 𝗜𝚫₀ ⊢ unboundedPrimes :=
  idelta0_iff_target.mpr primes_target

theorem primes_explicit : 𝗜𝚫₀ ⊢ “∀ x, ∃ p, x < p ∧ !isPrime.val p” :=
  unbounded_primes_idelta0

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Prime statements -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]


theorem primes_expanded :
    𝗜𝚫₀ ⊢ “∀ x, ∃ p, x < p ∧ (1 < p ∧
      ∀ d < p+1, (∃ t < p+1, p = d*t) → d = 1 ∨ d = p)” := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro V _ _
  simpa [models_iff, IsPrime, dvd_iff_bounded, le_iff_lt_succ] using
    (fun x : V => primes_in_every_model x)

def primeBoundFormula : ArithmeticFormula ℕ :=
  “∀ x, ↑(6 : ℕ) < x+1 → ∃ p <⁺ (!(powerTerm 11) x), x < p ∧ !isPrime.val p”

def primeBoundSentence : ArithmeticSentence := .univCl primeBoundFormula

theorem models_primeBound_iff : V↓[ℒₒᵣ] ⊧ primeBoundSentence ↔
    ∀ x : V, 6 ≤ x → ∃ p ≤ x^11, x < p ∧ IsPrime p := by
  simp [models_iff, Semiformula.eval_univCl, primeBoundSentence, primeBoundFormula,
    Semiformula.eval_substs, Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'',
    numeral_eq_natCast, isPrime, IsPrime, le_iff_lt_succ]

theorem prime_bound_idelta0 : 𝗜𝚫₀ ⊢ primeBoundSentence := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro V _ _
  exact models_primeBound_iff.mpr (fun _ h => prime_above_six h)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
