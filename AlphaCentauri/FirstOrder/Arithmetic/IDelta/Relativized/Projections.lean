import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Interpolation
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Moments
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Walk

/-!
# Projections

Long columns, long paths and projections for relativized counting.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

/-! ## ColumnsLong -/

section CoefficientColumns

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}

variable {S h m q r d : V} {F : WordField p}

def CoeffColumn (p w h x i a : V) : Prop :=
  ∀ j < h+1, slot w p a j = digit (i+w*(h-j)) x

lemma column_formula (p w h : V) : Relativized.level.DefinableRel₃ (CoeffColumn p w h) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold CoeffColumn
  definability

theorem PolySpace.column (R : PolySpace p w K h) (gt : 1 < p) (x i : V) :
    ∃! a, a < K ∧ CoeffColumn p w h x i a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun j y => y = digit (i+w*(h-j)) x
  have dg : Relativized.level.DefinableRel G := by unfold G; definability
  obtain ⟨a,ha,ca⟩ := slot_pack (F := G) R.hp R.hk
    (fun j _ => ⟨_,(digit_le_one (i+w*(h-j)) x).trans_lt gt,rfl⟩)
  refine ⟨a,⟨ha,ca⟩,?_⟩
  intro b hb
  exact slot_ext R.hp R.hk hb.1 ha (fun j hj => (hb.2 j hj).trans (ca j hj).symm)

theorem column_ext (wpos : 0 < w) (hK : Exponential (w*(h+1)) K) (hx : x < K) (hy : y < K)
    (same : ∀ i < w, ∃ a, CoeffColumn p w h x i a ∧ CoeffColumn p w h y i a) :
    x = y := by
  apply word_ext hK hx hy
  intro j hj
  have lo := mod_lt j wpos
  have hi : j/w < h+1 := div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
  have cut : h-(h-j/w) = j/w := by
    have e := lt_succ_iff_le.mp hi
    have g := sub_add_self_of_le e
    apply add_right_cancel (b := h-j/w)
    rw [sub_add_self_of_le (sub_le_self _ _),add_comm,g]
  obtain ⟨a,ca,cb⟩ := same _ lo
  have fit : h-j/w < h+1 := lt_succ_iff_le.mpr (sub_le_self _ _)
  have eq := (ca _ fit).symm.trans (cb _ fit)
  rw [cut,add_comm (j%w),div_add_mod] at eq
  rw [eq]

theorem PolySpace.eval_ext (R : PolySpace p w K h) (F : WordField p)
    (short : Brief p) (small : h < p) (ha : a < K) (hb : b < K)
    (same : ∀ t < p, F.Common w K (h+1) a b t) : a = b := by
  by_contra ne
  obtain ⟨X,d,room,top⟩ := short
  obtain ⟨v,hv,count⟩ := F.polynomial_agreement R.hp R.hk room top (small.le.trans top) ha hb ne
  have full : CountOf p (F.Common w K (h+1) a b) (p*1) :=
    (sum_constant p 1).congr (fun t ht => by simp [truthBit,same _ ht])
  have eq := count.unique full
  rw [mul_one] at eq
  exact small.not_ge (eq ▸ hv)

end CoefficientColumns

section ColumnState

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}

variable {S h m q r d : V} {F : WordField p}

structure ColumnSpace (p w K h S : V) : Prop extends PolySpace p w K h where
  width : 0 < w
  state : Exponential (w*w) S
  short : Brief p
  degree : h < p
  gt : 1 < p

def AtColumn (F : WordField p) (w K h x i t y : V) : Prop :=
  ∃ a < K, CoeffColumn p w h x i a ∧ F.Evaluates w K (h+1) a t y

def ColumnState (F : WordField p) (w K h x t z : V) : Prop :=
  ∀ i < w, AtColumn F w K h x i t (slot w p z i)

instance atColumn_defined (F : WordField p) (w K h x : V) :
    Relativized.level.DefinableRel₃ (AtColumn F w K h x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold AtColumn CoeffColumn
  definability

instance columnState_defined (F : WordField p) (w K h : V) :
    Relativized.level.DefinableRel₃ (ColumnState F w K h) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ColumnState AtColumn CoeffColumn
  definability

namespace ColumnSpace

variable (R : ColumnSpace p w K h S)
include R

theorem point (F : WordField p) (x i : V) (ht : t < p) :
    ∃! y, y < p ∧ AtColumn F w K h x i t y := by
  obtain ⟨a,⟨ha,ca⟩,ua⟩ := R.column R.gt x i
  obtain ⟨y,⟨hy,e⟩,uy⟩ := F.evaluate_unique R.hp R.hk le_rfl ht a
  refine ⟨y,⟨hy,_,ha,ca,e⟩,?_⟩
  rintro z ⟨hz,b,hb,cb,v⟩
  rw [ua b ⟨hb,cb⟩] at v
  exact uy z ⟨hz,v⟩

theorem pack (F : WordField p) (x : V) (ht : t < p) :
    ∃! z, z < S ∧ ColumnState F w K h x t z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun i y => AtColumn F w K h x i t y) := by definability
  obtain ⟨z,hz,g⟩ := slot_pack (F := fun i y => AtColumn F w K h x i t y)
    R.hp R.state (fun i _ => (R.point F x i ht).exists)
  refine ⟨z,⟨hz,g⟩,?_⟩
  intro u hu
  exact slot_ext R.hp R.state hu.1 hz (fun i hi =>
    (R.point F x i ht).unique ⟨slot_lt R.hp _ _,hu.2 i hi⟩ ⟨slot_lt R.hp _ _,g i hi⟩)

theorem agree (hx : x < K) (hy : y < K)
    (same : ∀ t < p, ∃ z, ColumnState F w K h x t z ∧ ColumnState F w K h y t z) : x = y := by
  apply column_ext (p := p) R.width R.hk hx hy
  intro i hi
  obtain ⟨a,⟨ha,ca⟩,ua⟩ := R.column R.gt x i
  obtain ⟨b,⟨hb,cb⟩,ub⟩ := R.column R.gt y i
  have e : a = b := by
    apply R.eval_ext F R.short R.degree ha hb
    intro t ht
    obtain ⟨z,s,u⟩ := same t ht
    obtain ⟨a',ha',ca',sa⟩ := s i hi
    obtain ⟨b',hb',cb',sb⟩ := u i hi
    rw [ua a' ⟨ha',ca'⟩] at sa
    rw [ub b' ⟨hb',cb'⟩] at sb
    exact ⟨_,slot_lt R.hp z i,sa,sb⟩
  exact ⟨a,ca,e.symm ▸ cb⟩

end ColumnSpace

end ColumnState

section ColumnSizes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}

variable {S h m q r d : V} {F : WordField p}

variable {H L k Y : V}

lemma column_width_bound (large : 4 ≤ L) (poly : L^11 ≤ 2*H) (bound : w ≤ 2*L) :
    2*(w*w+w*w)*(w*w+w*w) ≤ H := by
  have t := times_le bound bound
  have u := add_le_add t t
  have lp : 256 ≤ L^7 := by
    have d : (256 : V) ≤ 4^7 :=
      le_self_add.trans_eq (show (256 : V)+16128 = 4^7 by grind only)
    exact d.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) large 7)
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  calc
    _ ≤ 2*(2*(2*L*(2*L)+2*L*(2*L))*(2*L*(2*L)+2*L*(2*L))) :=
      Arithmetic.mul_le_mul_left (times_le (Arithmetic.mul_le_mul_left u) u)
    _ = 256*L^4 := by grind only
    _ ≤ L^7*L^4 := Arithmetic.mul_le_mul_right lp
    _ = L^11 := by rw [← pow_add]
    _ ≤ _ := poly

lemma two_level_blocks (hp : Exponential H Y) (pos : 0 < k) (fit : 2*k*k ≤ H) :
    ∃ r M, 0 < r ∧ H ≤ r^2 ∧ Exponential (k*r) M := by
  let r := H/k
  have lo : 2*k ≤ r := by
    have t := div_monotone fit k
    rwa [mul_comm (2*k) k, div_mul_right _ pos] at t
  have pr : 0 < r := (mul_pos zero_lt_two pos).trans_le lo
  obtain ⟨M,⟨_,hM⟩,_⟩ := power_initial_segment hp (mul_div_le H k)
  refine ⟨r,M,pr,?_,hM⟩
  have step : r+1 ≤ 2*r := by rw [two_mul]; exact add_le_add_right (pos_iff_one_le.mp pr) _
  calc
    H ≤ k*(r+1) := (lt_mul_div H pos).le
    _ ≤ k*(2*r) := Arithmetic.mul_le_mul_left step
    _ = 2*k*r := by grind only
    _ ≤ r*r := Arithmetic.mul_le_mul_right lo
    _ = r^2 := (sq _).symm

lemma column_blocks (large : (fieldThreshold 1 : V) ≤ log Y)
    (bound : w ≤ 2*ceilingLog (log Y)) (pos : 0 < w) :
    ∃ S r M, Exponential (w*w) S ∧ 0 < r ∧ log Y ≤ r^2 ∧
      Exponential ((w*w+w*w)*r) M := by
  have l : (2 : V)+((2^fieldFloor 1 : ℕ) : V) ≤ log Y := by
    simpa only [fieldThreshold,Nat.cast_add,Nat.cast_ofNat] using large
  have h : (2 : V) ≤ log Y := le_trans le_self_add l
  obtain ⟨U,hu,low,cap⟩ := ceiling_spec (one_lt_two.trans_le h)
  have size := ((standard_power (fieldFloor 1)).monotone_le_iff hu).mpr
    (le_trans le_add_self (l.trans low))
  have floor : (4 : V)+11*(2*11+4)+2*1 ≤ ceilingLog (log Y) := by
    simpa only [fieldFloor,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using size
  have left := le_trans le_self_add floor
  have four := le_trans le_self_add left
  have poly := (polynomial_lt_power hu 11 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  obtain ⟨_,_,hb,_⟩ := log_pos (zero_lt_two.trans_le (h.trans (log_le_self _)))
  obtain ⟨r,M,pr,len,hM⟩ := two_level_blocks hb ((mul_pos pos pos).trans_le le_self_add)
    (column_width_bound four poly bound)
  have room : w*w ≤ (w*w+w*w)*r := le_self_add.trans
    (le_mul_of_one_le_right (Arithmetic.zero_le _) (pos_iff_one_le.mp pr))
  obtain ⟨S,⟨_,hS⟩,_⟩ := power_initial_segment hM room
  exact ⟨S,r,M,hS,pr,len,hM⟩

end ColumnSizes

section ColumnSetup

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}

variable {S h m q r d : V} {F : WordField p}

structure ColumnRoom (n p w K h S r m : V) : Prop extends ColumnSpace p w K h S where
  length : n < w*(h+1)
  positive : 0 < r
  steps : n ≤ r^2
  record : Exponential ((w*w+w*w)*r) m

theorem column_setup (hn : Exponential n N) :
    ∃ p w K h S r m, ColumnRoom n p w K h S r m ∧ Nonempty (WordField p) := by
  let Y := 2*N + ((2^fieldThreshold 1 : ℕ) : V)
  have size := (standard_power (V := V) (fieldThreshold 1)).log_eq_of_exp.ge.trans
    (log_monotone (show ((2^fieldThreshold 1 : ℕ) : V) ≤ Y from le_add_self))
  have top : n+1 ≤ log Y := hn.succ.log_eq_of_exp.ge.trans
    (log_monotone (show 2*N ≤ Y from le_self_add))
  obtain ⟨w,p,pw,_,bound,hp,low,short,f⟩ := decoder_field 1 le_rfl size
  have large : 2 ≤ log Y := (le_self_add.trans
    (show (2 : V)+((2^fieldFloor 1 : ℕ) : V) ≤ log Y by
      simpa only [fieldThreshold,Nat.cast_add,Nat.cast_ofNat] using size))
  have lb : log Y ≤ p := by simpa only [pow_one] using low
  have b : w ≤ 2*ceilingLog (log Y) := by simpa only [Nat.mul_one,Nat.cast_ofNat] using bound
  obtain ⟨S,r,m,hS,pos,len,rec⟩ := column_blocks size b pw.pos
  have fit : w*(n/w+1) ≤ n+w := by rw [mul_add,mul_one]; exact add_le_add_left (mul_div_le _ _) _
  obtain ⟨K,⟨_,hk⟩,_⟩ := power_initial_segment (hn.add_mul hp) fit
  exact ⟨p,w,K,n/w,S,r,m,⟨⟨⟨hp,hk⟩,pw.pos,hS,brief_of_bound short,
    (div_le n w).trans_lt ((succ_le_iff_lt.mp top).trans_le lb),
    one_lt_two.trans_le (large.trans lb)⟩,lt_mul_div _ pw.pos,pos,
    (succ_le_iff_lt.mp top).le.trans len,rec⟩,f⟩

theorem ColumnRoom.iterate (R : ColumnRoom n p w K h S r m)
    {T : V → V → V → Prop} (d : Relativized.level.DefinableRel₃ T) (t : Transition T (S*S)) :
    Iteration T (S*S) (r^2) (iterGraph T (w*w+w*w) (S*S) m r 1) :=
  short_iteration t R.positive (R.state.add_mul R.state) R.record 1

end ColumnSetup

section ColumnPair

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}

variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

def ColumnPair (F : WordField p) (w K h S t x z : V) : Prop :=
  ColumnState F w K h (x%K) t (z%S) ∧ ColumnState F w K h (x/K) t (z/S)

instance columnPair_defined (F : WordField p) (w K h S : V) :
    Relativized.level.DefinableRel₃ (ColumnPair F w K h S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ColumnPair
  definability

theorem ColumnSpace.pair (R : ColumnSpace p w K h S) (F : WordField p) (ht : t < p) (x : V) :
    ∃! z, z < S*S ∧ ColumnPair F w K h S t x z :=
  pair_outputs (R.pack F (x%K) ht) (R.pack F (x/K) ht)

theorem ColumnSpace.pair_ext (R : ColumnSpace p w K h S)
    (hx : x < K*K) (hy : y < K*K)
    (same : ∀ t < p, ∃ z, ColumnPair F w K h S t x z ∧ ColumnPair F w K h S t y z) : x = y := by
  have lo : x%K = y%K := by
    apply R.agree (F := F) (mod_lt _ R.hk.range_pos) (mod_lt _ R.hk.range_pos)
    intro t ht
    obtain ⟨z,u,v⟩ := same t ht
    exact ⟨z%S,u.1,v.1⟩
  have hi : x/K = y/K := by
    apply R.agree (F := F) (div_lt_of_lt_mul hx) (div_lt_of_lt_mul hy)
    intro t ht
    obtain ⟨z,u,v⟩ := same t ht
    exact ⟨z/S,u.2,v.2⟩
  exact (div_add_mod x K).symm.trans (by rw [lo,hi,div_add_mod])

def SmallRun (T : V → V → V → V → Prop) (w S r m t i a b : V) : Prop :=
  iterGraph (T t) (w*w+w*w) (S*S) m r 1 0 i a b

def ColumnBoundary (T : V → V → V → V → Prop) (w S r m t i a b : V) : Prop :=
  Boundary (Block (T t) (w*w+w*w) (S*S) m) (w*w+w*w) (S*S) m r 0 i a b

theorem column_boundary_defined (dt : Relativized.level.DefinableRel₄ T) (w S r m : V) :
    Relativized.level.DefinableRel₄ (ColumnBoundary T w S r m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ColumnBoundary Boundary Jump Block BlockRun
  definability

def ColumnTail (T : V → V → V → V → Prop) (w S r m t i v b : V) : Prop :=
  Block (T t) (w*w+w*w) (S*S) m (0+r*(i/r)) (i%r) v b

theorem column_tail_defined (dt : Relativized.level.DefinableRel₄ T) (w S r m : V) :
    Relativized.level.DefinableRel₄ (ColumnTail T w S r m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ColumnTail Block BlockRun
  definability

theorem small_run_defined (dt : Relativized.level.DefinableRel₄ T) (w S r m : V) :
    Relativized.level.DefinableRel₄ (SmallRun T w S r m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := column_boundary_defined dt w S r m
  have := column_tail_defined dt w S r m
  unfold SmallRun
  simp only [iterGraph, Nat.zero_add, pow_one, ComposeBlocks]
  change Relativized.level.DefinableRel₄ (fun t i a b => ∃ v < S*S, ColumnBoundary T w S r m t (i/r) a v ∧
    ColumnTail T w S r m t i v b)
  definability

def ColumnRun (F : WordField p) (T : V → V → V → V → Prop)
    (w K h S r m x i y : V) : Prop :=
  ∀ t < p, ∃ a < S*S, ∃ b < S*S,
    ColumnPair F w K h S t x a ∧ SmallRun T w S r m t i a b ∧ ColumnPair F w K h S t y b

theorem column_run_defined (F : WordField p) (dt : Relativized.level.DefinableRel₄ T) (w K h S r m : V) :
    Relativized.level.DefinableRel₃ (ColumnRun F T w K h S r m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := small_run_defined dt w S r m
  unfold ColumnRun
  definability

end ColumnPair

section ColumnSimulation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

namespace ColumnRoom

variable (R : ColumnRoom n p w K h S r m) (dt : Relativized.level.DefinableRel₄ T)
  (tr : ∀ t < p, Transition (T t) (S*S))

include R dt tr

theorem run_unique (hi : i ≤ n) (hy : y < K*K) (hz : z < K*K)
    (u : ColumnRun F T w K h S r m x i y) (v : ColumnRun F T w K h S r m x i z) :
    y = z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  apply R.pair_ext (F := F) hy hz
  intro t ht
  obtain ⟨a,ha,b,hb,ax,g,by'⟩ := u t ht
  obtain ⟨c,hc,d,hd,cx,f,dz⟩ := v t ht
  have e : a = c := (R.pair F ht x).unique ⟨ha,ax⟩ ⟨hc,cx⟩
  subst c
  have it := R.iterate (by definability) (tr t ht)
  have e : b = d := (it.total 0 i (hi.trans R.steps) a ha).unique ⟨hb,g⟩ ⟨hd,f⟩
  subst d
  exact ⟨b,by',dz⟩

theorem run_zero (F : WordField p) (x : V) : ColumnRun F T w K h S r m x 0 x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro t ht
  obtain ⟨a,⟨ha,g⟩,_⟩ := R.pair F ht x
  exact ⟨a,ha,a,ha,g,(R.iterate (by definability) (tr t ht)).zero 0 a ha,g⟩

theorem run_succ (hi : i < n) (u : ColumnRun F T w K h S r m x i y)
    (advance : ∀ t < p, ∀ a < S*S, ∀ b < S*S,
      ColumnPair F w K h S t y a → ColumnPair F w K h S t z b → T t i a b) :
    ColumnRun F T w K h S r m x (i+1) z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro t ht
  obtain ⟨a,ha,b,hb,ax,g,by'⟩ := u t ht
  obtain ⟨d,⟨hd,dz⟩,_⟩ := R.pair F ht z
  have it := R.iterate (by definability) (tr t ht)
  refine ⟨a,ha,d,hd,ax,it.step 0 i (hi.trans_le R.steps) a ha b hb d hd g ?_,dz⟩
  rw [zero_add]
  exact advance t ht b hb d hd by' dz

theorem simulate (hL : L ≤ n) (dI : Relativized.level.DefinableRel I)
    (hx : x < K*K) (ini : I 0 x)
    (advance : ∀ i < L, ∀ y < K*K, I i y → ∃ z < K*K, I (i+1) z ∧
      ∀ t < p, ∀ a < S*S, ∀ b < S*S,
      ColumnPair F w K h S t y a → ColumnPair F w K h S t z b → T t i a b) :
    ∀ i ≤ L, ∃! y, y < K*K ∧ I i y ∧ ColumnRun F T w K h S r m x i y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := column_run_defined F dt w K h S r m
  have existsRun : ∀ i ≤ L, ∃ y < K*K, I i y ∧ ColumnRun F T w K h S r m x i y := by
    intro i
    induction i using Relativized.succ_induction
    · definability
    case zero => exact fun _ => ⟨x,hx,ini,R.run_zero dt tr F x⟩
    case succ i ih =>
      intro hi
      have lt := succ_le_iff_lt.mp hi
      obtain ⟨y,hy,iy,g⟩ := ih lt.le
      obtain ⟨z,hz,iz,f⟩ := advance i lt y hy iy
      exact ⟨z,hz,iz,R.run_succ dt tr (lt.trans_le hL) g f⟩
  intro i hi
  obtain ⟨y,hy,iy,g⟩ := existsRun i hi
  exact ⟨y,⟨hy,iy,g⟩,fun z hz => R.run_unique dt tr (hi.trans hL) hz.1 hy hz.2.2 g⟩

end ColumnRoom

end ColumnSimulation

section ColumnSum

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

namespace ColumnSpace

variable (R : ColumnSpace p w K h S)
include R

lemma bit_sum (F : WordField p) (hx : x < K) (hi : i < w*(h+1)) (y : V) :
    digit i (fieldAdd K x y) = fieldAdd p (digit i x) (digit i y) := by
  have eq := (field_add_spec R.hk hx y).2 i hi
  have small := digit_le_one i (fieldAdd K x y)
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with a|a <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with b|b <;>
    rw [a,b] at eq ⊢
  · rw [F.add_zero F.pow.pos]
    exact (le_one_iff_eq_zero_or_one.mp small).resolve_right (fun e => eq.mp e rfl)
  · rw [F.zero_add R.gt]
    exact eq.mpr zero_ne_one
  · rw [F.add_zero R.gt]
    exact eq.mpr one_ne_zero
  · rw [F.add_self R.gt]
    exact (le_one_iff_eq_zero_or_one.mp small).resolve_right (fun e => eq.mp e rfl)

omit R in
lemma capacity (hi : i < w) (j : V) : i+w*(h-j) < w*(h+1) := by
  rw [mul_add,mul_one,add_comm i]
  exact add_lt_add_of_le_of_lt (Arithmetic.mul_le_mul_left (sub_le_self h j)) hi

theorem point_sum (ht : t < p) (hx : x < K) (hi : i < w)
    (ax : AtColumn F w K h x i t a) (by' : AtColumn F w K h y i t b) :
    AtColumn F w K h (fieldAdd K x y) i t (fieldAdd p a b) := by
  obtain ⟨u,_,cu,eu⟩ := ax
  obtain ⟨v,_,cv,ev⟩ := by'
  obtain ⟨z,⟨hz,cz⟩,_⟩ := R.column R.gt (fieldAdd K x y) i
  refine ⟨z,hz,cz,R.eval_add F ht eu ev ?_⟩
  intro j hj
  rw [cz j hj,cu j hj,cv j hj,R.bit_sum F hx (capacity hi j)]

end ColumnSpace

end ColumnSum

section ColumnShift

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

namespace ColumnSpace

variable (R : ColumnSpace p w K h S)
include R

lemma shifted_bit (hi : i < w*(h+1)) (x : V) :
    digit (i+1) (2*x) = digit i x := by
  rw [digit_succ (hi.trans_eq R.hk.log_eq_of_exp.symm),div_mul_right _ zero_lt_two]

lemma shift_top (hx : 2*x < K) :
    digit ((w-1)+w*h) x = 0 := by
  have e : (w-1)+w*h+1 = w*(h+1) := by
    rw [add_right_comm, sub_add_self_of_le (pos_iff_one_le.mp R.width),mul_add,mul_one,add_comm]
  have lt := (lt_add_one ((w-1)+w*h)).trans_eq e
  rw [← R.shifted_bit lt,e,digit_eq R.hk,div_eq_zero_of_lt _ hx,zero_mod]

theorem point_shift (hi : i+1 < w) (ax : AtColumn F w K h x i t a) :
    AtColumn F w K h (2*x) (i+1) t a := by
  obtain ⟨u,hu,cu,eu⟩ := ax
  refine ⟨u,hu,?_,eu⟩
  intro j hj
  rw [cu j hj,add_right_comm i 1,R.shifted_bit (capacity ((lt_add_one i).trans hi) j)]

theorem point_wrap (ht : t < p) (hx : 2*x < K) (ax : AtColumn F w K h x (w-1) t a) :
    AtColumn F w K h (2*x) 0 t (F.mul t a) := by
  obtain ⟨u,_,cu,eu⟩ := ax
  obtain ⟨v,⟨hv,cv⟩,_⟩ := R.column R.gt (2*x) 0
  refine ⟨v,hv,cv,R.eval_shift F ht eu ?_ ?_ ?_⟩
  · rw [cu 0 (lt_succ_iff_le.mpr (Arithmetic.zero_le h)),sub_zero,R.shift_top hx]
  · intro j hj
    have eq : h-(j+1)+1 = h-j := by
      apply add_right_cancel (b := j)
      rw [add_assoc,add_comm 1 j,sub_add_self_of_le (succ_le_iff_lt.mpr hj),sub_add_self_of_le hj.le]
    have cut : (w-1)+w*(h-(j+1))+1 = w*(h-j) := by
      rw [add_right_comm,sub_add_self_of_le (pos_iff_one_le.mp R.width),← eq,mul_add,mul_one,add_comm]
    have top : w-1 < w := by
      exact (lt_add_one _).trans_eq (sub_add_self_of_le (pos_iff_one_le.mp R.width))
    rw [cv j (lt_succ_iff_le.mpr hj.le),cu (j+1) (add_lt_add_left hj _),zero_add,← cut,
      R.shifted_bit (capacity top _)]
  · rw [cv h (lt_add_one _),Arithmetic.sub_self,mul_zero,zero_add,digit_low,mod_mul_self_right]

end ColumnSpace

end ColumnShift

section ColumnEquivalence

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

def SameColumns (F : WordField p) (w K h S t x y : V) : Prop :=
  ∃ a < S, ColumnState F w K h x t a ∧ ColumnState F w K h y t a

namespace ColumnSpace

variable (R : ColumnSpace p w K h S)
include R

lemma same_self (F : WordField p) (ht : t < p) (x : V) : SameColumns F w K h S t x x := by
  obtain ⟨a,⟨ha,g⟩,_⟩ := R.pack F x ht
  exact ⟨a,ha,g,g⟩

lemma same_unique (ht : t < p) (e : SameColumns F w K h S t x y)
    (ha : a < S) (hb : b < S)
    (ca : ColumnState F w K h x t a) (cb : ColumnState F w K h y t b) : a = b := by
  obtain ⟨c,hc,u,v⟩ := e
  exact ((R.pack F x ht).unique ⟨ha,ca⟩ ⟨hc,u⟩).trans
    ((R.pack F y ht).unique ⟨hc,v⟩ ⟨hb,cb⟩)

lemma same_pointwise (ht : t < p)
    (matchAt : ∀ i < w, ∃ z < p, AtColumn F w K h x i t z ∧ AtColumn F w K h y i t z) :
    SameColumns F w K h S t x y := by
  obtain ⟨a,⟨ha,g⟩,_⟩ := R.pack F x ht
  refine ⟨a,ha,g,?_⟩
  intro i hi
  obtain ⟨z,hz,u,v⟩ := matchAt i hi
  rw [(R.point F x i ht).unique ⟨slot_lt R.hp _ _,g i hi⟩ ⟨hz,u⟩]
  exact v

theorem same_sum (ht : t < p) (hx : x < K) (hx' : x' < K)
    (e : SameColumns F w K h S t x x') (g : SameColumns F w K h S t y y') :
    SameColumns F w K h S t (fieldAdd K x y) (fieldAdd K x' y') := by
  obtain ⟨a,_,ax,ax'⟩ := e
  obtain ⟨b,_,by',bv⟩ := g
  apply R.same_pointwise ht
  intro i hi
  exact ⟨_,(field_add_spec R.hp (slot_lt R.hp _ _) _).1,
    R.point_sum ht hx hi (ax i hi) (by' i hi), R.point_sum ht hx' hi (ax' i hi) (bv i hi)⟩

theorem same_shift (ht : t < p) (hx : 2*x < K) (hy : 2*y < K)
    (e : SameColumns F w K h S t x y) : SameColumns F w K h S t (2*x) (2*y) := by
  obtain ⟨a,_,ax,ay⟩ := e
  apply R.same_pointwise ht
  intro i hi
  rcases eq_or_lt_of_le (Arithmetic.zero_le i) with eq|pos
  · subst i
    have top : w-1 < w := (lt_add_one _).trans_eq (sub_add_self_of_le (pos_iff_one_le.mp R.width))
    exact ⟨_,F.closed.mul_lt _ ht _ (slot_lt R.hp _ _),
      R.point_wrap ht hx (ax _ top),R.point_wrap ht hy (ay _ top)⟩
  · have eq := sub_add_self_of_le (pos_iff_one_le.mp pos)
    have l := eq.trans_lt hi
    have u := ax (i-1) ((lt_add_one _).trans l)
    have v := ay (i-1) ((lt_add_one _).trans l)
    rw [← eq]
    exact ⟨_,slot_lt R.hp _ _,R.point_shift l u,R.point_shift l v⟩

end ColumnSpace

end ColumnEquivalence

section ColumnTransport

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

def PairMatch (F : WordField p) (w K h S t x y : V) : Prop :=
  SameColumns F w K h S t (x%K) (y%K) ∧ SameColumns F w K h S t (x/K) (y/K)

def Respects (F : WordField p) (w K h S : V) (D : V → V → V → Prop) : Prop :=
  ∀ t < p, ∀ i x x' y y', D i x y → D i x' y' →
    PairMatch F w K h S t x x' → PairMatch F w K h S t y y'

def PointImage (F : WordField p) (w K h S : V) (D : V → V → V → Prop) (t i a b : V) : Prop :=
  ∃ x < K*K, ∃ y < K*K, D i x y ∧ ColumnPair F w K h S t x a ∧ ColumnPair F w K h S t y b

def PointUpdate (F : WordField p) (w K h S : V) (D : V → V → V → Prop) (t i a b : V) : Prop :=
  PointImage F w K h S D t i a b ∨ (b = 0 ∧ ¬ ∃ v < S*S, PointImage F w K h S D t i a v)

theorem point_update_defined (F : WordField p) (w K h S : V) (dD : Relativized.level.DefinableRel₃ D) :
    Relativized.level.DefinableRel₄ (PointUpdate F w K h S D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : Relativized.level.DefinableRel₄ (PointImage F w K h S D) := by
    unfold PointImage
    definability
  unfold PointUpdate
  definability

namespace ColumnSpace

variable (R : ColumnSpace p w K h S)
include R

lemma match_of_common (ha : a < S*S)
    (u : ColumnPair F w K h S t x a) (v : ColumnPair F w K h S t y a) :
    PairMatch F w K h S t x y :=
  ⟨⟨_,mod_lt a R.state.range_pos,u.1,v.1⟩,⟨_,div_lt_of_lt_mul ha,u.2,v.2⟩⟩

lemma match_unique (ht : t < p) (e : PairMatch F w K h S t x y)
    (ha : a < S*S) (hb : b < S*S)
    (u : ColumnPair F w K h S t x a) (v : ColumnPair F w K h S t y b) : a = b := by
  have lo := R.same_unique ht e.1 (mod_lt a R.state.range_pos) (mod_lt b R.state.range_pos) u.1 v.1
  have hi := R.same_unique ht e.2 (div_lt_of_lt_mul ha) (div_lt_of_lt_mul hb) u.2 v.2
  exact (div_add_mod a S).symm.trans (by rw [lo,hi,div_add_mod])

theorem point_transition (res : Respects F w K h S D) (t : V) (ht : t < p) :
    Transition (PointUpdate F w K h S D t) (S*S) := by
  intro i a ha
  by_cases ex : ∃ b < S*S, PointImage F w K h S D t i a b
  · obtain ⟨b,hb,g⟩ := ex
    refine ⟨b,⟨hb,.inl g⟩,?_⟩
    rintro c ⟨hc,f|⟨_,no⟩⟩
    · obtain ⟨x,_,y,_,d,u,v⟩ := f
      obtain ⟨x',_,y',_,d',u',v'⟩ := g
      exact R.match_unique ht (res t ht i x x' y y' d d' (R.match_of_common ha u u')) hc hb v v'
    · exact (no ⟨b,hb,g⟩).elim
  · refine ⟨0,⟨mul_pos R.state.range_pos R.state.range_pos,.inr ⟨rfl,ex⟩⟩,?_⟩
    rintro c ⟨hc,f|⟨eq,_⟩⟩
    · exact (ex ⟨c,hc,f⟩).elim
    · exact eq

end ColumnSpace

end ColumnTransport

section ColumnIteration

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

def LongRun (F : WordField p) (w K h S r m : V) (D : V → V → V → Prop) :=
  ColumnRun F (PointUpdate F w K h S D) w K h S r m

theorem long_run_defined (F : WordField p) (w K h S r m : V) (dD : Relativized.level.DefinableRel₃ D) :
    Relativized.level.DefinableRel₃ (LongRun F w K h S r m D) :=
  column_run_defined F (point_update_defined F w K h S dD) w K h S r m

structure LongIteration (K L : V) (I : V → V → Prop) (D G : V → V → V → Prop) : Prop where
  graph : Relativized.level.DefinableRel₃ G
  total : ∀ x < K*K, I 0 x → ∀ i ≤ L, ∃! y, y < K*K ∧ I i y ∧ G x i y
  unique : ∀ x i, i ≤ L → ∀ y < K*K, ∀ z < K*K, G x i y → G x i z → y = z
  zero : ∀ x, G x 0 x
  step : ∀ x i, i < L → ∀ y < K*K, ∀ z < K*K, G x i y → D i y z → G x (i+1) z

theorem ColumnRoom.transfer (R : ColumnRoom n p w K h S r m) (hL : L ≤ n)
    (dI : Relativized.level.DefinableRel I) (dD : Relativized.level.DefinableRel₃ D) (res : Respects F w K h S D)
    (advance : ∀ i < L, ∀ y < K*K, I i y → ∃ z < K*K, I (i+1) z ∧ D i y z) :
    LongIteration K L I D (LongRun F w K h S r m D) := by
  have dt := point_update_defined F w K h S dD
  have tr := R.point_transition res
  refine ⟨long_run_defined F w K h S r m dD,?_,?_,R.run_zero dt tr F,?_⟩
  · intro x hx ix
    apply R.simulate dt tr hL dI hx ix
    intro i hi y hy iy
    obtain ⟨z,hz,iz,d⟩ := advance i hi y hy iy
    exact ⟨z,hz,iz,fun _ _ _ _ _ _ u v => .inl ⟨y,hy,z,hz,d,u,v⟩⟩
  · intro x i hi y hy z hz g f
    exact R.run_unique dt tr (hi.trans hL) hy hz g f
  · intro x i hi y hy z hz g d
    exact R.run_succ dt tr (hi.trans_le hL) g (fun _ _ _ _ _ _ u v => .inl ⟨y,hy,z,hz,d,u,v⟩)

end ColumnIteration

section MoveCapacity

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

lemma digit_above (hK : Exponential k K) (hx : x < K) (hi : k ≤ i) :
    digit i x = 0 := by
  unfold digit
  split
  next h =>
    obtain ⟨u,hu,he,_⟩ := h
    exact (hx.not_ge ((hK.monotone_le he hi).trans hu)).elim
  next => rfl

theorem xor_narrow (hK : Exponential k K) (hB : Exponential n B)
    (small : B ≤ K) (hx : x < B) (hy : y < B) :
    fieldAdd K x y = fieldAdd B x y := by
  obtain ⟨lt,bits⟩ := field_add_spec hK (hx.trans_le small) y
  obtain ⟨lt',bits'⟩ := field_add_spec hB hx y
  apply word_ext hK lt (lt'.trans_le small)
  intro i hi
  rw [bits i hi]
  rcases lt_or_ge i n with l|l
  · exact (bits' i l).symm
  · rw [digit_above hB hx l,digit_above hB hy l,digit_above hB lt' l]
    simp

def Operand (f : V → V) : Prop :=
  (∃ a ≤ 2, ∀ x, f x = a) ∨ (∀ x, f x = 2*x) ∨ (∀ x, f x = 2*(2*x))

lemma double_le (x : V) : x ≤ 2*x := by rw [two_mul]; exact le_self_add

lemma Operand.bound (d : Operand f) (hx : x < B) : f x < 2*(2*B) := by
  have pos := (Arithmetic.zero_le _).trans_lt hx
  have two : 2 ≤ 2*B := by simpa using
    (show 2*1 ≤ 2*B from Arithmetic.mul_le_mul_left (pos_iff_one_le.mp pos))
  have top := mul_lt_mul_of_pos_left hx zero_lt_two
  rcases d with ⟨a,ha,e⟩|e|e <;> rw [e]
  · have low := mul_lt_mul_of_pos_left (one_lt_two.trans_le two) zero_lt_two
    rw [mul_one] at low
    exact ha.trans_lt low
  · exact top.trans_le (double_le _)
  · exact mul_lt_mul_of_pos_left top zero_lt_two

theorem Operand.congr (d : Operand f) (R : ColumnSpace p w K h S) (ht : t < p)
    (hx : 2*(2*x) < K) (hy : 2*(2*y) < K) (e : SameColumns F w K h S t x y) :
    SameColumns F w K h S t (f x) (f y) := by
  have step := R.same_shift ht ((double_le _).trans_lt hx) ((double_le _).trans_lt hy) e
  rcases d with ⟨a,_,g⟩|g|g <;> rw [g,g]
  · exact R.same_self F ht a
  · exact step
  · exact R.same_shift ht hx hy step

def DegreeRoom (K k i x : V) : Prop :=
  ∃ B ≤ K, Exponential (k+2*i) B ∧ x%K < B ∧ x/K < B

instance degree_room_defined (K k : V) : Relativized.level.DefinableRel (DegreeRoom K k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold DegreeRoom
  definability

lemma next_degree (hb : Exponential (k+2*i) B) :
    Exponential (k+2*(i+1)) (2*(2*B)) := by
  rw [show k+2*(i+1) = k+2*i+1+1 by grind only]
  exact hb.succ.succ

lemma ColumnRoom.capacity_step (R : ColumnRoom n p w K h S r m)
    (fit : k+2*L ≤ n) (hi : i < L) (hb : Exponential (k+2*i) B) :
    2*(2*B) ≤ K :=
  (next_degree hb).monotone_le R.hk ((add_le_add_right
    (Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr hi)) _).trans (fit.trans R.length.le))

end MoveCapacity

section MovePlan

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

structure MovePlan (P Q : V → V → V) : Prop where
  left : Graph₂ P
  right : Graph₂ Q
  first : ∀ i, Operand (P i)
  second : ∀ i, Operand (Q i)

noncomputable def movePair (K : V) (P Q : V → V → V) (i x : V) :=
  fieldAdd K (x%K) (P i (x/K)) + K*fieldAdd K (x/K) (Q i (x%K))

def MoveStep (K k L : V) (P Q : V → V → V) (i x y : V) : Prop :=
  i < L ∧ DegreeRoom K k i x ∧ y = movePair K P Q i x

lemma MovePlan.step_defined (plan : MovePlan P Q) (K k L : V) :
    Relativized.level.DefinableRel₃ (MoveStep K k L P Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := plan.left.1
  have := plan.left.2
  have := plan.right.1
  have := plan.right.2
  have := (field_add_defined (V := V)).1
  have := (field_add_defined (V := V)).2
  unfold MoveStep movePair
  definability

theorem MovePlan.successor (plan : MovePlan P Q) (R : ColumnRoom n p w K h S r m)
    (fit : k+2*L ≤ n) (hi : i < L) (deg : DegreeRoom K k i x) :
    movePair K P Q i x < K*K ∧ DegreeRoom K k (i+1) (movePair K P Q i x) := by
  obtain ⟨B,_,hb,hx,hy⟩ := deg
  have bound := R.capacity_step fit hi hb
  have top := (double_le B).trans (double_le _)
  have first := (plan.first i).bound hy
  have second := (plan.second i).bound hx
  have lo := hx.trans_le top
  have up := hy.trans_le top
  have a : fieldAdd K (x%K) (P i (x/K)) < 2*(2*B) := by
    rw [xor_narrow R.hk (next_degree hb) bound lo first]
    exact (field_add_spec (next_degree hb) lo _).1
  have b : fieldAdd K (x/K) (Q i (x%K)) < 2*(2*B) := by
    rw [xor_narrow R.hk (next_degree hb) bound up second]
    exact (field_add_spec (next_degree hb) up _).1
  refine ⟨pack_lt (a.trans_le bound) (b.trans_le bound),_,bound,next_degree hb,?_⟩
  unfold movePair
  rw [low_pack (a.trans_le bound),high_pack (a.trans_le bound)]
  exact ⟨a,b⟩

lemma ColumnRoom.double_room (R : ColumnRoom n p w K h S r m)
    (fit : k+2*L ≤ n) (hi : i < L) (deg : DegreeRoom K k i x) :
    2*(2*(x%K)) < K ∧ 2*(2*(x/K)) < K := by
  obtain ⟨B,_,hb,hx,hy⟩ := deg
  have bound := R.capacity_step fit hi hb
  exact ⟨(mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hx zero_lt_two) zero_lt_two).trans_le bound,
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hy zero_lt_two) zero_lt_two).trans_le bound⟩

theorem MovePlan.respects (plan : MovePlan P Q) (R : ColumnRoom n p w K h S r m)
    (F : WordField p) (fit : k+2*L ≤ n) :
    Respects F w K h S (MoveStep K k L P Q) := by
  rintro t ht i x x' y y' ⟨hi,dx,rfl⟩ ⟨_,dx',rfl⟩ ⟨u,v⟩
  obtain ⟨hx,hy⟩ := R.double_room fit hi dx
  obtain ⟨hx',hy'⟩ := R.double_room fit hi dx'
  have a := (plan.first i).congr R.toColumnSpace ht hy hy' v
  have b := (plan.second i).congr R.toColumnSpace ht hx hx' u
  have lo := mod_lt x R.hk.range_pos
  have lo' := mod_lt x' R.hk.range_pos
  have aa := (field_add_spec R.hk lo (P i (x/K))).1
  have aa' := (field_add_spec R.hk lo' (P i (x'/K))).1
  have top (z : V) : z ≤ 2*(2*z) := (double_le z).trans (double_le _)
  unfold PairMatch movePair
  rw [low_pack aa,high_pack aa,low_pack aa',high_pack aa']
  exact ⟨R.same_sum ht lo lo' u a,
    R.same_sum ht ((top _).trans_lt hy) ((top _).trans_lt hy') v b⟩

theorem MovePlan.iterate (plan : MovePlan P Q) (R : ColumnRoom n p w K h S r m)
    (F : WordField p) (fit : k+2*L ≤ n) :
    LongIteration K L (DegreeRoom K k) (MoveStep K k L P Q)
      (LongRun F w K h S r m (MoveStep K k L P Q)) := by
  have small : L ≤ n := (double_le L).trans (le_add_self.trans fit)
  apply R.transfer small inferInstance (plan.step_defined K k L) (plan.respects R F fit)
  intro i hi y _ dy
  have u := plan.successor R fit hi dy
  exact ⟨_,u.1,u.2,hi,dy,rfl⟩

end MovePlan

/-! ## PathsLong -/

section IndexedRun

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {U : V → V → V → V → Prop}

def JoinedImage (F : WordField p) (w K h S : V) (U : V → V → V → V → Prop) (z : V) :=
  PointImage F w K h S (U (z/p)) (z%p)

def JoinedUpdate (F : WordField p) (w K h S : V) (U : V → V → V → V → Prop) (z : V) :=
  PointUpdate F w K h S (U (z/p)) (z%p)

theorem joined_image_defined (F : WordField p) (w K h S : V) (d : Relativized.level.DefinableRel₄ U) :
    Relativized.level.DefinableRel₄ (JoinedImage F w K h S U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold JoinedImage PointImage
  definability

theorem joined_update_defined (F : WordField p) (w K h S : V) (d : Relativized.level.DefinableRel₄ U) :
    Relativized.level.DefinableRel₄ (JoinedUpdate F w K h S U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := joined_image_defined F w K h S d
  change Relativized.level.DefinableRel₄ (fun z i a b => JoinedImage F w K h S U z i a b ∨
    (b = 0 ∧ ¬ ∃ v < S*S, JoinedImage F w K h S U z i a v))
  definability

def IndexedRun (F : WordField p) (w K h S r m : V) (U : V → V → V → V → Prop) (z : V) :=
  LongRun F w K h S r m (U z)

theorem indexed_run_defined (F : WordField p) (w K h S r m : V) (d : Relativized.level.DefinableRel₄ U) :
    Relativized.level.DefinableRel₄ (IndexedRun F w K h S r m U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := small_run_defined (joined_update_defined F w K h S d) w S r m
  have g : Relativized.level.DefinableRel₄ (fun z x i y => ∀ t < p, ∃ a < S*S, ∃ b < S*S,
      ColumnPair F w K h S t x a ∧
      SmallRun (JoinedUpdate F w K h S U) w S r m (t+p*z) i a b ∧
      ColumnPair F w K h S t y b) := by definability
  apply g.of_iff
  intro v
  change IndexedRun F w K h S r m U (v 0) (v 1) (v 2) (v 3) ↔ _
  unfold IndexedRun LongRun ColumnRun
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  unfold SmallRun JoinedUpdate
  rw [low_pack ht,high_pack ht]

end IndexedRun

section PathOperand

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

open Classical in
noncomputable def pathOperand (a o x : V) : V :=
  if o < 4 ∧ a = lane o then distance o else
  if 4 ≤ o ∧ o < 8 ∧ a = across (o-4) then distance (o-4)*(2*x) else 0

lemma distance_cases (o : V) : distance o = 1 ∨ distance o = 2 := by
  rcases mod_two (o/2) with h|h
  · exact .inl (by rw [distance,h,add_zero])
  · exact .inr (by rw [distance,h,one_add_one_eq_two])

lemma path_operand (a o : V) : Operand (pathOperand a o) := by
  unfold pathOperand
  by_cases f : o < 4 ∧ a = lane o
  · exact .inl ⟨_,(distance_range o).2,fun x => ite_eq_left f⟩
  by_cases g : 4 ≤ o ∧ o < 8 ∧ a = across (o-4)
  · rcases distance_cases (o-4) with e|e
    · exact .inr (.inl (fun x => by dsimp only; rw [ite_eq_right f,ite_eq_left g,e,one_mul]))
    · exact .inr (.inr (fun x => by dsimp only; rw [ite_eq_right f,ite_eq_left g,e]))
  exact .inl ⟨0,Arithmetic.zero_le _,fun x => by dsimp only; rw [ite_eq_right f,ite_eq_right g]⟩

theorem path_operand_defined (a : V) : Graph₂ (pathOperand a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let A := fun o => o < 4 ∧ a = lane o
  let B := fun o => 4 ≤ o ∧ o < 8 ∧ a = across (o-4)
  have g : Relativized.level.DefinableRel₃ (fun y o x =>
      (A o ∧ y = distance o) ∨ (¬ A o ∧ ((B o ∧ y = distance (o-4)*(2*x)) ∨ (¬B o ∧ y = 0)))) := by
    unfold A B distance across lane
    definability
  have b : Graph₂ (fun (_ x : V) => 2*(2*(x+1))) := by definability
  obtain ⟨C,hC⟩ := b.1
  refine ⟨⟨C,fun v => le_trans ?_ (hC v)⟩,g.of_iff ?_⟩
  · exact ((path_operand a (v 0)).bound (lt_add_one (v 1))).le
  · intro v
    dsimp only [pathOperand,A,B]
    split <;> first | (split <;> grind only) | grind only

instance path_operand_bounded (a : V) : Bounded₂ (pathOperand a) := (path_operand_defined a).1
instance path_operand_formula (a : V) : Relativized.level.DefinableFunction₂ (pathOperand a) :=
  (path_operand_defined a).2

noncomputable def pathSide (a z i x : V) := pathOperand a (slot 4 16 z i) x

theorem path_plan (z : V) : MovePlan (pathSide 0 z) (pathSide 1 z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  exact ⟨by unfold pathSide; definability,by unfold pathSide; definability,
    fun i => path_operand _ _,fun i => path_operand _ _⟩

end PathOperand

section ReadLanes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

def ReadLanes (l N K x y : V) : Prop :=
  y < N ∧ ∀ i < l, digit (2*i) y = digit i (x%K) ∧ digit (1+2*i) y = digit i (x/K)

instance read_lanes_defined (l N K : V) : Relativized.level.DefinableRel (ReadLanes l N K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReadLanes
  definability

lemma parity_cases (hi : i < 2*l) :
    ∃ j < l, i = 2*j ∨ i = 1+2*j := by
  have lj : i/2 < l := div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  refine ⟨i/2,lj,?_⟩
  have eq := (div_add_mod i 2).symm
  rcases mod_two i with e|e
  · exact .inl (by rwa [e,add_zero] at eq)
  · exact .inr (by rwa [e,add_comm] at eq)

theorem read_lanes (hn : Exponential (2*l) N) (K x : V) :
    ∃! y, ReadLanes l N K x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i => (i%2 = 0 ∧ digit (i/2) (x%K) = 1) ∨ (i%2 = 1 ∧ digit (i/2) (x/K) = 1)
  have d : Relativized.level.DefinablePred P := by unfold P; definability
  obtain ⟨y,⟨hy,bits⟩,_⟩ := bit_comprehension (P := P) hn
  have g : ReadLanes l N K x y := by
    refine ⟨hy,?_⟩
    intro i hi
    have up := pack_lt one_lt_two hi
    constructor
    · apply digit_same
      rw [bits _ (mul_lt_mul_of_pos_left hi zero_lt_two)]
      unfold P
      rw [mod_mul_self_right,div_mul_right _ zero_lt_two]
      simp
    · apply digit_same
      rw [bits _ up]
      unfold P
      rw [low_pack (one_lt_two : (1 : V) < 2),high_pack (one_lt_two : (1 : V) < 2)]
      simp
  refine ⟨y,g,?_⟩
  intro z gz
  apply word_ext hn gz.1 hy
  intro i hi
  obtain ⟨j,hj,e|e⟩ := parity_cases hi
  · rw [e,(gz.2 j hj).1,(g.2 j hj).1]
  · rw [e,(gz.2 j hj).2,(g.2 j hj).2]

theorem load_lanes (hb : Exponential l B) (fit : B ≤ K) (y : V) :
    ∃ x < K*K, DegreeRoom K l 0 x ∧ ∀ i < l,
      digit (2*i) y = digit i (x%K) ∧ digit (1+2*i) y = digit i (x/K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun i => digit (2*i) y = 1) := by definability
  have e : Relativized.level.DefinablePred (fun i => digit (1+2*i) y = 1) := by definability
  obtain ⟨u,⟨hu,f⟩,_⟩ := bit_comprehension (P := fun i => digit (2*i) y = 1) hb
  obtain ⟨v,⟨hv,g⟩,_⟩ := bit_comprehension (P := fun i => digit (1+2*i) y = 1) hb
  refine ⟨_,pack_lt (hu.trans_le fit) (hv.trans_le fit),?_⟩
  unfold DegreeRoom
  rw [low_pack (hu.trans_le fit),high_pack (hu.trans_le fit),mul_zero,add_zero]
  exact ⟨⟨B,fit,hb,hu,hv⟩,fun i hi => ⟨digit_same (f i hi).symm,digit_same (g i hi).symm⟩⟩

end ReadLanes

section PathTrace

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

def InitialLanes (l N K B y x : V) : Prop :=
  x < K*K ∧ x%K < B ∧ x/K < B ∧ ReadLanes l N K x y

instance initial_lanes_defined (l N K B : V) : Relativized.level.DefinableRel (InitialLanes l N K B) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold InitialLanes
  definability

theorem initial_lanes (hb : Exponential l B) (fit : B ≤ K) (hy : y < N) :
    ∃! x, InitialLanes l N K B y x := by
  obtain ⟨x,hx,⟨C,_,hc,u,v⟩,g⟩ := load_lanes hb fit y
  rw [mul_zero,add_zero] at hc
  rw [hc.uniq hb] at u v
  refine ⟨x,⟨hx,u,v,hy,g⟩,?_⟩
  rintro z ⟨_,a,b,_,f⟩
  have lo := word_ext hb a u (fun i hi => by rw [← (f i hi).1,← (g i hi).1])
  have up := word_ext hb b v (fun i hi => by rw [← (f i hi).2,← (g i hi).2])
  exact (div_add_mod z K).symm.trans (by rw [lo,up,div_add_mod])

def WordMove (K l L z : V) := MoveStep K l L (pathSide 0 z) (pathSide 1 z)

theorem word_move_defined (K l L : V) : Relativized.level.DefinableRel₄ (WordMove K l L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold WordMove MoveStep movePair pathSide
  definability

def PathTrace (K l L N B : V) (A : V → V → V → V → Prop) (z y i v : V) : Prop :=
  ∃ x < K*K, ∃ u < K*K, InitialLanes l N K B y x ∧
    DegreeRoom K l i u ∧ A z x i u ∧ ReadLanes l N K u v ∧ i ≤ L

theorem path_trace_defined (K l L N B : V) (d : Relativized.level.DefinableRel₄ A) :
    Relativized.level.DefinableRel₄ (PathTrace K l L N B A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PathTrace
  definability

structure LaneRuns (K l L N B : V) (A : V → V → V → V → Prop) : Prop where
  hn : Exponential (2*l) N
  hb : Exponential l B
  fit : B ≤ K
  graph : Relativized.level.DefinableRel₄ A
  run : ∀ z, LongIteration K L (DegreeRoom K l) (WordMove K l L z) (A z)

theorem LaneRuns.total (R : LaneRuns K l L N B A) (z : V) (hy : y < N) (hi : i ≤ L) :
    ∃! v, v < N ∧ PathTrace K l L N B A z y i v := by
  obtain ⟨x,ix,ux⟩ := initial_lanes R.hb R.fit hy
  have dx : DegreeRoom K l 0 x := ⟨B,R.fit,by rw [mul_zero,add_zero]; exact R.hb,ix.2.1,ix.2.2.1⟩
  obtain ⟨u,⟨hu,du,gu⟩,_⟩ := (R.run z).total x ix.1 dx i hi
  obtain ⟨v,rv,uv⟩ := read_lanes R.hn K u
  refine ⟨v,⟨rv.1,x,ix.1,u,hu,ix,du,gu,rv,hi⟩,?_⟩
  rintro v' ⟨_,a,_,b,hb,ia,_,ga,rb,_⟩
  rw [ux a ia] at ga
  rw [(R.run z).unique x i hi b hb u hu ga gu] at rb
  exact uv v' rb

theorem LaneRuns.zero (R : LaneRuns K l L N B A) (z : V) (hy : y < N) :
    PathTrace K l L N B A z y 0 y := by
  obtain ⟨x,ix,_⟩ := initial_lanes R.hb R.fit hy
  have dx : DegreeRoom K l 0 x := ⟨B,R.fit,by rw [mul_zero,add_zero]; exact R.hb,ix.2.1,ix.2.2.1⟩
  exact ⟨x,ix.1,x,ix.1,ix,dx,(R.run z).zero x,ix.2.2.2,Arithmetic.zero_le _⟩

theorem ColumnRoom.lanes (R : ColumnRoom n p w K h S r m) (F : WordField p)
    (hn : Exponential (2*l) N) (hb : Exponential l B) (fit : l+2*L ≤ n) :
    LaneRuns K l L N B (IndexedRun F w K h S r m (WordMove K l L)) :=
  ⟨hn,hb,hb.monotone_le R.hk (le_self_add.trans (fit.trans R.length.le)),
    indexed_run_defined F w K h S r m (word_move_defined K l L),
    fun z => (path_plan z).iterate R F fit⟩

end PathTrace

section OperandBits

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

lemma binary_choice (ha : a < 2) : a = 0 ∨ a = 1 :=
  le_one_iff_eq_zero_or_one.mp (lt_succ_iff_le.mp (ha.trans_eq one_add_one_eq_two.symm))

lemma twice_bits (hb : Exponential l B) (hi : i < l) (x : V) :
    digit i (2*x) = 1 ↔ ∃ j < l, i = j+1 ∧ digit j x = 1 := by
  constructor
  · intro eq
    rcases eq_or_lt_of_le (Arithmetic.zero_le i) with e|pos
    · rw [← e,digit_low,mod_mul_self_right] at eq
      exact (zero_ne_one eq).elim
    have r := sub_add_self_of_le (pos_iff_one_le.mp pos)
    have lt := (sub_le_self i 1).trans_lt hi
    refine ⟨i-1,lt,r.symm,?_⟩
    rw [← r,digit_succ (lt.trans_eq hb.log_eq_of_exp.symm),div_mul_right _ zero_lt_two] at eq
    exact eq
  · rintro ⟨j,hj,rfl,e⟩
    rw [digit_succ (hj.trans_eq hb.log_eq_of_exp.symm),div_mul_right _ zero_lt_two,e]

lemma shifted_bits (hb : Exponential l B) (hi : i < l) (o x : V) :
    digit i (distance o*(2*x)) = 1 ↔ ∃ j < l, i = j+distance o ∧ digit j x = 1 := by
  rcases distance_cases o with e|e
  · rw [e,one_mul,twice_bits hb hi]
  rw [e,twice_bits hb hi]
  constructor
  · rintro ⟨u,hu,iu,bit⟩
    obtain ⟨j,hj,uj,bj⟩ := (twice_bits hb hu x).mp bit
    exact ⟨j,hj,by rw [iu,uj,add_assoc,one_add_one_eq_two],bj⟩
  · rintro ⟨j,hj,ij,bj⟩
    rw [← one_add_one_eq_two,← add_assoc] at ij
    have lt : j+1 < l := (lt_add_one _).trans (ij.symm.trans_lt hi)
    exact ⟨j+1,lt,ij,(twice_bits hb lt x).mpr ⟨j,hj,rfl,bj⟩⟩

lemma unit_bit (i : V) : digit i 1 = 1 ↔ i = 0 := by
  rcases eq_or_lt_of_le (Arithmetic.zero_le i) with e|pos
  · rw [← e,digit_low,mod_eq_self_of_lt one_lt_two]
    simp
  rw [digit_above Exponential.exponential_one_two one_lt_two (pos_iff_one_le.mp pos)]
  simp [pos.ne']

lemma flip_bits (hb : Exponential l B) (hi : i < l) (ho : o < 4) :
    digit i (distance o) = 1 ↔ i = o/2 := by
  have small : o/2 < 2 := div_lt_of_lt_mul (ho.trans_eq (by grind only))
  rw [distance,mod_eq_self_of_lt small]
  rcases binary_choice small with eq|eq
  · rw [eq,add_zero,unit_bit]
  rw [eq,one_add_one_eq_two]
  have bit := twice_bits hb hi 1
  rw [mul_one] at bit
  rw [bit]
  constructor
  · rintro ⟨j,_,e,h⟩
    rwa [(unit_bit j).mp h,zero_add] at e
  · intro e
    exact ⟨0,(Arithmetic.zero_le i).trans_lt hi,by rw [zero_add,e],(unit_bit _).mpr rfl⟩

lemma xor_test (hK : Exponential k K) (hx : x < K) (hi : i < k) (y : V) :
    digit i (fieldAdd K x y) = 1 ↔ (digit i x = 1 ↔ ¬digit i y = 1) := by
  rw [(field_add_spec hK hx y).2 i hi]
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with a|a <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with b|b <;>
    simp [a,b]

end OperandBits

section ReverseAxes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

lemma dual_bit (hb : b < 2) : 1-(1-b) = b := by
  rcases binary_choice hb with e|e <;> simp [e]

lemma reverse_axis (hb : b < 2) (hu : u < l) (e : u+1+i = l) :
    axis (2*l) b u = (1-b)+2*i := by
  have small := lt_succ_iff_le.mp (hb.trans_eq one_add_one_eq_two.symm)
  apply add_right_cancel (b := b+2*u+1)
  rw [axis_rank hb hu]
  calc
    _ = 2*(u+1+i) := by rw [e]
    _ = (1-b+b)+2*i+2*u+1 := by rw [sub_add_self_of_le small]; grind only
    _ = _ := by ac_rfl

lemma axis_coordinates (ha : a < 2) (hb : b < 2) (hu : u < l)
    (e : a+2*i = axis (2*l) b u) : a = 1-b ∧ u+1+i = l := by
  have r := sub_add_self_of_le (succ_le_iff_lt.mpr hu)
  have rev : u+1+(l-(u+1)) = l := (add_comm _ _).trans r
  rw [reverse_axis hb hu rev] at e
  have lt : 1-b < 2 := (sub_le_self _ _).trans_lt one_lt_two
  have eq := congrArg (·%2) e
  have eq' := congrArg (·/2) e
  rw [low_pack ha,low_pack lt] at eq
  rw [high_pack ha,high_pack lt] at eq'
  exact ⟨eq,by rw [eq',rev]⟩

lemma reverse_control (ha : a < 2) (hi : i < l) (hb : b < 2) (hc : c < 2) (d y : V) :
    ShiftControl l b c d (a+2*i) y ↔
    a = 1-b ∧ ∃ j < l, i = j+d ∧ digit ((1-c)+2*j) y = 1 := by
  constructor
  · rintro ⟨u,hu,e,top,hit⟩
    obtain ⟨ab,rev⟩ := axis_coordinates ha hb hu e
    have r := sub_add_self_of_le (succ_le_iff_lt.mpr top)
    have rev' : u+d+1+(l-(u+d+1)) = l := (add_comm _ _).trans r
    rw [reverse_axis hc top rev'] at hit
    have eq : i = l-(u+d+1)+d := by
      apply add_left_cancel (a := u+1)
      exact rev.trans (rev'.symm.trans (by ac_rfl))
    exact ⟨ab,_,(le_self_add.trans_eq eq.symm).trans_lt hi,eq,hit⟩
  · rintro ⟨rfl,j,_,rfl,hit⟩
    let u := l-(j+d+1)
    have rev : u+1+(j+d) = l := by
      rw [add_assoc,add_comm 1,sub_add_self_of_le (succ_le_iff_lt.mpr hi)]
    have rev' : u+d+1+j = l := (show u+d+1+j = u+1+(j+d) by ac_rfl).trans rev
    have top := succ_le_iff_lt.mp (le_self_add.trans_eq rev')
    have hu := (le_self_add.trans_lt top : u < l)
    refine ⟨u,hu,(reverse_axis hb hu rev).symm,top,?_⟩
    rw [reverse_axis hc top rev']
    exact hit

end ReverseAxes

section LetterMask

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

open Classical in
def LetterMask (l o y i : V) : Prop :=
  if o < 4 then i = o else
  if o < 8 then ShiftControl l (lane (o-4)) (across (o-4)) (distance (o-4)) i y else False

lemma code_split (ha : a < 2) (i o : V) :
    a+2*i = o ↔ a = lane o ∧ i = o/2 := by
  constructor
  · rintro rfl
    exact ⟨(low_pack ha _).symm,(high_pack ha _).symm⟩
  · rintro ⟨rfl,rfl⟩
    rw [lane,add_comm,div_add_mod]

theorem operand_hit (hb : Exponential l B) (hi : i < l) (ha : a < 2)
    (other : ∀ j < l, digit ((1-a)+2*j) y = digit j x) (o : V) :
    digit i (pathOperand a o x) = 1 ↔ LetterMask l o y (a+2*i) := by
  unfold LetterMask pathOperand
  by_cases lo : o < 4
  · rw [ite_eq_left lo,code_split ha]
    by_cases e : a = lane o
    · rw [ite_eq_left (And.intro lo e),flip_bits hb hi lo]
      simp [e]
    · rw [ite_eq_right (fun h => e h.2),ite_eq_right (fun h => lo.not_ge h.1),digit_zero]
      simp [e]
  have big := le_of_not_gt lo
  rw [ite_eq_right (fun h => lo h.1),ite_eq_right lo]
  by_cases mid : o < 8
  · rw [ite_eq_left mid,reverse_control ha hi (lane_range _) (across_range _)]
    change _ ↔ a = across (o-4) ∧ _
    by_cases e : a = across (o-4)
    · rw [ite_eq_left (And.intro big (And.intro mid e)),shifted_bits hb hi]
      refine ⟨fun ⟨j,hj,eq,g⟩ => ⟨e,j,hj,eq,?_⟩,?_⟩
      · rw [← e,other j hj,g]
      · rintro ⟨_,j,hj,eq,g⟩
        rw [← e,other j hj] at g
        exact ⟨j,hj,eq,g⟩
    · rw [ite_eq_right (fun h => e h.2.2),digit_zero]
      simp [e]
  · rw [ite_eq_right mid,ite_eq_right (fun h => mid h.2.1),digit_zero]
    simp

open Classical in
noncomputable def letter (hn : Exponential (2*l) N) (T : V → V → V) (o y : V) :=
  if o < 4 then flipAt hn o y else if o < 8 then T (o-4) y else y

lemma letter_value (hn : Exponential (2*l) N) (sh : ShiftFamily l N T') (hy : y < N) (o : V) :
    letter hn T' o y < N ∧ ∀ i < 2*l, digit i (letter hn T' o y) = 1 ↔
      (digit i y = 1 ↔ ¬ LetterMask l o y i) := by
  unfold letter LetterMask
  by_cases lo : o < 4
  · simp only [ite_eq_left lo]
    exact flipAt_spec hn o y
  simp only [ite_eq_right lo]
  by_cases mid : o < 8
  · have d := sh.shear (o-4) y hy
    refine ⟨by rw [ite_eq_left mid]; exact d.1,?_⟩
    intro i hi
    rw [ite_eq_left mid,ite_eq_left mid,d.2 i hi]
    simp only [hi,true_and]
  · simp [mid,hy]

end LetterMask

section ReadMove

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

theorem read_move (hn : Exponential (2*l) N) (sh : ShiftFamily l N T')
    (hb : Exponential l B) (hK : Exponential k K) (fit : l ≤ k)
    (hx : x < K*K) (r : ReadLanes l N K x y) (z i : V) :
    ReadLanes l N K (movePair K (pathSide 0 z) (pathSide 1 z) i x)
      (letter hn T' (slot 4 16 z i) y) := by
  let o := slot 4 16 z i
  have lo := mod_lt x hK.range_pos
  have up := div_lt_of_lt_mul hx
  have a := (field_add_spec hK lo (pathOperand 0 o (x/K))).1
  obtain ⟨range,bits⟩ := letter_value hn sh r.1 o
  refine ⟨range,?_⟩
  intro j hj
  unfold movePair pathSide
  rw [low_pack a,high_pack a]
  constructor
  · have other : ∀ u < l, digit ((1-0)+2*u) y = digit u (x/K) := by
      intro u hu
      rw [sub_zero,(r.2 u hu).2]
    have g := operand_hit hb hj zero_lt_two other o
    rw [zero_add] at g
    apply digit_same
    rw [bits _ (mul_lt_mul_of_pos_left hj zero_lt_two),xor_test hK lo (hj.trans_le fit),
      (r.2 j hj).1,g]
  · have other : ∀ u < l, digit ((1-1)+2*u) y = digit u (x%K) := by
      intro u hu
      rw [Arithmetic.sub_self,zero_add,(r.2 u hu).1]
    have g := operand_hit hb hj one_lt_two other o
    apply digit_same
    rw [bits _ (pack_lt one_lt_two hj),xor_test hK up (hj.trans_le fit),
      (r.2 j hj).2,g]

theorem ColumnRoom.trace_step (R : ColumnRoom n p w K h S r m)
    (hn : Exponential (2*l) N) (sh : ShiftFamily l N T') (hb : Exponential l B)
    (fit : l+2*L ≤ n) (runs : LaneRuns K l L N B A)
    (hi : i < L) (g : PathTrace K l L N B A z y i v) :
    PathTrace K l L N B A z y (i+1) (letter hn T' (slot 4 16 z i) v) := by
  obtain ⟨x,hx,u,hu,ix,du,gu,ru,_⟩ := g
  obtain ⟨hs,ds⟩ := (path_plan z).successor R fit hi du
  have next := (runs.run z).step x i hi u hu _ hs gu ⟨hi,du,rfl⟩
  exact ⟨x,hx,_,hs,ix,ds,next,read_move hn sh hb R.hk
    (le_self_add.trans (fit.trans R.length.le)) hu ru z i,succ_le_iff_lt.mpr hi⟩

end ReadMove

section WordPaths

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

structure WordPaths (hn : Exponential (2*l) N) (L : V) (T : V → V → V) (W : V → V → V → V) : Prop where
  graph : Graph₃ W
  range : ∀ z i y, W z i y < N
  zero : ∀ z, ∀ y < N, W z 0 y = y
  step : ∀ z, ∀ i < L, ∀ y < N, W z (i+1) y = letter hn T (slot 4 16 z i) (W z i y)

theorem trace_function (R : LaneRuns K l L N B A) :
    ∃ W : V → V → V → V, Graph₃ W ∧ (∀ z i y, W z i y < N) ∧
      ∀ z, ∀ i ≤ L, ∀ y < N, ∀ v < N, PathTrace K l L N B A z y i v ↔ W z i y = v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := path_trace_defined K l L N B R.graph
  let G := fun z i y v => v < N ∧
    ((i ≤ L ∧ y < N ∧ PathTrace K l L N B A z y i v) ∨ (¬(i ≤ L ∧ y < N) ∧ v = 0))
  have dg : Relativized.level.DefinableRel₄ (fun v z i y => G z i y v) := by
    unfold G
    definability
  have ex (z i y : V) : ∃! v, G z i y v := by
    by_cases h : i ≤ L ∧ y < N
    · obtain ⟨v,⟨hv,g⟩,uv⟩ := R.total z h.2 h.1
      refine ⟨v,⟨hv,.inl ⟨h.1,h.2,g⟩⟩,?_⟩
      rintro u ⟨hu,⟨_,_,e⟩|⟨no,_⟩⟩
      · exact uv u ⟨hu,e⟩
      · exact (no h).elim
    · refine ⟨0,⟨R.hn.range_pos,.inr ⟨h,rfl⟩⟩,?_⟩
      rintro u ⟨_,⟨hi,hy,_⟩|⟨_,e⟩⟩
      · exact (h ⟨hi,hy⟩).elim
      · exact e
  let W := fun z i y => Classical.choose! (ex z i y)
  have eq (v z i y : V) : v = W z i y ↔ G z i y v := Classical.choose!_eq_iff_right _
  have small (z i y : V) := ((eq _ z i y).mp rfl).1
  refine ⟨W,⟨⟨&N,fun v => (small (v 0) (v 1) (v 2)).le⟩,
    dg.of_iff (fun v => eq (v 0) (v 1) (v 2) (v 3))⟩,small,?_⟩
  intro z i hi y hy v hv
  rw [eq_comm,eq]
  simp [G,hv,hi,hy]

theorem prescribed_walks (hn : Exponential (2*l) N) (sh : ShiftFamily l N T')
    (hb : Exponential (4*L) b) : ∃ W, WordPaths hn L T' W := by
  obtain ⟨B,⟨_,hB⟩,_⟩ := power_initial_segment hn (double_le l)
  have small : 2*L ≤ 4*L := Arithmetic.mul_le_mul_right
    (show (2 : V) ≤ 4 from le_self_add.trans_eq (show (2 : V)+2 = 4 by grind only))
  obtain ⟨C,⟨_,hc⟩,_⟩ := power_initial_segment hb small
  obtain ⟨p,w,K,h,S,r,m,R,⟨F⟩⟩ := column_setup (hB.add_mul hc)
  have runs := R.lanes F hn hB le_rfl
  obtain ⟨W,d,range,e⟩ := trace_function runs
  refine ⟨W,d,range,fun z y hy => (e z 0 (Arithmetic.zero_le _) y hy y hy).mp (runs.zero z hy),?_⟩
  intro z i hi y hy
  have g := (e z i hi.le y hy _ (range z i y)).mpr rfl
  have nxt := R.trace_step hn sh hB le_rfl runs hi g
  exact (e z _ (succ_le_iff_lt.mpr hi) y hy _ (letter_value hn sh (range z i y) _).1).mp nxt

end WordPaths

section PathFirst

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

lemma word_radix : Exponential (4 : V) 16 := by
  simpa using (four_bits (V := V))

lemma low_letter (z : V) : slot 4 16 z 0 = z%16 := by
  have h : Exponential ((4 : V)*0) 1 := by rw [mul_zero]; exact Exponential.exponential_zero_one
  rw [slot_eq h,div_one]

lemma word_reduce (hb : Exponential (4*L) b) (hi : i < L) (z : V) :
    slot 4 16 (z%b) i = slot 4 16 z i := by
  obtain ⟨u,_,hu⟩ := place_exists hb hi.le
  have eq : z%b + b*(z/b) = z := (add_comm _ _).trans (div_add_mod z b)
  have h := slot_stable hu.range_pos word_radix.range_pos
    (dvd_mul_of_dvd_left (place_dvd word_radix hu hb hi) (z/b)) (z%b)
  rw [eq] at h
  rw [slot_eq hu,slot_eq hu,h]

lemma word_tail (hb : Exponential (4*L) b) (hi : i ≤ L) (ha : a < 16) (z : V) :
    slot 4 16 (a+16*z) (i+1) = slot 4 16 z i := by
  obtain ⟨u,_,hu⟩ := place_exists hb hi
  have e : Exponential (4*(i+1)) (16*u) := by
    rw [mul_add,mul_one,add_comm]
    exact word_radix.add_mul hu
  rw [slot_eq e,slot_eq hu,Arithmetic.div_mul,high_pack ha]

namespace WordPaths

variable (paths : WordPaths hn L T W)
include paths

theorem reduce (hb : Exponential (4*L) b) (z : V) (hy : y < N) (hi : i ≤ L) :
    W (z%b) i y = W z i y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  revert hi
  induction i using Relativized.succ_induction
  · definability
  case zero => intro _; rw [paths.zero _ _ hy,paths.zero _ _ hy]
  case succ i ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    rw [paths.step _ i lt _ hy,paths.step _ i lt _ hy,ih lt.le,word_reduce hb lt]

theorem first (sh : ShiftFamily l N T) (hb : Exponential (4*L) b) (z : V)
    (ha : a < 16) (hy : y < N) (hi : i < L) :
    W (a+16*z) (i+1) y = W z i (letter hn T a y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  let v := letter hn T a y
  have hv : v < N := (letter_value hn sh hy _).1
  change W _ _ y = W z i v
  revert hi
  induction i using Relativized.succ_induction
  · definability
  case zero =>
    intro h
    rw [paths.step _ _ h _ hy,paths.zero _ _ hy,paths.zero _ _ hv,low_letter,low_pack ha]
  case succ i ih =>
    intro h
    have lt := (lt_add_one i).trans h
    rw [paths.step _ _ h _ hy,paths.step _ _ lt _ hv,ih lt,word_tail hb lt.le ha]

end WordPaths

end PathFirst

section LetterSum

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

lemma brief_sixteen : Brief (16 : V) := by simpa using (standard_brief (V := V) 16)

lemma four_congr (h : ∀ i < 4, f i = g i) : fourSum f = fourSum g := by
  unfold fourSum
  rw [h _ (four_code zero_lt_two zero_lt_two),h _ (four_code zero_lt_two one_lt_two),
    h _ (four_code one_lt_two zero_lt_two),h _ (four_code one_lt_two one_lt_two)]

theorem letter_sum (hn : Exponential (2*l) N) (T : V → V → V) (y : V)
    (dg : Graph₁ g)
    (h : ∀ a < 16, g a = f (letter hn T a y)) :
    total 16 g = 8*f y + (fourMoved T f y + fourMoved (flipAt hn) f y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  have two : Brief (2 : V) := by simpa using (standard_brief (V := V) 2)
  have four : Brief (4 : V) := by simpa using (standard_brief (V := V) 4)
  have eight : Brief (8 : V) := by simpa using (standard_brief (V := V) 8)
  have e : (4 : V)+4 = 8 := by grind only
  have u : (8 : V)+8 = 16 := by grind only
  have a : (4 : V) ≤ 8 := le_self_add.trans_eq e
  have b : (8 : V) ≤ 16 := le_self_add.trans_eq u
  have d : Graph₁ (fun i => g (4+i)) := by definability
  have r : Sums 8 (fun i => g (8+i)) (8*f y) := by
    apply (sum_constant _ _).congr
    intro i hi
    have high : 8 ≤ 8+i := le_self_add
    rw [h _ ((add_lt_add_right hi 8).trans_eq u),letter,ite_eq_right (a.trans high).not_gt,
      ite_eq_right high.not_gt]
  have s := eight.tot dg
  have all := brief_sixteen.tot dg
  have middle := s
  rw [← e] at middle
  have eq := sum_append middle (four.tot dg) (four.tot d)
  rw [e,quad_total two dg,quad_total two d] at eq
  have flips : fourSum g = fourMoved (flipAt hn) f y := by
    apply four_congr
    intro i hi
    rw [h _ (hi.trans_le (a.trans b)),letter,ite_eq_left hi]
    rfl
  have shears : fourSum (fun i => g (4+i)) = fourMoved T f y := by
    apply four_congr
    intro i hi
    have mid := (add_lt_add_right hi 4).trans_eq e
    have low : 4 ≤ 4+i := le_self_add
    rw [h _ (mid.trans_le b),letter,ite_eq_right low.not_gt,ite_eq_left mid,add_sub_self']
    rfl
  rw [← u] at all
  have endpt := sum_append all s r
  rw [u,eq,flips,shears] at endpt
  exact endpt.trans (by ac_rfl)

end LetterSum

section PathCount

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

noncomputable def pathCount (W : V → V → V → V) (b : V) (f : V → V) (i y : V) :=
  total b (fun z => f (W z i y))

namespace WordPaths

variable (paths : WordPaths hn L T W)
include paths

theorem count_defined (lb : Brief b) (df : Graph₁ f) :
    Graph₂ (pathCount W b f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have := df.1
  have := df.2
  exact lb.family₂ (q := fun i y z => f (W z i y)) (by definability)

theorem count_zero (b : V) (f : V → V) (hy : y < N) : pathCount W b f 0 y = b*f y :=
  ((sum_constant b (f y)).congr
    (g := fun z => f (W z 0 y)) (fun z _ => by rw [paths.zero _ _ hy])).total_eq

theorem count_step (sh : ShiftFamily l N T) (hb : Exponential (4*L) b)
    (lb : Brief b) (df : Graph₁ f) (hi : i < L) :
    LazyStep N T (flipAt hn) (pathCount W b f i) (pathCount W b f (i+1)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have := df.1
  have := df.2
  intro y hy
  let g := fun z => f (W z (i+1) y)
  let q := fun z a => g ((a+16*z)%b)
  have dg : Graph₁ g := by unfold g; definability
  have := dg.1
  have := dg.2
  have dq : Graph₂ q := by unfold q; definability
  have ds := lb.family (matrix_flip dq)
  have da : Graph₁ (fun z => g (z%b)) := by definability
  have lr := brief_sixteen (V := V)
  change 16*total b g = _
  rw [← lb.repeat_low lr dg,mul_comm b,lr.unpack lb da dq (fun _ _ _ _ => rfl),lb.swap lr dq]
  apply letter_sum hn T y ds
  intro a ha
  let v := letter hn T a y
  have step (z : V) (_ : z < b) : f (W z i v) = q z a := by
    unfold q g v
    rw [paths.reduce hb _ hy (succ_le_iff_lt.mpr hi),paths.first sh hb z ha hy hi]
  exact lb.identify (f := fun z => f (W z i v)) (by definability) step

theorem test (sh : ShiftFamily l N T) (hb : Exponential (4*L) b)
    (lb : Brief b) (dA : Relativized.level.DefinablePred A) :
    WalkTest N L b T (flipAt hn) (pathCount W b (fun y => truthBit (A y))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  exact ⟨paths.count_defined lb (bit_defined A),by
    intro i _ y _
    have d : Relativized.level.DefinablePred (fun z => A (W z i y)) := by definability
    have lt : pathCount W b (fun y => truthBit (A y)) i y ≤ b*1 :=
      (lb.tot (bit_defined (fun z => A (W z i y)))).bound (fun z _ => by
        dsimp only [truthBit]
        split <;> simp)
    simpa only [mul_one] using lt,
    fun i hi => paths.count_step sh hb lb (bit_defined A) hi⟩

end WordPaths

end PathCount

section PathPermutation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

lemma letter_involution (hn : Exponential (2*l) N) (sh : ShiftFamily l N T) (a : V) (hy : y < N) :
    letter hn T a (letter hn T a y) = y := by
  unfold letter
  by_cases flip : a < 4
  · simp only [ite_eq_left flip]
    apply word_ext hn (flipAt_spec hn _ _).1 hy
    intro i hi
    rw [(flipAt_spec hn _ _).2 i hi,(flipAt_spec hn _ _).2 i hi]
    by_cases eq : i = a <;> simp [eq]
  simp only [ite_eq_right flip]
  by_cases shear : a < 8
  · simp only [ite_eq_left shear]
    have d := shift_block (lane_range (a-4)) (across_range _) (lane_diff _) l (distance (a-4)) N
    have e := sh.shear (a-4) y hy
    exact d.involution hn hy e (sh.shear _ _ e.1)
  simp only [ite_eq_right shear]

lemma letter_reverse (hn : Exponential (2*l) N) (sh : ShiftFamily l N T) (a : V)
    (hx : x < N) (hy : y < N) : letter hn T a x = y ↔ x = letter hn T a y := by
  constructor
  · intro e
    rw [← e,letter_involution hn sh _ hx]
  · intro e
    rw [e,letter_involution hn sh _ hy]

theorem WordPaths.inverse (paths : WordPaths hn L T W) (sh : ShiftFamily l N T)
    (z : V) (hi : i ≤ L) :
    ∀ v < N, ∃ u < N, W z i u = v ∧ ∀ y < N, W z i y = v → y = u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  revert hi
  induction i using Relativized.succ_induction
  · definability
  case zero =>
    intro _ v hv
    refine ⟨v,hv,paths.zero _ _ hv,?_⟩
    intro y hy e
    rwa [paths.zero _ _ hy] at e
  case succ i ih =>
    intro bound v hv
    have lt := succ_le_iff_lt.mp bound
    obtain ⟨u,hu,e,un⟩ := ih lt.le _ (letter_value hn sh hv (slot 4 16 z i)).1
    refine ⟨u,hu,?_,?_⟩
    · rw [paths.step z i lt u hu,letter_reverse hn sh _ (paths.range z i u) hv]
      exact e
    · intro y hy h
      rw [paths.step z i lt y hy,letter_reverse hn sh _ (paths.range z i y) hv] at h
      exact un y hy h

theorem WordPaths.permutation (paths : WordPaths hn L T W) (sh : ShiftFamily l N T)
    (z : V) (hi : i ≤ L) : PermutationGraph N (fun y x => W z i x = y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  refine ⟨by definability,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,e,u⟩ := paths.inverse sh z hi y hy
    exact ⟨x,⟨hx,e⟩,fun v h => u v h.1 h.2⟩
  · exact fun x _ => ⟨_,⟨paths.range z i x,rfl⟩,fun y h => h.2.symm⟩

lemma WordPaths.image (paths : WordPaths hn L T W) (z i : V) (x : V) (A : V → Prop) :
    A (W z i x) ↔ ∃ y < N, A y ∧ W z i x = y := by
  constructor
  · exact fun h => ⟨_,paths.range z i x,h,rfl⟩
  · rintro ⟨_,_,h,rfl⟩
    exact h

end PathPermutation

/-! ## Projections -/

section WalkMixing

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

theorem walk_mixing (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (pw : Pow2 J) (power : Exponential J K) (hk : Brief K) :
    let L := 256*J
    ∃ (b : V) (F : WordField b) (T : V → V → V) (W : V → V → V → V) (d e σ ρ : V),
      Exponential (4*L) b ∧ Brief b ∧ ShiftFamily l N T ∧ WordPaths hn L T W ∧
      (∀ z, PermutationGraph N (fun y x => W z L x = y)) ∧
      0 < d ∧ 0 < e ∧ 0 < σ ∧ 0 < ρ ∧ Brief d ∧ Brief e ∧ Brief σ ∧ Brief ρ ∧
      walkPrecision (2*l) K ≤ e ∧ 2*l*K ≤ ρ ∧
      ∀ c < b, ∀ i < c, ∀ j < c, i ≠ j →
      ∀ A C : V → Prop, Relativized.level.DefinablePred A → Relativized.level.DefinablePred C →
      ∃ r s G,
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (A y)) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (C y)) s ∧
        FamilyTree (fun z y => A (W (F.walkWord i z) L y) ∧ C (W (F.walkWord j z) L y))
          (2*l) N (b*b) σ ρ G ∧
        K*(e*d*b)^2*total (b*b) (fun z => G z (2*l) 0) ≤
          σ*(b*b)*(K*r (2*l) 0*s (2*l) 0+(12+2*L)*(e*d*b)^2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨b,F,T,d,e,σ,ρ,hb,lb,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,go⟩ :=
    curve_mixing hn hl pw power hk
  obtain ⟨W,paths⟩ := prescribed_walks hn sh hb
  have := paths.graph.1
  have := paths.graph.2
  refine ⟨b,F,T,W,d,e,σ,ρ,hb,lb,sh,paths,fun z => paths.permutation sh z le_rfl,
    hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,?_⟩
  intro c hc i hi j hj ne A C dA dC
  exact go c hc i hi j hj ne _ _ A C (fun z y => A (W z (256*J) y))
    (fun z y => C (W z (256*J) y))
    (paths.test sh hb lb dA) (paths.test sh hb lb dC)
    (fun _ hy => paths.count_zero _ _ hy) (fun _ hy => paths.count_zero _ _ hy)
    (by definability) (by definability) (fun _ _ => rfl) (fun _ _ => rfl)

end WalkMixing

section ReduceLetter

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {H M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

lemma reduce_control (hm : Exponential (2*r) M) (le : r ≤ l)
    (ha : a < 2) (hi : i < r) (hc : c < 2) (hd : d < 2) (s y : V) :
    ShiftControl r c d s (a+2*i) (y%M) ↔ ShiftControl l c d s (a+2*i) y := by
  rw [reverse_control ha hi hc hd,reverse_control ha (hi.trans_le le) hc hd]
  have bit : 1-d < 2 := (sub_le_self _ _).trans_lt one_lt_two
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨j,hj,eq,g⟩
    rw [digit_mod_field hm (pack_lt bit hj)] at g
    exact ⟨j,hj.trans_le le,eq,g⟩
  · rintro ⟨j,_,eq,g⟩
    have hj : j < r := (le_self_add.trans_eq eq.symm).trans_lt hi
    exact ⟨j,hj,eq,by rw [digit_mod_field hm (pack_lt bit hj),g]⟩

lemma reduce_mask (hm : Exponential (2*r) M) (le : r ≤ l) (hi : i < 2*r) (a y : V) :
    LetterMask r a (y%M) i ↔ LetterMask l a y i := by
  unfold LetterMask
  split
  · exact Iff.rfl
  split
  · obtain ⟨j,hj,eq|eq⟩ := parity_cases hi
    · rw [eq,← zero_add (2*j)]
      exact reduce_control hm le zero_lt_two hj (lane_range _) (across_range _) _ _
    · rw [eq]
      exact reduce_control hm le one_lt_two hj (lane_range _) (across_range _) _ _
  exact Iff.rfl

theorem reduce_letter (hn : Exponential (2*l) N) (hm : Exponential (2*r) M)
    (big : ShiftFamily l N T) (small : ShiftFamily r M U) (le : r ≤ l)
    (a : V) (hy : y < N) : letter hn T a y % M = letter hm U a (y%M) := by
  have left := letter_value hn big hy a
  have right := letter_value hm small (mod_lt y hm.range_pos) a
  apply word_ext hm (mod_lt _ hm.range_pos) right.1
  intro i hi
  rw [digit_mod_field hm hi,left.2 _ (hi.trans_le (Arithmetic.mul_le_mul_left le)),right.2 _ hi,
    digit_mod_field hm hi,reduce_mask hm le hi]

lemma reduce_twice (hm : Exponential (2*r) M) (hn : Exponential (2*l) N) (le : r ≤ l)
    (x : V) : x%N%M = x%M := by
  apply word_ext hm (mod_lt _ hm.range_pos) (mod_lt _ hm.range_pos)
  intro i hi
  rw [digit_mod_field hm hi,digit_mod_field hn (hi.trans_le (Arithmetic.mul_le_mul_left le)),
    digit_mod_field hm hi]

end ReduceLetter

section ReverseSegment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {H M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

def ReverseSlots (s t z a : V) : Prop :=
  ∀ j < s, slot 4 16 z (s*t+j) = slot 4 16 a (s-(j+1))

instance reverse_slots_defined (s : V) : Relativized.level.DefinableRel₃ (ReverseSlots s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReverseSlots
  definability

lemma reverse_index (hi : i < s) : s-(i+1) < s ∧ s-((s-(i+1))+1) = i ∧
    s-i = (s-(i+1))+1 := by
  have e := sub_add_self_of_le (succ_le_iff_lt.mpr hi)
  have lt : s-(i+1) < s :=
    (lt_add_one _).trans_le ((add_le_add_right le_add_self _).trans_eq e)
  have r : s-i = s-(i+1)+1 := by
    apply add_right_cancel (b := i)
    rw [sub_add_self_of_le hi.le,add_assoc,add_comm 1 i,e]
  rw [← r]
  exact ⟨lt,by
    apply add_right_cancel (b := s-i)
    rw [sub_add_self_of_le (sub_le_self _ _),add_comm,sub_add_self_of_le hi.le],rfl⟩

lemma segment_bound (ht : t < J) (hj : j < s) : s*t+j < s*J := by
  have top : s*(t+1) ≤ s*J := Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr ht)
  rw [mul_add,mul_one] at top
  exact (add_lt_add_right hj _).trans_le top

theorem WordPaths.reverse_segment (paths : WordPaths hn (s*J) T W)
    (part : WordPaths hm s U Y) (big : ShiftFamily l N T) (small : ShiftFamily r M U)
    (le : r ≤ l) (ht : t < J) (hx : x < N) (rev : ReverseSlots s t z a) :
    Y a s (W z (s*(t+1)) x % M) = W z (s*t) x % M := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have := part.graph.1
  have := part.graph.2
  let v := W z (s*(t+1)) x % M
  have hv : v < M := mod_lt _ hm.range_pos
  have walk : ∀ i ≤ s, Y a i v = W z (s*t+(s-i)) x % M := by
    intro i
    induction i using Relativized.succ_induction
    · definability
    case zero =>
      intro _
      rw [part.zero a v hv,sub_zero]
      unfold v
      rw [mul_add,mul_one]
    case succ i ih =>
      intro bound
      have hi := succ_le_iff_lt.mp bound
      obtain ⟨lt,eq,cut⟩ := reverse_index hi
      have e := rev _ lt
      rw [eq] at e
      rw [part.step a i hi v hv,ih hi.le,cut,← add_assoc,
        paths.step z _ (segment_bound ht lt) x hx,e,reduce_letter hn hm big small le _ (paths.range _ _ _),
        letter_involution hm small _ (mod_lt _ hm.range_pos)]
  simpa only [Arithmetic.sub_self,add_zero] using walk s le_rfl

end ReverseSegment

section AppendSegment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {H M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

def Earlier (s t z z' : V) : Prop :=
  ∀ i < s*t, slot 4 16 z i = slot 4 16 z' i

lemma Earlier.shorten (eq : Earlier s t z z') (hi : i ≤ t) :
    Earlier s i z z' := fun j hj => eq j (hj.trans_le (Arithmetic.mul_le_mul_left hi))

lemma Earlier.copy (eq : Earlier s t z z') (hi : i < t) (rev : ReverseSlots s i z a) :
    ReverseSlots s i z' a := by
  intro j hj
  exact (eq _ (segment_bound hi hj)).symm.trans (rev j hj)

theorem append_reverse (hD : Exponential (4*(s*J)) D) (ht : t < J) (z a : V) :
    ∃ z' < D, Earlier s t z z' ∧ ReverseSlots s t z' a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i y => (i < s*t ∧ y = slot 4 16 z i) ∨
    (¬i < s*t ∧ y = slot 4 16 a (s-(i-s*t+1)))
  have d : Relativized.level.DefinableRel P := by unfold P; definability
  have ex (i : V) (_ : i < s*J) : ∃ y < 16, P i y := by
    by_cases e : i < s*t
    · exact ⟨_,slot_lt word_radix z i,.inl ⟨e,rfl⟩⟩
    · exact ⟨_,slot_lt word_radix a _,.inr ⟨e,rfl⟩⟩
  obtain ⟨z',hz',g⟩ := slot_pack word_radix hD ex
  refine ⟨z',hz',?_,?_⟩
  · intro i hi
    have l := hi.trans_le (Arithmetic.mul_le_mul_left ht.le)
    exact ((g i l).resolve_right (fun h => h.1 hi)).2.symm
  · intro j hj
    have e := (g _ (segment_bound ht hj)).resolve_left
      (fun h => (show s*t ≤ s*t+j from le_self_add).not_gt h.1)
    rw [e.2,add_sub_self']

theorem WordPaths.earlier (paths : WordPaths hn (s*J) T W)
    (hx : x < N) (ht : t ≤ J) (eq : Earlier s t z z') :
    W z (s*t) x = W z' (s*t) x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have g : ∀ i ≤ s*t, W z i x = W z' i x := by
    intro i
    induction i using Relativized.succ_induction
    · definability
    case zero => intro _; rw [paths.zero z x hx,paths.zero z' x hx]
    case succ i ih =>
      intro bound
      have hi := succ_le_iff_lt.mp bound
      have top := hi.trans_le (Arithmetic.mul_le_mul_left ht)
      rw [paths.step z _ top x hx,paths.step z' _ top x hx,eq i hi,ih hi.le]
  exact g _ le_rfl

end AppendSegment

section CubeStages

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

noncomputable def stageSize (N u t : V) := dropBits N (2*(u*t))

structure CubeStages (N l u J : V) : Prop where
  power : Exponential (2*l) N
  room : 2+u*J ≤ l

namespace CubeStages

variable (H : CubeStages N l u J)
include H

lemma cut (ht : t ≤ J) : u*t ≤ l :=
  (Arithmetic.mul_le_mul_left ht).trans (le_add_self.trans H.room)

lemma length (ht : t ≤ J) : 2 ≤ l-u*t := by
  have bound : 2+u*t ≤ l := (add_le_add_right (Arithmetic.mul_le_mul_left ht) _).trans H.room
  exact le_of_add_le_add_right (bound.trans_eq (sub_add_self_of_le (H.cut ht)).symm)

theorem size (ht : t ≤ J) : Exponential (2*(l-u*t)) (stageSize N u t) := by
  have fit := H.cut ht
  obtain ⟨x,⟨_,hx⟩,_⟩ := power_initial_segment H.power (Arithmetic.mul_le_mul_left fit)
  obtain ⟨y,⟨_,hy⟩,_⟩ := power_initial_segment H.power
    (Arithmetic.mul_le_mul_left (sub_le_self l (u*t)))
  have e := hx.add_mul hy
  rw [← mul_add,add_comm (u*t),sub_add_self_of_le fit] at e
  unfold stageSize
  rw [drop_eq hx,← e.uniq H.power,div_mul_right _ hx.range_pos]
  exact hy

lemma nested (ht : t < J) : l-u*(t+1) ≤ l-u*t := by
  have a := H.cut ht.le
  have b := H.cut (succ_le_iff_lt.mpr ht)
  have e : l-u*(t+1)+u = l-u*t := by
    apply add_right_cancel (b := u*t)
    rw [sub_add_self_of_le a,add_assoc,add_comm u]
    have eq := sub_add_self_of_le b
    simpa only [mul_add,mul_one] using eq
  exact le_self_add.trans_eq e

theorem ratio (ht : t < J) (hq : Exponential (2*u) q) :
    stageSize N u t = stageSize N u (t+1)*q := by
  have next := (H.size (succ_le_iff_lt.mpr ht)).add_mul hq
  have e : l-u*(t+1)+u = l-u*t := by
    apply add_right_cancel (b := u*t)
    rw [sub_add_self_of_le (H.cut ht.le),add_assoc,add_comm u]
    have eq := sub_add_self_of_le (H.cut (succ_le_iff_lt.mpr ht))
    simpa only [mul_add,mul_one] using eq
  rw [← mul_add,e] at next
  exact (H.size ht.le).uniq next

end CubeStages

lemma initial_size (N u : V) : stageSize N u 0 = N := by
  have h : Exponential (2*(u*0)) 1 := by rw [mul_zero,mul_zero]; exact Exponential.exponential_zero_one
  rw [stageSize,drop_eq h,div_one]

end CubeStages

section Projection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

noncomputable def stageVertex (W : V → V → V → V) (N u s t z x : V) :=
  W z (s*t) x % stageSize N u t

noncomputable def stageLabel (s b α t : V) := slot (4*s+4*s) (b*b) α t

noncomputable def stageWord (F : WordField b) (N u s t α y : V) :=
  F.walkWord (y/stageSize N u (t+1)) (stageLabel s b α t)

def Accepted (F : WordField b) (W : V → V → V → V) (N u s t α x z : V) : Prop :=
  ∀ i < t, ReverseSlots s i z (stageWord F N u s i α (stageVertex W N u s i z x))

def Projection (F : WordField b) (W : V → V → V → V) (N u s D t α x y : V) : Prop :=
  ∃ z < D, Accepted F W N u s t α x z ∧ y = stageVertex W N u s t z x

theorem accepted_defined (F : WordField b) (N u s : V) (dw : Graph₃ W) :
    Relativized.level.DefinableRel₄ (Accepted F W N u s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  have := dw.1
  have := dw.2
  unfold Accepted stageWord stageVertex stageSize stageLabel
  definability

theorem projection_defined (F : WordField b) (N u s D : V) (dw : Graph₃ W) :
    Relativized.level.DefinableRel₄ (Projection F W N u s D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := accepted_defined F N u s dw
  have := dw.1
  have := dw.2
  unfold Projection stageVertex stageSize
  definability

structure Projector (F : WordField b) (N l u J s D : V)
    (T : V → V → V) (W : V → V → V → V) : Prop where
  stages : CubeStages N l u J
  length : Exponential (4*s) b
  space : Exponential (4*(s*J)) D
  shifts : ShiftFamily l N T
  trace : WordPaths stages.power (s*J) T W

theorem build_projector (F : WordField b) (st : CubeStages N l u J)
    (hb : Exponential (4*s) b) (hD : Exponential (4*(s*J)) D) :
    ∃ T W, Projector F N l u J s D T W := by
  obtain ⟨T,sh⟩ := shift_family st.power
  obtain ⟨W,paths⟩ := prescribed_walks st.power sh hD
  exact ⟨T,W,st,hb,hD,sh,paths⟩

end Projection

section ProjectionAppend

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

theorem stage_range (ht : t ≤ J) (x z : V) :
    stageVertex W N u s t z x < stageSize N u t :=
  mod_lt _ (R.stages.size ht).range_pos

theorem visible (ht : t ≤ J) (g : Projection F W N u s D t α x y) :
    y < stageSize N u t := by
  obtain ⟨z,_,_,rfl⟩ := g
  exact R.stage_range ht _ z

lemma stage_agree (ht : t ≤ J) (hx : x < N) (eq : Earlier s t z z') :
    stageVertex W N u s t z x = stageVertex W N u s t z' x := by
  unfold stageVertex
  rw [R.trace.earlier hx ht eq]

lemma accepted_agree (ht : t ≤ J) (hx : x < N) (eq : Earlier s t z z')
    (g : Accepted F W N u s t α x z) : Accepted F W N u s t α x z' := by
  intro i hi
  rw [← R.stage_agree (hi.le.trans ht) hx (eq.shorten hi.le)]
  exact eq.copy hi (g i hi)

theorem extend (ht : t < J) (hx : x < N) (g : Projection F W N u s D t α x y) :
    ∃ z < D, Accepted F W N u s (t+1) α x z ∧ y = stageVertex W N u s t z x := by
  obtain ⟨z,_,run,rfl⟩ := g
  obtain ⟨v,hv,eq,rev⟩ := append_reverse R.space ht z
    (stageWord F N u s t α (stageVertex W N u s t z x))
  have id := R.stage_agree ht.le hx eq
  refine ⟨v,hv,?_,id⟩
  intro i hi
  rcases eq_or_lt_of_le (lt_succ_iff_le.mp hi) with e|l'
  · subst i
    rw [← id]
    exact rev
  · exact R.accepted_agree ht.le hx eq run i l'

theorem label_space : Exponential ((4*s+4*s)*J) (D*D) := by
  rw [add_mul,mul_assoc]
  exact R.space.add_mul R.space

theorem label_extend (ht : t < J) (α : V) (ha : a < b*b) :
    ∃ β < D*D, stageLabel s b β t = a ∧ ∀ i < t, stageLabel s b β i = stageLabel s b α i :=
  slot_replace (R.length.add_mul R.length) R.label_space ht ha α

theorem identity (hx : x < N) (α y : V) : Projection F W N u s D 0 α x y ↔ y = x := by
  have e (z : V) : stageVertex W N u s 0 z x = x := by
    rw [stageVertex,initial_size,mul_zero,R.trace.zero _ _ hx,mod_eq_self_of_lt hx]
  constructor
  · rintro ⟨z,_,_,rfl⟩
    exact e z
  · rintro rfl
    exact ⟨0,R.space.range_pos,fun i hi => ((Arithmetic.zero_le i).not_gt hi).elim,(e 0).symm⟩

end Projector

lemma label_agree (F : WordField b) (W : V → V → V → V) (N u D x y : V)
    (eq : ∀ i < t, stageLabel s b β i = stageLabel s b α i) :
    Projection F W N u s D t β x y ↔ Projection F W N u s D t α x y := by
  unfold Projection Accepted stageWord
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [eq i hi]

end ProjectionAppend

section ProjectionStep

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

def OneBlock (F : WordField b) (Y : V → V → V → V) (M s a x y : V) : Prop :=
  y < M ∧ Y (F.walkWord (x/M) a) s y = x%M

lemma one_block_defined (F : WordField b) (d : Graph₃ Y) (M s : V) :
    Relativized.level.DefinableRel₃ (OneBlock F Y M s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := d.1
  have := d.2
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  unfold OneBlock
  definability

theorem WordPaths.one_block (paths : WordPaths hm s U Y) (sh : ShiftFamily r M U)
    (F : WordField b) (a x : V) : ∃! y, OneBlock F Y M s a x y :=
  (paths.permutation sh (F.walkWord (x/M) a) le_rfl).forward _ (mod_lt x hm.range_pos)

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

lemma last_block (ht : t < J) (hx : x < N)
    (sh : ShiftFamily (l-u*(t+1)) (stageSize N u (t+1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y)
    (g : Accepted F W N u s (t+1) α x z) :
    OneBlock F Y (stageSize N u (t+1)) s (stageLabel s b α t)
      (stageVertex W N u s t z x) (stageVertex W N u s (t+1) z x) := by
  have step := R.trace.reverse_segment paths R.shifts sh (sub_le_self _ _) ht hx (g t (lt_add_one t))
  refine ⟨R.stage_range (succ_le_iff_lt.mpr ht) x z,?_⟩
  have eq := reduce_twice (R.stages.size (succ_le_iff_lt.mpr ht)) (R.stages.size ht.le)
    (R.stages.nested ht) (W z (s*t) x)
  exact step.trans eq.symm

theorem step (ht : t < J) (hx : x < N)
    (sh : ShiftFamily (l-u*(t+1)) (stageSize N u (t+1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y) (α y : V) :
    Projection F W N u s D (t+1) α x y ↔
      ∃ v < stageSize N u t, Projection F W N u s D t α x v ∧
        OneBlock F Y (stageSize N u (t+1)) s (stageLabel s b α t) v y := by
  constructor
  · rintro ⟨z,hz,g,rfl⟩
    refine ⟨_,R.stage_range ht.le x z,⟨z,hz,?_,rfl⟩,R.last_block ht hx sh paths g⟩
    exact fun i hi => g i (hi.trans (lt_add_one _))
  · rintro ⟨v,_,old,last⟩
    obtain ⟨z,hz,g,rfl⟩ := R.extend ht hx old
    exact ⟨z,hz,g,(paths.one_block sh F _ _).unique last (R.last_block ht hx sh paths g)⟩

theorem append_label (ht : t < J) (α : V) (ha : a < b*b)
    (sh : ShiftFamily (l-u*(t+1)) (stageSize N u (t+1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y) :
    ∃ β < D*D, ∀ x < N, ∀ y,
      Projection F W N u s D (t+1) β x y ↔
        ∃ v < stageSize N u t, Projection F W N u s D t α x v ∧
          OneBlock F Y (stageSize N u (t+1)) s a v y := by
  obtain ⟨β,hβ,last,eq⟩ := R.label_extend ht α ha
  refine ⟨β,hβ,?_⟩
  intro x hx y
  rw [R.step ht hx sh paths,last]
  apply exists_congr
  intro v
  exact and_congr_right (fun _ => and_congr (label_agree F W N u D x v eq) Iff.rfl)

end Projector

end ProjectionStep

section ProjectionTotal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

theorem total (α : V) (hx : x < N) (ht : t ≤ J) :
    ∃! y, Projection F W N u s D t α x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := projection_defined F N u s D R.trace.graph
  have all : ∀ i ≤ J, ∃ y < stageSize N u i, Projection F W N u s D i α x y ∧
      ∀ v < stageSize N u i, Projection F W N u s D i α x v → v = y := by
    intro i
    induction i using Relativized.succ_induction
    · unfold stageSize
      definability
    case zero =>
      intro _
      exact ⟨x,by rwa [initial_size],(R.identity hx α x).mpr rfl,
        fun v _ => (R.identity hx α v).mp⟩
    case succ i ih =>
      intro top
      have hi := succ_le_iff_lt.mp top
      obtain ⟨v,hv,gv,uv⟩ := ih hi.le
      obtain ⟨U,sh⟩ := shift_family (R.stages.size top)
      obtain ⟨Y,paths⟩ := prescribed_walks (R.stages.size top) sh R.length
      obtain ⟨y,gy,uy⟩ := paths.one_block sh F (stageLabel s b α i) v
      refine ⟨y,gy.1,(R.step hi hx sh paths α y).mpr ⟨v,hv,gv,gy⟩,?_⟩
      intro a _ ga
      obtain ⟨w,hw,gw,e⟩ := (R.step hi hx sh paths α a).mp ga
      rw [uv w hw gw] at e
      exact uy a e
  obtain ⟨y,_,g,e⟩ := all t ht
  exact ⟨y,g,fun v h => e v (R.visible ht h) h⟩

end Projector

theorem shrinking_projections (F : WordField b) (hn : Exponential (2*l) N)
    (fit : 2+u*J ≤ l) (hb : Exponential (4*s) b) (hD : Exponential (4*(s*J)) D) :
    ∃ T W, Projector F N l u J s D T W ∧
      Relativized.level.DefinableRel₄ (Projection F W N u s D) ∧
      (∀ α, ∀ x < N, ∀ t ≤ J, ∃! y, Projection F W N u s D t α x y) ∧
      (∀ α, ∀ x < N, ∀ y, Projection F W N u s D 0 α x y ↔ y = x) ∧
      (∀ t < J, ∀ α, ∀ x < N, ∀ y, Projection F W N u s D (t+1) α x y →
        y < stageSize N u (t+1)) := by
  obtain ⟨T,W,R⟩ := build_projector F (show CubeStages N l u J from ⟨hn,fit⟩) hb hD
  exact ⟨T,W,R,projection_defined F N u s D R.trace.graph,fun α _ hx _ ht => R.total α hx ht,
    fun α _ hx y => R.identity hx α y,fun _ ht _ _ _ _ => R.visible (succ_le_iff_lt.mpr ht)⟩

end ProjectionTotal

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
