import BoundedPrimes.Relativized.Restrictions
import BoundedPrimes.Relativized.MatrixRows
import BoundedPrimes.Relativized.PackSum

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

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

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
