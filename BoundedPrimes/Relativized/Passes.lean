import BoundedPrimes.Relativized.Predictors

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section FirstPredictor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {s R T : V → V → V} {P A : V → Prop}
variable {X n w t e S N M E D W : V} {a : ℕ}

/-- The leaves and averaging inequalities of (9), with denominator D
and tolerance 1/W. Unused low bits are propagated to both children. -/
structure Estimates (A : V → Prop) (n N D W : V) (r : V → V → V) : Prop where
  bounded : Bounded₂ r
  formula : Relativized.level.DefinableFunction₂ r
  range : ∀ j ≤ n, ∀ y < N, r j y ≤ D
  leaves : ∀ y < N, r 0 y = D * truthBit (A y)
  step : ∀ j < n, ∀ y < N, ∀ l < N, ∀ h < N, Force n j y l False → Force n j y h True →
    ¬ Apart (2*D) (2*(W*r (j+1) y)) (W*r j l + W*r j h)

def Roots (T : V → V → V) (N j y : V) := T (j*N+y) 1

theorem roots_defined [Bounded₂ T] [Relativized.level.DefinableFunction₂ T] (N : V) :
    Graph₂ (Roots T N) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Roots
  definability

theorem HybridTrees.estimates [Bounded₂ R] [Relativized.level.DefinableFunction₂ R]
    [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A]
    (trees : HybridTrees s P A n w N M S T)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (d : Design n w t e s) (ht : Exponential t S) (hn : Exponential n N)
    (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n*E) D)
    (le : M ≤ S) (short : S ≤ (log X)^a) (scale : W ≤ X)
    (rank : ∀ m < M, MaskRank w m (R m))
    (hard : ¬ Predictable (PredictL s R A n w N M e E) (PredictR s R A n w N M e E)
      P (predictorSize n N D) M W 2) :
    Estimates A n N S W (Roots T N) := by
  have := d.bounded
  have := d.formula
  have := trees.bounded
  have := trees.formula
  have defn := roots_defined (T := T) N
  refine ⟨defn.1, defn.2, ?_, ?_, ?_⟩
  · intro j hj y hy
    exact (trees.nodes j hj y hy).1 1 zero_lt_one
      (lt_of_lt_of_le one_lt_two (le_mul_self_of_pos_right ht.range_pos))
  · intro y hy
    simpa only [Roots, zero_mul, zero_add] using trees.start hn hy
  intro j hj y hy l hl h hh f₀ f₁ gap
  have bad := trees.failure d room big ht hm le short scale hj hy hl hh gap
  exact hard (bad.sample.predict room (le.trans short) d hj ht hm he hd rank hl hh f₀ f₁)

lemma first_table_power {L k Q : V} {p : ℕ} (room : CountRoom X a)
    (sizes : FirstSizes X L n w k Q e p) (hn : 1 ≤ n) :
    ∃ E D, Exponential e E ∧ Exponential (n*E) D ∧ D ≤ X := by
  obtain ⟨E, he, cube⟩ := sizes.table
  have one : 1 ≤ n*E := pos_iff_one_le.mp (mul_pos (pos_iff_one_le.mpr hn) he.range_pos)
  have size := Arithmetic.sq_le_sq.mp (cube_lengths one cube).2
  obtain ⟨b, lb, hex, _⟩ := log_pos room.pos
  obtain ⟨D, ⟨lt, hd⟩, _⟩ := power_initial_segment hex size
  exact ⟨E, D, he, hd, lt.trans lb⟩

lemma predictor_size (hn : Exponential n N) (ln : N ≤ X) (ld : D ≤ X) :
    predictorSize n N D ≤ X^4 := by
  have mul {b c a d : V} (l : b ≤ a) (r : c ≤ d) : b*c ≤ a*d :=
    (Arithmetic.mul_le_mul_right l).trans (Arithmetic.mul_le_mul_left r)
  calc
    _ ≤ X*(X*(X*X)) := mul ln (mul ln (mul (hn.lt.le.trans ln) ld))
    _ = _ := by rw [pow_succ, pow_succ, sq]; ac_rfl

/-- All descriptions are below X^4. The design, ranks, test pair and budget
are chosen independently of P and the precision. -/
theorem first_predictor_pass (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X)
    (A : V → Prop) [Relativized.level.DefinablePred A] :
    ∃ N M S C, Exponential n N ∧ Exponential w M ∧ 0 < S ∧
      S ≤ (log X)^(2*firstScale K) ∧ C ≤ X^4 ∧
      ∃ G H : V → V → Prop, Relativized.level.DefinableRel G ∧ Relativized.level.DefinableRel H ∧
        ∀ P : V → Prop, Relativized.level.DefinablePred P →
          ∃ r, ∀ W ≤ X, ¬ Predictable G H P C M W 2 → Estimates A n N S W r := by
  obtain ⟨B, z, S, N, h⟩ := initial_pass K big base wide hn size
  obtain ⟨M, le, hm⟩ := h.masks
  obtain ⟨E, D, he, hd, ld⟩ :=
    first_table_power h.room (first_design K big base wide hn size).2 hn
  obtain ⟨R, _, _, rank⟩ := mask_ranks h.room h.width M
  have := h.design.bounded
  have := h.design.formula
  let s := wordSets (firstBits K : V) (firstAlphabet K : V) w B z
  let e := ceilingLog (log X)/4
  refine ⟨N, M, S, predictorSize n N D, h.output, hm, h.seed.range_pos, h.short,
    predictor_size h.output h.output_le ld,
    PredictL s R A n w N M e E, PredictR s R A n w N M e E, inferInstance, inferInstance, ?_⟩
  intro P dp
  obtain ⟨T, trees⟩ := hybrid_trees (s := s) (P := P) (A := A) (n := n) (N := N)
    h.room h.seed h.short M
  exact ⟨Roots T N, fun _ scale => trees.estimates h.room (first_extra_cutoff K big)
    h.design h.seed h.output hm he hd le h.short scale rank⟩

end FirstPredictor

section ErrorBudget

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {D S M t w W η : V} {p q r f g m : V → V}

lemma times_average (h : AverageTree S η p) (L : V) :
    AverageTree S (L*η) (fun z => L*p z) := by
  constructor
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := L) (h.1 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using le
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := L) (h.2 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using le

theorem doubled_gap {x y : V} (budget : t*(2*((2*W)*η)) ≤ D)
    (gap : y + 2*D < x) :
    2*y + 2*(D + t*(2*((2*W)*η))) < 2*x := by
  rw [← mul_add]
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  apply lt_of_le_of_lt _ gap
  rw [two_mul D]
  exact add_le_add_right (add_le_add_right budget _) _

theorem approximate_root (budget : t*(2*((2*W)*η)) ≤ D)
    (gap : Apart (2*D) (2*(W*p 1)) (W*q 1 + W*r 1)) :
    Apart (2*(D + t*(2*((2*W)*η)))) (2*((2*W)*p 1)) ((2*W)*q 1 + (2*W)*r 1) := by
  rcases gap with h | h
  · exact Or.inl (by simpa only [mul_add, mul_assoc] using doubled_gap budget h)
  · exact Or.inr (by simpa only [mul_add, mul_assoc] using doubled_gap budget h)

def HalfGap (t S M : V) (m f g : V → V) (W : V) : Prop :=
  ∃ x < S, ∃ u v,
    Sums M (fun i => f (xorWord t S x (m i))) u ∧
    Sums M (fun i => g (xorWord t S x (m i))) v ∧ W*v + M < W*u

theorem cancel_approximate (ht : Exponential t S) (pd : 0 < D)
    (pf : ∀ i < S, p (S+i) = (2*D) * (W * f i))
    (qg : ∀ i < S, q (S+i) = (2*D) * (W * g i))
    (count : ∀ y < S, (∃ u, Sums M (fun j => f (xorWord t S y (m j))) u) ∧
                     (∃ v, Sums M (fun j => g (xorWord t S y (m j))) v))
    (gap : LeafGap t S M (2*D) m p q) : HalfGap t S M m f g W := by
  obtain ⟨y, hy, x, z, hx, hz, lt⟩ := gap
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := count y hy
  have e : x = (2*D) * (W*u) :=
    (hx.congr (g := fun j => (2*D) * (W * f (xorWord t S y (m j))))
      (fun j _ => pf _ (xor_bits ht hy (m j)).1)).unique ((hu.scale W).scale (2*D))
  have e' : z = (2*D) * (W*v) :=
    (hz.congr (g := fun j => (2*D) * (W * g (xorWord t S y (m j))))
      (fun j _ => qg _ (xor_bits ht hy (m j)).1)).unique ((hv.scale W).scale (2*D))
  refine ⟨y, hy, u, v, hu, hv, (mul_lt_mul_iff_right₀ (mul_pos zero_lt_two pd)).mp ?_⟩
  rw [e, e', mul_comm M (2*D)] at lt
  rwa [mul_add]

end ErrorBudget

section ApproxSample

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a c : ℕ} {X D S M t w W η : V} {p q r : V → V} {F G H : V → Prop}

structure SeedRow (S D η : V) (F : V → Prop) (p : V → V) : Prop where
  bound : ∀ z, 0 < z → z < 2*S → p z ≤ D
  leaf : ∀ i < S, p (S+i) = D * truthBit (F i)
  tree : AverageTree S η p

theorem approximate_local [Bounded₁ p] [Relativized.level.DefinableFunction₁ p]
    [Bounded₁ q] [Relativized.level.DefinableFunction₁ q] [Bounded₁ r] [Relativized.level.DefinableFunction₁ r]
    [Relativized.level.DefinablePred F] [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H]
    (m : V → V) [Bounded₁ m] [Relativized.level.DefinableFunction₁ m]
    (ht : Exponential t S) (hm : Exponential w M) (pd : 0 < D)
    (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (short : M ≤ (log X)^a) (space : 2*((2*W)*D) < X^(c+1))
    (budget : t*(2*((2*W)*η)) ≤ D)
    (hp : SeedRow S D η F p) (hq : SeedRow S D η G q) (hr : SeedRow S D η H r)
    (gap : Apart (2*D) (2*(W*p 1)) (W*q 1 + W*r 1)) :
    HalfGap t S M m (twiceBit F) (pairBit G H) W ∨
    HalfGap t S M m (pairBit G H) (twiceBit F) W := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : Graph₁ (fun z => (2*W)*p z) := by definability
  have dq : Graph₁ (fun z => (2*W)*q z) := by definability
  have dr : Graph₁ (fun z => (2*W)*r z) := by definability
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  have := dr.1
  have := dr.2
  have f (i : V) (hi : i < S) : 2*((2*W)*p (S+i)) = (2*D) * (W * twiceBit F i) := by
    rw [hp.leaf i hi, twiceBit]
    ac_rfl
  have g (i : V) (hi : i < S) :
      (2*W)*q (S+i) + (2*W)*r (S+i) = (2*D) * (W * pairBit G H i) := by
    rw [hq.leaf i hi, hr.leaf i hi, pairBit, ← mul_add, ← mul_add]
    ac_rfl
  have sums (y : V) (_ : y < S) :
      (∃ u, Sums M (fun j => twiceBit F (xorWord t S y (m j))) u) ∧
      (∃ v, Sums M (fun j => pairBit G H (xorWord t S y (m j))) v) := by
    obtain ⟨_, sf⟩ := masked_count m room short t S y F
    obtain ⟨_, sg⟩ := masked_count m room short t S y G
    obtain ⟨_, sh⟩ := masked_count m room short t S y H
    exact ⟨⟨_, sf.scale 2⟩, ⟨_, sg.add sh⟩⟩
  have res := xor_discrepancy m ht room.pos big short hm.range_pos space
    (fun z hz lz => ⟨Arithmetic.mul_le_mul_left (hp.bound z hz lz),
      Arithmetic.mul_le_mul_left (hq.bound z hz lz), Arithmetic.mul_le_mul_left (hr.bound z hz lz)⟩)
    (times_average hp.tree (2*W)) (times_average hq.tree (2*W)) (times_average hr.tree (2*W))
    (approximate_root budget gap)
  rcases res with pos | neg
  · exact Or.inl (cancel_approximate ht pd f g sums pos)
  · exact Or.inr (cancel_approximate ht pd g f (fun y hy => (sums y hy).symm) neg)

variable {s : V → V → V} {P A : V → Prop} {n N j y l h e : V}

theorem approximate_sample [Bounded₁ p] [Relativized.level.DefinableFunction₁ p]
    [Bounded₁ q] [Relativized.level.DefinableFunction₁ q] [Bounded₁ r] [Relativized.level.DefinableFunction₁ r]
    [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A]
    (d : Design n w t e s) (hj : j < n)
    (ht : Exponential t S) (hm : Exponential w M) (pd : 0 < D)
    (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (short : M ≤ (log X)^a) (space : 2*((2*W)*D) < X^(c+1))
    (budget : t*(2*((2*W)*η)) ≤ D)
    (hp : SeedRow S D η (SeedTest s P A n w N M (j+1) y) p)
    (hq : SeedRow S D η (SeedTest s P A n w N M j l) q)
    (hr : SeedRow S D η (SeedTest s P A n w N M j h) r)
    (gap : Apart (2*D) (2*(W*p 1)) (W*q 1 + W*r 1)) :
    BadSlice s P A n w t N M S W 1 j y l h := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := d.bounded
  have := d.formula
  have ds : Graph₁ (fun i => s j i) := by definability
  have := ds.1
  have := ds.2
  let m := interleave ht w (s j)
  have slice (x : V) (hx : x < S) :
      Slice s w t S M j x (fun i => xorWord t S x (m i)) := by
    have df : Graph₁ (fun i => xorWord t S x (m i)) := by
      unfold xorWord
      definability
    have bij := subcube_bijection ht hm (d.positions j hj) hx
    exact ⟨df.1, df.2, bij.1, bij.2⟩
  have bad := approximate_local m ht hm pd room big short space budget hp hq hr gap
  rcases bad with ⟨x, hx, u, v, hu, hv, lt⟩ | ⟨x, hx, v, u, hv, hu, lt⟩
  · exact ⟨x, hx, _, slice x hx, u, v, hu, hv, Or.inl (by rwa [one_mul])⟩
  · exact ⟨x, hx, _, slice x hx, u, v, hu, hv, Or.inr (by rwa [one_mul])⟩

end ApproxSample

section SeedOracle

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {s T : V → V → V} {P A : V → Prop} {n N w M S D η : V}

/-- One instance is needed for the entire parameterized test family. -/
def SeedOracle (S D η L : V) : Prop :=
  ∀ F : V → V → Prop, Relativized.level.DefinableRel F →
    ∃ T : V → V → V, Bounded₂ T ∧ Relativized.level.DefinableFunction₂ T ∧
      ∀ i < L, SeedRow S D η (F i) (T i)

structure ApproxRows (s : V → V → V) (P A : V → Prop) (n w N M S D η : V)
    (T : V → V → V) : Prop where
  bounded : Bounded₂ T
  formula : Relativized.level.DefinableFunction₂ T
  nodes : ∀ j ≤ n, ∀ y < N, SeedRow S D η (SeedTest s P A n w N M j y) (T (j*N+y))
  start : ∀ y < N, T y 1 = D * truthBit (A y)

noncomputable def repaired (T : V → V → V) (A : V → Prop) (N D i z : V) : V :=
  if i < N then D * truthBit (A i) else T i z

theorem repaired_defined [Bounded₂ T] [Relativized.level.DefinableFunction₂ T]
    [Relativized.level.DefinablePred A] (N D : V) : Graph₂ (repaired T A N D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (fun i z => D + T i z) := by definability
  obtain ⟨b, hb⟩ := d.1
  have df : Relativized.level.DefinableRel₃ (fun v i z => (i < N ∧
      ((A i ∧ v = D) ∨ (¬A i ∧ v = 0))) ∨ (¬i < N ∧ v = T i z)) := by
    definability
  refine ⟨⟨b, fun v => le_trans ?_ (hb v)⟩, df.of_iff ?_⟩
  · unfold repaired
    split
    · by_cases hit : A (v 0)
      · simpa only [truthBit, hit, ↓reduceIte, mul_one] using
          (show D ≤ D + T (v 0) (v 1) from le_self_add)
      · simp [truthBit, hit]
    · exact le_add_self
  · intro v
    by_cases h : v 1 < N <;> by_cases hit : A (v 1) <;> simp [repaired, truthBit, h, hit]

theorem SeedOracle.hybrids [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A]
    (oracle : SeedOracle S D η ((n+1)*N)) (hn : Exponential n N) (w M : V) :
    ∃ T, ApproxRows s P A n w N M S D η T := by
  obtain ⟨T, _, _, rows⟩ := oracle (SeedFamily s P A n w N M) inferInstance
  have defn := repaired_defined (T := T) (A := A) N D
  refine ⟨_, defn.1, defn.2, ?_, fun y hy => by simp [repaired, hy]⟩
  intro j hj y hy
  by_cases z : j = 0
  · subst j
    have eq : repaired T A N D (0*N+y) = fun _ => D * truthBit (A y) := by
      funext i
      simp [repaired, hy]
    rw [eq]
    constructor
    · intro _ _ _
      by_cases hit : A y <;> simp [truthBit, hit]
    · intro i _
      rw [seed_test_zero hn hy]
    · constructor <;> intro i _ _ <;> simp [two_mul]
  · have l : ¬ j*N+y < N := not_lt.mpr
      (le_trans (le_mul_self_of_pos_left (pos_iff_ne_zero.mpr z)) le_self_add)
    have eq : repaired T A N D (j*N+y) = T (j*N+y) := by
      funext i
      simp [repaired, l]
    rw [eq]
    have lt : j*N+y < (n+1)*N := by
      simpa only [add_comm, mul_comm] using pack_lt hy (le_iff_lt_succ.mp hj)
    have row := rows _ lt
    unfold SeedFamily at row
    rwa [div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy] at row

end SeedOracle

section SecondPredictor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a c : ℕ} {X n N w M t S e E B D W η : V}
variable {s T R : V → V → V} {P A : V → Prop}

theorem ApproxRows.estimates [Bounded₂ R] [Relativized.level.DefinableFunction₂ R]
    [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A]
    (rows : ApproxRows s P A n w N M S D η T)
    (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (d : Design n w t e s) (ht : Exponential t S) (hm : Exponential w M)
    (he : Exponential e E) (hb : Exponential (n*E) B)
    (short : M ≤ (log X)^a) (space : 2*((2*W)*D) < X^(c+1))
    (pd : 0 < D) (budget : t*(2*((2*W)*η)) ≤ D)
    (rank : ∀ m < M, MaskRank w m (R m))
    (hard : ¬ Predictable (PredictL s R A n w N M e E) (PredictR s R A n w N M e E)
      P (predictorSize n N B) M W 1) :
    Estimates A n N D W (Roots T N) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := rows.bounded
  have := rows.formula
  have defn := roots_defined (T := T) N
  refine ⟨defn.1, defn.2, ?_, ?_, ?_⟩
  · intro j hj y hy
    exact (rows.nodes j hj y hy).bound 1 zero_lt_one
      (lt_of_lt_of_le one_lt_two (le_mul_self_of_pos_right ht.range_pos))
  · intro y hy
    simpa only [Roots, zero_mul, zero_add] using rows.start y hy
  intro j hj y hy l hl h hh f₀ f₁ gap
  have df (i : V) : Graph₁ (fun z => T i z) := by definability
  have := (df ((j+1)*N+y)).1
  have := (df ((j+1)*N+y)).2
  have := (df (j*N+l)).1
  have := (df (j*N+l)).2
  have := (df (j*N+h)).1
  have := (df (j*N+h)).2
  have bad := approximate_sample d hj ht hm pd room big short space budget
    (rows.nodes _ (succ_le_iff_lt.mpr hj) _ hy) (rows.nodes _ hj.le _ hl)
    (rows.nodes _ hj.le _ hh) gap
  exact hard (bad.predict room short d hj ht hm he hb rank hl hh f₀ f₁)

/-- The predictor pair does not depend on the seed estimator. -/
theorem second_predictor_pass (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (d : Design n w t e s) (ht : Exponential t S) (hn : Exponential n N)
    (hm : Exponential w M) (he : Exponential e E) (hb : Exponential (n*E) B)
    (short : M ≤ (log X)^a) (A : V → Prop) [Relativized.level.DefinablePred A] :
    ∃ G H : V → V → Prop, Relativized.level.DefinableRel G ∧ Relativized.level.DefinableRel H ∧
      ∀ P : V → Prop, Relativized.level.DefinablePred P → ∀ D η, 0 < D → SeedOracle S D η ((n+1)*N) →
        ∃ r, ∀ W, 2*((2*W)*D) < X^(c+1) → t*(2*((2*W)*η)) ≤ D →
          ¬ Predictable G H P (predictorSize n N B) M W 1 → Estimates A n N D W r := by
  obtain ⟨R, _, _, rank⟩ := mask_ranks room (hm.lt.le.trans short) M
  have := d.bounded
  have := d.formula
  refine ⟨PredictL s R A n w N M e E, PredictR s R A n w N M e E,
    inferInstance, inferInstance, ?_⟩
  intro P dp D η pd oracle
  obtain ⟨T, rows⟩ := oracle.hybrids (s := s) (P := P) (A := A) hn w M
  exact ⟨Roots T N, fun _ space budget => rows.estimates room big d ht hm he hb
    short space pd budget rank⟩

end SecondPredictor

section SingleDecoder

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {Test : V → V → V → V → Prop} {One : V → Prop}
variable {B b C K U d p h i l : V}

def ReadOne (Test : V → V → V → V → Prop) (One : V → Prop) (U p h i : V) : Prop :=
  ∃ q < U, Test p h i q ∧ (∀ r < U, Test p h i r → r = q) ∧ One q

def ReadCode (Test : V → V → V → V → Prop) (One : V → Prop) (C K U d i : V) : Prop :=
  d < C*K ∧ ReadOne Test One U (d%C) (d/C) i

def SingleDecoder (Test : V → V → V → V → Prop) (One : V → Prop)
    (B b C K U y d i : V) : Prop :=
  y < B ∧ ∀ l < b, digit l y = 1 ↔ ReadCode Test One C K U d (i*b+l)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme] in
lemma read_one_iff {q : V} (hq : q < U) (hit : Test p h i q)
    (uniq : ∀ r < U, Test p h i r → r = q) (One : V → Prop) :
    ReadOne Test One U p h i ↔ One q := by
  constructor
  · rintro ⟨r, hr, h', _, bit⟩
    rwa [uniq _ hr h'] at bit
  · exact fun bit => ⟨q, hq, hit, uniq, bit⟩

lemma read_code_iff (hp : p < C) (hh : h < K)
    (Test : V → V → V → V → Prop) (One : V → Prop) (U i : V) :
    ReadCode Test One C K U (h*C+p) i ↔ ReadOne Test One U p h i := by
  simp only [ReadCode, join_lt hp hh, mod_mul_add_of_lt _ _ hp, div_mul_add _ _ hp, true_and]

variable [Relativized.level.DefinableRel₄ Test] [Relativized.level.DefinablePred One]

instance read_one_defined (U : V) : Relativized.level.DefinableRel₃ (ReadOne Test One U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReadOne
  definability

instance read_code_defined (C K U : V) : Relativized.level.DefinableRel (ReadCode Test One C K U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReadCode
  definability

instance single_decoder_defined (B b C K U : V) :
    Relativized.level.DefinableRel₃ (SingleDecoder Test One B b C K U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SingleDecoder
  definability

theorem single_decoder_total (hb : Exponential b B) (C K U d i : V) :
    ∃! y, SingleDecoder Test One B b C K U y d i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun l => ReadCode Test One C K U d (i*b+l)
  have f : Relativized.level.DefinablePred F := by unfold F; definability
  exact bit_comprehension (P := F) hb

theorem single_decoder_graph (hb : Exponential b B) (C K U : V) :
    DecoderGraph (SingleDecoder Test One B b C K U) B b := by
  intro d _ i _
  obtain ⟨y, hy, un⟩ := single_decoder_total (Test := Test) (One := One) hb C K U d i
  exact ⟨y, hy.1, hy, fun z _ => un z⟩

instance edit_gap_defined {F : V → V → V → Prop} [Relativized.level.DefinableRel₃ F] (B b : V) :
    Relativized.level.DefinableRel₃ (Gap F B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Gap
  definability

instance edit_first_defined {F : V → V → V → Prop} [Relativized.level.DefinableRel₃ F] (B b : V) :
    Relativized.level.DefinableRel₃ (FirstGap F B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold FirstGap
  definability

instance edited_defined {F : V → V → V → Prop} [Relativized.level.DefinableRel₃ F] (B b : V) :
    Relativized.level.DefinableRel (Message F B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Message
  definability

end SingleDecoder

section Reconstruction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {Test : V → V → V → V → Prop} {One : V → Prop} {Y : V → V → Prop}
variable {X B b C K U p : V} {a : ℕ}

def WordTable (Y : V → V → Prop) (B b : V) : Prop :=
  ∀ i ≤ b, ∃ y < B, Y y i ∧ ∀ z, Y z i → z = y

/-- R is the sample space for the random pair of vectors. Key adds the
correct anchor value. The candidate search and One have already been fixed.
The per-location bound d suffices, even for dependent failures. -/
def LocalRecovery (Test : V → V → V → V → Prop) (One : V → Prop)
    (Y : V → V → Prop) (X b K U p : V) (a : ℕ) : Prop :=
  ∃ R d, R ≤ (log X)^a ∧ (b+1)*b*d < R ∧
    ∃ (key : V → V) (bad : V → V → Prop),
      (∀ j < R, key j < K) ∧ Relativized.level.DefinableRel bad ∧
      (∀ i < (b+1)*b, ∃ v ≤ d, CountOf R (bad i) v) ∧
      ∀ j < R, ∀ i ≤ b, ∀ l < b, ¬bad (i*b+l) j →
        ∃ q < U, Test p (key j) (i*b+l) q ∧
          (∀ r < U, Test p (key j) (i*b+l) r → r = q) ∧
          ∀ y, Y y i → (One q ↔ digit l y = 1)

/-- The correct key is used only to exhibit a code. The decoder never
has to determine whether the supplied key is correct. -/
theorem LocalRecovery.shared (loc : LocalRecovery Test One Y X b K U p a)
    (room : CountRoom X a) (short : (b+1)*b ≤ (log X)^a) :
    ∃ h < K, ∀ i ≤ b, ∀ y, Y y i → ∀ l < b,
      (digit l y = 1 ↔ ReadOne Test One U p h (i*b+l)) := by
  obtain ⟨R, d, small, low, key, bad, bound, _, errors, ok⟩ := loc
  obtain ⟨j, hj, good⟩ := avoid_cover room short small errors low
  refine ⟨key j, bound j hj, ?_⟩
  intro i hi y hy l hl
  have lt : i*b+l < (b+1)*b := by
    rw [mul_comm (b+1)]
    exact join_lt hl (le_iff_lt_succ.mp hi)
  obtain ⟨q, hq, hit, un, same⟩ := ok j hj i hi l hl (good _ lt)
  exact ((read_one_iff hq hit un One).trans (same y hy)).symm

theorem LocalRecovery.reconstruct (loc : LocalRecovery Test One Y X b K U p a)
    (room : CountRoom X a) (short : (b+1)*b ≤ (log X)^a)
    (space : C*K ≤ B) (hp : p < C) :
    ∃ d < B, ∀ i ≤ b, ∀ y < B, Y y i → SingleDecoder Test One B b C K U y d i := by
  obtain ⟨h, hh, read⟩ := loc.shared room short
  refine ⟨h*C+p, lt_of_lt_of_le (join_lt hp hh) space, ?_⟩
  intro i hi y hy hit
  exact ⟨hy, fun l hl => (read i hi y hit l hl).trans (read_code_iff hp hh Test One U _).symm⟩

variable {G H : V → V → Prop} {M W k : V}

/-- The missing coding theorem from §5 stated at the level of one location.
Test and One must be selected before any message. The bit source may
depend on the message but is fixed before the predictor description p. -/
def Coding (G H : V → V → Prop) (X C M W k : V) (a : ℕ) : Prop :=
  ∃ b B K U, 0 < b ∧ Exponential b B ∧ (b+1)*b ≤ (log X)^a ∧ C*K ≤ B ∧
    ∃ (Test : V → V → V → V → Prop) (One : V → Prop),
      Relativized.level.DefinableRel₄ Test ∧ Relativized.level.DefinablePred One ∧
      ∀ Y : V → V → Prop, Relativized.level.DefinableRel Y → WordTable Y B b →
        ∃ P : V → Prop, Relativized.level.DefinablePred P ∧
          ∀ p < C, Advantage P (G p) (H p) M W k →
            LocalRecovery Test One Y X b K U p a

/-- The order of choices in §6.3. Apply the local coding theorem only to
the first missed edit of the already constructed decoder. -/
theorem Coding.hard (code : Coding G H X C M W k a) (room : CountRoom X a) :
    ∃ P : V → Prop, Relativized.level.DefinablePred P ∧ ¬Predictable G H P C M W k := by
  obtain ⟨b, B, K, U, pos, hb, short, space, Test, One, _, _, encode⟩ := code
  let F := SingleDecoder Test One B b C K U
  have graph : DecoderGraph F B b := single_decoder_graph hb C K U
  obtain ⟨valid, missed⟩ := message_missing pos hb graph
  obtain ⟨P, dp, localBound⟩ := encode (Message F B b) inferInstance valid
  refine ⟨P, dp, ?_⟩
  rintro ⟨p, hp, adv⟩
  exact missed ((localBound _ hp adv).reconstruct room short space hp)

end Reconstruction

section NodeWord

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N z v b : V}

def Padded (n N z y : V) : Prop :=
  y < N ∧ ∀ i < n, digit i y = 1 ↔ n-log z ≤ i ∧ digit (i-(n-log z)) (z-level z) = 1

theorem padded_unique (hn : Exponential n N) (z : V) : ∃! y, Padded n N z y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i => n-log z ≤ i ∧ digit (i-(n-log z)) (z-level z) = 1
  have d : Relativized.level.DefinablePred F := by unfold F; definability
  exact bit_comprehension (P := F) hn

noncomputable def nodeWord (hn : Exponential n N) (z : V) :=
  Classical.choose! (padded_unique hn z)

theorem padded_spec (hn : Exponential n N) (z : V) :
    Padded n N z (nodeWord hn z) := (Classical.choose!_eq_iff_right (padded_unique hn z)).mp rfl

instance node_word_bounded (hn : Exponential n N) : Bounded₁ (nodeWord hn) :=
  ⟨&N, fun v => by simpa using (padded_spec hn (v 0)).1.le⟩

instance node_word_defined (hn : Exponential n N) : Relativized.level.DefinableFunction₁ (nodeWord hn) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun y z => Padded n N z y) := by unfold Padded; definability
  exact d.of_iff (fun _ => Classical.choose!_eq_iff_right _)

theorem node_leaf_word (hn : Exponential n N) {y : V} (hy : y < N) :
    n-log (N+y) = 0 ∧ nodeWord hn (N+y) = y := by
  have l : N+y < 2*N := by rw [two_mul]; exact add_lt_add_right hy _
  have level' := level_eq hn.range_pow2 (show N ≤ N+y from le_self_add) l
  have log' := log_eq_of_pos (lt_of_lt_of_le hn.range_pos le_self_add) hn le_self_add l
  have eq : n-log (N+y) = 0 := by rw [log', sub_self]
  refine ⟨eq, word_ext hn (padded_spec hn _).1 hy ?_⟩
  intro i hi
  simpa [eq, level'] using (padded_spec hn (N+y)).2 i hi

lemma shift_index {j i : V} (h : j < i) : i-j = i-(j+1)+1 := by
  apply (add_right_cancel (b := j))
  rw [sub_add_self_of_le h.le, add_assoc, add_comm 1 j, sub_add_self_of_le (succ_le_iff_lt.mpr h)]

theorem node_force (hn : Exponential n N) (lt : log z < n)
    (dep : log v = log z + 1) (step : v - level v = 2*(z-level z) + b) (hb : b < 2) :
    Force n (n-log v) (nodeWord hn z) (nodeWord hn v) (b = 1) := by
  let j := n-log v
  have eq : n-log z = j+1 := by unfold j; rw [dep, ← shift_index lt]
  intro i hi
  rw [(padded_spec hn v).2 i hi, (padded_spec hn z).2 i hi, eq]
  change (j ≤ i ∧ digit (i-j) (v-level v) = 1) ↔
    i = j ∧ b = 1 ∨ i ≠ j ∧ (j+1 ≤ i ∧ digit (i-(j+1)) (z-level z) = 1)
  rcases lt_trichotomy i j with l | rfl | l
  · simp [l.not_ge, l.ne, (l.trans (lt_add_one j)).not_ge]
  · have bit : digit 0 (v-level v) = b := by
      rw [digit_low, step, mod_mul_add' _ _ zero_lt_two, mod_eq_self_of_lt hb]
    simp [bit]
  · have l' : i-(j+1) < log z := by
      apply (Arithmetic.tsub_lt_iff_left (succ_le_iff_lt.mpr l)).mpr
      rw [← eq, add_comm, sub_add_self_of_le lt.le]
      exact hi
    have same : digit (i-j) (v-level v) = digit (i-(j+1)) (z-level z) := by
      rw [shift_index l, digit_succ l', step, div_mul_add' _ _ hb]
    simp [l.le, l.ne', succ_le_iff_lt.mpr l, same]

theorem node_children (hn : Exponential n N) (hz : 0 < z) (lt : z < N) :
    ∃ j < n, n-log z = j+1 ∧ n-log (2*z) = j ∧ n-log (2*z+1) = j ∧
      Force n j (nodeWord hn z) (nodeWord hn (2*z)) False ∧
      Force n j (nodeWord hn z) (nodeWord hn (2*z+1)) True := by
  have l := ((level_pow z).monotone_iff hn).mpr (lt_of_le_of_lt (level_spec hz).1 lt)
  have dl := log_two_mul_of_pos hz
  have dr := log_two_mul_add_one_of_pos hz
  have ge := (level_spec hz).1
  have left : 2*z - level (2*z) = 2*(z-level z) + 0 := by
    rw [add_zero, level_left hz, Arithmetic.mul_sub ge]
  have right : 2*z+1 - level (2*z+1) = 2*(z-level z) + 1 := by
    rw [level_right hz, add_comm (2*z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_comm 1, Arithmetic.mul_sub ge]
  have lt' : n-(log z+1) < n := by
    apply succ_le_iff_lt.mp
    rw [← shift_index l]
    exact sub_le_self _ _
  refine ⟨_, lt', shift_index l, by rw [dl], by rw [dr], ?_, ?_⟩
  · simpa [dl] using
      node_force hn l dl left zero_lt_two
  · simpa [dr] using node_force hn l dr right one_lt_two

end NodeWord

section BatchPredictor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {s R : V → V → V} {A : V → V → Prop} {P : V → Prop}
variable {n w N M e E C L i W k : V}

def BatchL (s R : V → V → V) (A : V → V → Prop) (n w N M e E C b u : V) : Prop :=
  PredictL s R (A (b/C)) n w N M e E (b%C) u

def BatchR (s R : V → V → V) (A : V → V → Prop) (n w N M e E C b u : V) : Prop :=
  PredictR s R (A (b/C)) n w N M e E (b%C) u

theorem row_hard (hi : i < L)
    (hard : ¬ Predictable (BatchL s R A n w N M e E C) (BatchR s R A n w N M e E C)
      P (C*L) M W k) :
    ¬ Predictable (PredictL s R (A i) n w N M e E) (PredictR s R (A i) n w N M e E)
      P C M W k := by
  rintro ⟨p, hp, adv⟩
  apply hard
  refine ⟨_, join_lt hp hi, ?_⟩
  have l : BatchL s R A n w N M e E C (i*C+p) = PredictL s R (A i) n w N M e E p := by
    funext u
    rw [BatchL, div_mul_add _ _ hp, mod_mul_add_of_lt _ _ hp]
  have r : BatchR s R A n w N M e E C (i*C+p) = PredictR s R (A i) n w N M e E p := by
    funext u
    rw [BatchR, div_mul_add _ _ hp, mod_mul_add_of_lt _ _ hp]
  rwa [l, r]

variable [Bounded₂ s] [Relativized.level.DefinableFunction₂ s] [Bounded₂ R] [Relativized.level.DefinableFunction₂ R]
variable [Relativized.level.DefinableRel A]

def RowEval (s R : V → V → V) (A : V → V → Prop) (n w N M e E i p y u : V) : Prop :=
  EvalTable s R (A i) n w N M e E p y u

instance row_eval_defined (n w N M e E : V) :
    Relativized.level.DefinableRel₄ (RowEval s R A n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change Relativized.level.DefinableRel₄ (fun i p y u => ∃ v < N, A i v ∧ ∀ l < n, (digit l v = 1 ↔
    (l < p%n ∧ PackedLookup s R n w M e E p u l) ∨ (¬l < p%n ∧ digit l y = 1)))
  definability

instance batchL_defined (n w N M e E C : V) :
    Relativized.level.DefinableRel (BatchL s R A n w N M e E C) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change Relativized.level.DefinableRel (fun b u =>
    RowEval s R A n w N M e E (b/C) (b%C/N/N) (b%C/N%N) u)
  definability

instance batchR_defined (n w N M e E C : V) :
    Relativized.level.DefinableRel (BatchR s R A n w N M e E C) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change Relativized.level.DefinableRel (fun b u =>
    RowEval s R A n w N M e E (b/C) (b%C/N/N) (b%C%N) u)
  definability

end BatchPredictor

section EstimateTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N D W : V} {A : V → Prop} {r : V → V → V}

noncomputable def asTree (hn : Exponential n N) (W : V) (r : V → V → V) (z : V) : V :=
  W * r (n-log z) (nodeWord hn z)

theorem Estimates.tree (h : Estimates A n N D W r) (hn : Exponential n N) :
    SeedRow N (W*D) D A (asTree hn W r) := by
  constructor
  · intro z _ _
    exact Arithmetic.mul_le_mul_left (h.range _ (sub_le_self _ _) _ (padded_spec hn z).1)
  · intro y hy
    obtain ⟨j, v⟩ := node_leaf_word hn hy
    rw [asTree, j, v, h.leaves _ hy, mul_assoc]
  · have step (z : V) (hz : 0 < z) (lt : z < N) : ¬ Apart (2*D)
        (2*asTree hn W r z) (asTree hn W r (2*z) + asTree hn W r (2*z+1)) := by
      obtain ⟨j, hj, eq, l, u, f, g⟩ := node_children hn hz lt
      unfold asTree
      rw [eq, l, u]
      exact h.step _ hj _ (padded_spec hn _).1 _ (padded_spec hn _).1 _ (padded_spec hn _).1 f g
    constructor
    · intro z hz lt
      simpa only [add_zero, zero_add, mul_zero] using
        (le_of_not_gt (fun b => step z hz lt (Or.inl b)) :
          2*asTree hn W r z ≤ asTree hn W r (2*z) + asTree hn W r (2*z+1) + 2*D)
    · intro z hz lt
      simpa only [add_zero, zero_add, mul_zero] using
        (le_of_not_gt (fun b => step z hz lt (Or.inr b)) :
          asTree hn W r (2*z) + asTree hn W r (2*z+1) ≤ 2*asTree hn W r z + 2*D)

end EstimateTree

section BatchTrees

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {s T : V → V → V} {A : V → V → Prop} {P : V → Prop}
variable {X n w N M S D L W Q : V} {a : ℕ}

def JointTest (s : V → V → V) (P : V → Prop) (A : V → V → Prop) (n w N M c r : V) : Prop :=
  SeedFamily s P (A (c/((n+1)*N))) n w N M (c%((n+1)*N)) r

def RowTree (T : V → V → V) (n N i j z : V) := T (i*((n+1)*N)+j) z

theorem row_tree_defined [Bounded₂ T] [Relativized.level.DefinableFunction₂ T] (n N i : V) :
    Graph₂ (RowTree T n N i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold RowTree
  definability

theorem batch_trees [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    [Relativized.level.DefinablePred P] [Relativized.level.DefinableRel A]
    (room : CountRoom X a) (hs : Exponential (w*Q) S)
    (short : S ≤ (log X)^a) (n N M L : V) :
    ∃ T : V → V → V, Bounded₂ T ∧ Relativized.level.DefinableFunction₂ T ∧
      ∀ i < L, HybridTrees s P (A i) n w N M S (RowTree T n N i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := JointTest s P A n w N M
  have d : Relativized.level.DefinableRel F := by
    unfold F JointTest SeedFamily SeedTest Hybrid
    definability
  obtain ⟨T, b, dT, rows⟩ := seed_trees F (((n+1)*N)*L) hs room.pos
    (cutoff_step (c := 0) room.cutoff_le) short
  refine ⟨T, b, dT, ?_⟩
  intro i hi
  have df := row_tree_defined (T := T) n N i
  refine ⟨df.1, df.2, ?_⟩
  intro j hj y hy
  have lj : j*N+y < (n+1)*N := by
    simpa only [add_comm, mul_comm] using pack_lt hy (le_iff_lt_succ.mp hj)
  have eq (r : V) : F (i*((n+1)*N)+(j*N+y)) r ↔ SeedTest s P (A i) n w N M j y r := by
    unfold F JointTest SeedFamily
    rw [div_mul_add _ _ lj, mod_mul_add_of_lt _ _ lj, div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy]
  obtain ⟨bound, leaf, tree, count⟩ := rows _ (join_lt lj hi)
  refine ⟨bound, ?_, tree, count.congr ?_⟩
  · intro r hr
    by_cases hit : F (i*((n+1)*N)+(j*N+y)) r
    · simp [RowTree, truthBit, (eq r).mp hit, (leaf r hr).1 hit]
    · simp [RowTree, truthBit, mt (eq r).mpr hit, (leaf r hr).2 hit]
  · intro r _
    exact congrArg truthBit (propext (eq r))

noncomputable def BatchOutput (hn : Exponential n N) (T : V → V → V) (W i z : V) :=
  asTree hn W (Roots (RowTree T n N i) N) z

theorem batch_output_defined [Bounded₂ T] [Relativized.level.DefinableFunction₂ T]
    (hn : Exponential n N) (W : V) :
    Graph₂ (BatchOutput hn T W) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold BatchOutput asTree Roots RowTree
  definability

end BatchTrees

section FirstOracle

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X n N w M L W k C : V} {G H : V → V → Prop}

/-- Metatheoretic schema for §5, for pairs of uniformly bounded tests.
Only one instance is used in each pass for each input family. -/
def CodingFor (X limit M W k : V) : Prop :=
  ∀ C ≤ limit, ∀ G H : V → V → Prop, Relativized.level.DefinableRel G → Relativized.level.DefinableRel H →
    ∃ a : ℕ, CountRoom X a ∧ Coding G H X C M W k a

theorem CodingFor.source {limit : V} (code : CodingFor X limit M W k) (le : C ≤ limit)
    [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H] :
    ∃ P : V → Prop, Relativized.level.DefinablePred P ∧ ¬Predictable G H P C M W k := by
  obtain ⟨_, room, loc⟩ := code C le G H inferInstance inferInstance
  exact loc.hard room

theorem first_seed_oracle (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X)
    (power : Exponential n N) (hm : Exponential w M) (scale : W ≤ X)
    (code : CodingFor X (X^4*L) M W 2) :
    ∃ S, 0 < S ∧ S ≤ (log X)^(2*firstScale K) ∧ SeedOracle N (W*S) S L := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨B, z, S, N', h⟩ := initial_pass K big base wide hn size
  have eq := h.output.uniq power
  subst N'
  obtain ⟨M', le, hm'⟩ := h.masks
  rw [hm'.uniq hm] at le
  obtain ⟨E, D, he, hd, ld⟩ :=
    first_table_power h.room (first_design K big base wide hn size).2 hn
  obtain ⟨R, _, _, rank⟩ := mask_ranks h.room h.width M
  have := h.design.bounded
  have := h.design.formula
  let s := wordSets (firstBits K : V) (firstAlphabet K : V) w B z
  let e := ceilingLog (log X)/4
  let C := predictorSize n N D
  have bound : C*L ≤ X^4*L := Arithmetic.mul_le_mul_right (predictor_size power h.output_le ld)
  refine ⟨S, h.seed.range_pos, h.short, ?_⟩
  intro A dA
  obtain ⟨P, dp, hard⟩ := code.source (G := BatchL s R A n w N M e E C)
    (H := BatchR s R A n w N M e E C) bound
  obtain ⟨T, _, _, rows⟩ := batch_trees (s := s) (P := P) (A := A) h.room h.seed h.short n N M L
  have df := batch_output_defined (T := T) power W
  refine ⟨_, df.1, df.2, ?_⟩
  intro i hi
  have : Relativized.level.DefinablePred (A i) := by definability
  have est := (rows i hi).estimates h.room (first_extra_cutoff K big)
    h.design h.seed power hm he hd le h.short scale rank (row_hard hi hard)
  exact est.tree power

end FirstOracle

section TwoPass

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X t S n N w M e E B w₁ M₁ : V} {s : V → V → V} {a : ℕ}

lemma precision_budget {H R : V} (base : 2 ≤ H) (ht : t ≤ H) (d : ℕ) :
    t*(2*((2*H^d)*R)) ≤ H^(d+10)*R := by
  have two : (2 : V)*2 ≤ H^2 := by
    rw [sq]
    exact (Arithmetic.mul_le_mul_right base).trans (Arithmetic.mul_le_mul_left base)
  have le : t*(2*2) ≤ H^10 := calc
    _ ≤ H*(H^2) := (Arithmetic.mul_le_mul_right ht).trans (Arithmetic.mul_le_mul_left two)
    _ = H^3 := by rw [pow_succ H 2, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (one_lt_two.le.trans base) (by decide)
  rw [pow_add, mul_comm (H^d)]
  apply le_trans _ (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right le))
  exact le_of_eq (by ac_rfl)

lemma precision_space {H R : V} {d p : ℕ} (base : 2 ≤ H) (small : R ≤ H^p) :
    2*((2*H^d)*(H^(d+10)*R)) ≤ H^(2+d+(d+10+p)) := by
  rw [pow_add H (2+d), pow_add H 2 d, pow_add H (d+10) p,
    ← mul_assoc 2 (2*H^d), ← mul_assoc 2 2]
  have two : (2 : V)*2 ≤ H^2 := by
    rw [sq]
    exact (Arithmetic.mul_le_mul_right base).trans (Arithmetic.mul_le_mul_left base)
  exact (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right two)).trans
    (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left small))

/-- One denominator works for all predicates. The seed oracle is a uniform
existence result. Each actual row family is selected inside the reduction. -/
theorem two_pass_counting (K d : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (room : CountRoom X a) (degrees : 2+d+(d+10+2*firstScale K) ≤ a)
    (base : ceilingLog (log X) ≤ w₁) (wide : w₁ ≤ (K : V)*ceilingLog (log X))
    (hm₁ : Exponential w₁ M₁)
    (positive : 1 ≤ t) (size : t^3 ≤ log X)
    (design : Design n w t e s) (ht : Exponential t S) (hn : Exponential n N)
    (hm : Exponential w M) (he : Exponential e E) (hb : Exponential (n*E) B)
    (short : M ≤ (log X)^a)
    (coding₁ : CodingFor X (X^4*((n+1)*N)) M₁ ((log X)^(d+10)) 2)
    (coding₂ : CodingFor X (predictorSize n N B) M ((log X)^d) 1) :
    ∃ D, 0 < D ∧ D ≤ (log X)^(d+10+2*firstScale K) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r := by
  have high := (first_threshold K big).1
  have one := one_lt_two.le.trans high
  have floor := cutoff_step (c := 0) room.cutoff_le
  have scale : (log X)^(d+10) ≤ X :=
    (short_lt room.pos floor (pow_le_pow_right₀ one
      (show d+10 ≤ a by omega))).le
  obtain ⟨R, pr, small, oracle⟩ :=
    first_seed_oracle K big base wide positive size ht hm₁ scale coding₁
  have pos := mul_pos (pow_pos (lt_of_lt_of_le zero_lt_two high) (d+10)) pr
  refine ⟨_, pos, ?_, ?_⟩
  · rw [pow_add _ (d+10)]
    exact Arithmetic.mul_le_mul_left small
  intro A dA
  obtain ⟨G, H, _, _, reduce⟩ :=
    second_predictor_pass room floor design ht hn hm he hb short A
  obtain ⟨P, dp, hard⟩ := coding₂.source (G := G) (H := H) le_rfl
  obtain ⟨r, est⟩ := reduce P dp _ _ pos oracle
  have space : 2*((2*(log X)^d)*((log X)^(d+10)*R)) < X^(0+1 : ℕ) := by
    rw [pow_one]
    exact short_lt room.pos floor ((precision_space high small).trans
      (pow_le_pow_right₀ one degrees))
  exact ⟨r, est _ space (precision_budget high (cube_lengths positive size).1 d) hard⟩

end TwoPass

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
