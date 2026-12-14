import BoundedPrimes.Relativized.Schedules
import BoundedPrimes.Relativized.CubicDesign

/-! # Hardness

Predictors and the hardness of description bounds for the relativized argument. -/

/-! ## Predictors -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section Generator

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n w N M j r y u : V} {s : V → V → V} {P A : V → Prop}

/-- Coordinate order is the supplied order, including for nonstandard w. -/
def Restricted (s : V → V → V) (w M r j u : V) : Prop :=
  u < M ∧ ∀ i < w, (digit i u = 1 ↔ digit (s j i) r = 1)

def OutputBit (s : V → V → V) (P : V → Prop) (w M r j : V) : Prop :=
  ∃ u < M, Restricted s w M r j u ∧ P u

def Hybrid (s : V → V → V) (P : V → Prop) (n w N M j y r v : V) : Prop :=
  v < N ∧ ∀ i < n, (digit i v = 1 ↔
    (i < j ∧ OutputBit s P w M r i) ∨ (¬i < j ∧ digit i y = 1))

def SeedTest (s : V → V → V) (P A : V → Prop) (n w N M j y r : V) : Prop :=
  ∃ v < N, Hybrid s P n w N M j y r v ∧ A v

theorem hybrid_zero (hy : y < N) (s : V → V → V) (P : V → Prop) (n w M r : V) :
    Hybrid s P n w N M 0 y r y := by
  refine ⟨hy, ?_⟩
  intro i _
  simp

theorem hybrid_full {v : V} (h : Hybrid s P n w N M n y r v) :
    ∀ i < n, (digit i v = 1 ↔ OutputBit s P w M r i) := by
  intro i hi
  simpa [hi] using h.2 i hi

variable [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]

theorem restricted_unique (s : V → V → V) [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    (hm : Exponential w M) (r j : V) : ∃! u, Restricted s w M r j u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : Relativized.level.DefinablePred (fun i => digit (s j i) r = 1) := by definability
  exact bit_comprehension (P := fun i => digit (s j i) r = 1) hm

theorem output_bit (hm : Exponential w M) (h : Restricted s w M r j u) :
    OutputBit s P w M r j ↔ P u := by
  constructor
  · rintro ⟨v, _, h', hit⟩
    rwa [(restricted_unique s hm r j).unique h' h] at hit
  · exact fun hit => ⟨u, h.1, h, hit⟩

variable [Relativized.level.DefinablePred P]

instance output_defined (w M : V) : Relativized.level.DefinableRel (OutputBit s P w M) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold OutputBit Restricted
  definability

theorem hybrid_unique (hn : Exponential n N) (w M j y r : V) :
    ∃! v, Hybrid s P n w N M j y r v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i => (i < j ∧ OutputBit s P w M r i) ∨ (¬i < j ∧ digit i y = 1)
  have d : Relativized.level.DefinablePred F := by unfold F; definability
  exact bit_comprehension (P := F) hn

theorem seed_test_zero (hn : Exponential n N) (hy : y < N) (w M r : V) :
    SeedTest s P A n w N M 0 y r ↔ A y := by
  have h := hybrid_zero hy s P n w M r
  constructor
  · rintro ⟨v, _, hv, hit⟩
    rwa [(hybrid_unique hn w M 0 y r).unique hv h] at hit
  · exact fun hit => ⟨_, hy, h, hit⟩

/-- Pack the index (j,y) as j*N+y. There is no restriction on the
number of indices for the uniform family of seed trees. -/
def SeedFamily (s : V → V → V) (P A : V → Prop) (n w N M c r : V) : Prop :=
  SeedTest s P A n w N M (c/N) (c%N) r

instance seed_family_defined [Relativized.level.DefinablePred A] (n w N M : V) :
    Relativized.level.DefinableRel (SeedFamily s P A n w N M) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SeedFamily SeedTest Hybrid
  definability

end Generator

section Hybrids

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X k Q e B z n w N M S j y : V}
variable {s : V → V → V} {P A : V → Prop} {T : V → V → V}

structure HybridTrees (s : V → V → V) (P A : V → Prop)
    (n w N M S : V) (T : V → V → V) : Prop where
  bounded : Bounded₂ T
  formula : Relativized.level.DefinableFunction₂ T
  nodes : ∀ j ≤ n, ∀ y < N,
    (∀ z, 0 < z → z < 2*S → T (j*N+y) z ≤ S) ∧
    (∀ r < S, T (j*N+y) (S+r) = S * truthBit (SeedTest s P A n w N M j y r)) ∧
    AverageTree S 0 (T (j*N+y)) ∧
    CountOf S (SeedTest s P A n w N M j y) (T (j*N+y) 1)

theorem hybrid_trees [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A]
    (room : CountRoom X a) (hs : Exponential (w*Q) S)
    (short : S ≤ (log X)^a) (M : V) :
    ∃ T : V → V → V, HybridTrees s P A n w N M S T := by
  let F := SeedFamily s P A n w N M
  obtain ⟨T, b, d, h⟩ := seed_trees F ((n+1)*N) hs room.pos
    (cutoff_step (c := 0) room.cutoff_le) short
  refine ⟨T, b, d, ?_⟩
  intro j hj y hy
  have lt : j*N+y < (n+1)*N := by
    simpa only [add_comm, mul_comm] using pack_lt hy (le_iff_lt_succ.mp hj)
  have eq (r : V) : F (j*N+y) r ↔ SeedTest s P A n w N M j y r := by
    unfold F SeedFamily
    rw [div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy]
  obtain ⟨bound, leaf, tree, count⟩ := h _ lt
  refine ⟨bound, ?_, tree, count.congr ?_⟩
  · intro r hr
    by_cases hit : F (j*N+y) r
    · simp [truthBit, (eq r).mp hit, (leaf r hr).1 hit]
    · simp [truthBit, mt (eq r).mpr hit, (leaf r hr).2 hit]
  · intro r _
    exact congrArg truthBit (propext (eq r))

theorem HybridTrees.start [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    [Relativized.level.DefinablePred P] (trees : HybridTrees s P A n w N M S T)
    (hn : Exponential n N) (hy : y < N) : T y 1 = S * truthBit (A y) := by
  have count := (trees.nodes 0 (Arithmetic.zero_le n) y hy).2.2.2
  rw [zero_mul, zero_add] at count
  exact (Sums.congr count (g := fun _ => truthBit (A y))
    (fun r _ => congrArg truthBit (propext (seed_test_zero hn hy w M r)))).unique
      (sum_constant S _)

theorem InitialPass.hybrids (h : InitialPass X k Q n w e B z S N a)
    (P A : V → Prop) [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A] :
    ∃ M ≤ S, Exponential w M ∧ ∃ T : V → V → V,
      HybridTrees (wordSets k Q w B z) P A n w N M S T := by
  have := h.design.bounded
  have := h.design.formula
  obtain ⟨M, l, hm⟩ := h.masks
  exact ⟨M, l, hm, hybrid_trees h.room h.seed h.short M⟩

end Hybrids

section ScaledTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {S X W t w M : V} {p q r : V → V}

lemma times_exact (h : AverageTree S 0 p) (W : V) :
    AverageTree S 0 (fun z => W * p z) := by
  constructor
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := W) (h.1 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using le
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := W) (h.2 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using le

def LocalGap (t S M : V) (m p q : V → V) (W : V) : Prop :=
  ∃ y < S, ∃ u v,
    Sums M (fun j => p (xorWord t S y (m j))) u ∧
    Sums M (fun j => q (xorWord t S y (m j))) v ∧ W*v + 2*M < W*u

/-- Cancel the leaf scale S from the discrepancy obtained by (2). -/
theorem cancel_leaves {f g m : V → V}
    (ht : Exponential t S)
    (pf : ∀ i < S, p (S+i) = S * (W * f i))
    (qg : ∀ i < S, q (S+i) = S * (W * g i))
    (count : ∀ y < S, (∃ u, Sums M (fun j => f (xorWord t S y (m j))) u) ∧
                     (∃ v, Sums M (fun j => g (xorWord t S y (m j))) v))
    (gap : LeafGap t S M (2*S) m p q) : LocalGap t S M m f g W := by
  obtain ⟨y, hy, x, z, hx, hz, lt⟩ := gap
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := count y hy
  have e : x = S * (W*u) :=
    (hx.congr (g := fun j => S * (W * f (xorWord t S y (m j))))
      (fun j _ => pf _ (xor_bits ht hy (m j)).1)).unique ((hu.scale W).scale S)
  have e' : z = S * (W*v) :=
    (hz.congr (g := fun j => S * (W * g (xorWord t S y (m j))))
      (fun j _ => qg _ (xor_bits ht hy (m j)).1)).unique ((hv.scale W).scale S)
  refine ⟨y, hy, u, v, hu, hv, (mul_lt_mul_iff_right₀ ht.range_pos).mp ?_⟩
  rw [e, e'] at lt
  simpa only [mul_add, mul_assoc, mul_comm, mul_left_comm] using lt

/-- Both sample spaces can be short even though a uniform prefix of
every test cannot be stored. -/
theorem scaled_discrepancy [Bounded₁ p] [Relativized.level.DefinableFunction₁ p]
    [Bounded₁ q] [Relativized.level.DefinableFunction₁ q] [Bounded₁ r] [Relativized.level.DefinableFunction₁ r]
    (m : V → V) [Bounded₁ m] [Relativized.level.DefinableFunction₁ m]
    (ht : Exponential t S) (hm : Exponential w M) (le : M ≤ S)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (short : S ≤ (log X)^a) (scale : W ≤ X)
    (b : ∀ z, 0 < z → z < 2*S → p z ≤ S ∧ q z ≤ S ∧ r z ≤ S)
    (hp : AverageTree S 0 p) (hq : AverageTree S 0 q) (hr : AverageTree S 0 r)
    (gap : Apart (2*S) (2*(W*p 1)) (W*q 1 + W*r 1)) :
    LeafGap t S M (2*S) m (fun z => 2*(W*p z)) (fun z => W*q z + W*r z) ∨
    LeafGap t S M (2*S) m (fun z => W*q z + W*r z) (fun z => 2*(W*p z)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : Graph₁ (fun z => W*p z) := by definability
  have dq : Graph₁ (fun z => W*q z) := by definability
  have dr : Graph₁ (fun z => W*r z) := by definability
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  have := dr.1
  have := dr.2
  have h2 : 2 ≤ X := by simpa only [one_add_one_eq_two] using succ_le_iff_lt.mpr room.large
  have bound : 2*(W*S) < X^(2+1 : ℕ) := by
    have hS := short_lt room.pos room.cutoff_le short
    rw [← mul_assoc, pow_succ, sq]
    exact lt_of_le_of_lt (Arithmetic.mul_le_mul_right
      ((Arithmetic.mul_le_mul_right h2).trans (Arithmetic.mul_le_mul_left scale)))
      (mul_lt_mul_of_pos_left hS (mul_pos room.pos room.pos))
  apply xor_discrepancy (p := fun z => W*p z) (q := fun z => W*q z) (r := fun z => W*r z)
    m ht room.pos big (le.trans short) hm.range_pos bound _ (times_exact hp W)
    (times_exact hq W) (times_exact hr W)
  · simpa using gap
  · intro z hz lz
    obtain ⟨l, h, k⟩ := b z hz lz
    exact ⟨Arithmetic.mul_le_mul_left l, Arithmetic.mul_le_mul_left h, Arithmetic.mul_le_mul_left k⟩

end ScaledTree

section LocalGap

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {S X W t w M : V} {p q r : V → V} {F G H : V → Prop}

noncomputable def twiceBit (F : V → Prop) (i : V) : V := 2 * truthBit (F i)
noncomputable def pairBit (G H : V → Prop) (i : V) : V := truthBit (G i) + truthBit (H i)

def LocalDiscrepancy (t S M : V) (m : V → V) (F G H : V → Prop) (W : V) : Prop :=
  LocalGap t S M m (twiceBit F) (pairBit G H) W ∨
  LocalGap t S M m (pairBit G H) (twiceBit F) W

lemma masked_count (m : V → V) [Bounded₁ m] [Relativized.level.DefinableFunction₁ m]
    (room : CountRoom X a) (short : M ≤ (log X)^a) (t S y : V)
    (F : V → Prop) [Relativized.level.DefinablePred F] :
    ∃ u, Sums M (fun j => truthBit (F (xorWord t S y (m j)))) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun j => F (xorWord t S y (m j))
  have d : Relativized.level.DefinablePred P := by unfold P xorWord; definability
  exact (count_exists (P := P) room short).exists

theorem exact_local_gap [Bounded₁ p] [Relativized.level.DefinableFunction₁ p]
    [Bounded₁ q] [Relativized.level.DefinableFunction₁ q] [Bounded₁ r] [Relativized.level.DefinableFunction₁ r]
    [Relativized.level.DefinablePred F] [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H]
    (m : V → V) [Bounded₁ m] [Relativized.level.DefinableFunction₁ m]
    (ht : Exponential t S) (hm : Exponential w M) (le : M ≤ S)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (short : S ≤ (log X)^a) (scale : W ≤ X)
    (b : ∀ z, 0 < z → z < 2*S → p z ≤ S ∧ q z ≤ S ∧ r z ≤ S)
    (hp : AverageTree S 0 p) (hq : AverageTree S 0 q) (hr : AverageTree S 0 r)
    (fp : ∀ i < S, p (S+i) = S * truthBit (F i))
    (gq : ∀ i < S, q (S+i) = S * truthBit (G i))
    (hr' : ∀ i < S, r (S+i) = S * truthBit (H i))
    (gap : Apart (2*S) (2*(W*p 1)) (W*q 1 + W*r 1)) :
    LocalDiscrepancy t S M m F G H W := by
  have f (i : V) (hi : i < S) : 2*(W*p (S+i)) = S * (W * twiceBit F i) := by
    rw [fp i hi, twiceBit]
    ac_rfl
  have g (i : V) (hi : i < S) :
      W*q (S+i) + W*r (S+i) = S * (W * pairBit G H i) := by
    rw [gq i hi, hr' i hi, pairBit, ← mul_add, ← mul_add, mul_left_comm]
  have sums (y : V) (_ : y < S) :
      (∃ u, Sums M (fun j => twiceBit F (xorWord t S y (m j))) u) ∧
      (∃ v, Sums M (fun j => pairBit G H (xorWord t S y (m j))) v) := by
    obtain ⟨_, sf⟩ := masked_count m room (le.trans short) t S y F
    obtain ⟨_, sg⟩ := masked_count m room (le.trans short) t S y G
    obtain ⟨_, sh⟩ := masked_count m room (le.trans short) t S y H
    exact ⟨⟨_, sf.scale 2⟩, ⟨_, sg.add sh⟩⟩
  rcases scaled_discrepancy m ht hm le room big short scale b hp hq hr gap with pos | neg
  · exact Or.inl (cancel_leaves ht f g sums pos)
  · exact Or.inr (cancel_leaves ht g f (fun y hy => (sums y hy).symm) neg)

end LocalGap

section HybridFailure

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {S X W t w M n N e j y y₀ y₁ : V}
variable {s T : V → V → V} {P A : V → Prop}

instance seed_test_defined [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A] (n w N M j y : V) :
    Relativized.level.DefinablePred (SeedTest s P A n w N M j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SeedTest Hybrid
  definability

def HybridFailure (N S W : V) (T : V → V → V) (j y y₀ y₁ : V) : Prop :=
  Apart (2*S) (2*(W*T ((j+1)*N+y) 1)) (W*T (j*N+y₀) 1 + W*T (j*N+y₁) 1)

def WitnessFixing (s : V → V → V) (P A : V → Prop) (n w t N M S W j y y₀ y₁ : V) : Prop :=
  ∃ m : V → V, Bounded₁ m ∧ Relativized.level.DefinableFunction₁ m ∧
    (∀ i < M, MaskBits (s j) w t S i (m i)) ∧
    (∀ x < S, (∀ i < M, xorWord t S x (m i) < S ∧ Outside (s j) w t x (xorWord t S x (m i))) ∧
      ∀ v < S, Outside (s j) w t x v → ∃! i, i < M ∧ xorWord t S x (m i) = v) ∧
    LocalDiscrepancy t S M m (SeedTest s P A n w N M (j+1) y)
      (SeedTest s P A n w N M j y₀) (SeedTest s P A n w N M j y₁) W

theorem HybridTrees.failure [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A]
    (trees : HybridTrees s P A n w N M S T) (design : Design n w t e s)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (ht : Exponential t S) (hm : Exponential w M) (le : M ≤ S)
    (short : S ≤ (log X)^a) (scale : W ≤ X)
    (hj : j < n) (hy : y < N) (h₀ : y₀ < N) (h₁ : y₁ < N)
    (gap : HybridFailure N S W T j y y₀ y₁) :
    WitnessFixing s P A n w t N M S W j y y₀ y₁ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := trees.bounded
  have := trees.formula
  have := design.bounded
  have := design.formula
  have ds : Graph₁ (fun i => s j i) := by definability
  have := ds.1
  have := ds.2
  let m := interleave ht w (s j)
  refine ⟨m, inferInstance, inferInstance, fun i _ => interleave_spec ht w i,
    fun _ hx => subcube_bijection ht hm (design.positions j hj) hx, ?_⟩
  obtain ⟨pf, lf, tf, _⟩ := trees.nodes _ (succ_le_iff_lt.mpr hj) _ hy
  obtain ⟨pg, lg, tg, _⟩ := trees.nodes _ hj.le _ h₀
  obtain ⟨ph, lh, th, _⟩ := trees.nodes _ hj.le _ h₁
  have d (c : V) : Graph₁ (fun z => T c z) := by definability
  have := (d ((j+1)*N+y)).1
  have := (d ((j+1)*N+y)).2
  have := (d (j*N+y₀)).1
  have := (d (j*N+y₀)).2
  have := (d (j*N+y₁)).1
  have := (d (j*N+y₁)).2
  exact exact_local_gap m ht hm le room big short scale
    (fun z hz lz => ⟨pf z hz lz, pg z hz lz, ph z hz lz⟩) tf tg th lf lg lh gap

lemma first_extra_cutoff (K : ℕ) (big : (firstThreshold K : V) ≤ log X) :
    (cutoff (2*firstScale K) 2 : V) ≤ log X := by
  have e : cutoff (2*firstScale K) 2 ≤ firstThreshold K := by
    have eq : cutoff (2*firstScale K) 2 = 2 + cutoff (2*firstScale K) 1 := by
      simp only [cutoff]
      omega
    rw [eq, firstThreshold]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  exact le_trans (Nat.cast_le.mpr e) big

end HybridFailure

section Earlier

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {t w M N n e j l x y r : V} {s : V → V → V} {P A : V → Prop}

/-- At most u positions of the current input are read by an earlier bit.
The conclusion compares arbitrary seeds with the same outside fixing. -/
theorem Design.earlier (h : Design n w t e s) (hj : j < n) (hl : l < j)
    (P : V → Prop) (M : V) :
    ∃ u < e, CountOf w (Common s w j l) u ∧
      ∀ x y, Outside (s j) w t x y →
        (∀ k < w, Common s w j l k → digit (s j k) x = digit (s j k) y) →
        (OutputBit s P w M x l ↔ OutputBit s P w M y l) := by
  obtain ⟨u, hu, count⟩ := h.small j hj l hl
  refine ⟨u, hu, count, ?_⟩
  intro x y off agree
  have eq (i : V) (hi : i < w) : digit (s l i) x = digit (s l i) y := by
    by_cases inSet : ∃ k < w, s j k = s l i
    · obtain ⟨k, hk, e'⟩ := inSet
      have v := agree k hk ⟨i, hi, e'⟩
      rwa [e'] at v
    · exact off _ ((h.positions l (hl.trans hj)).inside i hi) inSet
  have same (u : V) : Restricted s w M x l u ↔ Restricted s w M y l u := by
    unfold Restricted
    apply and_congr_right
    intro _
    exact forall_congr' (fun i => forall_congr' (fun hi => by rw [eq i hi]))
  simp only [OutputBit, same]

/-- Force position j to a chosen truth value and preserve every other bit. -/
def Force (n j y z : V) (b : Prop) : Prop :=
  ∀ i < n, digit i z = 1 ↔ (i = j ∧ b) ∨ (i ≠ j ∧ digit i y = 1)

theorem force_exists (hn : Exponential n N) (j y : V) (b : Prop) :
    ∃! z, z < N ∧ Force n j y z b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i => (i = j ∧ b) ∨ (i ≠ j ∧ digit i y = 1)
  have d : Relativized.level.DefinablePred F := by
    by_cases hb : b <;> simp only [F, hb, and_true, and_false, false_or] <;> definability
  exact bit_comprehension (P := F) hn

theorem hybrid_force {z v : V} {b : Prop} (h : Force n j y z b)
    (hit : OutputBit s P w M r j ↔ b) :
    Hybrid s P n w N M (j+1) y r v ↔ Hybrid s P n w N M j z r v := by
  unfold Hybrid
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rcases lt_trichotomy i j with l | rfl | l
  · simp [l, l.trans (lt_add_one j)]
  · simp [h i hi, hit]
  · have ne := (succ_le_iff_lt.mpr l).not_gt
    simp [ne, l.not_gt, h i hi, l.ne']

theorem seed_test_split {y₀ y₁ : V} (h₀ : Force n j y y₀ False) (h₁ : Force n j y y₁ True) :
    (¬OutputBit s P w M r j →
      (SeedTest s P A n w N M (j+1) y r ↔ SeedTest s P A n w N M j y₀ r)) ∧
    (OutputBit s P w M r j →
      (SeedTest s P A n w N M (j+1) y r ↔ SeedTest s P A n w N M j y₁ r)) := by
  constructor
  · intro no
    simp only [SeedTest, hybrid_force h₀ (iff_false_intro no)]
  · intro yes
    simp only [SeedTest, hybrid_force h₁ (iff_true_intro yes)]

end Earlier

section FirstHybrid

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w n : V}

def FirstHybrid (X w n k Q e : V) (a : ℕ) (P A : V → Prop) : Prop :=
  ∃ B z S N M, InitialPass X k Q n w e B z S N a ∧ M ≤ S ∧ Exponential w M ∧
    ∃ T : V → V → V,
      HybridTrees (wordSets k Q w B z) P A n w N M S T ∧
      (∀ y < N, T y 1 = S * truthBit (A y)) ∧
      ∀ j < n, ∀ y < N, ∃ y₀ < N, ∃ y₁ < N,
        Force n j y y₀ False ∧ Force n j y y₁ True ∧
        ∀ W ≤ X, HybridFailure N S W T j y y₀ y₁ →
          WitnessFixing (wordSets k Q w B z) P A n w (w*Q) N M S W j y y₀ y₁

/-- Everything up to the outside fixing in §6.1 for the first pass.
The signed inequality is strict on both sides at the same scale. -/
theorem first_hybrid_pass (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X)
    (P A : V → Prop) [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A] :
    FirstHybrid X w n (firstBits K : V) (firstAlphabet K : V)
      (ceilingLog (log X)/4) (2*firstScale K) P A := by
  obtain ⟨B, z, S, N, h⟩ := initial_pass K big base wide hn size
  have := h.design.bounded
  have := h.design.formula
  obtain ⟨M, le, hm, T, trees⟩ := h.hybrids P A
  refine ⟨B, z, S, N, M, h, le, hm, T, trees, fun _ hy => trees.start h.output hy, ?_⟩
  intro j hj y hy
  obtain ⟨y₀, ⟨l₀, f₀⟩, _⟩ := force_exists h.output j y False
  obtain ⟨y₁, ⟨l₁, f₁⟩, _⟩ := force_exists h.output j y True
  refine ⟨y₀, l₀, y₁, l₁, f₀, f₁, ?_⟩
  intro W scale
  exact trees.failure h.design h.room (first_extra_cutoff K big)
    h.seed hm le h.short scale hj hy l₀ l₁

end FirstHybrid

section Overlap

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {s R : V → V → V} {n w t e M E j l u v a m x y : V}

def OverlapMask (s : V → V → V) (w M j l m : V) : Prop :=
  m < M ∧ ∀ i < w, digit i m = 1 ↔ Common s w j l i

def Address (s R : V → V → V) (w M e E j l u a : V) : Prop :=
  a < E ∧ ∃ m < M, OverlapMask s w M j l m ∧
    ∀ q < e, digit q a = 1 ↔
      ∃ i < w, digit i m = 1 ∧ R m i = q ∧ digit i u = 1

lemma digit_same {i j x y : V} (h : digit i x = 1 ↔ digit j y = 1) :
    digit i x = digit j y := by
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with l | l <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j y) with r | r <;>
    simp_all

theorem overlap_unique [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    (hm : Exponential w M) (j l : V) : ∃! m, OverlapMask s w M j l m := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : Relativized.level.DefinablePred (Common s w j l) := by unfold Common; definability
  exact bit_comprehension (P := Common s w j l) hm

theorem OverlapMask.small (h : OverlapMask s w M j l m) (d : Design n w t e s)
    (hj : j < n) (hl : l < j) (rank : MaskRank w m (R m)) : R m w < e := by
  obtain ⟨c, hc, count⟩ := d.small j hj l hl
  have run : Running w (fun i => digit i m) (R m) := rank
  suffices R m w = c by rwa [this]
  apply Sums.unique _ count
  apply run.sums.congr
  intro i hi
  by_cases hit : Common s w j l i
  · simp [truthBit, hit, (h.2 i hi).mpr hit]
  · have z := (le_one_iff_eq_zero_or_one.mp (digit_le_one i m)).resolve_right
      (mt (h.2 i hi).mp hit)
    simp [truthBit, hit, z]

theorem address_unique [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    [Bounded₂ R] [Relativized.level.DefinableFunction₂ R] (hm : Exponential w M)
    (he : Exponential e E) (j l u : V) : ∃! a, Address s R w M e E j l u a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨m, mask, un⟩ := overlap_unique (s := s) hm j l
  let F := fun q => ∃ i < w, digit i m = 1 ∧ R m i = q ∧ digit i u = 1
  have d : Relativized.level.DefinablePred F := by unfold F; definability
  obtain ⟨a, ⟨ha, bits⟩, uniq⟩ := bit_comprehension (P := F) he
  refine ⟨a, ⟨ha, m, mask.1, mask, bits⟩, ?_⟩
  rintro b ⟨hb, m', _, h', bits'⟩
  rw [un m' h'] at bits'
  exact uniq b ⟨hb, bits'⟩

theorem Address.read (h : Address s R w M e E j l u a) (hm : Exponential w M)
    (d : Design n w t e s) (hj : j < n) (hl : l < j)
    (mask : OverlapMask s w M j l m) (rank : MaskRank w m (R m))
    {i : V} (hi : i < w) (hit : Common s w j l i) :
    digit (R m i) a = 1 ↔ digit i u = 1 := by
  have := d.bounded
  have := d.formula
  obtain ⟨_, m', _, mask', bits⟩ := h
  rw [(overlap_unique (s := s) hm j l).unique mask' mask] at bits
  have bit := (mask.2 i hi).mpr hit
  rw [bits _ ((rank.strict hi le_rfl bit).trans (mask.small d hj hl rank))]
  constructor
  · rintro ⟨k, hk, hbit, eq, hk'⟩
    rwa [rank.injective hk hi hbit bit eq] at hk'
  · exact fun h => ⟨i, hi, bit, rfl, h⟩

theorem Address.earlier (h : Address s R w M e E j l u a)
    (h' : Address s R w M e E j l v a)
    (hm : Exponential w M) (d : Design n w t e s) (hj : j < n) (hl : l < j)
    (rank : ∀ m < M, MaskRank w m (R m))
    (rx : Restricted s w M x j u) (ry : Restricted s w M y j v)
    (off : Outside (s j) w t x y) (P : V → Prop) :
    OutputBit s P w M x l ↔ OutputBit s P w M y l := by
  obtain ⟨_, _, _, dep⟩ := d.earlier hj hl P M
  obtain ⟨m, lm, mask, _⟩ := h.2
  apply dep _ _ off
  intro i hi hit
  apply digit_same
  rw [← rx.2 i hi, ← ry.2 i hi, ← h.read hm d hj hl mask (rank m lm) hi hit,
    ← h'.read hm d hj hl mask (rank m lm) hi hit]

end Overlap

section Lookup

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {s R : V → V → V} {P A : V → Prop}
variable {n w t e S N M E D j l u x r c : V}

def Lookup (s R : V → V → V) (w M e E j c u l : V) : Prop :=
  ∃ a < E, Address s R w M e E j l u a ∧ digit (l*E+a) c = 1

def RowEntry (s R : V → V → V) (P : V → Prop) (w t M S e E j x l a : V) : Prop :=
  l < j ∧ ∃ r < S, Outside (s j) w t x r ∧
    ∃ u < M, Restricted s w M r j u ∧ Address s R w M e E j l u a ∧ OutputBit s P w M r l

def Reproduces (s R : V → V → V) (P : V → Prop) (w t M S e E j x c : V) : Prop :=
  ∀ r < S, Outside (s j) w t x r → ∀ u, Restricted s w M r j u →
    ∀ l < j, Lookup s R w M e E j c u l ↔ OutputBit s P w M r l

variable [Bounded₂ R] [Relativized.level.DefinableFunction₂ R]

instance lookup_defined [Bounded₂ s] [Relativized.level.DefinableFunction₂ s] (w M e E j c : V) :
    Relativized.level.DefinableRel (Lookup s R w M e E j c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Lookup Address OverlapMask Common
  definability

theorem pack_entries [Bounded₂ s] [Relativized.level.DefinableFunction₂ s] [Relativized.level.DefinablePred P]
    (hd : Exponential (n*E) D) (w t M S e j x : V) :
    ∃ c < D, ∀ l < n, ∀ a < E,
      digit (l*E+a) c = 1 ↔ RowEntry s R P w t M S e E j x l a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (RowEntry s R P w t M S e E j x) := by
    unfold RowEntry Outside Restricted Address OverlapMask Common
    definability
  let F := fun i => RowEntry s R P w t M S e E j x (i/E) (i%E)
  have f : Relativized.level.DefinablePred F := by unfold F; definability
  obtain ⟨c, ⟨hc, bits⟩, _⟩ := bit_comprehension (P := F) hd
  refine ⟨c, hc, ?_⟩
  intro l hl a ha
  have h : l*E+a < n*E := by simpa only [add_comm, mul_comm] using pack_lt ha hl
  simpa only [F, div_mul_add _ _ ha, mod_mul_add_of_lt _ _ ha] using bits _ h

theorem pack_overlap_tables [Relativized.level.DefinablePred P] (d : Design n w t e s)
    (hj : j < n) (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n*E) D)
    (rank : ∀ m < M, MaskRank w m (R m)) (x S : V) :
    ∃ c < D, Reproduces s R P w t M S e E j x c := by
  have := d.bounded
  have := d.formula
  obtain ⟨c, hc, bits⟩ := pack_entries (s := s) (R := R) (P := P) hd w t M S e j x
  refine ⟨c, hc, ?_⟩
  intro r hr off u ru l hl
  constructor
  · rintro ⟨a, ha, addr, bit⟩
    obtain ⟨_, r', _, off', v, _, rv, addr', out⟩ := (bits l (hl.trans hj) a ha).mp bit
    have same : Outside (s j) w t r' r := fun i hi out =>
      (off' i hi out).symm.trans (off i hi out)
    exact (addr'.earlier addr hm d hj hl rank rv ru same P).mp out
  · intro out
    obtain ⟨a, addr, _⟩ := address_unique (s := s) (R := R) hm he j l u
    exact ⟨a, addr.1, addr, (bits l (hl.trans hj) a addr.1).mpr
      ⟨hl, r, hr, off, u, ru.1, ru, addr, out⟩⟩

/-- Apply the original test with a supplied prefix table and suffix.
Every table string is legal, regardless of how its bits were produced. -/
def Supplied (s R : V → V → V) (A : V → Prop) (n w N M e E j c y u : V) : Prop :=
  ∃ v < N, A v ∧ ∀ l < n, (digit l v = 1 ↔
    (l < j ∧ Lookup s R w M e E j c u l) ∨ (¬l < j ∧ digit l y = 1))

omit [Bounded₂ R] [Relativized.level.DefinableFunction₂ R] in
theorem Reproduces.test (h : Reproduces s R P w t M S e E j x c)
    (hr : r < S) (off : Outside (s j) w t x r) (ru : Restricted s w M r j u)
    (A : V → Prop) (n N y : V) :
    Supplied s R A n w N M e E j c y u ↔ SeedTest s P A n w N M j y r := by
  have replace (l : V) : (l < j ∧ Lookup s R w M e E j c u l) ↔
      (l < j ∧ OutputBit s P w M r l) :=
    and_congr_right (fun hl => h _ hr off _ ru _ hl)
  simp only [Supplied, SeedTest, Hybrid, replace]
  exact ⟨fun ⟨v, l, a, b⟩ => ⟨v, l, ⟨l, b⟩, a⟩, fun ⟨v, l, ⟨_, b⟩, a⟩ => ⟨v, l, a, b⟩⟩

end Lookup

section CubeInputs

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {s : V → V → V} {w t S M j x : V} {f : V → V}

structure Slice (s : V → V → V) (w t S M j x : V) (f : V → V) : Prop where
  bounded : Bounded₁ f
  formula : Relativized.level.DefinableFunction₁ f
  into : ∀ i < M, f i < S ∧ Outside (s j) w t x (f i)
  onto : ∀ r < S, Outside (s j) w t x r → ∃! i, i < M ∧ f i = r

theorem insert_input [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    (hs : Positions (s j) w t) (ht : Exponential t S) (x : V)
    {u : V} (hu : u < M) :
    ∃! r, r < S ∧ Outside (s j) w t x r ∧ Restricted s w M r j u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i => (∃ k < w, s j k = i ∧ digit k u = 1) ∨
    (¬∃ k < w, s j k = i) ∧ digit i x = 1
  have d : Relativized.level.DefinablePred F := by unfold F; definability
  obtain ⟨r, ⟨hr, bits⟩, _⟩ := bit_comprehension (P := F) ht
  have off : Outside (s j) w t x r := by
    intro i hi h
    apply digit_same
    rw [bits i hi]
    refine ⟨fun hit => Or.inr ⟨h, hit⟩, ?_⟩
    rintro (⟨k, hk, eq, _⟩ | ⟨_, hit⟩)
    · exact (h ⟨k, hk, eq⟩).elim
    · exact hit
  have inside : Restricted s w M r j u := by
    refine ⟨hu, ?_⟩
    intro k hk
    rw [bits _ (hs.inside k hk)]
    refine ⟨fun hit => Or.inl ⟨k, hk, rfl, hit⟩, ?_⟩
    rintro (⟨l, hl, eq, hit⟩ | ⟨h, _⟩)
    · rwa [hs.inj l hl k hk eq] at hit
    · exact (h ⟨k, hk, rfl⟩).elim
  refine ⟨r, ⟨hr, off, inside⟩, ?_⟩
  rintro r' ⟨hr', off', inside'⟩
  apply word_ext ht hr' hr
  intro i hi
  by_cases h : ∃ k < w, s j k = i
  · obtain ⟨k, hk, rfl⟩ := h
    exact (inside'.2 _ hk).symm.trans (inside.2 _ hk)
  · rw [← off' _ hi h, ← off _ hi h]

theorem Slice.inputs [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    (slice : Slice s w t S M j x f) (hs : Positions (s j) w t)
    (ht : Exponential t S) {u : V} (hu : u < M) :
    ∃! i, i < M ∧ Restricted s w M (f i) j u := by
  obtain ⟨r, ⟨hr, off, res⟩, un⟩ := insert_input hs ht x hu
  obtain ⟨i, ⟨hi, eq⟩, uniq⟩ := slice.onto r hr off
  refine ⟨i, ⟨hi, by rwa [eq]⟩, ?_⟩
  rintro k ⟨hk, h⟩
  exact uniq k ⟨hk, un _ ⟨(slice.into _ hk).1, (slice.into _ hk).2, h⟩⟩

/-- Count a predicate on the current words and transfer to the seed enumeration. -/
theorem Slice.count [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    {a : ℕ} {X : V} (slice : Slice s w t S M j x f)
    (hs : Positions (s j) w t) (ht : Exponential t S) (hm : Exponential w M)
    (room : CountRoom X a) (short : M ≤ (log X)^a)
    (P : V → Prop) [Relativized.level.DefinablePred P] (G : V → Prop)
    (matchval : ∀ i < M, ∀ u, Restricted s w M (f i) j u → (P u ↔ G i)) :
    ∃ v, CountOf M P v ∧ CountOf M G v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := slice.bounded
  have := slice.formula
  let B := fun u i => Restricted s w M (f i) j u
  have d : Relativized.level.DefinableRel B := by unfold B Restricted; definability
  have := (bit_defined P).1
  have := (bit_defined P).2
  obtain ⟨v, h, _⟩ := count_exists (P := P) room short
  refine ⟨v, h, sum_reindex (P := B) h room.pos (c := 0) room.cutoff_le short short
    (fun u _ => room.bit (P u)) (fun _ hu => slice.inputs hs ht hu) ?_ ?_⟩
  · intro i _
    obtain ⟨u, h, un⟩ := restricted_unique s hm (f i) j
    exact ⟨u, ⟨h.1, h⟩, fun _ l => un _ l.2⟩
  · intro u _ i hi b
    exact congrArg truthBit (propext (matchval i hi u b))

end CubeInputs

section Advantage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {P F G H : V → Prop} {M k W : V}

def Select (P G H : V → Prop) (i : V) : Prop :=
  (¬ P i ∧ G i) ∨ (P i ∧ H i)

instance select_defined [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] :
    Relativized.level.DefinablePred (Select P G H) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Select
  definability

def Advantage (P G H : V → Prop) (M W k : V) : Prop :=
  ∃ u v, CountOf M (Select P G H) u ∧ CountOf M (Select P H G) v ∧ W*v + k*M < W*u

def SampleGap (F G H : V → Prop) (M W k : V) : Prop :=
  ∃ u v, Sums M (twiceBit F) u ∧ Sums M (pairBit G H) v ∧ Apart (k*M) (W*u) (W*v)

lemma select_sum (P G H : V → Prop) (i : V) :
    (truthBit (Select P G H i) : V) + truthBit (Select P H G i) = pairBit G H i := by
  by_cases b : P i
  · simp [pairBit, Select, b, add_comm]
  · simp [pairBit, Select, b]

lemma signed_gap {u v : V} (gap : Apart (k*M) (W*(2*u)) (W*(u+v))) :
    W*v + k*M < W*u ∨ W*u + k*M < W*v := by
  unfold Apart at gap
  rw [two_mul, mul_add, mul_add, add_assoc, add_assoc] at gap
  exact gap.imp (add_lt_add_iff_left _ |>.mp) (add_lt_add_iff_left _ |>.mp)

variable {s : V → V → V} {w t S j x : V} {f : V → V}

/-- Transfer the discrepancy in either direction. The test with the true bit
has twice its count in the first sum and occurs once in the second sum. -/
theorem Slice.advantage [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H]
    {a : ℕ} {X : V} {L R : V → Prop}
    (slice : Slice s w t S M j x f) (hs : Positions (s j) w t)
    (ht : Exponential t S) (hm : Exponential w M)
    (room : CountRoom X a) (short : M ≤ (log X)^a)
    (gap : SampleGap F L R M W k)
    (tests : ∀ i < M, ∀ u, Restricted s w M (f i) j u →
      (G u ↔ L i) ∧ (H u ↔ R i) ∧ (F i ↔ Select P G H u)) :
    Advantage P G H M W k ∨ Advantage P H G M W k := by
  let B := fun i => OutputBit s P w M (f i) j
  have other (i : V) (hi : i < M) (u : V) (h : Restricted s w M (f i) j u) :
      Select P H G u ↔ Select B R L i := by
    obtain ⟨l, r, _⟩ := tests i hi u h
    simp only [Select, B, l, r, output_bit hm h]
  obtain ⟨u, cu, fu⟩ := slice.count hs ht hm room short (Select P G H) F
    (fun i hi y h => (tests i hi y h).2.2.symm)
  obtain ⟨v, cv, fv⟩ := slice.count hs ht hm room short (Select P H G) _ other
  obtain ⟨p, q, fp, gq, diff⟩ := gap
  have eq : p = 2*u := fp.unique (Sums.scale fu 2)
  have eq' : q = u+v := by
    apply gq.unique
    apply (Sums.add fu fv).congr
    intro i hi
    obtain ⟨y, h, _⟩ := restricted_unique s hm (f i) j
    obtain ⟨l, r, b⟩ := tests i hi y h
    rw [b, ← other i hi y h, select_sum, pairBit, pairBit, l, r]
  rw [eq, eq'] at diff
  rcases signed_gap diff with pos | neg
  · exact Or.inl ⟨u, v, cu, cv, pos⟩
  · exact Or.inr ⟨v, u, cv, cu, neg⟩

end Advantage

section FixedSample

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {s R : V → V → V} {P A : V → Prop} {f : V → V}
variable {X n w t e S N M E D j x y y₀ y₁ W k : V} {a : ℕ}

def BadSlice (s : V → V → V) (P A : V → Prop) (n w t N M S W k j y y₀ y₁ : V) : Prop :=
  ∃ x < S, ∃ f : V → V, Slice s w t S M j x f ∧
    SampleGap (fun i => SeedTest s P A n w N M (j+1) y (f i))
      (fun i => SeedTest s P A n w N M j y₀ (f i))
      (fun i => SeedTest s P A n w N M j y₁ (f i)) M W k

theorem WitnessFixing.sample (h : WitnessFixing s P A n w t N M S W j y y₀ y₁) :
    BadSlice s P A n w t N M S W 2 j y y₀ y₁ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨m, _, _, _, un, gap⟩ := h
  have slice (x : V) (hx : x < S) :
      Slice s w t S M j x (fun i => xorWord t S x (m i)) := by
    have d : Graph₁ (fun i => xorWord t S x (m i)) := by
      unfold xorWord
      definability
    exact ⟨d.1, d.2, (un _ hx).1, (un _ hx).2⟩
  rcases gap with ⟨x, hx, u, v, hu, hv, lt⟩ | ⟨x, hx, v, u, hv, hu, lt⟩
  · exact ⟨x, hx, _, slice x hx, u, v, hu, hv, Or.inl lt⟩
  · exact ⟨x, hx, _, slice x hx, u, v, hu, hv, Or.inr lt⟩

instance supplied_defined [Bounded₂ s] [Relativized.level.DefinableFunction₂ s]
    [Bounded₂ R] [Relativized.level.DefinableFunction₂ R] [Relativized.level.DefinablePred A]
    (n w N M e E j c y : V) :
    Relativized.level.DefinablePred (Supplied s R A n w N M e E j c y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Supplied
  definability

theorem BadSlice.tables [Bounded₂ R] [Relativized.level.DefinableFunction₂ R]
    [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A]
    (bad : BadSlice s P A n w t N M S W k j y y₀ y₁)
    (room : CountRoom X a) (short : M ≤ (log X)^a)
    (d : Design n w t e s) (hj : j < n) (ht : Exponential t S)
    (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n*E) D)
    (rank : ∀ m < M, MaskRank w m (R m))
    (h₀ : Force n j y y₀ False) (h₁ : Force n j y y₁ True) :
    ∃ c < D, let G := Supplied s R A n w N M e E j c
             Advantage P (G y₀) (G y₁) M W k ∨ Advantage P (G y₁) (G y₀) M W k := by
  have := d.bounded
  have := d.formula
  obtain ⟨x, _, f, slice, gap⟩ := bad
  obtain ⟨c, hc, rep⟩ := pack_overlap_tables (P := P) d hj hm he hd rank x S
  refine ⟨c, hc, slice.advantage (d.positions j hj) ht hm room short gap ?_⟩
  intro i hi u res
  obtain ⟨hr, off⟩ := slice.into i hi
  have a₀ := rep.test hr off res A n N y₀
  have a₁ := rep.test hr off res A n N y₁
  refine ⟨a₀, a₁, ?_⟩
  obtain ⟨z, o⟩ := seed_test_split (s := s) (P := P) (A := A) (M := M)
    (w := w) (r := f i) (N := N) h₀ h₁
  rw [output_bit hm res] at z o
  by_cases hit : P u
  · simpa only [Select, hit, not_true_eq_false, false_and, false_or, true_and] using
      (o hit).trans a₁.symm
  · simpa only [Select, hit, not_false_eq_true, true_and, false_and, or_false] using
      (z hit).trans a₀.symm

end FixedSample

section Predictor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {s R : V → V → V} {P A : V → Prop}
variable {X n w t e S N M E D j y y₀ y₁ W k : V} {a : ℕ}

def predictorSize (n N D : V) := N*(N*(n*D))

def predictorCode (n N j c l r : V) := ((c*n+j)*N+l)*N+r

def EvalTable (s R : V → V → V) (A : V → Prop) (n w N M e E p y u : V) : Prop :=
  Supplied s R A n w N M e E (p%n) (p/n) y u

def PredictL (s R : V → V → V) (A : V → Prop) (n w N M e E b u : V) : Prop :=
  EvalTable s R A n w N M e E (b/N/N) (b/N%N) u

def PredictR (s R : V → V → V) (A : V → Prop) (n w N M e E b u : V) : Prop :=
  EvalTable s R A n w N M e E (b/N/N) (b%N) u

def Predictable (G H : V → V → Prop) (P : V → Prop) (C M W k : V) : Prop :=
  ∃ b < C, Advantage P (G b) (H b) M W k

lemma join_lt {l r B C : V} (hl : l < B) (hr : r < C) : r*B+l < B*C := by
  rw [mul_comm r B, add_comm]
  exact pack_lt hl hr

theorem predictor_code {c : V} (hj : j < n) (hc : c < D)
    (hl : y₀ < N) (hr : y₁ < N) (s R : V → V → V) (A : V → Prop) (w M e E : V) :
    let b := predictorCode n N j c y₀ y₁
    b < predictorSize n N D ∧
    PredictL s R A n w N M e E b = Supplied s R A n w N M e E j c y₀ ∧
    PredictR s R A n w N M e E b = Supplied s R A n w N M e E j c y₁ := by
  refine ⟨join_lt hr (join_lt hl (join_lt hj hc)), ?_⟩
  constructor <;> funext u <;>
    simp only [PredictL, PredictR, EvalTable, predictorCode, div_mul_add _ _ hr,
      mod_mul_add_of_lt _ _ hr, div_mul_add _ _ hl, mod_mul_add_of_lt _ _ hl,
      div_mul_add _ _ hj, mod_mul_add_of_lt _ _ hj]

section Uniform
variable [Bounded₂ s] [Relativized.level.DefinableFunction₂ s] [Bounded₂ R] [Relativized.level.DefinableFunction₂ R]
variable [Relativized.level.DefinablePred A]

def PackedLookup (s R : V → V → V) (n w M e E p u l : V) : Prop :=
  Lookup s R w M e E (p%n) (p/n) u l

instance packed_lookup_defined (n w M e E : V) :
    Relativized.level.DefinableRel₃ (PackedLookup s R n w M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PackedLookup Lookup Address OverlapMask Common
  definability

instance table_eval_defined (n w N M e E : V) :
    Relativized.level.DefinableRel₃ (EvalTable s R A n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change Relativized.level.DefinableRel₃ (fun p y u => ∃ v < N, A v ∧ ∀ l < n, (digit l v = 1 ↔
    (l < p%n ∧ PackedLookup s R n w M e E p u l) ∨ (¬l < p%n ∧ digit l y = 1)))
  definability

instance predictL_defined (n w N M e E : V) :
    Relativized.level.DefinableRel (PredictL s R A n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PredictL
  definability

instance predictR_defined (n w N M e E : V) :
    Relativized.level.DefinableRel (PredictR s R A n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PredictR
  definability

end Uniform

theorem BadSlice.predict [Bounded₂ R] [Relativized.level.DefinableFunction₂ R]
    [Relativized.level.DefinablePred P] [Relativized.level.DefinablePred A]
    (bad : BadSlice s P A n w t N M S W k j y y₀ y₁)
    (room : CountRoom X a) (short : M ≤ (log X)^a)
    (d : Design n w t e s) (hj : j < n) (ht : Exponential t S)
    (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n*E) D)
    (rank : ∀ m < M, MaskRank w m (R m)) (l₀ : y₀ < N) (l₁ : y₁ < N)
    (h₀ : Force n j y y₀ False) (h₁ : Force n j y y₁ True) :
    Predictable (PredictL s R A n w N M e E) (PredictR s R A n w N M e E)
      P (predictorSize n N D) M W k := by
  obtain ⟨c, hc, adv⟩ := bad.tables room short d hj ht hm he hd rank h₀ h₁
  rcases adv with pos | neg
  · obtain ⟨lt, l, r⟩ := predictor_code hj hc l₀ l₁ s R A w M e E
    exact ⟨_, lt, by rw [l, r]; exact pos⟩
  · obtain ⟨lt, l, r⟩ := predictor_code hj hc l₁ l₀ s R A w M e E
    exact ⟨_, lt, by rw [l, r]; exact neg⟩

end Predictor

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Passes -/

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

/-! ## Hardness -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section DescriptionBounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X n N U V' M W k : V} {C : ℕ}

theorem CodingFor.shrink (h : CodingFor X U M W k) (le : V' ≤ U) :
    CodingFor X V' M W k := fun c hc => h c (hc.trans le)

lemma output_power (pos : 0 < X) (size : n ≤ (C : V)*log X) :
    ∃ N, Exponential n N ∧ N ≤ X^C := by
  obtain ⟨b, lb, hb, _⟩ := log_pos pos
  obtain ⟨N, ⟨ln, hn⟩, _⟩ := power_initial_segment (power_scale hb C) (show n ≤ log X*(C : V) by rwa [mul_comm])
  exact ⟨N, hn, ln.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) lb _)⟩

lemma batch_size (hn : Exponential n N) (le : N ≤ X^C) :
    X^4*((n+1)*N) ≤ X^(4+C*2) := by
  rw [pow_add X 4, pow_mul, sq]
  exact Arithmetic.mul_le_mul_left (times_le ((succ_le_iff_lt.mpr hn.lt).trans le) le)

lemma full_size (hn : Exponential n N) (le : N ≤ X^C) :
    predictorSize n N (N^16) ≤ X^(C*19) := by
  calc
    _ ≤ N*(N*(N*N^16)) :=
      Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hn.lt.le))
    _ = N^19 := by
      rw [pow_succ N 18, pow_succ N 17, pow_succ N 16]
      ac_rfl
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (Arithmetic.zero_le _) le _

lemma four_bits : Exponential (4 : V) ((16 : ℕ) : V) := by
  have h := standard_power (V := V) 4
  rw [show (2^4 : ℕ) = 16 from rfl, Nat.cast_ofNat] at h
  exact h

/-- Two instances of §5, one for each precision. Widths can be different. -/
def LocalCodes (X : V) (C K d : ℕ) : Prop :=
  (∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V)*ceilingLog (log X) ∧
    Exponential w M ∧ CodingFor X (X^(4+C*2)) M ((log X)^(d+10)) 2) ∧
  (∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V)*ceilingLog (log X) ∧
    Exponential w M ∧ CodingFor X (X^(C*19)) M ((log X)^d) 1)

end DescriptionBounds

section SectionSix

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X n : V}

def sixFloor (C K : ℕ) := 2 + 124*(2*124+4) + C + K
def sixDegree (K d : ℕ) := 2+d+(d+10+2*firstScale K) + 2*K
def sixThreshold (C K d : ℕ) :=
  firstThreshold K + 2^sixFloor C K + cutoff (sixDegree K d) 1

theorem six_sizes (C K d : ℕ) (large : (sixThreshold C K d : V) ≤ log X) :
    (firstThreshold K : V) ≤ log X ∧ CountRoom X (sixDegree K d) ∧
    2 ≤ ceilingLog (log X) ∧ (124 : V)*(2*124+4) ≤ ceilingLog (log X) ∧
    (C : V) ≤ ceilingLog (log X) ∧ (K : V) ≤ ceilingLog (log X) := by
  have large' : (firstThreshold K : V) + ((2^sixFloor C K : ℕ) : V) +
      (cutoff (sixDegree K d) 1 : V) ≤ log X := by
    simpa only [sixThreshold, Nat.cast_add] using large
  have big := le_trans le_self_add large'
  have first := le_trans le_self_add big
  obtain ⟨_, room, U, hu, low, _⟩ := first_threshold K first
  have fl := ((standard_power (sixFloor C K)).monotone_le_iff hu).mpr
    (le_trans le_add_self (big.trans low))
  have fl' : (2 : V)+124*(2*124+4)+(C : V)+(K : V) ≤ ceilingLog (log X) := by
    simpa only [sixFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using fl
  have both := le_trans le_self_add fl'
  have left := le_trans le_self_add both
  exact ⟨first, ⟨room.large, le_trans le_add_self large'⟩, le_trans le_self_add left,
    le_trans le_add_self left, le_trans le_add_self both, le_trans le_add_self fl'⟩

/-- Equation (9), in arbitrary models, assuming the per-bit input from §5.
D is chosen before A. The same r supplies all suffix values and all tree nodes. -/
theorem section_six (C K d : ℕ) (hc : 1 ≤ C)
    (large : (sixThreshold C K d : V) ≤ log X) (length : n ≤ (C : V)*log X)
    (codes : LocalCodes X C K d) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧ D ≤ (log X)^(d+10+2*firstScale K) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r := by
  obtain ⟨big, room, base, floor, cl, kl⟩ := six_sizes C K d large
  obtain ⟨⟨w₁, M₁, l₁, u₁, hm₁, code₁⟩, w, M, l, u, hm, code₂⟩ := codes
  obtain ⟨N, hn, bound⟩ := output_power room.pos length
  obtain ⟨high, _, U, hu, _, cap, _⟩ := first_threshold K big
  have width : w ≤ ceilingLog (log X)^2 := by
    rw [sq]
    exact u.trans (Arithmetic.mul_le_mul_right kl)
  have short : M ≤ (log X)^(sixDegree K d) := by
    obtain ⟨M', hm', small⟩ := scaled_length hu cap high K
      (show w ≤ ceilingLog (log X)*(K : V) by rwa [mul_comm])
    rw [hm'.uniq hm] at small
    exact small.trans (pow_le_pow_right₀ (one_lt_two.le.trans high) (Nat.le_add_left _ _))
  have hc' : (1 : V) ≤ (C : V) := by simpa using (Nat.cast_le (α := V)).mpr hc
  obtain ⟨B, _, _, positive, size, design⟩ := second_design room hm short
    (lt_of_lt_of_le one_lt_two high) floor base hc' cl width length (one_lt_two.le.trans (base.trans l))
  obtain ⟨b, _, hb, _⟩ := log_pos room.pos
  obtain ⟨S, ⟨_, ht⟩, _⟩ := power_initial_segment hb (cube_lengths positive size).1
  obtain ⟨D, pd, small, all⟩ := two_pass_counting K d big room (Nat.le_add_right _ _)
    l₁ u₁ hm₁ positive size design ht hn hm four_bits (power_scale hn 16) short
    (code₁.shrink (batch_size hn bound)) (code₂.shrink (full_size hn bound))
  exact ⟨N, D, hn, bound, pd, small, all⟩

end SectionSix

section MessageSizes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X H b B R v : V} {q : ℕ}

def messageFactor (C : ℕ) := 2^20*(C+1)
noncomputable def messageLength (X : V) (C : ℕ) := log X * (messageFactor C : V)

theorem message_power (C : ℕ) (pos : 0 < X) : ∃ B, Exponential (messageLength X C) B := by
  obtain ⟨U, _, hu, _⟩ := log_pos pos
  exact ⟨_, power_scale hu _⟩

lemma locations_bound (base : 2 ≤ H) (size : b ≤ H^2) :
    (b+1)*b < H^12 := by
  have hh : 1 < H := lt_of_lt_of_le one_lt_two base
  have le : 1 ≤ H^2 := one_le_pow₀ hh.le
  have left : b+1 ≤ H^3 := calc
    _ ≤ H^2+H^2 := (add_le_add_left size 1).trans (add_le_add_right le _)
    _ = 2*H^2 := (two_mul _).symm
    _ ≤ H*H^2 := Arithmetic.mul_le_mul_right base
    _ = H^3 := by rw [pow_succ H 2, mul_comm]
  apply lt_of_le_of_lt (times_le left size)
  rw [← pow_add]
  exact pow_lt_pow_right₀ hh (by decide)

theorem message_space (C : ℕ) (base : 2 ≤ log X)
    (fit : 2*(q+1) ≤ messageFactor C) (hb : Exponential (messageLength X C) B) :
    X^q * X ≤ B := by
  have one := one_lt_two.le.trans base
  obtain ⟨U, _, hu, lt⟩ := log_pos (lt_of_lt_of_le (zero_lt_one.trans_le one) (log_le_self X))
  have small : log X+1 ≤ log X*2 := by rw [mul_two]; exact add_le_add_right one _
  have f : (2 : V)*((q+1 : ℕ) : V) ≤ (messageFactor C : V) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := V)).mpr fit
  have le : (log X+1)*((q+1 : ℕ) : V) ≤ messageLength X C := by
    apply le_trans (Arithmetic.mul_le_mul_right small)
    rw [mul_assoc]
    exact Arithmetic.mul_le_mul_left f
  rw [← pow_succ]
  exact (pow_le_pow_left₀ (Arithmetic.zero_le _) lt.le _).trans
    ((power_scale hu.succ (q+1)).monotone_le hb le)

theorem message_locations (C : ℕ) (base : 2 ≤ log X)
    (big : (messageFactor C : V) ≤ log X) :
    0 < messageLength X C ∧ (messageLength X C+1)*messageLength X C < (log X)^12 := by
  have m : (0 : V) < (messageFactor C : V) := by
    have h : 0 < messageFactor C := by unfold messageFactor; omega
    simpa using (Nat.cast_lt (α := V)).mpr h
  exact ⟨mul_pos (lt_of_lt_of_le zero_lt_two base) m, locations_bound base
    (by rw [sq]; exact Arithmetic.mul_le_mul_left big)⟩

lemma rate_to_count (h : 0 < H) (rate : H^12*v ≤ R) : v ≤ R/H^12 := by
  have e := div_monotone rate (H^12)
  rwa [div_mul_right _ (pow_pos h 12)] at e

lemma rate_to_total {m : V} (h : 0 < R) (size : m < H^12) : m*(R/H^12) < R := by
  rcases (Arithmetic.zero_le (R/H^12)).eq_or_lt with z | pos
  · rwa [← z, mul_zero]
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right size pos) (mul_div_le _ _)

end MessageSizes

section Pointwise

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X N M W k b B : V} {C q : ℕ}

/-- A test for a unique candidate q and its bit at zero must work with a
key below X. R counts the possible random choices. The field construction
is still needed to supply this hypothesis. -/
def Pointwise (Test : V → V → V → V → Prop) (One : V → Prop)
    (Y : V → V → Prop) (X b p : V) (a : ℕ) : Prop :=
  ∃ R, 0 < R ∧ R ≤ (log X)^a ∧
    ∃ (key : V → V) (bad : V → V → Prop),
      (∀ j < R, key j < X) ∧ Relativized.level.DefinableRel bad ∧
      (∀ i < (b+1)*b, ∃ v, CountOf R (bad i) v ∧ (log X)^12*v ≤ R) ∧
      ∀ j < R, ∀ i ≤ b, ∀ l < b, ¬bad (i*b+l) j →
        ∃ q < X, Test p (key j) (i*b+l) q ∧
          (∀ r < X, Test p (key j) (i*b+l) r → r = q) ∧
          ∀ y, Y y i → (One q ↔ digit l y = 1)

/-- The polynomial coefficient vectors and anchor data fit below X.
The candidate check is fixed before the message, with no advice from it. -/
def PointCode (X M W : V) (C q : ℕ) : Prop :=
  ∀ (G H : V → V → Prop), Relativized.level.DefinableRel G → Relativized.level.DefinableRel H →
    ∃ (a : ℕ) (Test : V → V → V → V → Prop) (One : V → Prop),
      12 ≤ a ∧ CountRoom X a ∧ Relativized.level.DefinableRel₄ Test ∧ Relativized.level.DefinablePred One ∧
      ∀ B, Exponential (messageLength X C) B →
        ∀ Y : V → V → Prop, Relativized.level.DefinableRel Y → WordTable Y B (messageLength X C) →
          ∃ P : V → Prop, Relativized.level.DefinablePred P ∧ ∀ p < X^q,
            Advantage P (G p) (H p) M W 1 → Pointwise Test One Y X (messageLength X C) p a

lemma Advantage.lower {P G H : V → Prop} (h : Advantage P G H M W k) (hk : 1 ≤ k) :
    Advantage P G H M W 1 := by
  obtain ⟨u, v, cu, cv, lt⟩ := h
  exact ⟨u, v, cu, cv, lt_of_le_of_lt (add_le_add_right (Arithmetic.mul_le_mul_right hk) _) lt⟩

theorem PointCode.coding (localCode : PointCode X M W C q)
    (base : 2 ≤ log X) (big : (messageFactor C : V) ≤ log X)
    (fit : 2*(q+1) ≤ messageFactor C) (hk : 1 ≤ k) :
    CodingFor X (X^q) M W k := by
  intro L le G H dG dH
  obtain ⟨a, Test, One, deg, room, test, one, encode⟩ := localCode G H dG dH
  obtain ⟨B, hb⟩ := message_power C room.pos
  obtain ⟨pos, size⟩ := message_locations C base big
  have short := size.le.trans (pow_le_pow_right₀ (one_lt_two.le.trans base) deg)
  have space := (Arithmetic.mul_le_mul_right le).trans (message_space C base fit hb)
  refine ⟨a, room, _, B, X, X, pos, hb, short, space, Test, One, test, one, ?_⟩
  intro Y dy valid
  obtain ⟨P, dp, localBound⟩ := encode B hb Y dy valid
  refine ⟨P, dp, ?_⟩
  intro p hp adv
  obtain ⟨R, pr, small, key, bad, bound, db, rate, ok⟩ :=
    localBound p (lt_of_lt_of_le hp le) (adv.lower hk)
  refine ⟨R, R/((log X)^12), small, rate_to_total pr size, key, bad, bound, db, ?_, ok⟩
  intro i hi
  obtain ⟨v, count, good⟩ := rate i hi
  exact ⟨v, rate_to_count (lt_of_lt_of_le zero_lt_two base) good, count⟩

def HasPointCode (X : V) (C K d q : ℕ) : Prop :=
  ∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V)*ceilingLog (log X) ∧
    Exponential w M ∧ PointCode X M ((log X)^d) C q

/-- Both passes of §6 under the stated local input at precisions d+10 and d.
No design, seed oracle, compression, global decoder, or tree is a hypothesis. -/
theorem section_six_from_pointwise {n : V} (C K d : ℕ) (hc : 1 ≤ C)
    (large : (sixThreshold C K d : V) ≤ log X)
    (big : (messageFactor C : V) ≤ log X) (length : n ≤ (C : V)*log X)
    (first : HasPointCode X C K (d+10) (4+C*2))
    (second : HasPointCode X C K d (C*19)) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧ D ≤ (log X)^(d+10+2*firstScale K) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r := by
  have base := (first_threshold K (six_sizes C K d large).1).1
  obtain ⟨v, U, lv, uv, hv, code₁⟩ := first
  obtain ⟨w, M, lw, uw, hm, code₂⟩ := second
  exact section_six C K d hc large length
    ⟨⟨v, U, lv, uv, hv, code₁.coding base big (by unfold messageFactor; omega) one_lt_two.le⟩,
      w, M, lw, uw, hm, code₂.coding base big (by unfold messageFactor; omega) le_rfl⟩

end Pointwise

section Subtree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {L N i z : V}

noncomputable def branch (L i z : V) := (L+i)*level z + (z-level z)

theorem branch_children (L i : V) (hz : 0 < z) :
    branch L i (2*z) = 2*branch L i z ∧ branch L i (2*z+1) = 2*branch L i z + 1 := by
  have ge := (level_spec hz).1
  have r : 2*z+1 - level (2*z+1) = 2*(z-level z) + 1 := by
    rw [level_right hz, add_comm (2*z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_comm 1, Arithmetic.mul_sub ge]
  unfold branch
  rw [level_left hz, ← Arithmetic.mul_sub ge, r, level_right hz, mul_left_comm (L+i) 2,
    mul_add, add_assoc]
  exact ⟨rfl, rfl⟩

lemma branch_level (hi : i < L) (hz : 0 < z) :
    0 < branch L i z ∧ branch L i z < (2*L)*level z := by
  have low := lt_of_le_of_lt (Arithmetic.zero_le _) hi
  have l : z-level z < level z :=
    (Arithmetic.tsub_lt_iff_left (level_spec hz).1).mpr (by rw [← two_mul]; exact (level_spec hz).2)
  have lim : L+i < 2*L := by rw [two_mul]; exact add_lt_add_right hi _
  exact ⟨lt_of_lt_of_le (mul_pos (lt_of_lt_of_le low le_self_add) (level_pow z).range_pos)
      le_self_add, by rw [mul_comm (2*L)]; exact join_lt l lim⟩

lemma branch_range (hi : i < L) (hn : Pow2 N) (hz : 0 < z) (lt : z < 2*N) :
    0 < branch L i z ∧ branch L i z < 2*(L*N) := by
  have le : level z ≤ N := ((level_pow z).range_pow2.le_iff_lt_two hn).mpr
    (lt_of_le_of_lt (level_spec hz).1 lt)
  have h := branch_level hi hz
  exact ⟨h.1, by rw [← mul_assoc]; exact lt_of_lt_of_le h.2 (Arithmetic.mul_le_mul_left le)⟩

lemma branch_inside (hi : i < L) (hn : Pow2 N) (hz : 0 < z) (lt : z < N) :
    0 < branch L i z ∧ branch L i z < L*N := by
  have le : 2*level z ≤ N := ((level_pow z).succ.range_pow2.le_iff_lt_two hn).mpr
    (mul_lt_mul_of_pos_left (lt_of_le_of_lt (level_spec hz).1 lt) zero_lt_two)
  have h := branch_level hi hz
  rw [mul_comm 2 L, mul_assoc] at h
  exact ⟨h.1, lt_of_lt_of_le h.2 (Arithmetic.mul_le_mul_left le)⟩

lemma branch_leaf (L i : V) (hn : Pow2 N) {y : V} (hy : y < N) :
    branch L i (N+y) = L*N+(i*N+y) := by
  have l : N+y < 2*N := by rw [two_mul]; exact add_lt_add_right hy _
  rw [branch, level_eq hn le_self_add l, add_tsub_cancel_left, add_mul, add_assoc]

theorem SeedRow.subtree {p : V → V} {A : V → Prop} {D η : V}
    (row : SeedRow (L*N) D η A p) (hi : i < L) (hn : Pow2 N) :
    SeedRow N D η (fun y => A (i*N+y)) (fun z => p (branch L i z)) := by
  constructor
  · intro z hz lt
    have h := branch_range hi hn hz lt
    exact row.bound _ h.1 h.2
  · intro y hy
    have lim : i*N+y < L*N := by rw [mul_comm L N]; exact join_lt hy hi
    rw [branch_leaf L i hn hy, row.leaf _ lim]
  · have step (z : V) (hz : 0 < z) := branch_children L i hz
    constructor
    · intro z hz lt
      have h := branch_inside hi hn hz lt
      simp only [(step z hz).1, (step z hz).2]
      exact row.tree.1 _ h.1 h.2
    · intro z hz lt
      have h := branch_inside hi hn hz lt
      simp only [(step z hz).1, (step z hz).2]
      exact row.tree.2 _ h.1 h.2

end Subtree

section UniformSix

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X m n L N D W : V}

theorem estimates_oracle (hl : Exponential m L) (hn : Exponential n N)
    (all : ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A (m+n) (L*N) D W r) :
    SeedOracle N (W*D) D L := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro F df
  let A := fun u => F (u/N) (u%N)
  have da : Relativized.level.DefinablePred A := by unfold A; definability
  obtain ⟨r, est⟩ := all A da
  have := est.bounded
  have := est.formula
  let p := asTree (hl.add_mul hn) W r
  let T := fun i z => p (branch L i z)
  have d : Graph₂ T := by
    unfold T p asTree branch
    definability
  refine ⟨T, d.1, d.2, ?_⟩
  intro i hi
  have row := (est.tree (hl.add_mul hn)).subtree hi hn.range_pow2
  refine ⟨row.bound, ?_, row.tree⟩
  intro y hy
  have l := row.leaf _ hy
  simpa only [A, div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy] using l

/-- Uniform version for §7 and later. Both parameter and leaf lengths
can be nonstandard. The total bit length is charged against C·log X. -/
theorem section_six_uniform (C K d : ℕ) (hc : 1 ≤ C)
    (large : (sixThreshold C K d : V) ≤ log X)
    (big : (messageFactor C : V) ≤ log X) (length : m+n ≤ (C : V)*log X)
    (first : HasPointCode X C K (d+10) (4+C*2))
    (second : HasPointCode X C K d (C*19)) :
    ∃ L N D, Exponential m L ∧ Exponential n N ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale K) ∧ SeedOracle N ((log X)^d*D) D L := by
  obtain ⟨B, D, hb, _, pos, small, all⟩ :=
    section_six_from_pointwise C K d hc large big length first second
  obtain ⟨L, ⟨_, hl⟩, _⟩ := power_initial_segment hb (show m ≤ m+n from le_self_add)
  obtain ⟨N, ⟨_, hn⟩, _⟩ := power_initial_segment hb (show n ≤ m+n from le_add_self)
  rw [hb.uniq (hl.add_mul hn)] at all
  exact ⟨L, N, D, hl, hn, pos, small, estimates_oracle hl hn all⟩

end UniformSix

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
