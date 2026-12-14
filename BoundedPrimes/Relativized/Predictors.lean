import BoundedPrimes.Relativized.Schedules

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
