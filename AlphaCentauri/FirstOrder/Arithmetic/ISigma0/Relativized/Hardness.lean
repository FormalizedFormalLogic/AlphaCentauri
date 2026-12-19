module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.Relativized.Designs
/-! # Hardness

Predictors and the hardness of description bounds for the relativized argument.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V]
    [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction]

section Generator

variable {n w N M j r y u : V} {f : V → V → V} {P Q : V → Prop}

/-- Coordinate order is the supplied order, including for nonstandard `w`. -/
def Restricted (f : V → V → V) (w M r j u : V) : Prop :=
  u < M ∧ ∀ i < w, (digit i u = 1 ↔ digit (f j i) r = 1)

def OutputBit (f : V → V → V) (P : V → Prop) (w M r j : V) : Prop :=
  ∃ u < M, Restricted f w M r j u ∧ P u

def Hybrid (f : V → V → V) (P : V → Prop) (n w N M j y r v : V) : Prop :=
  v < N ∧ ∀ i < n, (digit i v = 1 ↔
    (i < j ∧ OutputBit f P w M r i) ∨ (¬i < j ∧ digit i y = 1))

def SeedTest (f : V → V → V) (P Q : V → Prop) (n w N M j y r : V) : Prop :=
  ∃ v < N, Hybrid f P n w N M j y r v ∧ Q v

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma hybrid_zero (hy : y < N) (f : V → V → V) (P : V → Prop) (n w M r : V) :
    Hybrid f P n w N M 0 y r y := by
  use hy
  intro i _
  simp

variable [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]

lemma restricted_unique (f : V → V → V) [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
    (hm : Exponential w M) (r j : V) : ∃! u, Restricted f w M r j u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : 𝚺ᴿ₀.DefinablePred (fun i ↦ digit (f j i) r = 1) := by definability
  exact bit_comprehension (P := fun i ↦ digit (f j i) r = 1) hm

lemma output_bit (hm : Exponential w M) (h : Restricted f w M r j u) :
    OutputBit f P w M r j ↔ P u := by
  constructor
  · rintro ⟨v, _, h', hit⟩
    rwa [(restricted_unique f hm r j).unique h' h] at hit
  · intro hit
    exact ⟨u, h.1, h, hit⟩

variable [𝚺ᴿ₀.DefinablePred P]

instance output_defined (w M : V) : 𝚺ᴿ₀.DefinableRel (OutputBit f P w M) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold OutputBit Restricted
  definability

lemma hybrid_unique (hn : Exponential n N) (w M j y r : V) :
    ∃! v, Hybrid f P n w N M j y r v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i ↦ (i < j ∧ OutputBit f P w M r i) ∨ (¬i < j ∧ digit i y = 1)
  have d : 𝚺ᴿ₀.DefinablePred F := by unfold F; definability
  exact bit_comprehension (P := F) hn

lemma seed_test_zero (hn : Exponential n N) (hy : y < N) (w M r : V) :
    SeedTest f P Q n w N M 0 y r ↔ Q y := by
  have h := hybrid_zero hy f P n w M r
  constructor
  · rintro ⟨v, _, hv, hit⟩
    rwa [(hybrid_unique hn w M 0 y r).unique hv h] at hit
  · intro hit
    exact ⟨_, hy, h, hit⟩

/-- Pack the index `(j, y)` as `j * N + y`. -/
def SeedFamily (f : V → V → V) (P Q : V → Prop) (n w N M c r : V) : Prop :=
  SeedTest f P Q n w N M (c / N) (c % N) r

instance seed_family_defined [𝚺ᴿ₀.DefinablePred Q] (n w N M : V) :
    𝚺ᴿ₀.DefinableRel (SeedFamily f P Q n w N M) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SeedFamily SeedTest Hybrid
  definability

end Generator

section Hybrids

variable {a : ℕ} {X k u e B z n w N M S j y : V}
variable {f : V → V → V} {P P₁ : V → Prop} {f₀ : V → V → V}

structure HybridTrees (f : V → V → V) (P P₁ : V → Prop)
    (n w N M S : V) (f₀ : V → V → V) : Prop where
  bounded : Bounded₂ f₀
  formula : 𝚺ᴿ₀.DefinableFunction₂ f₀
  nodes : ∀ j ≤ n, ∀ y < N,
    (∀ z, 0 < z → z < 2 * S → f₀ (j * N + y) z ≤ S) ∧
    (∀ r < S, f₀ (j * N + y) (S + r) = S * truthBit (SeedTest f P P₁ n w N M j y r)) ∧
    AverageTree S 0 (f₀ (j * N + y)) ∧
    CountOf S (SeedTest f P P₁ n w N M j y) (f₀ (j * N + y) 1)

lemma hybrid_trees [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
    [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred P₁]
    (room : CountRoom X a) (hs : Exponential (w * u) S)
    (short : S ≤ (log X) ^ a) (M : V) :
    ∃ f₀ : V → V → V, HybridTrees f P P₁ n w N M S f₀ := by
  let F := SeedFamily f P P₁ n w N M
  obtain ⟨f₀, b, d, h⟩ := seed_trees F ((n + 1) * N) hs room.pos
    (cutoff_step (c := 0) room.cutoff_le) short
  use f₀
  use b, d
  intro j hj y hy
  have lt : j * N + y < (n + 1) * N := by
    simpa only [add_comm, mul_comm] using pack_lt hy (le_iff_lt_succ.mp hj)
  have eq (r : V) : F (j * N + y) r ↔ SeedTest f P P₁ n w N M j y r := by
    unfold F SeedFamily
    rw [div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy]
  obtain ⟨bound, leaf, tree, count⟩ := h _ lt
  refine ⟨bound, ?_, tree, count.congr ?_⟩
  · intro r hr
    by_cases hit : F (j * N + y) r
    · simp [truthBit, (eq r).mp hit, (leaf r hr).1 hit]
    · simp [truthBit, mt (eq r).mpr hit, (leaf r hr).2 hit]
  · intro r _
    exact congrArg truthBit (propext (eq r))

lemma HybridTrees.start [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
    [𝚺ᴿ₀.DefinablePred P] (trees : HybridTrees f P P₁ n w N M S f₀)
    (hn : Exponential n N) (hy : y < N) : f₀ y 1 = S * truthBit (P₁ y) := by
  have count := (trees.nodes 0 (Arithmetic.zero_le n) y hy).2.2.2
  rw [zero_mul, zero_add] at count
  exact (Sums.congr count (g := fun _ ↦ truthBit (P₁ y))
    (fun r _ ↦ congrArg truthBit (propext (seed_test_zero hn hy w M r)))).unique
      (sum_constant S _)

lemma InitialPass.hybrids (h : InitialPass X k u n w e B z S N a)
    (P P₁ : V → Prop) [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred P₁] :
    ∃ M ≤ S, Exponential w M ∧ ∃ f₀ : V → V → V,
      HybridTrees (wordSets k u w B z) P P₁ n w N M S f₀ := by
  have := h.design.bounded
  have := h.design.formula
  obtain ⟨M, l, hm⟩ := h.masks
  use M
  exact ⟨l, hm, hybrid_trees h.room h.seed h.short M⟩

end Hybrids

section ScaledTree

variable {a : ℕ} {S X o t w M : V} {f₀ f₁ f₂ : V → V}

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma times_exact (h : AverageTree S 0 f₀) (o : V) :
    AverageTree S 0 (fun z ↦ o * f₀ z) := by
  constructor
  · intro z hz lz
    have hle := Arithmetic.mul_le_mul_left (a := o) (h.1 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using hle
  · intro z hz lz
    have hle := Arithmetic.mul_le_mul_left (a := o) (h.2 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using hle

def LocalGap (t S M : V) (m f₀ f₁ : V → V) (o : V) : Prop :=
  ∃ y < S, ∃ u v,
    Sums M (fun j ↦ f₀ (xorWord t S y (m j))) u ∧
    Sums M (fun j ↦ f₁ (xorWord t S y (m j))) v ∧ o * v + 2 * M < o * u

/-- Cancel the leaf scale `S` from the discrepancy. -/
lemma cancel_leaves {f g m : V → V}
    (ht : Exponential t S)
    (pf : ∀ i < S, f₀ (S + i) = S * (o * f i))
    (qg : ∀ i < S, f₁ (S + i) = S * (o * g i))
    (count : ∀ y < S, (∃ u, Sums M (fun j ↦ f (xorWord t S y (m j))) u) ∧
                     (∃ v, Sums M (fun j ↦ g (xorWord t S y (m j))) v))
    (gap : LeafGap t S M (2 * S) m f₀ f₁) : LocalGap t S M m f g o := by
  obtain ⟨y, hy, x, z, hx, hz, lt⟩ := gap
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := count y hy
  have e : x = S * (o * u) :=
    (hx.congr (g := fun j ↦ S * (o * f (xorWord t S y (m j))))
      (fun j _ ↦ pf _ (xor_bits ht hy (m j)).1)).unique ((hu.scale o).scale S)
  have e' : z = S * (o * v) :=
    (hz.congr (g := fun j ↦ S * (o * g (xorWord t S y (m j))))
      (fun j _ ↦ qg _ (xor_bits ht hy (m j)).1)).unique ((hv.scale o).scale S)
  use y
  refine ⟨hy, u, v, hu, hv, (mul_lt_mul_iff_right₀ ht.range_pos).mp ?_⟩
  rw [e, e'] at lt
  simpa only [mul_add, mul_assoc, mul_comm, mul_left_comm] using lt

lemma scaled_discrepancy [Bounded₁ f₀] [𝚺ᴿ₀.DefinableFunction₁ f₀]
    [Bounded₁ f₁] [𝚺ᴿ₀.DefinableFunction₁ f₁] [Bounded₁ f₂]
    [𝚺ᴿ₀.DefinableFunction₁ f₂]
    (m : V → V) [Bounded₁ m] [𝚺ᴿ₀.DefinableFunction₁ m]
    (ht : Exponential t S) (hm : Exponential w M) (hle : M ≤ S)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (short : S ≤ (log X) ^ a) (scale : o ≤ X)
    (b : ∀ z, 0 < z → z < 2 * S → f₀ z ≤ S ∧ f₁ z ≤ S ∧ f₂ z ≤ S)
    (hp : AverageTree S 0 f₀) (hq : AverageTree S 0 f₁) (hr : AverageTree S 0 f₂)
    (gap : Apart (2 * S) (2 * (o * f₀ 1)) (o * f₁ 1 + o * f₂ 1)) :
    LeafGap t S M (2 * S) m (fun z ↦ 2 * (o * f₀ z)) (fun z ↦ o * f₁ z + o * f₂ z) ∨
    LeafGap t S M (2 * S) m (fun z ↦ o * f₁ z + o * f₂ z) (fun z ↦ 2 * (o * f₀ z)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : Graph₁ (fun z ↦ o * f₀ z) := by definability
  have dq : Graph₁ (fun z ↦ o * f₁ z) := by definability
  have dr : Graph₁ (fun z ↦ o * f₂ z) := by definability
  have := dp.bound
  have := dp.graph
  have := dq.bound
  have := dq.graph
  have := dr.bound
  have := dr.graph
  have h2 : 2 ≤ X := by simpa only [one_add_one_eq_two] using succ_le_iff_lt.mpr room.large
  have bound : 2 * (o * S) < X ^ (2 + 1 : ℕ) := by
    have hS := short_lt room.pos room.cutoff_le short
    rw [← mul_assoc, pow_succ, sq]
    exact lt_of_le_of_lt (Arithmetic.mul_le_mul_right
      ((Arithmetic.mul_le_mul_right h2).trans (Arithmetic.mul_le_mul_left scale)))
      (mul_lt_mul_of_pos_left hS (mul_pos room.pos room.pos))
  apply xor_discrepancy (p := fun z ↦ o * f₀ z) (q := fun z ↦ o * f₁ z) (r := fun z ↦ o * f₂ z)
    m ht room.pos big (hle.trans short) hm.range_pos bound _ (times_exact hp o)
    (times_exact hq o) (times_exact hr o)
  · simpa using gap
  · intro z hz lz
    obtain ⟨l, h, k⟩ := b z hz lz
    exact ⟨Arithmetic.mul_le_mul_left l, Arithmetic.mul_le_mul_left h, Arithmetic.mul_le_mul_left k⟩

end ScaledTree

section LocalGap

variable {a : ℕ} {S X o t w M : V} {h k f₀ : V → V} {Q P₁ P₂ : V → Prop}

noncomputable def twiceBit (Q : V → Prop) (i : V) : V := 2 * truthBit (Q i)
noncomputable def pairBit (P₁ P₂ : V → Prop) (i : V) : V := truthBit (P₁ i) + truthBit (P₂ i)

def LocalDiscrepancy (t S M : V) (m : V → V) (Q P₁ P₂ : V → Prop) (o : V) : Prop :=
  LocalGap t S M m (twiceBit Q) (pairBit P₁ P₂) o ∨
  LocalGap t S M m (pairBit P₁ P₂) (twiceBit Q) o

lemma masked_count (m : V → V) [Bounded₁ m] [𝚺ᴿ₀.DefinableFunction₁ m]
    (room : CountRoom X a) (short : M ≤ (log X) ^ a) (t S y : V)
    (Q : V → Prop) [𝚺ᴿ₀.DefinablePred Q] :
    ∃ u, Sums M (fun j ↦ truthBit (Q (xorWord t S y (m j)))) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun j ↦ Q (xorWord t S y (m j))
  have d : 𝚺ᴿ₀.DefinablePred P := by unfold P xorWord; definability
  exact (count_exists (P := P) room short).exists

lemma exact_local_gap [Bounded₁ h] [𝚺ᴿ₀.DefinableFunction₁ h]
    [Bounded₁ k] [𝚺ᴿ₀.DefinableFunction₁ k] [Bounded₁ f₀]
    [𝚺ᴿ₀.DefinableFunction₁ f₀]
    [𝚺ᴿ₀.DefinablePred Q] [𝚺ᴿ₀.DefinablePred P₁]
    [𝚺ᴿ₀.DefinablePred P₂]
    (m : V → V) [Bounded₁ m] [𝚺ᴿ₀.DefinableFunction₁ m]
    (ht : Exponential t S) (hm : Exponential w M) (hle : M ≤ S)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (short : S ≤ (log X) ^ a) (scale : o ≤ X)
    (b : ∀ z, 0 < z → z < 2 * S → h z ≤ S ∧ k z ≤ S ∧ f₀ z ≤ S)
    (hp : AverageTree S 0 h) (hq : AverageTree S 0 k) (hr : AverageTree S 0 f₀)
    (fp : ∀ i < S, h (S + i) = S * truthBit (Q i))
    (gq : ∀ i < S, k (S + i) = S * truthBit (P₁ i))
    (hr' : ∀ i < S, f₀ (S + i) = S * truthBit (P₂ i))
    (gap : Apart (2 * S) (2 * (o * h 1)) (o * k 1 + o * f₀ 1)) :
    LocalDiscrepancy t S M m Q P₁ P₂ o := by
  have f (i : V) (hi : i < S) : 2 * (o * h (S + i)) = S * (o * twiceBit Q i) := by
    rw [fp i hi, twiceBit]
    ac_rfl
  have g (i : V) (hi : i < S) :
      o * k (S + i) + o * f₀ (S + i) = S * (o * pairBit P₁ P₂ i) := by
    rw [gq i hi, hr' i hi, pairBit, ← mul_add, ← mul_add, mul_left_comm]
  have sums (y : V) (_ : y < S) :
      (∃ u, Sums M (fun j ↦ twiceBit Q (xorWord t S y (m j))) u) ∧
      (∃ v, Sums M (fun j ↦ pairBit P₁ P₂ (xorWord t S y (m j))) v) := by
    obtain ⟨_, sf⟩ := masked_count m room (hle.trans short) t S y Q
    obtain ⟨_, sg⟩ := masked_count m room (hle.trans short) t S y P₁
    obtain ⟨_, sh⟩ := masked_count m room (hle.trans short) t S y P₂
    exact ⟨⟨_, sf.scale 2⟩, ⟨_, sg.add sh⟩⟩
  rcases scaled_discrepancy m ht hm hle room big short scale b hp hq hr gap with pos | neg
  · exact Or.inl (cancel_leaves ht f g sums pos)
  · exact Or.inr (cancel_leaves ht g f (fun y hy ↦ (sums y hy).symm) neg)

end LocalGap

section HybridFailure

variable {a : ℕ} {S X u t w M n N e j y y₀ y₁ : V}
variable {f g : V → V → V} {P Q : V → Prop}

instance seed_test_defined [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
    [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred Q] (n w N M j y : V) :
    𝚺ᴿ₀.DefinablePred (SeedTest f P Q n w N M j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SeedTest Hybrid
  definability

def HybridFailure (N S u : V) (g : V → V → V) (j y y₀ y₁ : V) : Prop :=
  Apart (2 * S) (2 * (u * g ((j + 1) * N + y) 1)) (u * g (j * N + y₀) 1 + u * g (j * N + y₁) 1)

def WitnessFixing (f : V → V → V) (P Q : V → Prop) (n w t N M S u j y y₀ y₁ : V) : Prop :=
  ∃ m : V → V, Bounded₁ m ∧ 𝚺ᴿ₀.DefinableFunction₁ m ∧
    (∀ i < M, MaskBits (f j) w t S i (m i)) ∧
    (∀ x < S, (∀ i < M, xorWord t S x (m i) < S ∧ Outside (f j) w t x (xorWord t S x (m i))) ∧
      ∀ v < S, Outside (f j) w t x v → ∃! i, i < M ∧ xorWord t S x (m i) = v) ∧
    LocalDiscrepancy t S M m (SeedTest f P Q n w N M (j + 1) y)
      (SeedTest f P Q n w N M j y₀) (SeedTest f P Q n w N M j y₁) u

lemma HybridTrees.failure [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred Q]
    (trees : HybridTrees f P Q n w N M S g) (design : Design n w t e f)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (ht : Exponential t S) (hm : Exponential w M) (hle : M ≤ S)
    (short : S ≤ (log X) ^ a) (scale : u ≤ X)
    (hj : j < n) (hy : y < N) (h₀ : y₀ < N) (h₁ : y₁ < N)
    (gap : HybridFailure N S u g j y y₀ y₁) :
    WitnessFixing f P Q n w t N M S u j y y₀ y₁ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := trees.bounded
  have := trees.formula
  have := design.bounded
  have := design.formula
  have ds : Graph₁ (fun i ↦ f j i) := by definability
  have := ds.bound
  have := ds.graph
  let m := interleave ht w (f j)
  use m
  refine ⟨inferInstance, inferInstance, fun i _ ↦ interleave_spec ht w i,
    fun _ hx ↦ subcube_bijection ht hm (design.positions j hj) hx, ?_⟩
  obtain ⟨pf, lf, tf, _⟩ := trees.nodes _ (succ_le_iff_lt.mpr hj) _ hy
  obtain ⟨pg, lg, tg, _⟩ := trees.nodes _ hj.le _ h₀
  obtain ⟨ph, lh, th, _⟩ := trees.nodes _ hj.le _ h₁
  have d (c : V) : Graph₁ (fun z ↦ g c z) := by definability
  have := (d ((j + 1) * N + y)).bound
  have := (d ((j + 1) * N + y)).graph
  have := (d (j * N + y₀)).bound
  have := (d (j * N + y₀)).graph
  have := (d (j * N + y₁)).bound
  have := (d (j * N + y₁)).graph
  exact exact_local_gap m ht hm hle room big short scale
    (fun z hz lz ↦ ⟨pf z hz lz, pg z hz lz, ph z hz lz⟩) tf tg th lf lg lh gap

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma first_extra_cutoff (K : ℕ) (big : (firstThreshold K : V) ≤ log X) :
    (cutoff (2 * firstScale K) 2 : V) ≤ log X := by
  have e : cutoff (2 * firstScale K) 2 ≤ firstThreshold K := by
    have eq : cutoff (2 * firstScale K) 2 = 2 + cutoff (2 * firstScale K) 1 := by
      simp only [cutoff]
      omega
    rw [eq, firstThreshold]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  exact le_trans (Nat.cast_le.mpr e) big

end HybridFailure

section Earlier

variable {t w M N n e j l x y r : V} {f : V → V → V} {P Q : V → Prop}

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
/-- At most `u` positions of the current input are read by an earlier bit. -/
lemma Design.earlier (h : Design n w t e f) (hj : j < n) (hl : l < j)
    (P : V → Prop) (M : V) :
    ∃ u < e, CountOf w (Common f w j l) u ∧
      ∀ x y, Outside (f j) w t x y →
        (∀ k < w, Common f w j l k → digit (f j k) x = digit (f j k) y) →
        (OutputBit f P w M x l ↔ OutputBit f P w M y l) := by
  obtain ⟨u, hu, count⟩ := h.small j hj l hl
  use u
  use hu, count
  intro x y off agree
  have eq (i : V) (hi : i < w) : digit (f l i) x = digit (f l i) y := by
    by_cases inSet : ∃ k < w, f j k = f l i
    · obtain ⟨k, hk, e'⟩ := inSet
      have v := agree k hk ⟨i, hi, e'⟩
      rwa [e'] at v
    · exact off _ ((h.positions l (hl.trans hj)).inside i hi) inSet
  have same (u : V) : Restricted f w M x l u ↔ Restricted f w M y l u := by
    unfold Restricted
    apply and_congr_right
    intro _
    exact forall_congr' (fun i ↦ forall_congr' (fun hi ↦ by rw [eq i hi]))
  simp only [OutputBit, same]

/-- Force position j to a chosen truth value and preserve every other bit. -/
def Force (n j y z : V) (b : Prop) : Prop :=
  ∀ i < n, digit i z = 1 ↔ (i = j ∧ b) ∨ (i ≠ j ∧ digit i y = 1)

lemma force_exists (hn : Exponential n N) (j y : V) (b : Prop) :
    ∃! z, z < N ∧ Force n j y z b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i ↦ (i = j ∧ b) ∨ (i ≠ j ∧ digit i y = 1)
  have d : 𝚺ᴿ₀.DefinablePred F := by
    by_cases hb : b <;> simp only [F, hb, and_true, and_false, false_or] <;> definability
  exact bit_comprehension (P := F) hn

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma hybrid_force {z v : V} {b : Prop} (h : Force n j y z b)
    (hit : OutputBit f P w M r j ↔ b) :
    Hybrid f P n w N M (j + 1) y r v ↔ Hybrid f P n w N M j z r v := by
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

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma seed_test_split {y₀ y₁ : V} (h₀ : Force n j y y₀ False) (h₁ : Force n j y y₁ True) :
    (¬OutputBit f P w M r j →
      (SeedTest f P Q n w N M (j + 1) y r ↔ SeedTest f P Q n w N M j y₀ r)) ∧
    (OutputBit f P w M r j →
      (SeedTest f P Q n w N M (j + 1) y r ↔ SeedTest f P Q n w N M j y₁ r)) := by
  constructor
  · intro no
    simp only [SeedTest, hybrid_force h₀ (iff_false_intro no)]
  · intro yes
    simp only [SeedTest, hybrid_force h₁ (iff_true_intro yes)]

end Earlier

section FirstHybrid

variable {X w n : V}

def FirstHybrid (X w n k Q e : V) (a : ℕ) (P A : V → Prop) : Prop :=
  ∃ B z S N M, InitialPass X k Q n w e B z S N a ∧ M ≤ S ∧ Exponential w M ∧
    ∃ T : V → V → V,
      HybridTrees (wordSets k Q w B z) P A n w N M S T ∧
      (∀ y < N, T y 1 = S * truthBit (A y)) ∧
      ∀ j < n, ∀ y < N, ∃ y₀ < N, ∃ y₁ < N,
        Force n j y y₀ False ∧ Force n j y y₁ True ∧
        ∀ W ≤ X, HybridFailure N S W T j y y₀ y₁ →
          WitnessFixing (wordSets k Q w B z) P A n w (w * Q) N M S W j y y₀ y₁

end FirstHybrid

section Overlap

variable {f g : V → V → V} {n w t e M E j l u v a m x y : V}

def OverlapMask (f : V → V → V) (w M j l m : V) : Prop :=
  m < M ∧ ∀ i < w, digit i m = 1 ↔ Common f w j l i

def Address (f g : V → V → V) (w M e E j l u a : V) : Prop :=
  a < E ∧ ∃ m < M, OverlapMask f w M j l m ∧
    ∀ q < e, digit q a = 1 ↔
      ∃ i < w, digit i m = 1 ∧ g m i = q ∧ digit i u = 1

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma digit_same {i j x y : V} (h : digit i x = 1 ↔ digit j y = 1) :
    digit i x = digit j y := by
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with l | l <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j y) with r | r <;>
    simp_all

lemma overlap_unique [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
    (hm : Exponential w M) (j l : V) : ∃! m, OverlapMask f w M j l m := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : 𝚺ᴿ₀.DefinablePred (Common f w j l) := by unfold Common; definability
  exact bit_comprehension (P := Common f w j l) hm

lemma OverlapMask.small (h : OverlapMask f w M j l m) (d : Design n w t e f)
    (hj : j < n) (hl : l < j) (rank : MaskRank w m (g m)) : g m w < e := by
  obtain ⟨c, hc, count⟩ := d.small j hj l hl
  have run : Running w (fun i ↦ digit i m) (g m) := rank
  suffices g m w = c by rwa [this]
  apply Sums.unique _ count
  apply run.sums.congr
  intro i hi
  by_cases hit : Common f w j l i
  · simp [truthBit, hit, (h.2 i hi).mpr hit]
  · have z := (le_one_iff_eq_zero_or_one.mp (digit_le_one i m)).resolve_right
      (mt (h.2 i hi).mp hit)
    simp [truthBit, hit, z]

lemma address_unique [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
    [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g] (hm : Exponential w M)
    (he : Exponential e E) (j l u : V) : ∃! a, Address f g w M e E j l u a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨m, mask, un⟩ := overlap_unique (f := f) hm j l
  let F := fun q ↦ ∃ i < w, digit i m = 1 ∧ g m i = q ∧ digit i u = 1
  have d : 𝚺ᴿ₀.DefinablePred F := by unfold F; definability
  obtain ⟨a, ⟨ha, bits⟩, uniq⟩ := bit_comprehension (P := F) he
  use a
  use ⟨ha, m, mask.1, mask, bits⟩
  rintro b ⟨hb, m', _, h', bits'⟩
  rw [un m' h'] at bits'
  exact uniq b ⟨hb, bits'⟩

lemma Address.read (h : Address f g w M e E j l u a) (hm : Exponential w M)
    (d : Design n w t e f) (hj : j < n) (hl : l < j)
    (mask : OverlapMask f w M j l m) (rank : MaskRank w m (g m))
    {i : V} (hi : i < w) (hit : Common f w j l i) :
    digit (g m i) a = 1 ↔ digit i u = 1 := by
  have := d.bounded
  have := d.formula
  obtain ⟨_, m', _, mask', bits⟩ := h
  rw [(overlap_unique (f := f) hm j l).unique mask' mask] at bits
  have bit := (mask.2 i hi).mpr hit
  rw [bits _ ((rank.strict hi le_rfl bit).trans (mask.small d hj hl rank))]
  constructor
  · rintro ⟨k, hk, hbit, eq, hk'⟩
    rwa [rank.injective hk hi hbit bit eq] at hk'
  · intro h
    exact ⟨i, hi, bit, rfl, h⟩

lemma Address.earlier (h : Address f g w M e E j l u a)
    (h' : Address f g w M e E j l v a)
    (hm : Exponential w M) (d : Design n w t e f) (hj : j < n) (hl : l < j)
    (rank : ∀ m < M, MaskRank w m (g m))
    (rx : Restricted f w M x j u) (ry : Restricted f w M y j v)
    (off : Outside (f j) w t x y) (P : V → Prop) :
    OutputBit f P w M x l ↔ OutputBit f P w M y l := by
  obtain ⟨_, _, _, dep⟩ := d.earlier hj hl P M
  obtain ⟨m, lm, mask, _⟩ := h.2
  apply dep _ _ off
  intro i hi hit
  apply digit_same
  rw [← rx.2 i hi, ← ry.2 i hi, ← h.read hm d hj hl mask (rank m lm) hi hit,
    ← h'.read hm d hj hl mask (rank m lm) hi hit]

end Overlap

section Lookup

variable {g k : V → V → V} {P Q : V → Prop}
variable {n w t e S N M E D j l u x r c : V}

def Lookup (g k : V → V → V) (w M e E j c u l : V) : Prop :=
  ∃ a < E, Address g k w M e E j l u a ∧ digit (l * E + a) c = 1

def RowEntry (g k : V → V → V) (P : V → Prop) (w t M S e E j x l a : V) : Prop :=
  l < j ∧ ∃ r < S, Outside (g j) w t x r ∧
    ∃ u < M, Restricted g w M r j u ∧ Address g k w M e E j l u a ∧ OutputBit g P w M r l

def Reproduces (g k : V → V → V) (P : V → Prop) (w t M S e E j x c : V) : Prop :=
  ∀ r < S, Outside (g j) w t x r → ∀ u, Restricted g w M r j u →
    ∀ l < j, Lookup g k w M e E j c u l ↔ OutputBit g P w M r l

variable [Bounded₂ k] [𝚺ᴿ₀.DefinableFunction₂ k]

instance lookup_defined [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g] (w M e E j c : V) :
    𝚺ᴿ₀.DefinableRel (Lookup g k w M e E j c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Lookup Address OverlapMask Common
  definability

lemma pack_entries [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    [𝚺ᴿ₀.DefinablePred P]
    (hd : Exponential (n * E) D) (w t M S e j x : V) :
    ∃ c < D, ∀ l < n, ∀ a < E,
      digit (l * E + a) c = 1 ↔ RowEntry g k P w t M S e E j x l a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴿ₀.DefinableRel (RowEntry g k P w t M S e E j x) := by
    unfold RowEntry Outside Restricted Address OverlapMask Common
    definability
  let F := fun i ↦ RowEntry g k P w t M S e E j x (i / E) (i % E)
  have f : 𝚺ᴿ₀.DefinablePred F := by unfold F; definability
  obtain ⟨c, ⟨hc, bits⟩, _⟩ := bit_comprehension (P := F) hd
  use c
  use hc
  intro l hl a ha
  have h : l * E + a < n * E := by simpa only [add_comm, mul_comm] using pack_lt ha hl
  simpa only [F, div_mul_add _ _ ha, mod_mul_add_of_lt _ _ ha] using bits _ h

lemma pack_overlap_tables [𝚺ᴿ₀.DefinablePred P] (d : Design n w t e g)
    (hj : j < n) (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n * E) D)
    (rank : ∀ m < M, MaskRank w m (k m)) (x S : V) :
    ∃ c < D, Reproduces g k P w t M S e E j x c := by
  have := d.bounded
  have := d.formula
  obtain ⟨c, hc, bits⟩ := pack_entries (g := g) (k := k) (P := P) hd w t M S e j x
  use c
  use hc
  intro r hr off u ru l hl
  constructor
  · rintro ⟨a, ha, addr, bit⟩
    obtain ⟨_, r', _, off', v, _, rv, addr', out⟩ := (bits l (hl.trans hj) a ha).mp bit
    have same : Outside (g j) w t r' r := fun i hi out ↦
      (off' i hi out).symm.trans (off i hi out)
    exact (addr'.earlier addr hm d hj hl rank rv ru same P).mp out
  · intro out
    obtain ⟨a, addr, _⟩ := address_unique (f := g) (g := k) hm he j l u
    use a
    exact ⟨addr.1, addr, (bits l (hl.trans hj) a addr.1).mpr
      ⟨hl, r, hr, off, u, ru.1, ru, addr, out⟩⟩

/-- The original test applied to a supplied prefix table and suffix. -/
def Supplied (g k : V → V → V) (Q : V → Prop) (n w N M e E j c y u : V) : Prop :=
  ∃ v < N, Q v ∧ ∀ l < n, (digit l v = 1 ↔
    (l < j ∧ Lookup g k w M e E j c u l) ∨ (¬l < j ∧ digit l y = 1))

omit [Bounded₂ k] [𝚺ᴿ₀.DefinableFunction₂ k] in
omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Reproduces.test (h : Reproduces g k P w t M S e E j x c)
    (hr : r < S) (off : Outside (g j) w t x r) (ru : Restricted g w M r j u)
    (Q : V → Prop) (n N y : V) :
    Supplied g k Q n w N M e E j c y u ↔ SeedTest g P Q n w N M j y r := by
  have replace (l : V) : (l < j ∧ Lookup g k w M e E j c u l) ↔
      (l < j ∧ OutputBit g P w M r l) :=
    and_congr_right (fun hl ↦ h _ hr off _ ru _ hl)
  simp only [Supplied, SeedTest, Hybrid, replace]
  exact ⟨fun ⟨v, l, a, b⟩ ↦ ⟨v, l, ⟨l, b⟩, a⟩, fun ⟨v, l, ⟨_, b⟩, a⟩ ↦ ⟨v, l, a, b⟩⟩

end Lookup

section CubeInputs

variable {g : V → V → V} {w t S M j x : V} {f : V → V}

structure Slice (g : V → V → V) (w t S M j x : V) (f : V → V) : Prop where
  bounded : Bounded₁ f
  formula : 𝚺ᴿ₀.DefinableFunction₁ f
  into : ∀ i < M, f i < S ∧ Outside (g j) w t x (f i)
  onto : ∀ r < S, Outside (g j) w t x r → ∃! i, i < M ∧ f i = r

lemma insert_input [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    (hs : Positions (g j) w t) (ht : Exponential t S) (x : V)
    {u : V} (hu : u < M) :
    ∃! r, r < S ∧ Outside (g j) w t x r ∧ Restricted g w M r j u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i ↦ (∃ k < w, g j k = i ∧ digit k u = 1) ∨
    (¬∃ k < w, g j k = i) ∧ digit i x = 1
  have d : 𝚺ᴿ₀.DefinablePred F := by unfold F; definability
  obtain ⟨r, ⟨hr, bits⟩, _⟩ := bit_comprehension (P := F) ht
  have off : Outside (g j) w t x r := by
    intro i hi h
    apply digit_same
    rw [bits i hi]
    refine ⟨fun hit ↦ Or.inr ⟨h, hit⟩, ?_⟩
    rintro (⟨k, hk, eq, _⟩ | ⟨_, hit⟩)
    · exact (h ⟨k, hk, eq⟩).elim
    · exact hit
  have inside : Restricted g w M r j u := by
    use hu
    intro k hk
    rw [bits _ (hs.inside k hk)]
    refine ⟨fun hit ↦ Or.inl ⟨k, hk, rfl, hit⟩, ?_⟩
    rintro (⟨l, hl, eq, hit⟩ | ⟨h, _⟩)
    · rwa [hs.inj l hl k hk eq] at hit
    · exact (h ⟨k, hk, rfl⟩).elim
  use r
  use ⟨hr, off, inside⟩
  rintro r' ⟨hr', off', inside'⟩
  apply word_ext ht hr' hr
  intro i hi
  by_cases h : ∃ k < w, g j k = i
  · obtain ⟨k, hk, rfl⟩ := h
    exact (inside'.2 _ hk).symm.trans (inside.2 _ hk)
  · rw [← off' _ hi h, ← off _ hi h]

lemma Slice.inputs [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    (slice : Slice g w t S M j x f) (hs : Positions (g j) w t)
    (ht : Exponential t S) {u : V} (hu : u < M) :
    ∃! i, i < M ∧ Restricted g w M (f i) j u := by
  obtain ⟨r, ⟨hr, off, res⟩, un⟩ := insert_input hs ht x hu
  obtain ⟨i, ⟨hi, eq⟩, uniq⟩ := slice.onto r hr off
  use i
  use ⟨hi, by rwa [eq]⟩
  rintro k ⟨hk, h⟩
  exact uniq k ⟨hk, un _ ⟨(slice.into _ hk).1, (slice.into _ hk).2, h⟩⟩

/-- Count a predicate on the current words and transfer to the seed enumeration. -/
lemma Slice.count [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    {a : ℕ} {X : V} (slice : Slice g w t S M j x f)
    (hs : Positions (g j) w t) (ht : Exponential t S) (hm : Exponential w M)
    (room : CountRoom X a) (short : M ≤ (log X) ^ a)
    (P : V → Prop) [𝚺ᴿ₀.DefinablePred P] (G : V → Prop)
    (matchval : ∀ i < M, ∀ u, Restricted g w M (f i) j u → (P u ↔ G i)) :
    ∃ v, CountOf M P v ∧ CountOf M G v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := slice.bounded
  have := slice.formula
  let B := fun u i ↦ Restricted g w M (f i) j u
  have d : 𝚺ᴿ₀.DefinableRel B := by unfold B Restricted; definability
  have := (bit_defined P).bound
  have := (bit_defined P).graph
  obtain ⟨v, h, _⟩ := count_exists (P := P) room short
  use v
  refine ⟨h, sum_reindex (P := B) h room.pos (c := 0) room.cutoff_le short short
    (fun u _ ↦ room.bit (P u)) (fun _ hu ↦ slice.inputs hs ht hu) ?_ ?_⟩
  · intro i _
    obtain ⟨u, h, un⟩ := restricted_unique g hm (f i) j
    use u
    exact ⟨⟨h.1, h⟩, fun _ l ↦ un _ l.2⟩
  · intro u _ i hi b
    exact congrArg truthBit (propext (matchval i hi u b))

end CubeInputs

section Advantage

variable {P Q P₁ P₂ : V → Prop} {M k z : V}

def Select (P P₁ P₂ : V → Prop) (i : V) : Prop :=
  (¬ P i ∧ P₁ i) ∨ (P i ∧ P₂ i)

instance select_defined [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred P₁]
    [𝚺ᴿ₀.DefinablePred P₂] :
    𝚺ᴿ₀.DefinablePred (Select P P₁ P₂) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Select
  definability

def Advantage (P P₁ P₂ : V → Prop) (M z k : V) : Prop :=
  ∃ u v, CountOf M (Select P P₁ P₂) u ∧ CountOf M (Select P P₂ P₁) v ∧ z * v + k * M < z * u

def SampleGap (Q P₁ P₂ : V → Prop) (M z k : V) : Prop :=
  ∃ u v, Sums M (twiceBit Q) u ∧ Sums M (pairBit P₁ P₂) v ∧ Apart (k * M) (z * u) (z * v)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma select_sum (P P₁ P₂ : V → Prop) (i : V) :
    (truthBit (Select P P₁ P₂ i) : V) + truthBit (Select P P₂ P₁ i) = pairBit P₁ P₂ i := by
  by_cases b : P i
  · simp [pairBit, Select, b, add_comm]
  · simp [pairBit, Select, b]

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma signed_gap {u v : V} (gap : Apart (k * M) (z * (2 * u)) (z * (u + v))) :
    z * v + k * M < z * u ∨ z * u + k * M < z * v := by
  unfold Apart at gap
  rw [two_mul, mul_add, mul_add, add_assoc, add_assoc] at gap
  exact gap.imp (add_lt_add_iff_left _ |>.mp) (add_lt_add_iff_left _ |>.mp)

variable {g : V → V → V} {w t S j x : V} {f : V → V}

/-- The discrepancy transfers in either direction. -/
lemma Slice.advantage [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred P₁]
    [𝚺ᴿ₀.DefinablePred P₂]
    {a : ℕ} {X : V} {L R : V → Prop}
    (slice : Slice g w t S M j x f) (hs : Positions (g j) w t)
    (ht : Exponential t S) (hm : Exponential w M)
    (room : CountRoom X a) (short : M ≤ (log X) ^ a)
    (gap : SampleGap Q L R M z k)
    (tests : ∀ i < M, ∀ u, Restricted g w M (f i) j u →
      (P₁ u ↔ L i) ∧ (P₂ u ↔ R i) ∧ (Q i ↔ Select P P₁ P₂ u)) :
    Advantage P P₁ P₂ M z k ∨ Advantage P P₂ P₁ M z k := by
  let B := fun i ↦ OutputBit g P w M (f i) j
  have other (i : V) (hi : i < M) (u : V) (h : Restricted g w M (f i) j u) :
      Select P P₂ P₁ u ↔ Select B R L i := by
    obtain ⟨l, r, _⟩ := tests i hi u h
    simp only [Select, B, l, r, output_bit hm h]
  obtain ⟨u, cu, fu⟩ := slice.count hs ht hm room short (Select P P₁ P₂) Q
    (fun i hi y h ↦ (tests i hi y h).2.2.symm)
  obtain ⟨v, cv, fv⟩ := slice.count hs ht hm room short (Select P P₂ P₁) _ other
  obtain ⟨p, q, fp, gq, diff⟩ := gap
  have eq : p = 2 * u := fp.unique (Sums.scale fu 2)
  have eq' : q = u + v := by
    apply gq.unique
    apply (Sums.add fu fv).congr
    intro i hi
    obtain ⟨y, h, _⟩ := restricted_unique g hm (f i) j
    obtain ⟨l, r, b⟩ := tests i hi y h
    rw [b, ← other i hi y h, select_sum, pairBit, pairBit, l, r]
  rw [eq, eq'] at diff
  rcases signed_gap diff with pos | neg
  · exact Or.inl ⟨u, v, cu, cv, pos⟩
  · exact Or.inr ⟨v, u, cv, cu, neg⟩

end Advantage

section FixedSample

variable {g f₀ : V → V → V} {P Q : V → Prop} {f : V → V}
variable {X n w t e S N M E D j x y y₀ y₁ q k : V} {a : ℕ}

def BadSlice (g : V → V → V) (P Q : V → Prop) (n w t N M S q k j y y₀ y₁ : V) : Prop :=
  ∃ x < S, ∃ f : V → V, Slice g w t S M j x f ∧
    SampleGap (fun i ↦ SeedTest g P Q n w N M (j + 1) y (f i))
      (fun i ↦ SeedTest g P Q n w N M j y₀ (f i))
      (fun i ↦ SeedTest g P Q n w N M j y₁ (f i)) M q k

lemma WitnessFixing.sample (h : WitnessFixing g P Q n w t N M S q j y y₀ y₁) :
    BadSlice g P Q n w t N M S q 2 j y y₀ y₁ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨m, _, _, _, un, gap⟩ := h
  have slice (x : V) (hx : x < S) :
      Slice g w t S M j x (fun i ↦ xorWord t S x (m i)) := by
    have d : Graph₁ (fun i ↦ xorWord t S x (m i)) := by
      unfold xorWord
      definability
    exact ⟨d.bound, d.graph, (un _ hx).1, (un _ hx).2⟩
  rcases gap with ⟨x, hx, u, v, hu, hv, lt⟩ | ⟨x, hx, v, u, hv, hu, lt⟩
  · use x
    exact ⟨hx, _, slice x hx, u, v, hu, hv, Or.inl lt⟩
  · use x
    exact ⟨hx, _, slice x hx, u, v, hu, hv, Or.inr lt⟩

instance supplied_defined [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    [Bounded₂ f₀] [𝚺ᴿ₀.DefinableFunction₂ f₀] [𝚺ᴿ₀.DefinablePred Q]
    (n w N M e E j c y : V) :
    𝚺ᴿ₀.DefinablePred (Supplied g f₀ Q n w N M e E j c y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Supplied
  definability

lemma BadSlice.tables [Bounded₂ f₀] [𝚺ᴿ₀.DefinableFunction₂ f₀]
    [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred Q]
    (bad : BadSlice g P Q n w t N M S q k j y y₀ y₁)
    (room : CountRoom X a) (short : M ≤ (log X) ^ a)
    (d : Design n w t e g) (hj : j < n) (ht : Exponential t S)
    (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n * E) D)
    (rank : ∀ m < M, MaskRank w m (f₀ m))
    (h₀ : Force n j y y₀ False) (h₁ : Force n j y y₁ True) :
    ∃ c < D, let G := Supplied g f₀ Q n w N M e E j c
             Advantage P (G y₀) (G y₁) M q k ∨ Advantage P (G y₁) (G y₀) M q k := by
  have := d.bounded
  have := d.formula
  obtain ⟨x, _, f, slice, gap⟩ := bad
  obtain ⟨c, hc, rep⟩ := pack_overlap_tables (P := P) d hj hm he hd rank x S
  use c
  refine ⟨hc, slice.advantage (d.positions j hj) ht hm room short gap ?_⟩
  intro i hi u res
  obtain ⟨hr, off⟩ := slice.into i hi
  have a₀ := rep.test hr off res Q n N y₀
  have a₁ := rep.test hr off res Q n N y₁
  use a₀, a₁
  obtain ⟨z, o⟩ := seed_test_split (f := g) (P := P) (Q := Q) (M := M)
    (w := w) (r := f i) (N := N) h₀ h₁
  rw [output_bit hm res] at z o
  by_cases hit : P u
  · simpa only [Select, hit, not_true_eq_false, false_and, false_or, true_and] using
      (o hit).trans a₁.symm
  · simpa only [Select, hit, not_false_eq_true, true_and, false_and, or_false] using
      (z hit).trans a₀.symm

end FixedSample

section Predictor

variable {f g : V → V → V} {P Q : V → Prop}
variable {X n w t e S N M E D j y y₀ y₁ z k : V} {a : ℕ}

def predictorSize (n N D : V) := N * (N * (n * D))

def predictorCode (n N j c l r : V) := ((c * n + j) * N + l) * N + r

def EvalTable (f g : V → V → V) (Q : V → Prop) (n w N M e E p y u : V) : Prop :=
  Supplied f g Q n w N M e E (p % n) (p / n) y u

def PredictLeft (f g : V → V → V) (Q : V → Prop) (n w N M e E b u : V) : Prop :=
  EvalTable f g Q n w N M e E (b / N / N) (b / N % N) u

def PredictRight (f g : V → V → V) (Q : V → Prop) (n w N M e E b u : V) : Prop :=
  EvalTable f g Q n w N M e E (b / N / N) (b % N) u

def Predictable (G H : V → V → Prop) (P : V → Prop) (C M z k : V) : Prop :=
  ∃ b < C, Advantage P (G b) (H b) M z k

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma join_lt {l r B C : V} (hl : l < B) (hr : r < C) : r * B + l < B * C := by
  rw [mul_comm r B, add_comm]
  exact pack_lt hl hr

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma predictor_code {c : V} (hj : j < n) (hc : c < D)
    (hl : y₀ < N) (hr : y₁ < N) (f g : V → V → V) (Q : V → Prop) (w M e E : V) :
    let b := predictorCode n N j c y₀ y₁
    b < predictorSize n N D ∧
    PredictLeft f g Q n w N M e E b = Supplied f g Q n w N M e E j c y₀ ∧
    PredictRight f g Q n w N M e E b = Supplied f g Q n w N M e E j c y₁ := by
  use join_lt hr (join_lt hl (join_lt hj hc))
  constructor <;> funext u <;>
    simp only [PredictLeft, PredictRight, EvalTable, predictorCode, div_mul_add _ _ hr,
      mod_mul_add_of_lt _ _ hr, div_mul_add _ _ hl, mod_mul_add_of_lt _ _ hl,
      div_mul_add _ _ hj, mod_mul_add_of_lt _ _ hj]

section Uniform
variable [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f] [Bounded₂ g]
    [𝚺ᴿ₀.DefinableFunction₂ g]
variable [𝚺ᴿ₀.DefinablePred Q]

def PackedLookup (f g : V → V → V) (n w M e E p u l : V) : Prop :=
  Lookup f g w M e E (p % n) (p / n) u l

instance packed_lookup_defined (n w M e E : V) :
    𝚺ᴿ₀.DefinableRel₃ (PackedLookup f g n w M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PackedLookup Lookup Address OverlapMask Common
  definability

instance table_eval_defined (n w N M e E : V) :
    𝚺ᴿ₀.DefinableRel₃ (EvalTable f g Q n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change 𝚺ᴿ₀.DefinableRel₃ (fun p y u ↦ ∃ v < N, Q v ∧ ∀ l < n, (digit l v = 1 ↔
    (l < p % n ∧ PackedLookup f g n w M e E p u l) ∨ (¬l < p % n ∧ digit l y = 1)))
  definability

instance predictLeft_defined (n w N M e E : V) :
    𝚺ᴿ₀.DefinableRel (PredictLeft f g Q n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PredictLeft
  definability

instance predictRight_defined (n w N M e E : V) :
    𝚺ᴿ₀.DefinableRel (PredictRight f g Q n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PredictRight
  definability

end Uniform

lemma BadSlice.predict [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred Q]
    (bad : BadSlice f P Q n w t N M S z k j y y₀ y₁)
    (room : CountRoom X a) (short : M ≤ (log X) ^ a)
    (d : Design n w t e f) (hj : j < n) (ht : Exponential t S)
    (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n * E) D)
    (rank : ∀ m < M, MaskRank w m (g m)) (l₀ : y₀ < N) (l₁ : y₁ < N)
    (h₀ : Force n j y y₀ False) (h₁ : Force n j y y₁ True) :
    Predictable (PredictLeft f g Q n w N M e E) (PredictRight f g Q n w N M e E)
      P (predictorSize n N D) M z k := by
  obtain ⟨c, hc, adv⟩ := bad.tables room short d hj ht hm he hd rank h₀ h₁
  rcases adv with pos | neg
  · obtain ⟨lt, l, r⟩ := predictor_code hj hc l₀ l₁ f g Q w M e E
    exact ⟨_, lt, by rw [l, r]; exact pos⟩
  · obtain ⟨lt, l, r⟩ := predictor_code hj hc l₁ l₀ f g Q w M e E
    exact ⟨_, lt, by rw [l, r]; exact neg⟩

end Predictor

section FirstPredictor

variable {f g f₂ : V → V → V} {P P₁ : V → Prop}
variable {X n w t e S N M E D u : V} {a : ℕ}

/-- The leaves and averaging inequalities with denominator `D` and tolerance `1 / u`. -/
structure Estimates (P₁ : V → Prop) (n N D u : V) (r : V → V → V) : Prop where
  bounded : Bounded₂ r
  formula : 𝚺ᴿ₀.DefinableFunction₂ r
  range : ∀ j ≤ n, ∀ y < N, r j y ≤ D
  leaves : ∀ y < N, r 0 y = D * truthBit (P₁ y)
  step : ∀ j < n, ∀ y < N, ∀ l < N, ∀ h < N, Force n j y l False → Force n j y h True →
    ¬ Apart (2 * D) (2 * (u * r (j + 1) y)) (u * r j l + u * r j h)

def Roots (f₂ : V → V → V) (N j y : V) := f₂ (j * N + y) 1

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma roots_defined [Bounded₂ f₂] [𝚺ᴿ₀.DefinableFunction₂ f₂] (N : V) :
    Graph₂ (Roots f₂ N) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Roots
  definability

lemma HybridTrees.estimates [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred P₁]
    (trees : HybridTrees f P P₁ n w N M S f₂)
    (room : CountRoom X a) (big : (cutoff a 2 : V) ≤ log X)
    (d : Design n w t e f) (ht : Exponential t S) (hn : Exponential n N)
    (hm : Exponential w M) (he : Exponential e E) (hd : Exponential (n * E) D)
    (hle : M ≤ S) (short : S ≤ (log X) ^ a) (scale : u ≤ X)
    (rank : ∀ m < M, MaskRank w m (g m))
    (hard : ¬ Predictable (PredictLeft f g P₁ n w N M e E) (PredictRight f g P₁ n w N M e E)
      P (predictorSize n N D) M u 2) :
    Estimates P₁ n N S u (Roots f₂ N) := by
  have := d.bounded
  have := d.formula
  have := trees.bounded
  have := trees.formula
  have defn := roots_defined (f₂ := f₂) N
  refine ⟨defn.bound, defn.graph, ?_, ?_, ?_⟩
  · intro j hj y hy
    exact (trees.nodes j hj y hy).1 1 zero_lt_one
      (lt_of_lt_of_le one_lt_two (le_mul_self_of_pos_right ht.range_pos))
  · intro y hy
    simpa only [Roots, zero_mul, zero_add] using trees.start hn hy
  intro j hj y hy l hl h hh f₀ f₁ gap
  have bad := trees.failure d room big ht hm hle short scale hj hy hl hh gap
  exact hard (bad.sample.predict room (hle.trans short) d hj ht hm he hd rank hl hh f₀ f₁)

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma first_table_power {L k Q : V} {p : ℕ} (room : CountRoom X a)
    (sizes : FirstSizes X L n w k Q e p) (hn : 1 ≤ n) :
    ∃ E D, Exponential e E ∧ Exponential (n * E) D ∧ D ≤ X := by
  obtain ⟨E, he, cube⟩ := sizes.table
  have one : 1 ≤ n * E := pos_iff_one_le.mp (mul_pos (pos_iff_one_le.mpr hn) he.range_pos)
  have size := Arithmetic.sq_le_sq.mp (cube_lengths one cube).2
  obtain ⟨b, lb, hex, _⟩ := log_pos room.pos
  obtain ⟨D, ⟨lt, hd⟩, _⟩ := power_initial_segment hex size
  use E
  exact ⟨D, he, hd, lt.trans lb⟩

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma predictor_size (hn : Exponential n N) (ln : N ≤ X) (ld : D ≤ X) :
    predictorSize n N D ≤ X ^ 4 := by
  have mul {b c a d : V} (l : b ≤ a) (r : c ≤ d) : b * c ≤ a * d :=
    (Arithmetic.mul_le_mul_right l).trans (Arithmetic.mul_le_mul_left r)
  calc
    _ ≤ X * (X * (X * X)) := mul ln (mul ln (mul (hn.lt.le.trans ln) ld))
    _ = _ := by rw [pow_succ, pow_succ, sq]; ac_rfl

end FirstPredictor

section ErrorBudget

variable {D S M t o c : V} {k f₀ f₁ f g f₂ : V → V}

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma times_average (h : AverageTree S c k) (L : V) :
    AverageTree S (L * c) (fun z ↦ L * k z) := by
  constructor
  · intro z hz lz
    have hle := Arithmetic.mul_le_mul_left (a := L) (h.1 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using hle
  · intro z hz lz
    have hle := Arithmetic.mul_le_mul_left (a := L) (h.2 z hz lz)
    simpa only [mul_add, mul_zero, add_zero, zero_add, mul_left_comm] using hle

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma doubled_gap {x y : V} (budget : t * (2 * ((2 * o) * c)) ≤ D)
    (gap : y + 2 * D < x) :
    2 * y + 2 * (D + t * (2 * ((2 * o) * c))) < 2 * x := by
  rw [← mul_add]
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  apply lt_of_le_of_lt _ gap
  rw [two_mul D]
  exact add_le_add_right (add_le_add_right budget _) _

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma approximate_root (budget : t * (2 * ((2 * o) * c)) ≤ D)
    (gap : Apart (2 * D) (2 * (o * k 1)) (o * f₀ 1 + o * f₁ 1)) :
    Apart (2 * (D + t * (2 * ((2 * o) * c)))) (2 * ((2 * o) * k 1))
      ((2 * o) * f₀ 1 + (2 * o) * f₁ 1) := by
  rcases gap with h | h
  · exact Or.inl (by simpa only [mul_add, mul_assoc] using doubled_gap budget h)
  · exact Or.inr (by simpa only [mul_add, mul_assoc] using doubled_gap budget h)

def HalfGap (t S M : V) (f₂ f g : V → V) (o : V) : Prop :=
  ∃ x < S, ∃ u v,
    Sums M (fun i ↦ f (xorWord t S x (f₂ i))) u ∧
    Sums M (fun i ↦ g (xorWord t S x (f₂ i))) v ∧ o * v + M < o * u

lemma cancel_approximate (ht : Exponential t S) (pd : 0 < D)
    (pf : ∀ i < S, k (S + i) = (2 * D) * (o * f i))
    (qg : ∀ i < S, f₀ (S + i) = (2 * D) * (o * g i))
    (count : ∀ y < S, (∃ u, Sums M (fun j ↦ f (xorWord t S y (f₂ j))) u) ∧
                     (∃ v, Sums M (fun j ↦ g (xorWord t S y (f₂ j))) v))
    (gap : LeafGap t S M (2 * D) f₂ k f₀) : HalfGap t S M f₂ f g o := by
  obtain ⟨y, hy, x, z, hx, hz, lt⟩ := gap
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := count y hy
  have e : x = (2 * D) * (o * u) :=
    (hx.congr (g := fun j ↦ (2 * D) * (o * f (xorWord t S y (f₂ j))))
      (fun j _ ↦ pf _ (xor_bits ht hy (f₂ j)).1)).unique ((hu.scale o).scale (2 * D))
  have e' : z = (2 * D) * (o * v) :=
    (hz.congr (g := fun j ↦ (2 * D) * (o * g (xorWord t S y (f₂ j))))
      (fun j _ ↦ qg _ (xor_bits ht hy (f₂ j)).1)).unique ((hv.scale o).scale (2 * D))
  use y
  refine ⟨hy, u, v, hu, hv, (mul_lt_mul_iff_right₀ (mul_pos zero_lt_two pd)).mp ?_⟩
  rw [e, e', mul_comm M (2 * D)] at lt
  rwa [mul_add]

end ErrorBudget

section ApproxSample

variable {a c : ℕ} {X D S M t w o k : V} {f₀ f₁ f₂ : V → V} {Q P₁ P₂ : V → Prop}

structure SeedRow (S D k : V) (Q : V → Prop) (f₀ : V → V) : Prop where
  bound : ∀ z, 0 < z → z < 2 * S → f₀ z ≤ D
  leaf : ∀ i < S, f₀ (S + i) = D * truthBit (Q i)
  tree : AverageTree S k f₀

lemma approximate_local [Bounded₁ f₀] [𝚺ᴿ₀.DefinableFunction₁ f₀]
    [Bounded₁ f₁] [𝚺ᴿ₀.DefinableFunction₁ f₁] [Bounded₁ f₂]
    [𝚺ᴿ₀.DefinableFunction₁ f₂]
    [𝚺ᴿ₀.DefinablePred Q] [𝚺ᴿ₀.DefinablePred P₁]
    [𝚺ᴿ₀.DefinablePred P₂]
    (m : V → V) [Bounded₁ m] [𝚺ᴿ₀.DefinableFunction₁ m]
    (ht : Exponential t S) (hm : Exponential w M) (pd : 0 < D)
    (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (short : M ≤ (log X) ^ a) (space : 2 * ((2 * o) * D) < X ^ (c + 1))
    (budget : t * (2 * ((2 * o) * k)) ≤ D)
    (hp : SeedRow S D k Q f₀) (hq : SeedRow S D k P₁ f₁) (hr : SeedRow S D k P₂ f₂)
    (gap : Apart (2 * D) (2 * (o * f₀ 1)) (o * f₁ 1 + o * f₂ 1)) :
    HalfGap t S M m (twiceBit Q) (pairBit P₁ P₂) o ∨
    HalfGap t S M m (pairBit P₁ P₂) (twiceBit Q) o := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : Graph₁ (fun z ↦ (2 * o) * f₀ z) := by definability
  have dq : Graph₁ (fun z ↦ (2 * o) * f₁ z) := by definability
  have dr : Graph₁ (fun z ↦ (2 * o) * f₂ z) := by definability
  have := dp.bound
  have := dp.graph
  have := dq.bound
  have := dq.graph
  have := dr.bound
  have := dr.graph
  have f (i : V) (hi : i < S) : 2 * ((2 * o) * f₀ (S + i)) = (2 * D) * (o * twiceBit Q i) := by
    rw [hp.leaf i hi, twiceBit]
    ac_rfl
  have g (i : V) (hi : i < S) :
      (2 * o) * f₁ (S + i) + (2 * o) * f₂ (S + i) = (2 * D) * (o * pairBit P₁ P₂ i) := by
    rw [hq.leaf i hi, hr.leaf i hi, pairBit, ← mul_add, ← mul_add]
    ac_rfl
  have sums (y : V) (_ : y < S) :
      (∃ u, Sums M (fun j ↦ twiceBit Q (xorWord t S y (m j))) u) ∧
      (∃ v, Sums M (fun j ↦ pairBit P₁ P₂ (xorWord t S y (m j))) v) := by
    obtain ⟨_, sf⟩ := masked_count m room short t S y Q
    obtain ⟨_, sg⟩ := masked_count m room short t S y P₁
    obtain ⟨_, sh⟩ := masked_count m room short t S y P₂
    exact ⟨⟨_, sf.scale 2⟩, ⟨_, sg.add sh⟩⟩
  have res := xor_discrepancy m ht room.pos big short hm.range_pos space
    (fun z hz lz ↦ ⟨Arithmetic.mul_le_mul_left (hp.bound z hz lz),
      Arithmetic.mul_le_mul_left (hq.bound z hz lz), Arithmetic.mul_le_mul_left (hr.bound z hz lz)⟩)
    (times_average hp.tree (2 * o)) (times_average hq.tree (2 * o)) (times_average hr.tree (2 * o))
    (approximate_root budget gap)
  rcases res with pos | neg
  · exact Or.inl (cancel_approximate ht pd f g sums pos)
  · exact Or.inr (cancel_approximate ht pd g f (fun y hy ↦ (sums y hy).symm) neg)

variable {f₃ : V → V → V} {P P₃ : V → Prop} {n N j y l u' e : V}

lemma approximate_sample [Bounded₁ f₀] [𝚺ᴿ₀.DefinableFunction₁ f₀]
    [Bounded₁ f₁] [𝚺ᴿ₀.DefinableFunction₁ f₁] [Bounded₁ f₂]
    [𝚺ᴿ₀.DefinableFunction₁ f₂]
    [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred P₃]
    (d : Design n w t e f₃) (hj : j < n)
    (ht : Exponential t S) (hm : Exponential w M) (pd : 0 < D)
    (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (short : M ≤ (log X) ^ a) (space : 2 * ((2 * o) * D) < X ^ (c + 1))
    (budget : t * (2 * ((2 * o) * k)) ≤ D)
    (hp : SeedRow S D k (SeedTest f₃ P P₃ n w N M (j + 1) y) f₀)
    (hq : SeedRow S D k (SeedTest f₃ P P₃ n w N M j l) f₁)
    (hr : SeedRow S D k (SeedTest f₃ P P₃ n w N M j u') f₂)
    (gap : Apart (2 * D) (2 * (o * f₀ 1)) (o * f₁ 1 + o * f₂ 1)) :
    BadSlice f₃ P P₃ n w t N M S o 1 j y l u' := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := d.bounded
  have := d.formula
  have ds : Graph₁ (fun i ↦ f₃ j i) := by definability
  have := ds.bound
  have := ds.graph
  let m := interleave ht w (f₃ j)
  have slice (x : V) (hx : x < S) :
      Slice f₃ w t S M j x (fun i ↦ xorWord t S x (m i)) := by
    have df : Graph₁ (fun i ↦ xorWord t S x (m i)) := by
      unfold xorWord
      definability
    have bij := subcube_bijection ht hm (d.positions j hj) hx
    exact ⟨df.bound, df.graph, bij.1, bij.2⟩
  have bad := approximate_local m ht hm pd room big short space budget hp hq hr gap
  rcases bad with ⟨x, hx, u, v, hu, hv, lt⟩ | ⟨x, hx, v, u, hv, hu, lt⟩
  · use x
    exact ⟨hx, _, slice x hx, u, v, hu, hv, Or.inl (by rwa [one_mul])⟩
  · use x
    exact ⟨hx, _, slice x hx, u, v, hu, hv, Or.inr (by rwa [one_mul])⟩

end ApproxSample

section SeedOracle

variable {f g : V → V → V} {P Q : V → Prop} {n N w M S D u : V}

def SeedOracle (S D u L : V) : Prop :=
  ∀ F : V → V → Prop, 𝚺ᴿ₀.DefinableRel F →
    ∃ g : V → V → V, Bounded₂ g ∧ 𝚺ᴿ₀.DefinableFunction₂ g ∧
      ∀ i < L, SeedRow S D u (F i) (g i)

structure ApproxRows (f : V → V → V) (P Q : V → Prop) (n w N M S D u : V)
    (g : V → V → V) : Prop where
  bounded : Bounded₂ g
  formula : 𝚺ᴿ₀.DefinableFunction₂ g
  nodes : ∀ j ≤ n, ∀ y < N, SeedRow S D u (SeedTest f P Q n w N M j y) (g (j * N + y))
  start : ∀ y < N, g y 1 = D * truthBit (Q y)

noncomputable def repaired (g : V → V → V) (Q : V → Prop) (N D i z : V) : V :=
  if i < N then D * truthBit (Q i) else g i z

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma repaired_defined [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    [𝚺ᴿ₀.DefinablePred Q] (N D : V) : Graph₂ (repaired g Q N D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (fun i z ↦ D + g i z) := by definability
  obtain ⟨b, hb⟩ := d.bound
  have df : 𝚺ᴿ₀.DefinableRel₃ (fun v i z ↦ (i < N ∧
      ((Q i ∧ v = D) ∨ (¬Q i ∧ v = 0))) ∨ (¬i < N ∧ v = g i z)) := by
    definability
  refine ⟨⟨b, fun v ↦ le_trans ?_ (hb v)⟩, df.of_iff ?_⟩
  · unfold repaired
    split
    · by_cases hit : Q (v 0)
      · simpa only [truthBit, hit, ↓reduceIte, mul_one] using
          (show D ≤ D + g (v 0) (v 1) from le_self_add)
      · simp [truthBit, hit]
    · exact le_add_self
  · intro v
    by_cases h : v 1 < N <;> by_cases hit : Q (v 1) <;> simp [repaired, truthBit, h, hit]

lemma SeedOracle.hybrids [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
    [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred Q]
    (oracle : SeedOracle S D u ((n + 1) * N)) (hn : Exponential n N) (w M : V) :
    ∃ g, ApproxRows f P Q n w N M S D u g := by
  obtain ⟨g, _, _, rows⟩ := oracle (SeedFamily f P Q n w N M) inferInstance
  have defn := repaired_defined (g := g) (Q := Q) N D
  refine ⟨_, defn.bound, defn.graph, ?_, fun y hy ↦ by simp [repaired, hy]⟩
  intro j hj y hy
  by_cases z : j = 0
  · subst j
    have eq : repaired g Q N D (0 * N + y) = fun _ ↦ D * truthBit (Q y) := by
      funext i
      simp [repaired, hy]
    rw [eq]
    constructor
    · intro _ _ _
      by_cases hit : Q y <;> simp [truthBit, hit]
    · intro i _
      rw [seed_test_zero hn hy]
    · constructor <;> intro i _ _ <;> simp [two_mul]
  · have l : ¬ j * N + y < N := not_lt.mpr
      (le_trans (le_mul_self_of_pos_left (pos_iff_ne_zero.mpr z)) le_self_add)
    have eq : repaired g Q N D (j * N + y) = g (j * N + y) := by
      funext i
      simp [repaired, l]
    rw [eq]
    have lt : j * N + y < (n + 1) * N := by
      simpa only [add_comm, mul_comm] using pack_lt hy (le_iff_lt_succ.mp hj)
    have row := rows _ lt
    unfold SeedFamily at row
    rwa [div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy] at row

end SeedOracle

section SecondPredictor

variable {a c : ℕ} {X n N w M t S e E B D u v : V}
variable {f g k : V → V → V} {P Q : V → Prop}

lemma ApproxRows.estimates [Bounded₂ k] [𝚺ᴿ₀.DefinableFunction₂ k]
    [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinablePred Q]
    (rows : ApproxRows f P Q n w N M S D v g)
    (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (d : Design n w t e f) (ht : Exponential t S) (hm : Exponential w M)
    (he : Exponential e E) (hb : Exponential (n * E) B)
    (short : M ≤ (log X) ^ a) (space : 2 * ((2 * u) * D) < X ^ (c + 1))
    (pd : 0 < D) (budget : t * (2 * ((2 * u) * v)) ≤ D)
    (rank : ∀ m < M, MaskRank w m (k m))
    (hard : ¬ Predictable (PredictLeft f k Q n w N M e E) (PredictRight f k Q n w N M e E)
      P (predictorSize n N B) M u 1) :
    Estimates Q n N D u (Roots g N) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := rows.bounded
  have := rows.formula
  have defn := roots_defined (f₂ := g) N
  refine ⟨defn.bound, defn.graph, ?_, ?_, ?_⟩
  · intro j hj y hy
    exact (rows.nodes j hj y hy).bound 1 zero_lt_one
      (lt_of_lt_of_le one_lt_two (le_mul_self_of_pos_right ht.range_pos))
  · intro y hy
    simpa only [Roots, zero_mul, zero_add] using rows.start y hy
  intro j hj y hy l hl h hh f₀ f₁ gap
  have df (i : V) : Graph₁ (fun z ↦ g i z) := by definability
  have := (df ((j + 1) * N + y)).bound
  have := (df ((j + 1) * N + y)).graph
  have := (df (j * N + l)).bound
  have := (df (j * N + l)).graph
  have := (df (j * N + h)).bound
  have := (df (j * N + h)).graph
  have bad := approximate_sample d hj ht hm pd room big short space budget
    (rows.nodes _ (succ_le_iff_lt.mpr hj) _ hy) (rows.nodes _ hj.le _ hl)
    (rows.nodes _ hj.le _ hh) gap
  exact hard (bad.predict room short d hj ht hm he hb rank hl hh f₀ f₁)

lemma second_predictor_pass (room : CountRoom X a) (big : (cutoff a c : V) ≤ log X)
    (d : Design n w t e f) (ht : Exponential t S) (hn : Exponential n N)
    (hm : Exponential w M) (he : Exponential e E) (hb : Exponential (n * E) B)
    (short : M ≤ (log X) ^ a) (Q : V → Prop) [𝚺ᴿ₀.DefinablePred Q] :
    ∃ G H : V → V → Prop, 𝚺ᴿ₀.DefinableRel G ∧ 𝚺ᴿ₀.DefinableRel H ∧
      ∀ P : V → Prop, 𝚺ᴿ₀.DefinablePred P → ∀ D v, 0 < D →
        SeedOracle S D v ((n + 1) * N) →
        ∃ r, ∀ u, 2 * ((2 * u) * D) < X ^ (c + 1) → t * (2 * ((2 * u) * v)) ≤ D →
          ¬ Predictable G H P (predictorSize n N B) M u 1 → Estimates Q n N D u r := by
  obtain ⟨k, _, _, rank⟩ := mask_ranks room (hm.lt.le.trans short) M
  have := d.bounded
  have := d.formula
  refine ⟨PredictLeft f k Q n w N M e E, PredictRight f k Q n w N M e E,
    inferInstance, inferInstance, ?_⟩
  intro P dp D v pd oracle
  obtain ⟨g, rows⟩ := oracle.hybrids (f := f) (P := P) (Q := Q) hn w M
  exact ⟨Roots g N, fun _ space budget ↦ rows.estimates room big d ht hm he hb
    short space pd budget rank⟩

end SecondPredictor

section SingleDecoder

variable {S : V → V → V → V → Prop} {Q : V → Prop}
variable {B b u o v d p u' i l : V}

def ReadOne (S : V → V → V → V → Prop) (Q : V → Prop) (v p u' i : V) : Prop :=
  ∃ q < v, S p u' i q ∧ (∀ r < v, S p u' i r → r = q) ∧ Q q

def ReadCode (S : V → V → V → V → Prop) (Q : V → Prop) (u o v d i : V) : Prop :=
  d < u * o ∧ ReadOne S Q v (d % u) (d / u) i

def SingleDecoder (S : V → V → V → V → Prop) (Q : V → Prop)
    (B b u o v y d i : V) : Prop :=
  y < B ∧ ∀ l < b, digit l y = 1 ↔ ReadCode S Q u o v d (i * b + l)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
omit [Oracle V] in
lemma read_one_iff {q : V} (hq : q < v) (hit : S p u' i q)
    (uniq : ∀ r < v, S p u' i r → r = q) (Q : V → Prop) :
    ReadOne S Q v p u' i ↔ Q q := by
  constructor
  · rintro ⟨r, hr, h', _, bit⟩
    rwa [uniq _ hr h'] at bit
  · intro bit
    exact ⟨q, hq, hit, uniq, bit⟩

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma read_code_iff (hp : p < u) (hh : u' < o)
    (S : V → V → V → V → Prop) (Q : V → Prop) (v i : V) :
    ReadCode S Q u o v (u' * u + p) i ↔ ReadOne S Q v p u' i := by
  simp only [ReadCode, join_lt hp hh, mod_mul_add_of_lt _ _ hp, div_mul_add _ _ hp, true_and]

variable [𝚺ᴿ₀.DefinableRel₄ S] [𝚺ᴿ₀.DefinablePred Q]

instance read_one_defined (v : V) : 𝚺ᴿ₀.DefinableRel₃ (ReadOne S Q v) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReadOne
  definability

instance read_code_defined (u o v : V) :
    𝚺ᴿ₀.DefinableRel (ReadCode S Q u o v) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReadCode
  definability

instance single_decoder_defined (B b u o v : V) :
    𝚺ᴿ₀.DefinableRel₃ (SingleDecoder S Q B b u o v) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SingleDecoder
  definability

lemma single_decoder_total (hb : Exponential b B) (u o v d i : V) :
    ∃! y, SingleDecoder S Q B b u o v y d i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun l ↦ ReadCode S Q u o v d (i * b + l)
  have f : 𝚺ᴿ₀.DefinablePred F := by unfold F; definability
  exact bit_comprehension (P := F) hb

lemma single_decoder_graph (hb : Exponential b B) (u o v : V) :
    DecoderGraph (SingleDecoder S Q B b u o v) B b := by
  intro d _ i _
  obtain ⟨y, hy, un⟩ := single_decoder_total (S := S) (Q := Q) hb u o v d i
  use y
  exact ⟨hy.1, hy, fun z _ ↦ un z⟩

instance edit_gap_defined {F : V → V → V → Prop} [𝚺ᴿ₀.DefinableRel₃ F] (B b : V) :
    𝚺ᴿ₀.DefinableRel₃ (Gap F B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Gap
  definability

instance edit_first_defined {F : V → V → V → Prop} [𝚺ᴿ₀.DefinableRel₃ F] (B b : V) :
    𝚺ᴿ₀.DefinableRel₃ (FirstGap F B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold FirstGap
  definability

instance edited_defined {F : V → V → V → Prop} [𝚺ᴿ₀.DefinableRel₃ F] (B b : V) :
    𝚺ᴿ₀.DefinableRel (Message F B b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Message
  definability

end SingleDecoder

section Reconstruction

variable {S : V → V → V → V → Prop} {Q : V → Prop} {R₁ : V → V → Prop}
variable {X B b u t o p : V} {a : ℕ}

def WordTable (R₁ : V → V → Prop) (B b : V) : Prop :=
  ∀ i ≤ b, ∃ y < B, R₁ y i ∧ ∀ z, R₁ z i → z = y

def LocalRecovery (S : V → V → V → V → Prop) (Q : V → Prop)
    (R₁ : V → V → Prop) (X b t o p : V) (a : ℕ) : Prop :=
  ∃ R d, R ≤ (log X) ^ a ∧ (b + 1) * b * d < R ∧
    ∃ (key : V → V) (bad : V → V → Prop),
      (∀ j < R, key j < t) ∧ 𝚺ᴿ₀.DefinableRel bad ∧
      (∀ i < (b + 1) * b, ∃ v ≤ d, CountOf R (bad i) v) ∧
      ∀ j < R, ∀ i ≤ b, ∀ l < b, ¬bad (i * b + l) j →
        ∃ q < o, S p (key j) (i * b + l) q ∧
          (∀ r < o, S p (key j) (i * b + l) r → r = q) ∧
          ∀ y, R₁ y i → (Q q ↔ digit l y = 1)

lemma LocalRecovery.shared (loc : LocalRecovery S Q R₁ X b t o p a)
    (room : CountRoom X a) (short : (b + 1) * b ≤ (log X) ^ a) :
    ∃ h < t, ∀ i ≤ b, ∀ y, R₁ y i → ∀ l < b,
      (digit l y = 1 ↔ ReadOne S Q o p h (i * b + l)) := by
  obtain ⟨R, d, small, low, key, bad, bound, _, errors, ok⟩ := loc
  obtain ⟨j, hj, good⟩ := avoid_cover room short small errors low
  use key j, bound j hj
  intro i hi y hy l hl
  have lt : i * b + l < (b + 1) * b := by
    rw [mul_comm (b + 1)]
    exact join_lt hl (le_iff_lt_succ.mp hi)
  obtain ⟨q, hq, hit, un, same⟩ := ok j hj i hi l hl (good _ lt)
  exact ((read_one_iff hq hit un Q).trans (same y hy)).symm

lemma LocalRecovery.reconstruct (loc : LocalRecovery S Q R₁ X b t o p a)
    (room : CountRoom X a) (short : (b + 1) * b ≤ (log X) ^ a)
    (space : u * t ≤ B) (hp : p < u) :
    ∃ d < B, ∀ i ≤ b, ∀ y < B, R₁ y i → SingleDecoder S Q B b u t o y d i := by
  obtain ⟨h, hh, read⟩ := loc.shared room short
  use h * u + p, lt_of_lt_of_le (join_lt hp hh) space
  intro i hi y hy hit
  exact ⟨hy, fun l hl ↦ (read i hi y hit l hl).trans (read_code_iff hp hh S Q o _).symm⟩

variable {R₂ T₁ : V → V → Prop} {M c k : V}

def Coding (R₂ T₁ : V → V → Prop) (X u M c k : V) (a : ℕ) : Prop :=
  ∃ b B t o, 0 < b ∧ Exponential b B ∧ (b + 1) * b ≤ (log X) ^ a ∧ u * t ≤ B ∧
    ∃ (S : V → V → V → V → Prop) (Q : V → Prop),
      𝚺ᴿ₀.DefinableRel₄ S ∧ 𝚺ᴿ₀.DefinablePred Q ∧
      ∀ R₁ : V → V → Prop, 𝚺ᴿ₀.DefinableRel R₁ → WordTable R₁ B b →
        ∃ P : V → Prop, 𝚺ᴿ₀.DefinablePred P ∧
          ∀ p < u, Advantage P (R₂ p) (T₁ p) M c k →
            LocalRecovery S Q R₁ X b t o p a

lemma Coding.hard (code : Coding R₂ T₁ X u M c k a) (room : CountRoom X a) :
    ∃ P : V → Prop, 𝚺ᴿ₀.DefinablePred P ∧ ¬Predictable R₂ T₁ P u M c k := by
  obtain ⟨b, B, t, o, pos, hb, short, space, S, Q, _, _, encode⟩ := code
  let F := SingleDecoder S Q B b u t o
  have graph : DecoderGraph F B b := single_decoder_graph hb u t o
  obtain ⟨valid, missed⟩ := message_missing pos hb graph
  obtain ⟨P, dp, localBound⟩ := encode (Message F B b) inferInstance valid
  use P
  use dp
  rintro ⟨p, hp, adv⟩
  exact missed ((localBound _ hp adv).reconstruct room short space hp)

end Reconstruction

section NodeWord

variable {n N z v b : V}

def Padded (n N z y : V) : Prop :=
  y < N ∧ ∀ i < n, digit i y = 1 ↔ n - log z ≤ i ∧ digit (i - (n - log z)) (z - binaryLevel z) = 1

lemma padded_unique (hn : Exponential n N) (z : V) : ∃! y, Padded n N z y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i ↦ n - log z ≤ i ∧ digit (i - (n - log z)) (z - binaryLevel z) = 1
  have d : 𝚺ᴿ₀.DefinablePred F := by unfold F; definability
  exact bit_comprehension (P := F) hn

noncomputable def nodeWord (hn : Exponential n N) (z : V) :=
  Classical.choose! (padded_unique hn z)

lemma padded_spec (hn : Exponential n N) (z : V) :
    Padded n N z (nodeWord hn z) := (Classical.choose!_eq_iff_right (padded_unique hn z)).mp rfl

instance node_word_bounded (hn : Exponential n N) : Bounded₁ (nodeWord hn) :=
  ⟨&N, fun v ↦ by simpa using (padded_spec hn (v 0)).1.le⟩

instance node_word_defined (hn : Exponential n N) :
    𝚺ᴿ₀.DefinableFunction₁ (nodeWord hn) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴿ₀.DefinableRel (fun y z ↦ Padded n N z y) := by
    unfold Padded; definability
  exact d.of_iff (fun _ ↦ Classical.choose!_eq_iff_right _)

lemma node_leaf_word (hn : Exponential n N) {y : V} (hy : y < N) :
    n - log (N + y) = 0 ∧ nodeWord hn (N + y) = y := by
  have l : N + y < 2 * N := by rw [two_mul]; exact add_lt_add_right hy _
  have binaryLevel' := binaryLevel_eq hn.range_pow2 (show N ≤ N + y from le_self_add) l
  have log' := log_eq_of_pos (lt_of_lt_of_le hn.range_pos le_self_add) hn le_self_add l
  have eq : n - log (N + y) = 0 := by rw [log', sub_self]
  refine ⟨eq, word_ext hn (padded_spec hn _).1 hy ?_⟩
  intro i hi
  simpa [eq, binaryLevel'] using (padded_spec hn (N + y)).2 i hi

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma shift_index {j i : V} (h : j < i) : i - j = i - (j + 1) + 1 := by
  apply (add_right_cancel (b := j))
  rw [sub_add_self_of_le h.le, add_assoc, add_comm 1 j, sub_add_self_of_le (succ_le_iff_lt.mpr h)]

lemma node_force (hn : Exponential n N) (lt : log z < n)
    (dep : log v = log z + 1) (step : v - binaryLevel v = 2 * (z - binaryLevel z) + b)
    (hb : b < 2) :
    Force n (n - log v) (nodeWord hn z) (nodeWord hn v) (b = 1) := by
  let j := n - log v
  have eq : n - log z = j + 1 := by unfold j; rw [dep, ← shift_index lt]
  intro i hi
  rw [(padded_spec hn v).2 i hi, (padded_spec hn z).2 i hi, eq]
  change (j ≤ i ∧ digit (i - j) (v - binaryLevel v) = 1) ↔
    i = j ∧ b = 1 ∨ i ≠ j ∧ (j + 1 ≤ i ∧ digit (i - (j + 1)) (z - binaryLevel z) = 1)
  rcases lt_trichotomy i j with l | rfl | l
  · simp [l.not_ge, l.ne, (l.trans (lt_add_one j)).not_ge]
  · have bit : digit 0 (v - binaryLevel v) = b := by
      rw [digit_low, step, mod_mul_add' _ _ zero_lt_two, mod_eq_self_of_lt hb]
    simp [bit]
  · have l' : i - (j + 1) < log z := by
      apply (Arithmetic.tsub_lt_iff_left (succ_le_iff_lt.mpr l)).mpr
      rw [← eq, add_comm, sub_add_self_of_le lt.le]
      exact hi
    have same : digit (i - j) (v - binaryLevel v) = digit (i - (j + 1)) (z - binaryLevel z) := by
      rw [shift_index l, digit_succ l', step, div_mul_add' _ _ hb]
    simp [l.le, l.ne', succ_le_iff_lt.mpr l, same]

lemma node_children (hn : Exponential n N) (hz : 0 < z) (lt : z < N) :
    ∃ j < n, n - log z = j + 1 ∧ n - log (2 * z) = j ∧ n - log (2 * z + 1) = j ∧
      Force n j (nodeWord hn z) (nodeWord hn (2 * z)) False ∧
      Force n j (nodeWord hn z) (nodeWord hn (2 * z + 1)) True := by
  have l := ((binaryLevel_pow z).monotone_iff hn).mpr (lt_of_le_of_lt (binaryLevel_spec hz).1 lt)
  have dl := log_two_mul_of_pos hz
  have dr := log_two_mul_add_one_of_pos hz
  have ge := (binaryLevel_spec hz).1
  have left : 2 * z - binaryLevel (2 * z) = 2 * (z - binaryLevel z) + 0 := by
    rw [add_zero, binaryLevel_left hz, Arithmetic.mul_sub ge]
  have right : 2 * z + 1 - binaryLevel (2 * z + 1) = 2 * (z - binaryLevel z) + 1 := by
    rw [binaryLevel_right hz, add_comm (2 * z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_comm 1, Arithmetic.mul_sub ge]
  have lt' : n - (log z + 1) < n := by
    apply succ_le_iff_lt.mp
    rw [← shift_index l]
    exact sub_le_self _ _
  refine ⟨_, lt', shift_index l, by rw [dl], by rw [dr], ?_, ?_⟩
  · simpa [dl] using
      node_force hn l dl left zero_lt_two
  · simpa [dr] using node_force hn l dr right one_lt_two

end NodeWord

section BatchPredictor

variable {f g : V → V → V} {S : V → V → Prop} {P : V → Prop}
variable {n w N M e E z o i t k : V}

def BatchLeft (f g : V → V → V) (S : V → V → Prop) (n w N M e E z b u : V) : Prop :=
  PredictLeft f g (S (b / z)) n w N M e E (b % z) u

def BatchRight (f g : V → V → V) (S : V → V → Prop) (n w N M e E z b u : V) : Prop :=
  PredictRight f g (S (b / z)) n w N M e E (b % z) u

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma row_hard (hi : i < o)
    (hard : ¬ Predictable (BatchLeft f g S n w N M e E z) (BatchRight f g S n w N M e E z)
      P (z * o) M t k) :
    ¬ Predictable (PredictLeft f g (S i) n w N M e E) (PredictRight f g (S i) n w N M e E)
      P z M t k := by
  rintro ⟨p, hp, adv⟩
  apply hard
  refine ⟨_, join_lt hp hi, ?_⟩
  have l : BatchLeft f g S n w N M e E z (i * z + p) = PredictLeft f g (S i) n w N M e E p := by
    funext u
    rw [BatchLeft, div_mul_add _ _ hp, mod_mul_add_of_lt _ _ hp]
  have r : BatchRight f g S n w N M e E z (i * z + p) = PredictRight f g (S i) n w N M e E p := by
    funext u
    rw [BatchRight, div_mul_add _ _ hp, mod_mul_add_of_lt _ _ hp]
  rwa [l, r]

variable [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f] [Bounded₂ g]
    [𝚺ᴿ₀.DefinableFunction₂ g]
variable [𝚺ᴿ₀.DefinableRel S]

def RowEval (f g : V → V → V) (S : V → V → Prop) (n w N M e E i p y u : V) : Prop :=
  EvalTable f g (S i) n w N M e E p y u

instance row_eval_defined (n w N M e E : V) :
    𝚺ᴿ₀.DefinableRel₄ (RowEval f g S n w N M e E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change 𝚺ᴿ₀.DefinableRel₄ (fun i p y u ↦ ∃ v < N, S i v ∧ ∀ l < n, (digit l v = 1 ↔
    (l < p % n ∧ PackedLookup f g n w M e E p u l) ∨ (¬l < p % n ∧ digit l y = 1)))
  definability

instance batchLeft_defined (n w N M e E z : V) :
    𝚺ᴿ₀.DefinableRel (BatchLeft f g S n w N M e E z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change 𝚺ᴿ₀.DefinableRel (fun b u ↦
    RowEval f g S n w N M e E (b / z) (b % z / N / N) (b % z / N % N) u)
  definability

instance batchRight_defined (n w N M e E z : V) :
    𝚺ᴿ₀.DefinableRel (BatchRight f g S n w N M e E z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change 𝚺ᴿ₀.DefinableRel (fun b u ↦
    RowEval f g S n w N M e E (b / z) (b % z / N / N) (b % z % N) u)
  definability

end BatchPredictor

section EstimateTree

variable {n N D o : V} {Q : V → Prop} {k : V → V → V}

noncomputable def asTree (hn : Exponential n N) (o : V) (k : V → V → V) (z : V) : V :=
  o * k (n - log z) (nodeWord hn z)

lemma Estimates.tree (h : Estimates Q n N D o k) (hn : Exponential n N) :
    SeedRow N (o * D) D Q (asTree hn o k) := by
  constructor
  · intro z _ _
    exact Arithmetic.mul_le_mul_left (h.range _ (sub_le_self _ _) _ (padded_spec hn z).1)
  · intro y hy
    obtain ⟨j, v⟩ := node_leaf_word hn hy
    rw [asTree, j, v, h.leaves _ hy, mul_assoc]
  · have step (z : V) (hz : 0 < z) (lt : z < N) : ¬ Apart (2 * D)
        (2 * asTree hn o k z) (asTree hn o k (2 * z) + asTree hn o k (2 * z + 1)) := by
      obtain ⟨j, hj, eq, l, u, f, g⟩ := node_children hn hz lt
      unfold asTree
      rw [eq, l, u]
      exact h.step _ hj _ (padded_spec hn _).1 _ (padded_spec hn _).1 _ (padded_spec hn _).1 f g
    constructor
    · intro z hz lt
      simpa only [add_zero, zero_add, mul_zero] using
        (le_of_not_gt (fun b ↦ step z hz lt (Or.inl b)) :
          2 * asTree hn o k z ≤ asTree hn o k (2 * z) + asTree hn o k (2 * z + 1) + 2 * D)
    · intro z hz lt
      simpa only [add_zero, zero_add, mul_zero] using
        (le_of_not_gt (fun b ↦ step z hz lt (Or.inr b)) :
          asTree hn o k (2 * z) + asTree hn o k (2 * z + 1) ≤ 2 * asTree hn o k z + 2 * D)

end EstimateTree

section BatchTrees

variable {f g : V → V → V} {R₁ : V → V → Prop} {P : V → Prop}
variable {X n w N M S u v o : V} {a : ℕ}

def JointTest (f : V → V → V) (P : V → Prop) (R₁ : V → V → Prop) (n w N M c r : V) : Prop :=
  SeedFamily f P (R₁ (c / ((n + 1) * N))) n w N M (c % ((n + 1) * N)) r

def RowTree (g : V → V → V) (n N i j z : V) := g (i * ((n + 1) * N) + j) z

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma row_tree_defined [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g] (n N i : V) :
    Graph₂ (RowTree g n N i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold RowTree
  definability

lemma batch_trees [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
    [𝚺ᴿ₀.DefinablePred P] [𝚺ᴿ₀.DefinableRel R₁]
    (room : CountRoom X a) (hs : Exponential (w * o) S)
    (short : S ≤ (log X) ^ a) (n N M u : V) :
    ∃ g : V → V → V, Bounded₂ g ∧ 𝚺ᴿ₀.DefinableFunction₂ g ∧
      ∀ i < u, HybridTrees f P (R₁ i) n w N M S (RowTree g n N i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := JointTest f P R₁ n w N M
  have d : 𝚺ᴿ₀.DefinableRel F := by
    unfold F JointTest SeedFamily SeedTest Hybrid
    definability
  obtain ⟨g, b, dT, rows⟩ := seed_trees F (((n + 1) * N) * u) hs room.pos
    (cutoff_step (c := 0) room.cutoff_le) short
  use g
  use b, dT
  intro i hi
  have df := row_tree_defined (g := g) n N i
  use df.bound, df.graph
  intro j hj y hy
  have lj : j * N + y < (n + 1) * N := by
    simpa only [add_comm, mul_comm] using pack_lt hy (le_iff_lt_succ.mp hj)
  have eq (r : V) : F (i * ((n + 1) * N) + (j * N + y)) r ↔ SeedTest f P (R₁ i) n w N M j y r := by
    unfold F JointTest SeedFamily
    rw [div_mul_add _ _ lj, mod_mul_add_of_lt _ _ lj, div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy]
  obtain ⟨bound, leaf, tree, count⟩ := rows _ (join_lt lj hi)
  refine ⟨bound, ?_, tree, count.congr ?_⟩
  · intro r hr
    by_cases hit : F (i * ((n + 1) * N) + (j * N + y)) r
    · simp [RowTree, truthBit, (eq r).mp hit, (leaf r hr).1 hit]
    · simp [RowTree, truthBit, mt (eq r).mpr hit, (leaf r hr).2 hit]
  · intro r _
    exact congrArg truthBit (propext (eq r))

noncomputable def BatchOutput (hn : Exponential n N) (g : V → V → V) (v i z : V) :=
  asTree hn v (Roots (RowTree g n N i) N) z

lemma batch_output_defined [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    (hn : Exponential n N) (v : V) :
    Graph₂ (BatchOutput hn g v) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold BatchOutput asTree Roots RowTree
  definability

end BatchTrees

section FirstOracle

variable {X n N w M u v k o : V} {R₁ T₁ : V → V → Prop}

def CodingFor (X limit M v k : V) : Prop :=
  ∀ o ≤ limit, ∀ R₁ T₁ : V → V → Prop, 𝚺ᴿ₀.DefinableRel R₁ →
    𝚺ᴿ₀.DefinableRel T₁ →
    ∃ a : ℕ, CountRoom X a ∧ Coding R₁ T₁ X o M v k a

lemma CodingFor.source {limit : V} (code : CodingFor X limit M v k) (hle : o ≤ limit)
    [𝚺ᴿ₀.DefinableRel R₁] [𝚺ᴿ₀.DefinableRel T₁] :
    ∃ P : V → Prop, 𝚺ᴿ₀.DefinablePred P ∧ ¬Predictable R₁ T₁ P o M v k := by
  obtain ⟨_, room, loc⟩ := code o hle R₁ T₁ inferInstance inferInstance
  exact loc.hard room

lemma first_seed_oracle (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V) * ceilingLog (log X))
    (hn : 1 ≤ n) (size : n ^ 3 ≤ log X)
    (power : Exponential n N) (hm : Exponential w M) (scale : v ≤ X)
    (code : CodingFor X (X ^ 4 * u) M v 2) :
    ∃ S, 0 < S ∧ S ≤ (log X) ^ (2 * firstScale K) ∧ SeedOracle N (v * S) S u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨B, z, S, N', h⟩ := initial_pass K big base wide hn size
  have eq := h.output.uniq power
  subst N'
  obtain ⟨M', hle, hm'⟩ := h.masks
  rw [hm'.uniq hm] at hle
  obtain ⟨E, D, he, hd, ld⟩ :=
    first_table_power h.room (first_design K big base wide hn size).2 hn
  obtain ⟨R, _, _, rank⟩ := mask_ranks h.room h.width M
  have := h.design.bounded
  have := h.design.formula
  let s := wordSets (firstBits K : V) (firstAlphabet K : V) w B z
  let e := ceilingLog (log X) / 4
  let o := predictorSize n N D
  have bound : o * u ≤ X ^ 4 * u := Arithmetic.mul_le_mul_right
      (predictor_size power h.output_le ld)
  use S
  use h.seed.range_pos, h.short
  intro A dA
  obtain ⟨P, dp, hard⟩ := code.source (R₁ := BatchLeft s R A n w N M e E o)
    (T₁ := BatchRight s R A n w N M e E o) bound
  obtain ⟨T, _, _, rows⟩ := batch_trees (f := s) (P := P) (R₁ := A) h.room h.seed h.short n N M u
  have df := batch_output_defined (g := T) power v
  refine ⟨_, df.bound, df.graph, ?_⟩
  intro i hi
  have : 𝚺ᴿ₀.DefinablePred (A i) := by definability
  have est := (rows i hi).estimates h.room (first_extra_cutoff K big)
    h.design h.seed power hm he hd hle h.short scale rank (row_hard hi hard)
  exact est.tree power

end FirstOracle

section TwoPass

variable {X t S n N w M e E B w₁ M₁ : V} {f : V → V → V} {a : ℕ}

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma precision_budget {H R : V} (base : 2 ≤ H) (ht : t ≤ H) (d : ℕ) :
    t * (2 * ((2 * H ^ d) * R)) ≤ H ^ (d + 10) * R := by
  have two : (2 : V) * 2 ≤ H ^ 2 := by
    rw [sq]
    exact (Arithmetic.mul_le_mul_right base).trans (Arithmetic.mul_le_mul_left base)
  have hle : t * (2 * 2) ≤ H ^ 10 := calc
    _ ≤ H * (H ^ 2) := (Arithmetic.mul_le_mul_right ht).trans (Arithmetic.mul_le_mul_left two)
    _ = H ^ 3 := by rw [pow_succ H 2, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (one_lt_two.le.trans base) (by decide)
  rw [pow_add, mul_comm (H ^ d)]
  apply le_trans _ (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right hle))
  exact le_of_eq (by ac_rfl)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma precision_space {H R : V} {d p : ℕ} (base : 2 ≤ H) (small : R ≤ H ^ p) :
    2 * ((2 * H ^ d) * (H ^ (d + 10) * R)) ≤ H ^ (2 + d + (d + 10 + p)) := by
  rw [pow_add H (2 + d), pow_add H 2 d, pow_add H (d + 10) p,
    ← mul_assoc 2 (2 * H ^ d), ← mul_assoc 2 2]
  have two : (2 : V) * 2 ≤ H ^ 2 := by
    rw [sq]
    exact (Arithmetic.mul_le_mul_right base).trans (Arithmetic.mul_le_mul_left base)
  exact (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right two)).trans
    (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left small))

lemma two_pass_counting (K d : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (room : CountRoom X a) (degrees : 2 + d + (d + 10 + 2 * firstScale K) ≤ a)
    (base : ceilingLog (log X) ≤ w₁) (wide : w₁ ≤ (K : V) * ceilingLog (log X))
    (hm₁ : Exponential w₁ M₁)
    (positive : 1 ≤ t) (size : t ^ 3 ≤ log X)
    (design : Design n w t e f) (ht : Exponential t S) (hn : Exponential n N)
    (hm : Exponential w M) (he : Exponential e E) (hb : Exponential (n * E) B)
    (short : M ≤ (log X) ^ a)
    (coding₁ : CodingFor X (X ^ 4 * ((n + 1) * N)) M₁ ((log X) ^ (d + 10)) 2)
    (coding₂ : CodingFor X (predictorSize n N B) M ((log X) ^ d) 1) :
    ∃ D, 0 < D ∧ D ≤ (log X) ^ (d + 10 + 2 * firstScale K) ∧
      ∀ A : V → Prop, 𝚺ᴿ₀.DefinablePred A → ∃ r, Estimates A n N D ((log X) ^ d) r := by
  have high := (first_threshold K big).1
  have one := one_lt_two.le.trans high
  have floor := cutoff_step (c := 0) room.cutoff_le
  have scale : (log X) ^ (d + 10) ≤ X :=
    (short_lt room.pos floor (pow_le_pow_right₀ one
      (show d + 10 ≤ a by omega))).le
  obtain ⟨R, pr, small, oracle⟩ :=
    first_seed_oracle K big base wide positive size ht hm₁ scale coding₁
  have pos := mul_pos (pow_pos (lt_of_lt_of_le zero_lt_two high) (d + 10)) pr
  refine ⟨_, pos, ?_, ?_⟩
  · rw [pow_add _ (d + 10)]
    exact Arithmetic.mul_le_mul_left small
  intro A dA
  obtain ⟨G, H, _, _, reduce⟩ :=
    second_predictor_pass room floor design ht hn hm he hb short A
  obtain ⟨P, dp, hard⟩ := coding₂.source (R₁ := G) (T₁ := H) le_rfl
  obtain ⟨r, est⟩ := reduce P dp _ _ pos oracle
  have space : 2 * ((2 * (log X) ^ d) * ((log X) ^ (d + 10) * R)) < X ^ (0 + 1 : ℕ) := by
    rw [pow_one]
    exact short_lt room.pos floor ((precision_space high small).trans
      (pow_le_pow_right₀ one degrees))
  use r
  exact est _ space (precision_budget high (cube_lengths positive size).1 d) hard

end TwoPass

section DescriptionBounds

variable {X n N u v M z k : V} {C : ℕ}

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma CodingFor.shrink (h : CodingFor X u M z k) (hle : v ≤ u) :
    CodingFor X v M z k := fun c hc ↦ h c (hc.trans hle)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma output_power (pos : 0 < X) (size : n ≤ (C : V) * log X) :
    ∃ N, Exponential n N ∧ N ≤ X ^ C := by
  obtain ⟨b, lb, hb, _⟩ := log_pos pos
  obtain ⟨N, ⟨ln, hn⟩, _⟩ := power_initial_segment (power_scale hb C)
    (show n ≤ log X * (C : V) by rwa [mul_comm])
  use N
  exact ⟨hn, ln.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) lb _)⟩

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma batch_size (hn : Exponential n N) (hle : N ≤ X ^ C) :
    X ^ 4 * ((n + 1) * N) ≤ X ^ (4 + C * 2) := by
  rw [pow_add X 4, pow_mul, sq]
  exact Arithmetic.mul_le_mul_left (times_le ((succ_le_iff_lt.mpr hn.lt).trans hle) hle)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma full_size (hn : Exponential n N) (hle : N ≤ X ^ C) :
    predictorSize n N (N ^ 16) ≤ X ^ (C * 19) := by
  calc
    _ ≤ N * (N * (N * N ^ 16)) :=
      Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hn.lt.le))
    _ = N ^ 19 := by
      rw [pow_succ N 18, pow_succ N 17, pow_succ N 16]
      ac_rfl
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (Arithmetic.zero_le _) hle _

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma four_bits : Exponential (4 : V) ((16 : ℕ) : V) := by
  have h := standard_power (V := V) 4
  rw [show (2 ^ 4 : ℕ) = 16 from rfl, Nat.cast_ofNat] at h
  exact h

def LocalCodes (X : V) (C K d : ℕ) : Prop :=
  (∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V) * ceilingLog (log X) ∧
    Exponential w M ∧ CodingFor X (X ^ (4 + C * 2)) M ((log X) ^ (d + 10)) 2) ∧
  (∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V) * ceilingLog (log X) ∧
    Exponential w M ∧ CodingFor X (X ^ (C * 19)) M ((log X) ^ d) 1)

end DescriptionBounds

section Estimates

variable {X n : V}

def estimateFloor (C K : ℕ) := 2 + 124 * (2 * 124 + 4) + C + K
def estimateDegree (K d : ℕ) := 2 + d + (d + 10 + 2 * firstScale K) + 2 * K
def estimateThreshold (C K d : ℕ) :=
  firstThreshold K + 2 ^ estimateFloor C K + cutoff (estimateDegree K d) 1

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma estimate_sizes (C K d : ℕ) (large : (estimateThreshold C K d : V) ≤ log X) :
    (firstThreshold K : V) ≤ log X ∧ CountRoom X (estimateDegree K d) ∧
    2 ≤ ceilingLog (log X) ∧ (124 : V) * (2 * 124 + 4) ≤ ceilingLog (log X) ∧
    (C : V) ≤ ceilingLog (log X) ∧ (K : V) ≤ ceilingLog (log X) := by
  have large' : (firstThreshold K : V) + ((2 ^ estimateFloor C K : ℕ) : V) +
      (cutoff (estimateDegree K d) 1 : V) ≤ log X := by
    simpa only [estimateThreshold, Nat.cast_add] using large
  have big := le_trans le_self_add large'
  have first := le_trans le_self_add big
  obtain ⟨_, room, U, hu, low, _⟩ := first_threshold K first
  have fl := ((standard_power (estimateFloor C K)).monotone_le_iff hu).mpr
    (le_trans le_add_self (big.trans low))
  have fl' : (2 : V) + 124 * (2 * 124 + 4) + (C : V) + (K : V) ≤ ceilingLog (log X) := by
    simpa only [estimateFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using fl
  have both := le_trans le_self_add fl'
  have left := le_trans le_self_add both
  exact ⟨first, ⟨room.large, le_trans le_add_self large'⟩, le_trans le_self_add left,
    le_trans le_add_self left, le_trans le_add_self both, le_trans le_add_self fl'⟩

lemma estimates_exist (C K d : ℕ) (hc : 1 ≤ C)
    (large : (estimateThreshold C K d : V) ≤ log X) (length : n ≤ (C : V) * log X)
    (codes : LocalCodes X C K d) :
    ∃ N D, Exponential n N ∧ N ≤ X ^ C ∧ 0 < D ∧ D ≤ (log X) ^ (d + 10 + 2 * firstScale K) ∧
      ∀ A : V → Prop, 𝚺ᴿ₀.DefinablePred A → ∃ r, Estimates A n N D ((log X) ^ d) r := by
  obtain ⟨big, room, base, floor, cl, kl⟩ := estimate_sizes C K d large
  obtain ⟨⟨w₁, M₁, l₁, u₁, hm₁, code₁⟩, w, M, l, u, hm, code₂⟩ := codes
  obtain ⟨N, hn, bound⟩ := output_power room.pos length
  obtain ⟨high, _, U, hu, _, cap, _⟩ := first_threshold K big
  have width : w ≤ ceilingLog (log X) ^ 2 := by
    rw [sq]
    exact u.trans (Arithmetic.mul_le_mul_right kl)
  have short : M ≤ (log X) ^ (estimateDegree K d) := by
    obtain ⟨M', hm', small⟩ := scaled_length hu cap high K
      (show w ≤ ceilingLog (log X) * (K : V) by rwa [mul_comm])
    rw [hm'.uniq hm] at small
    exact small.trans (pow_le_pow_right₀ (one_lt_two.le.trans high) (Nat.le_add_left _ _))
  have hc' : (1 : V) ≤ (C : V) := by simpa using (Nat.cast_le (α := V)).mpr hc
  obtain ⟨B, _, _, positive, size, design⟩ := second_design room hm short
    (lt_of_lt_of_le one_lt_two high) floor base hc' cl width length
    (one_lt_two.le.trans (base.trans l))
  obtain ⟨b, _, hb, _⟩ := log_pos room.pos
  obtain ⟨S, ⟨_, ht⟩, _⟩ := power_initial_segment hb (cube_lengths positive size).1
  obtain ⟨D, pd, small, all⟩ := two_pass_counting K d big room (Nat.le_add_right _ _)
    l₁ u₁ hm₁ positive size design ht hn hm four_bits (power_scale hn 16) short
    (code₁.shrink (batch_size hn bound)) (code₂.shrink (full_size hn bound))
  use N
  exact ⟨D, hn, bound, pd, small, all⟩

end Estimates

section MessageSizes

variable {X u b B o v : V} {q : ℕ}

def messageFactor (C : ℕ) := 2 ^ 20 * (C + 1)
noncomputable def messageLength (X : V) (C : ℕ) := log X * (messageFactor C : V)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma message_power (C : ℕ) (pos : 0 < X) : ∃ B, Exponential (messageLength X C) B := by
  obtain ⟨U, _, hu, _⟩ := log_pos pos
  exact ⟨_, power_scale hu _⟩

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma locations_bound (base : 2 ≤ u) (size : b ≤ u ^ 2) :
    (b + 1) * b < u ^ 12 := by
  have hh : 1 < u := lt_of_lt_of_le one_lt_two base
  have hle : 1 ≤ u ^ 2 := one_le_pow₀ hh.le
  have left : b + 1 ≤ u ^ 3 := calc
    _ ≤ u ^ 2 + u ^ 2 := (add_le_add_left size 1).trans (add_le_add_right hle _)
    _ = 2 * u ^ 2 := (two_mul _).symm
    _ ≤ u * u ^ 2 := Arithmetic.mul_le_mul_right base
    _ = u ^ 3 := by rw [pow_succ u 2, mul_comm]
  apply lt_of_le_of_lt (times_le left size)
  rw [← pow_add]
  exact pow_lt_pow_right₀ hh (by decide)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma message_space (C : ℕ) (base : 2 ≤ log X)
    (fit : 2 * (q + 1) ≤ messageFactor C) (hb : Exponential (messageLength X C) B) :
    X ^ q * X ≤ B := by
  have one := one_lt_two.le.trans base
  obtain ⟨U, _, hu, lt⟩ := log_pos (lt_of_lt_of_le (zero_lt_one.trans_le one) (log_le_self X))
  have small : log X + 1 ≤ log X * 2 := by rw [mul_two]; exact add_le_add_right one _
  have f : (2 : V) * ((q + 1 : ℕ) : V) ≤ (messageFactor C : V) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := V)).mpr fit
  have hle : (log X + 1) * ((q + 1 : ℕ) : V) ≤ messageLength X C := by
    apply le_trans (Arithmetic.mul_le_mul_right small)
    rw [mul_assoc]
    exact Arithmetic.mul_le_mul_left f
  rw [← pow_succ]
  exact (pow_le_pow_left₀ (Arithmetic.zero_le _) lt.le _).trans
    ((power_scale hu.succ (q + 1)).monotone_le hb hle)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma message_locations (C : ℕ) (base : 2 ≤ log X)
    (big : (messageFactor C : V) ≤ log X) :
    0 < messageLength X C ∧ (messageLength X C + 1) * messageLength X C < (log X) ^ 12 := by
  have m : (0 : V) < (messageFactor C : V) := by
    have h : 0 < messageFactor C := by unfold messageFactor; omega
    simpa using (Nat.cast_lt (α := V)).mpr h
  exact ⟨mul_pos (lt_of_lt_of_le zero_lt_two base) m, locations_bound base
    (by rw [sq]; exact Arithmetic.mul_le_mul_left big)⟩

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma rate_to_count (h : 0 < u) (rate : u ^ 12 * v ≤ o) : v ≤ o / u ^ 12 := by
  have e := div_monotone rate (u ^ 12)
  rwa [div_mul_right _ (pow_pos h 12)] at e

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma rate_to_total {m : V} (h : 0 < o) (size : m < u ^ 12) : m * (o / u ^ 12) < o := by
  rcases (Arithmetic.zero_le (o / u ^ 12)).eq_or_lt with z | pos
  · rwa [← z, mul_zero]
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right size pos) (mul_div_le _ _)

end MessageSizes

section Pointwise

variable {X N M z k b B : V} {C q : ℕ}

def Pointwise (Test : V → V → V → V → Prop) (One : V → Prop)
    (Y : V → V → Prop) (X b p : V) (a : ℕ) : Prop :=
  ∃ R, 0 < R ∧ R ≤ (log X) ^ a ∧
    ∃ (key : V → V) (bad : V → V → Prop),
      (∀ j < R, key j < X) ∧ 𝚺ᴿ₀.DefinableRel bad ∧
      (∀ i < (b + 1) * b, ∃ v, CountOf R (bad i) v ∧ (log X) ^ 12 * v ≤ R) ∧
      ∀ j < R, ∀ i ≤ b, ∀ l < b, ¬bad (i * b + l) j →
        ∃ q < X, Test p (key j) (i * b + l) q ∧
          (∀ r < X, Test p (key j) (i * b + l) r → r = q) ∧
          ∀ y, Y y i → (One q ↔ digit l y = 1)

def PointCode (X M z : V) (C q : ℕ) : Prop :=
  ∀ (G H : V → V → Prop), 𝚺ᴿ₀.DefinableRel G → 𝚺ᴿ₀.DefinableRel H →
    ∃ (a : ℕ) (Test : V → V → V → V → Prop) (One : V → Prop),
      12 ≤ a ∧ CountRoom X a ∧ 𝚺ᴿ₀.DefinableRel₄ Test ∧
        𝚺ᴿ₀.DefinablePred One ∧
      ∀ B, Exponential (messageLength X C) B →
        ∀ Y : V → V → Prop, 𝚺ᴿ₀.DefinableRel Y → WordTable Y B (messageLength X C) →
          ∃ P : V → Prop, 𝚺ᴿ₀.DefinablePred P ∧ ∀ p < X ^ q,
            Advantage P (G p) (H p) M z 1 → Pointwise Test One Y X (messageLength X C) p a

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Advantage.lower {P G H : V → Prop} (h : Advantage P G H M z k) (hk : 1 ≤ k) :
    Advantage P G H M z 1 := by
  obtain ⟨u, v, cu, cv, lt⟩ := h
  use u
  exact ⟨v, cu, cv, lt_of_le_of_lt (add_le_add_right (Arithmetic.mul_le_mul_right hk) _) lt⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma PointCode.coding (localCode : PointCode X M z C q)
    (base : 2 ≤ log X) (big : (messageFactor C : V) ≤ log X)
    (fit : 2 * (q + 1) ≤ messageFactor C) (hk : 1 ≤ k) :
    CodingFor X (X ^ q) M z k := by
  intro L hle G H dG dH
  obtain ⟨a, Test, One, deg, room, test, one, encode⟩ := localCode G H dG dH
  obtain ⟨B, hb⟩ := message_power C room.pos
  obtain ⟨pos, size⟩ := message_locations C base big
  have short := size.le.trans (pow_le_pow_right₀ (one_lt_two.le.trans base) deg)
  have space := (Arithmetic.mul_le_mul_right hle).trans (message_space C base fit hb)
  use a
  refine ⟨room, _, B, X, X, pos, hb, short, space, Test, One, test, one, ?_⟩
  intro Y dy valid
  obtain ⟨P, dp, localBound⟩ := encode B hb Y dy valid
  use P
  use dp
  intro p hp adv
  obtain ⟨R, pr, small, key, bad, bound, db, rate, ok⟩ :=
    localBound p (lt_of_lt_of_le hp hle) (adv.lower hk)
  use R
  refine ⟨R / ((log X) ^ 12), small, rate_to_total pr size, key, bad, bound, db, ?_, ok⟩
  intro i hi
  obtain ⟨v, count, good⟩ := rate i hi
  use v
  exact ⟨rate_to_count (lt_of_lt_of_le zero_lt_two base) good, count⟩

def HasPointCode (X : V) (C K d q : ℕ) : Prop :=
  ∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V) * ceilingLog (log X) ∧
    Exponential w M ∧ PointCode X M ((log X) ^ d) C q

lemma exists_estimates_of_hasPointCode {n : V} (C K d : ℕ) (hc : 1 ≤ C)
    (large : (estimateThreshold C K d : V) ≤ log X)
    (big : (messageFactor C : V) ≤ log X) (length : n ≤ (C : V) * log X)
    (first : HasPointCode X C K (d + 10) (4 + C * 2))
    (second : HasPointCode X C K d (C * 19)) :
    ∃ N D, Exponential n N ∧ N ≤ X ^ C ∧ 0 < D ∧ D ≤ (log X) ^ (d + 10 + 2 * firstScale K) ∧
      ∀ A : V → Prop, 𝚺ᴿ₀.DefinablePred A → ∃ r, Estimates A n N D ((log X) ^ d) r := by
  have base := (first_threshold K (estimate_sizes C K d large).1).1
  obtain ⟨v, U, lv, uv, hv, code₁⟩ := first
  obtain ⟨w, M, lw, uw, hm, code₂⟩ := second
  exact estimates_exist C K d hc large length
    ⟨⟨v, U, lv, uv, hv, code₁.coding base big (by unfold messageFactor; omega) one_lt_two.le⟩,
      w, M, lw, uw, hm, code₂.coding base big (by unfold messageFactor; omega) le_rfl⟩

end Pointwise

end FFL.FirstOrder.Arithmetic.Relativized
