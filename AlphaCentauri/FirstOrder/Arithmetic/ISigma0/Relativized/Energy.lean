module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.Relativized.Comparison
/-! # Energy

Energy, moves and spectral gap estimates for relativized counting.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V]
    [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction]

/-! ## Energy -/

section GridFamily

variable {R : V}

variable {n N j y z a b D W : V}
  {f g : V → V}

variable {m : V} {f₁ : V → V → V → V} {g₁ : V → V → V}

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma lift_pair_rows (du : Graph₂ g₁) :
    Graph₃ (fun t j y ↦ g₁ ⟪t, j⟫ y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.bound
  have := du.graph
  definability

lemma Brief.threshold_rows (l : Brief b) (du : Graph₃ f₁) (W : V) :
    Graph₃ (fun t j y ↦ total b (fun i ↦ W * f₁ (i + b * t) j y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.bound
  have := du.graph
  have dg : Graph₃ (fun z y i ↦ W * f₁ (i + b * π₁ z) (π₂ z) y) := by definability
  apply (lift_pair_rows (l.family₂ dg)).of_iff
  intro t
  exact congrArg (total b) (funext fun i ↦ by simp)

def GridFamily (g₁ : V → V → V) (m n N b D W : V) (f₁ : V → V → V → V) : Prop :=
  Graph₃ f₁ ∧ ∀ t < m,
    MeanTree n N (b * D) (fun y ↦ W * D * g₁ t y) (f₁ t) ∧ SuffixOnly n N (f₁ t) ∧
    ∀ j ≤ n, ∀ y < N, f₁ t j y ≤ W * D * b

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma reindex_rows (du : Graph₃ f₁) (b t : V) :
    Graph₃ (fun i j y ↦ f₁ (i + b * t) j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.bound
  have := du.graph
  definability

/-- The parameter in the high bits may have a different width from the vertex. -/
def TestSupply (n N R D W : V) : Prop :=
  ∀ P : V → V → Prop, 𝚺ᴿ₀.DefinableRel P → ∃ f₁, FamilyTree P n N R D W f₁

lemma TestSupply.grid (fam : TestSupply n N R D W) (l : Brief b)
    (room : b * m ≤ R) (dv : Graph₂ g₁)
    (small : ∀ t < m, ∀ y < N, g₁ t y ≤ b) :
    ∃ f₁, GridFamily g₁ m n N b D W f₁ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dv.bound
  have := dv.graph
  obtain ⟨f₁, h⟩ := fam (fun z y ↦ z % b < g₁ (z / b) y) (by definability)
  refine ⟨_, l.threshold_rows h.1 W, ?_⟩
  intro t ht
  have row : FamilyTree (fun i y ↦ i < g₁ t y) n N b D W (fun i j y ↦ f₁ (i + b * t) j y) := by
    use reindex_rows h.1 b t
    intro i hi
    have e := h.2 _ ((pack_lt hi ht).trans_le room)
    dsimp only at e
    rwa [low_pack hi, high_pack hi] at e
  have d : Graph₃ (fun i j y ↦ W * f₁ (i + b * t) j y) := by
    have := h.1.bound
    have := h.1.graph
    definability
  have x := l.mean_sum (v := fun i y ↦ W * D * truthBit (i < g₁ t y)) d
    (e := fun _ ↦ D) (by definability) (fun i hi ↦ (row.2 i hi).1.mean_tree)
  rw [(sum_constant b D).total_eq] at x
  refine ⟨⟨x.graph, ?_, x.upper, x.lower⟩, ?_, ?_⟩
  · intro y hy
    exact (x.leaf y hy).trans (Sums.total_eq (Sums.scale
      (count_initial_segment l (small t ht y hy)) (W * D)))
  · intro j hj y hy z hz eq
    apply l.identify (family_column d j z)
    intro i hi
    exact congrArg (W * ·) ((row.2 i hi).2 j hj _ hy _ hz eq).symm
  · intro j hj y hy
    rw [mul_comm (W * D) b]
    exact (l.tot (family_column d j y)).bound
      (fun i hi ↦ Arithmetic.mul_le_mul_left ((row.2 i hi).1.range j hj y hy))

lemma HasFamilies.grid (fam : HasFamilies n N D W) (l : Brief b)
    (room : b * m ≤ N) (dv : Graph₂ g₁)
    (small : ∀ t < m, ∀ y < N, g₁ t y ≤ b) :
    ∃ f₁, GridFamily g₁ m n N b D W f₁ :=
  TestSupply.grid (R := N) fam l room dv small

end GridFamily

section DiagonalError

variable {j k a : V}
  {f g : V → V}

lemma Brief.cross_row (l : Brief k) (df : Graph₁ f)
    (dg : Graph₁ g) (hj : j < k)
    (off : ∀ i < k, i ≠ j → f i ≤ g i + a) :
    total k f + g j ≤ total k g + f j + k * a := by
  have one (u : V → V) : Sums k (fun i ↦ u j * truthBit (i = j)) (u j) := by
    simpa only [mul_one] using Sums.scale (count_singleton hj) (u j)
  apply ((l.tot df).add (one g)).mono (((l.tot dg).add (one f)).add (sum_constant k a))
  intro i hi
  by_cases e : i = j
  · subst i
    simp only [truthBit, ite_true, mul_one]
    exact (add_comm _ _).le.trans le_self_add
  · simpa only [truthBit, e, ite_false, mul_zero, add_zero] using off i hi e

lemma Brief.cross_bound (l : Brief k) (df : Graph₁ f)
    (dg : Graph₁ g)
    (off : ∀ i < k, ∀ j < k, i ≠ j → f (i + k * j) ≤ g (i + k * j) + a) :
    total (k * k) f + total k (fun j ↦ g (j + k * j)) ≤
      total (k * k) g + total k (fun j ↦ f (j + k * j)) + k * (k * a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have rows {u : V → V} (du : Graph₁ u) :
      Graph₂ (fun j i ↦ u (i + k * j)) ∧
        Graph₁ (fun j ↦ u (j + k * j)) := by
    have := du.bound
    have := du.graph
    constructor <;> definability
  obtain ⟨f₁, f₂⟩ := rows df
  obtain ⟨g₁, g₂⟩ := rows dg
  rw [l.pack l df, l.pack l dg]
  apply ((l.tot (l.family f₁)).add (l.tot g₂)).mono
    (((l.tot (l.family g₁)).add (l.tot f₂)).add (sum_constant _ _))
  intro j hj
  exact l.cross_row (matrix_row f₁ j) (matrix_row g₁ j) hj (fun i hi ↦ off i hi j hj)

lemma Brief.diagonal_error (l : Brief k) (df : Graph₁ f)
    (dg : Graph₁ g)
    (off : ∀ i < k, ∀ j < k, i ≠ j → ¬ Apart a (f (i + k * j)) (g (i + k * j))) :
    ¬ Apart (k * (k * a)) (total (k * k) f + total k (fun j ↦ g (j + k * j)))
      (total (k * k) g + total k (fun j ↦ f (j + k * j))) := by
  have h := l.cross_bound df dg (a := a)
    (fun i hi j hj ne ↦ le_of_not_gt fun e ↦ off i hi j hj ne (.inl e))
  have g' := l.cross_bound dg df (a := a)
    (fun i hi j hj ne ↦ le_of_not_gt fun e ↦ off i hi j hj ne (.inr e))
  exact fun e ↦ e.elim h.not_gt g'.not_gt

end DiagonalError

section

variable {n N j k y z a b D W : V} {f₁ : V → V → V}
  {f g : V → V}

variable {g₁ h₁ : V → V → V} {f₂ g₂ : V → V → V → V}

noncomputable def plusGram (k : V) (g₁ h₁ : V → V → V) (z y : V) :=
  g₁ (z % k) y * g₁ (z / k) y + h₁ (z % k) y * h₁ (z / k) y

noncomputable def minusGram (k : V) (g₁ h₁ : V → V → V) (z y : V) :=
  g₁ (z % k) y * h₁ (z / k) y + h₁ (z % k) y * g₁ (z / k) y

noncomputable def vectorSum (k : V) (g₁ : V → V → V) (y : V) := total k (fun i ↦ g₁ i y)

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma gram_graphs (dp : Graph₂ g₁) (dq : Graph₂ h₁) (k : V) :
    Graph₂ (plusGram k g₁ h₁) ∧ Graph₂ (minusGram k g₁ h₁) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.bound
  have := dp.graph
  have := dq.bound
  have := dq.graph
  unfold plusGram minusGram
  constructor <;> definability

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma packed_product_column (df : Graph₁ f)
    (dg : Graph₁ g) (k : V) :
    Graph₁ (fun z ↦ f (z % k) * g (z / k)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  have := dg.bound
  have := dg.graph
  definability

lemma gram_totals (l : Brief k) (dp : Graph₂ g₁)
    (dq : Graph₂ h₁) (y : V) :
    total (k * k) (fun z ↦ plusGram k g₁ h₁ z y) = (vectorSum k g₁ y) ^ 2 + (vectorSum k h₁ y) ^ 2 ∧
    total (k * k) (fun z ↦ minusGram k g₁ h₁ z y) = 2 * vectorSum k g₁ y * vectorSum k h₁ y := by
  have f := matrix_row (matrix_flip dp) y
  have g := matrix_row (matrix_flip dq) y
  unfold plusGram minusGram vectorSum
  constructor
  · rw [(l.mul l).plus (packed_product_column f f k) (packed_product_column g g k),
      l.product l f f, l.product l g g, sq, sq]
  · rw [(l.mul l).plus (packed_product_column f g k) (packed_product_column g f k),
      l.product l f g, l.product l g f, two_mul, add_mul, mul_comm (total k (fun i ↦ h₁ i y))]

def FlipSeparated (n N k : V) (g₁ h₁ : V → V → V) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j → CancelAxis n N (g₁ i) (h₁ i) (g₁ j) (h₁ j)

omit [Oracle V] in
lemma CancelAxis.scale {u v : V → V} (h : CancelAxis n N f g u v) (a : V) :
    CancelAxis n N (fun y ↦ a * f y) (fun y ↦ a * g y) u v := by
  obtain ⟨i, hi, e⟩ := h
  use i, hi
  rcases e with ⟨o, w⟩ | ⟨o, w⟩
  · exact .inl ⟨fun y hy z hz x ↦ ⟨congrArg (a * ·) (o y hy z hz x).1,
      congrArg (a * ·) (o y hy z hz x).2⟩, w⟩
  · exact .inr ⟨o, fun y hy z hz x ↦ ⟨congrArg (a * ·) (w y hy z hz x).1,
      congrArg (a * ·) (w y hy z hz x).2⟩⟩

lemma orthogonal_error (hn : Exponential n N) (l : Brief k) (sep : FlipSeparated n N k g₁ h₁)
    (pos : GridFamily (plusGram k g₁ h₁) (k * k) n N b D W f₂)
    (neg : GridFamily (minusGram k g₁ h₁) (k * k) n N b D W g₂) :
    ¬ Apart (k * (k * (n * (b * D + b * D))))
      (total (k * k) (fun z ↦ f₂ z n 0) + total k (fun j ↦ g₂ (j + k * j) n 0))
      (total (k * k) (fun z ↦ g₂ z n 0) + total k (fun j ↦ f₂ (j + k * j) n 0)) := by
  apply l.diagonal_error (family_column pos.1 n 0) (family_column neg.1 n 0)
  intro i hi j hj ne
  obtain ⟨a, hr, _⟩ := pos.2 _ (pack_lt hi hj)
  obtain ⟨w, hs, _⟩ := neg.2 _ (pack_lt hi hj)
  apply ((sep i hi j hj ne).scale (W * D)).orthogonal hn _ _ hr hs
  · simpa only [plusGram, low_pack hi, high_pack hi, mul_add, mul_assoc] using a
  · simpa only [minusGram, low_pack hi, high_pack hi, mul_add, mul_assoc] using w

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma tree_select {m : V} (h : GridFamily g₁ m n N b D W f₂)
    (df : Graph₁ f) (sel : ∀ i < k, f i < m) :
    GridFamily (fun i y ↦ g₁ (f i) y) k n N b D W (fun i j y ↦ f₂ (f i) j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.1.bound
  have := h.1.graph
  have := df.bound
  have := df.graph
  exact ⟨by definability, fun i hi ↦ h.2 _ (sel i hi)⟩

lemma grid_sum (l : Brief k) (dp : Graph₂ g₁)
    (h : GridFamily g₁ k n N b D W f₂) :
    let f₁ := fun j y ↦ total k (fun i ↦ f₂ i j y)
    MeanTree n N (k * (b * D)) (fun y ↦ W * D * vectorSum k g₁ y) f₁ ∧ SuffixOnly n N f₁ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : Graph₁ (fun _ : V ↦ b * D) := by definability
  have a := l.mean_sum (v := fun i y ↦ W * D * g₁ i y) h.1 de (fun i hi ↦ (h.2 i hi).1)
  rw [(sum_constant k (b * D)).total_eq] at a
  refine ⟨⟨a.graph, ?_, a.upper, a.lower⟩, ?_⟩
  · intro y hy
    exact (a.leaf y hy).trans (l.times (matrix_row (matrix_flip dp) y) (W * D))
  · intro j hj y hy z hz e
    apply l.identify (family_column h.1 j z)
    exact fun i hi ↦ ((h.2 i hi).2.1 j hj _ hy _ hz e).symm

noncomputable def diagonalSum (k : V) (g₁ : V → V → V) (y : V) :=
  total k (fun j ↦ g₁ (j + k * j) y)

lemma grid_diag (l : Brief k) (dp : Graph₂ g₁)
    (h : GridFamily g₁ (k * k) n N b D W f₂) :
    let f₁ := fun j y ↦ total k (fun i ↦ f₂ (i + k * i) j y)
    MeanTree n N (k * (b * D)) (fun y ↦ W * D * diagonalSum k g₁ y) f₁ ∧ SuffixOnly n N f₁ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.bound
  have := dp.graph
  have df : Graph₁ (fun i ↦ i + k * i) := by definability
  have dq : Graph₂ (fun i y ↦ g₁ (i + k * i) y) := by definability
  exact grid_sum l dq (tree_select h df (fun i hi ↦ pack_lt hi hi))

end

section OrthogonalSum

variable {R : V}

variable {n N k y z a b c D W d : V} {f₁ g₁ : V → V → V}
  {f g : V → V}

variable {h₁ f₂ : V → V → V} {g₂ h₂ : V → V → V → V}

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma gram_bound (hp : ∀ i < k, ∀ y < N, h₁ i y ≤ b)
    (hq : ∀ i < k, ∀ y < N, f₂ i y ≤ b) {z : V} (hz : z < k * k) (hy : y < N) :
    plusGram k h₁ f₂ z y ≤ b * b + b * b ∧ minusGram k h₁ f₂ z y ≤ b * b + b * b := by
  have pos : 0 < k := lt_of_not_ge (fun h ↦ by
    rw [le_antisymm h (Arithmetic.zero_le k), zero_mul] at hz
    exact (Arithmetic.zero_le z).not_gt hz)
  have lo := mod_lt z pos
  have hi := div_lt_of_lt_mul hz
  exact ⟨add_le_add (times_le (hp _ lo _ hy) (hp _ hi _ hy))
    (times_le (hq _ lo _ hy) (hq _ hi _ hy)),
    add_le_add (times_le (hp _ lo _ hy) (hq _ hi _ hy))
    (times_le (hq _ lo _ hy) (hp _ hi _ hy))⟩

lemma orthogonal_sum (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b * b + b * b)) (room : (b * b + b * b) * (k * k) ≤ R)
    (dp : Graph₂ h₁) (dq : Graph₂ f₂)
    (hp : ∀ i < k, ∀ y < N, h₁ i y ≤ b) (hq : ∀ i < k, ∀ y < N, f₂ i y ≤ b)
    (sep : FlipSeparated n N k h₁ f₂) :
    let d := (b * b + b * b) * D
    ∃ f₁ g₁ t u,
      MeanTree n N (k * k * d) (fun y ↦ W * D * ((vectorSum k h₁ y) ^ 2
          + (vectorSum k f₂ y) ^ 2)) f₁ ∧
      MeanTree n N (k * k * d) (fun y ↦ W * D * (2 * vectorSum k h₁ y * vectorSum k f₂ y)) g₁ ∧
      MeanTree n N (k * d) (fun y ↦ W * D * diagonalSum k (plusGram k h₁ f₂) y) t ∧
      MeanTree n N (k * d) (fun y ↦ W * D * diagonalSum k (minusGram k h₁ f₂) y) u ∧
      SuffixOnly n N f₁ ∧ SuffixOnly n N g₁ ∧ SuffixOnly n N t ∧ SuffixOnly n N u ∧
      ¬ Apart (k * (k * (n * (d + d)))) (f₁ n 0 + u n 0) (g₁ n 0 + t n 0) := by
  obtain ⟨da, dc⟩ := gram_graphs dp dq k
  obtain ⟨g₂, hu⟩ := fam.grid lb room da (fun _ hz _ hy ↦ (gram_bound hp hq hz hy).1)
  obtain ⟨h₂, ht⟩ := fam.grid lb room dc (fun _ hz _ hy ↦ (gram_bound hp hq hz hy).2)
  obtain ⟨a, ar⟩ := grid_sum (l.mul l) da hu
  obtain ⟨c, cr⟩ := grid_sum (l.mul l) dc ht
  obtain ⟨e, er⟩ := grid_diag l da hu
  obtain ⟨g, gr⟩ := grid_diag l dc ht
  refine ⟨_, _, _, _, ⟨a.graph, ?_, a.upper, a.lower⟩, ⟨c.graph, ?_, c.upper, c.lower⟩,
    e, g, ar, cr, er, gr, orthogonal_error hn l sep hu ht⟩
  · intro y hy
    exact (a.leaf y hy).trans (congrArg (W * D * ·) (gram_totals l dp dq y).1)
  · intro y hy
    exact (c.leaf y hy).trans (congrArg (W * D * ·) (gram_totals l dp dq y).2)

end OrthogonalSum

section AxisFunction

variable {n N j y z a : V} {f₁ : V → V → V}
  {f g : V → V}

variable {i v : V}

def BitComplement (n N j y z : V) : Prop :=
  z < N ∧ ∀ i < n, digit i z = 1 ↔ ((digit i y = 1) ↔ i ≠ j)

lemma complement_exists (hn : Exponential n N) (j y : V) : ∃! z, BitComplement n N j y z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴿ₀.DefinablePred (fun i ↦ (digit i y = 1) ↔ i ≠ j) := by definability
  exact bit_comprehension (P := fun i ↦ (digit i y = 1) ↔ i ≠ j) hn

noncomputable def flipAt (hn : Exponential n N) (j y : V) :=
  Classical.choose! (complement_exists hn j y)

lemma flipAt_spec (hn : Exponential n N) (j y : V) : BitComplement n N j y (flipAt hn j y) :=
  (Classical.choose!_eq_iff_right (complement_exists hn j y)).mp rfl

lemma flipAt_defined (hn : Exponential n N) : Graph₂ (flipAt hn) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴿ₀.DefinableRel₃ (fun z j y ↦ BitComplement n N j y z) := by
    unfold BitComplement
    definability
  exact ⟨⟨&N, fun v ↦ (flipAt_spec hn (v 0) (v 1)).1.le⟩,
    d.of_iff (fun _ ↦ Classical.choose!_eq_iff_right _)⟩

lemma flipAt_axis (hn : Exponential n N) (hj : j < n) (y : V) : AxisFlip n j y (flipAt hn j y) := by
  have e := (flipAt_spec hn j y).2
  constructor
  · intro i hi ne
    symm
    apply same_digit_by_one
    exact (e i hi).trans ⟨fun h ↦ h.mpr ne, fun h ↦ ⟨fun _ ↦ ne, fun _ ↦ h⟩⟩
  · intro eq
    have q := e j hj
    rw [eq] at q
    simp at q

lemma flipAt_mask (hn : Exponential n N) (hj : j < n) :
    ∃ a < N, ∀ y < N, flipAt hn j y = xorWord n N y a := by
  obtain ⟨a, ha, flip⟩ := axis_mask hn hj
  use a, ha
  intro y hy
  apply word_ext hn (flipAt_spec hn _ _).1 (xor_bits hn hy a).1
  intro i hi
  have f := flipAt_axis hn hj y
  by_cases e : i = j
  · subst i; rw [flip_distinct f.2 (flip y hy).2]
  · rw [← f.1 i hi e, ← (flip y hy).1 i hi e]

lemma SuffixOnly.reveal (h : SuffixOnly n N f₁) (hn : Exponential n N) (hj : j < n) :
    RevealAt n N j (f₁ j) (fun y ↦ f₁ j (flipAt hn j y)) := by
  obtain ⟨a, _, eq⟩ := flipAt_mask hn hj
  have flip (y : V) (hy : y < N) : AxisFlip n j y (xorWord n N y a) := by
    rw [← eq y hy]
    exact flipAt_axis hn hj y
  intro y hy z hz prior
  dsimp only
  rw [eq y hy, eq z hz]
  exact suffix_difference hn hj h flip y hy z hz prior

end AxisFunction

section

variable {n N j y a b c x z : V} {f₁ : V → V → V}
  {f g : V → V}

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma tree_height_short (hn : Exponential n N) : Brief (n + 1) := by
  apply brief_of_bound (X := 2 * N) (d := 1)
  rw [pow_one, hn.succ.log_eq_of_exp]

lemma sum_endpoints (hn : Exponential n N) (df : Graph₁ f) :
    total n (fun j ↦ f (j + 1)) + f 0 = total n f + f n := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  have l := tree_height_short hn
  have h := l.mono (le_self_add : n ≤ n + 1)
  have st := l.tot df
  have one (g : V → V) : Sums 1 g (g 0) := by
    have e := sum_single (f := g) zero_lt_one (fun i hi ne ↦
      False.elim (ne (lt_one_iff_eq_zero.mp hi)))
    exact e
  have endpt := sum_append st (h.tot df) (one (fun i ↦ f (n + i)))
  have shift : Graph₁ (fun j ↦ f (j + 1)) := by definability
  have t : Sums (1 + n) f (total (n + 1) f) := by rw [add_comm 1 n]; exact st
  have e := sum_append t (one f) ((h.tot shift).congr (g := fun j ↦ f (1 + j))
    (fun j _ ↦ congrArg f (add_comm _ _)))
  rw [add_zero] at endpt
  rw [add_comm _ (f 0), ← e, endpt]

lemma total_close (l : Brief n) (df : Graph₁ f)
    (dg : Graph₁ g) (point : ∀ i < n, ¬ Apart x (f i) (g i)) :
    ¬ Apart (n * x) (total n f) (total n g) := by
  have left := (l.tot df).mono ((l.tot dg).add (sum_constant n x))
    (fun i hi ↦ le_of_not_gt fun e ↦ point i hi (.inl e))
  have right := (l.tot dg).mono ((l.tot df).add (sum_constant n x))
    (fun i hi ↦ le_of_not_gt fun e ↦ point i hi (.inr e))
  exact fun bad ↦ bad.elim left.not_gt right.not_gt

omit [Oracle V] in
lemma telescope_cancel {p q t : V} (eq : t + a = p + b)
    (close : ¬ Apart x (2 * t) (p + q)) : ¬ Apart x (p + 2 * b) (q + 2 * a) := by
  have l := le_of_not_gt fun h ↦ close (.inl h)
  have w := le_of_not_gt fun h ↦ close (.inr h)
  have left : p + 2 * b ≤ q + 2 * a + x := by
    apply (add_le_add_iff_left p).mp
    calc
      _ = 2 * (p + b) := by grind
      _ = 2 * t + 2 * a := by rw [← eq, mul_add]
      _ ≤ p + q + x + 2 * a := add_le_add_left l _
      _ = _ := by ac_rfl
  have right : q + 2 * a ≤ p + 2 * b + x := by
    apply (add_le_add_iff_left p).mp
    calc
      _ = p + q + 2 * a := by ac_rfl
      _ ≤ 2 * t + x + 2 * a := add_le_add_left w _
      _ = 2 * (t + a) + x := by grind
      _ = _ := by rw [eq]; grind
  exact fun bad ↦ bad.elim left.not_gt right.not_gt

lemma telescope_rows (hn : Exponential n N)
    (df : Graph₁ f) (dg : Graph₁ g)
    (step : ∀ i < n, ¬ Apart x (2 * f (i + 1)) (f i + g i)) :
    ¬ Apart (n * x) (total n f + 2 * f n) (total n g + 2 * f 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  have := dg.bound
  have := dg.graph
  have l := (tree_height_short hn).mono (le_self_add : n ≤ n + 1)
  have shift : Graph₁ (fun i ↦ f (i + 1)) := by definability
  have sum : Graph₁ (fun i ↦ f i + g i) := by definability
  have c := total_close l (tree_scale_def shift 2) sum step
  rw [l.times shift, l.plus df dg] at c
  exact telescope_cancel (sum_endpoints hn df) c

lemma MeanTree.sibling (h : MeanTree n N x f f₁) (hn : Exponential n N)
    (hj : j < n) (hy : y < N) : ¬ Apart (2 * x) (2 * f₁ (j + 1) y)
      (f₁ j y + f₁ j (flipAt hn j y)) := by
  have e := flipAt_spec hn j y
  have same : Force n j y y (digit j y = 1) := by
    intro i hi
    by_cases q : i = j <;> simp [q]
  have opp : Force n j y (flipAt hn j y) (digit j y ≠ 1) := by
    intro i hi
    rw [e.2 i hi]
    by_cases q : i = j <;> simp [q]
  have pair {l u : V} (hl : l < N) (hu : u < N)
      (lo : Force n j y l False) (hi : Force n j y u True) :
      ¬ Apart (2 * x) (2 * f₁ (j + 1) y) (f₁ j l + f₁ j u) :=
    fun bad ↦ bad.elim (h.upper _ hj _ hy _ hl _ hu lo hi).not_gt
      (h.lower _ hj _ hy _ hl _ hu lo hi).not_gt
  by_cases on : digit j y = 1
  · rw [add_comm (f₁ j y)]
    simp only [on, ne_eq, not_true_eq_false] at same opp
    exact pair e.1 hy opp same
  · simp only [on, ne_eq, not_false_eq_true] at same opp
    exact pair hy e.1 same opp

lemma MeanTree.telescope (h : MeanTree n N x f f₁) (hr : SuffixOnly n N f₁)
    (hn : Exponential n N) (hy : y < N) :
    ¬ Apart (n * (2 * x)) (total n (fun i ↦ f₁ i y) + 2 * f₁ n 0)
      (total n (fun i ↦ f₁ i (flipAt hn i y)) + 2 * f y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.bound
  have := h.graph.graph
  have := (flipAt_defined hn).bound
  have := (flipAt_defined hn).graph
  rw [← hr.root hy hn.range_pos, ← h.leaf y hy]
  exact telescope_rows hn (f := fun i ↦ f₁ i y) (g := fun i ↦ f₁ i (flipAt hn i y))
    (by definability) (by definability) (fun _ hi ↦ h.sibling hn hi hy)

noncomputable def siblingValues (hn : Exponential n N) (f₁ : V → V → V) (j y : V) :=
  f₁ j (flipAt hn j y)

lemma sibling_graph (hn : Exponential n N) (dr : Graph₂ f₁) :
    Graph₂ (siblingValues hn f₁) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.bound
  have := dr.graph
  have := (flipAt_defined hn).bound
  have := (flipAt_defined hn).graph
  unfold siblingValues
  definability

lemma reveal_separated (hn : Exponential n N) (hr : SuffixOnly n N f₁) :
    FlipSeparated n N n f₁ (siblingValues hn f₁) := by
  intro i hi j hj ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · use i, hi
    exact .inl ⟨(hr.reveal hn hi).odd, (hr.reveal hn hj).even hj lt⟩
  · use j, hj
    exact .inr ⟨(hr.reveal hn hj).odd, (hr.reveal hn hi).even hi gt⟩

end

section

variable {l N b z i j : V} {f g : V → V → V}

noncomputable def lane (z : V) := z % 2
noncomputable def across (z : V) := 1 - lane z
noncomputable def distance (z : V) := 1 + z / 2 % 2
noncomputable def sourceIndex (z : V) := z / 2 / 2
noncomputable def shiftLength (l : V) := 2 * (2 * (l - 2))
noncomputable def sourceAxis (l z : V) := axis (2 * l) (lane z) (sourceIndex z)

omit [Oracle V] in
lemma lane_range (z : V) : lane z < 2 := mod_lt _ zero_lt_two
omit [Oracle V] in
lemma across_range (z : V) : across z < 2 := (sub_le_self _ _).trans_lt one_lt_two
omit [Oracle V] in
lemma lane_diff (z : V) : lane z ≠ across z := by
  have h := lane_range z
  rw [← one_add_one_eq_two, lt_succ_iff_le] at h
  rcases le_one_iff_eq_zero_or_one.mp h with e | e <;> simp [across, e]

omit [Oracle V] in
lemma distance_range (z : V) : 0 < distance z ∧ distance z ≤ 2 := by
  have h : z / 2 % 2 ≤ 1 :=
    lt_succ_iff_le.mp ((mod_lt (z / 2) zero_lt_two).trans_eq one_add_one_eq_two.symm)
  exact ⟨pos_iff_one_le.mpr le_self_add, (add_le_add_right h _).trans_eq one_add_one_eq_two⟩

omit [Oracle V] in
lemma source_top (hl : 2 ≤ l) (hz : z < shiftLength l) :
    sourceIndex z + distance z < l := by
  have x : z / 2 < 2 * (l - 2) := div_lt_of_lt_mul (by rw [mul_comm]; exact hz)
  have y : sourceIndex z < l - 2 := div_lt_of_lt_mul (by rw [mul_comm]; exact x)
  exact (add_lt_add_of_lt_of_le y (distance_range z).2).trans_eq (sub_add_self_of_le hl)

omit [Oracle V] in
lemma source_inside (hl : 2 ≤ l) (hz : z < shiftLength l) : sourceIndex z < l :=
  le_self_add.trans_lt (source_top hl hz)

omit [Oracle V] in
lemma shift_index_inj (a : lane i = lane j) (b : sourceIndex i = sourceIndex j)
    (c : distance i = distance j) : i = j := by
  have e : i / 2 % 2 = j / 2 % 2 := add_left_cancel c
  have d : i / 2 = j / 2 := by
    calc
      _ = 2 * (i / 2 / 2) + i / 2 % 2 := (div_add_mod _ _).symm
      _ = 2 * (j / 2 / 2) + j / 2 % 2 := by unfold sourceIndex at b; rw [b, e]
      _ = _ := div_add_mod _ _
  calc
    _ = 2 * (i / 2) + i % 2 := (div_add_mod _ _).symm
    _ = 2 * (j / 2) + j % 2 := by unfold lane at a; rw [a, d]
    _ = _ := div_add_mod _ _

structure ShiftFamily (l N : V) (g : V → V → V) : Prop where
  graph : Graph₂ g
  shear : ∀ z, BlockShear (2 * l) N (ShiftControl l (lane z) (across z) (distance z)) (g z)

def FamilyImage (l N z y x : V) : Prop :=
  ChangePrefix (2 * l) N (ShiftControl l (lane z) (across z) (distance z)) (2 * l) y x

lemma family_image (hn : Exponential (2 * l) N) (z y : V) : ∃! x, FamilyImage l N z y x := by
  obtain ⟨g, _, run⟩ :=
    prefix_map hn (M := ShiftControl l (lane z) (across z) (distance z)) inferInstance
  refine ⟨_, run (2 * l) y, ?_⟩
  intro x hx
  apply word_ext hn hx.1 (run _ _).1
  exact fun i hi ↦ (hx.2 i hi).trans ((run _ _).2 i hi).symm

lemma shift_family (hn : Exponential (2 * l) N) : ∃ g, ShiftFamily l N g := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let g := fun z y ↦ Classical.choose! (family_image hn z y)
  have spec (z y x : V) : x = g z y ↔ FamilyImage l N z y x := Classical.choose!_eq_iff_right _
  have dg : 𝚺ᴿ₀.DefinableRel₃ (fun x z y ↦ FamilyImage l N z y x) := by
    unfold FamilyImage ChangePrefix ShiftControl axis across distance lane
    definability
  exact ⟨g, ⟨⟨&N, fun v ↦ ((spec (v 0) (v 1) _).mp rfl).1.le⟩,
    dg.of_iff (fun v ↦ spec (v 1) (v 2) (v 0))⟩, fun z y _ ↦ (spec z y _).mp rfl⟩

noncomputable def moved (l : V) (g f : V → V → V) (z y : V) := f (sourceAxis l z) (g z y)

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma ShiftFamily.moved_def (h : ShiftFamily l N g) (dr : Graph₂ f) :
    Graph₂ (moved l g f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.bound
  have := h.graph.graph
  have := dr.bound
  have := dr.graph
  unfold moved sourceAxis axis sourceIndex lane
  definability

end

section ShiftEnergy

variable {R : V}

variable {l N D W b i j : V} {f₁ g₁ : V → V → V}

lemma ShiftFamily.separated (h : ShiftFamily l N g₁) (hn : Exponential (2 * l) N)
    (hl : 2 ≤ l) (hr : SuffixOnly (2 * l) N f₁) :
    FlipSeparated (2 * l) N (shiftLength l) (moved l g₁ f₁) (moved l g₁ (siblingValues hn f₁)) := by
  intro i hi j hj ne
  exact shift_cancel (T := g₁ i) (U := g₁ j) (f := f₁ (sourceAxis l i)) (f' := f₁ (sourceAxis l j))
    (g := siblingValues hn f₁ (sourceAxis l i)) (g' := siblingValues hn f₁ (sourceAxis l j))
    (h.shear i) (h.shear j)
    (lane_range i) (across_range i) (lane_diff i) (distance_range i).1 (source_top hl hi)
    (lane_range j) (across_range j) (lane_diff j) (distance_range j).1 (source_top hl hj)
    (hr.reveal hn (axis_lt (lane_range i) (source_inside hl hi)))
    (hr.reveal hn (axis_lt (lane_range j) (source_inside hl hj)))
    (fun e ↦ ne (shift_index_inj e.1 e.2.1 e.2.2))

lemma ShiftFamily.energy (h : ShiftFamily l N g₁) (hn : Exponential (2 * l) N)
    (hl : 2 ≤ l) (hr : SuffixOnly (2 * l) N f₁) (dr : Graph₂ f₁)
    (cap : ∀ i < 2 * l, ∀ y < N, f₁ i y ≤ b)
    (fam : TestSupply (2 * l) N R D W) (lb : Brief (b * b + b * b))
    (room : (b * b + b * b) * (shiftLength l * shiftLength l) ≤ R) :
    let k := shiftLength l
    let P := moved l g₁ f₁
    let Q := moved l g₁ (siblingValues hn f₁)
    let E := (b * b + b * b) * D
    ∃ a s t u,
      MeanTree (2 * l) N (k * k * E) (fun y ↦ W * D *
          ((vectorSum k P y) ^ 2 + (vectorSum k Q y) ^ 2)) a ∧
      MeanTree (2 * l) N (k * k * E) (fun y ↦ W * D * (2 * vectorSum k P y * vectorSum k Q y)) s ∧
      MeanTree (2 * l) N (k * E) (fun y ↦ W * D * diagonalSum k (plusGram k P Q) y) t ∧
      MeanTree (2 * l) N (k * E) (fun y ↦ W * D * diagonalSum k (minusGram k P Q) y) u ∧
      SuffixOnly (2 * l) N a ∧ SuffixOnly (2 * l) N s ∧
      SuffixOnly (2 * l) N t ∧ SuffixOnly (2 * l) N u ∧
      ¬ Apart (k * (k * (2 * l * (E + E)))) (a (2 * l) 0 + u (2 * l) 0) (s (2 * l) 0 + t (2 * l) 0)
          := by
  have height := (tree_height_short hn).mono (le_self_add : 2 * l ≤ 2 * l + 1)
  have short : Brief (shiftLength l) := by
    have le : 2 ≤ 2 * l := le_mul_of_one_le_right (Arithmetic.zero_le _) (one_lt_two.le.trans hl)
    exact (height.mono le).mul
      (height.mono (Arithmetic.mul_le_mul_left (sub_le_self l 2)))
  apply orthogonal_sum hn fam short lb room (h.moved_def dr)
    (h.moved_def (sibling_graph hn dr)) _ _ (h.separated hn hl hr)
  · exact fun i hi y hy ↦ cap _ (axis_lt (lane_range i) (source_inside hl hi)) _
      (h.shear i y hy).1
  · exact fun i hi y _ ↦ cap _ (axis_lt (lane_range i) (source_inside hl hi)) _
      (flipAt_spec hn _ _).1

end ShiftEnergy

/-! ## Moves -/

section ControlledGrid

variable {R : V}

variable {n N y z a b c D W : V} {f₁ g₁ : V → V → V}
  {f g : V → V}

variable {i u : V} {h₁ : V → V → V} {P : V → V → Prop}

lemma grid_chain (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b * (n + 1) ≤ R)
    (stable : StableControls n N P) (dM : 𝚺ᴿ₀.DefinableRel P)
    (df : Graph₁ f) (small : ∀ y < N, f y ≤ b)
    {U : V → V} (act : BlockShear n N P U) :
    ∃ f₁ g₁, MeanTree n N (b * D) (fun y ↦ W * D * f y) f₁ ∧
      MeanTree n N (b * D) (fun y ↦ W * D * f (U y)) g₁ ∧ SuffixOnly n N f₁ ∧ SuffixOnly n N g₁ ∧
      ¬ Apart (n * (n * (b * D + b * D))) (f₁ n 0) (g₁ n 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨h₁, dt, run⟩ := prefix_map hn dM
  have := dt.bound
  have := dt.graph
  have := df.bound
  have := df.graph
  have dp : Graph₂ (fun i y ↦ f (h₁ i y)) := by definability
  obtain ⟨u, h⟩ := fam.grid l room dp (fun i _ y _ ↦ small _ (run i y).1)
  have e := controlled_mean hn stable run h.1 (f := fun z ↦ W * D * f z)
    (fun t ht ↦ ⟨(h.2 t (lt_succ_iff_le.mpr ht)).1, (h.2 t (lt_succ_iff_le.mpr ht)).2.1⟩)
  obtain ⟨a, hr, _⟩ := h.2 0 (lt_succ_iff_le.mpr (Arithmetic.zero_le n))
  obtain ⟨c, hs, _⟩ := h.2 n (lt_add_one n)
  use u 0, u n
  refine ⟨⟨a.graph, ?_, a.upper, a.lower⟩, ⟨c.graph, ?_, c.upper, c.lower⟩, hr, hs, e⟩
  · intro y hy
    exact (a.leaf y hy).trans (congrArg (fun z ↦ W * D * f z) ((run 0 y).start hn hy))
  · intro y hy
    have eq : h₁ n y = U y := word_ext hn (run n y).1 (act y hy).1
      (fun i hi ↦ ((run n y).2 i hi).trans ((act y hy).2 i hi).symm)
    exact (c.leaf y hy).trans (congrArg (fun z ↦ W * D * f z) eq)

end ControlledGrid

section Compared

variable {n N j k y z a b c m : V} {f₁ g₁ : V → V → V}
  {f g : V → V}

def Compared (n N c a : V) (f g : V → V) : Prop :=
  ∃ f₁ g₁, MeanTree n N c f f₁ ∧ MeanTree n N c g g₁ ∧ SuffixOnly n N f₁ ∧ SuffixOnly n N g₁ ∧
    ¬ Apart a (f₁ n 0) (g₁ n 0)

omit [Oracle V] in
lemma apart_add {x y u v : V} (h : ¬ Apart a x y) (k : ¬ Apart b u v) :
    ¬ Apart (a + b) (x + u) (y + v) := by
  have t := add_le_add (le_of_not_gt fun e ↦ h (.inl e)) (le_of_not_gt fun e ↦ k (.inl e))
  have w := add_le_add (le_of_not_gt fun e ↦ h (.inr e)) (le_of_not_gt fun e ↦ k (.inr e))
  have left : x + u ≤ y + v + (a + b) := t.trans_eq (by ac_rfl)
  have right : y + v ≤ x + u + (a + b) := w.trans_eq (by ac_rfl)
  exact fun bad ↦ bad.elim left.not_gt right.not_gt

omit [Oracle V] in
lemma SuffixOnly.add (h : SuffixOnly n N f₁) (k : SuffixOnly n N g₁) :
    SuffixOnly n N (fun j y ↦ f₁ j y + g₁ j y) :=
  fun i hi y hy z hz e ↦ congrArg₂ (· + ·) (h i hi y hy z hz e) (k i hi y hy z hz e)

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Compared.add {p q : V → V} (h : Compared n N c a f g) (k : Compared n N m b p q) :
    Compared n N (c + m) (a + b) (fun y ↦ f y + p y) (fun y ↦ g y + q y) := by
  obtain ⟨_, _, u, v, i, j, e⟩ := h
  obtain ⟨_, _, w, t, l, f₁, d⟩ := k
  exact ⟨_, _, u.add w, v.add t, i.add l, j.add f₁, apart_add e d⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Compared.congr {p q : V → V} (h : Compared n N c a f g)
    (left : ∀ y < N, f y = p y) (right : ∀ y < N, g y = q y) : Compared n N c a p q := by
  obtain ⟨f₁, g₁, u, v, i, j, e⟩ := h
  exact ⟨f₁, g₁, ⟨u.graph, fun y hy ↦ (u.leaf y hy).trans (left y hy), u.upper, u.lower⟩,
    ⟨v.graph, fun y hy ↦ (v.leaf y hy).trans (right y hy), v.upper, v.lower⟩, i, j, e⟩

lemma Compared.bound (h : Compared n N c a f g) (hn : Exponential n N)
    (u : MeanTree n N m f f₁) (v : MeanTree n N m g g₁) :
    ¬ Apart (n * (m + c) + a + n * (c + m)) (f₁ n 0) (g₁ n 0) := by
  obtain ⟨_, _, x, y, _, _, e⟩ := h
  exact apart_join (apart_join (u.compare_exact x hn (fun _ _ ↦ rfl)) e)
    (y.compare_exact v hn (fun _ _ ↦ rfl))

end Compared

section

variable {l N b i j a y : V} {g f₁ : V → V → V} {f : V → V}

lemma two_total (l : Brief (2 : V)) (df : Graph₁ f) :
    total 2 f = f 0 + f 1 := by
  obtain ⟨u, h, e⟩ := l.tot df
  have t := h.next 0 zero_lt_two
  rw [zero_add, h.zero, zero_add] at t
  have s := h.next 1 one_lt_two
  rw [one_add_one_eq_two, t] at s
  exact e.symm.trans s

noncomputable def shearCode (b j : V) := b + 2 * j
noncomputable def shiftCode (b j i : V) := b + 2 * (j + 2 * i)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma low_lane (hb : b < 2) (j i : V) : lane (shiftCode b j i) = b := low_pack hb _
omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma low_source (hb : b < 2) (hj : j < 2) (i : V) : sourceIndex (shiftCode b j i) = i := by
  rw [sourceIndex, shiftCode, high_pack hb, high_pack hj]
omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma low_distance (hb : b < 2) (hj : j < 2) (i : V) :
    distance (shiftCode b j i) = 1 + j := by
  rw [distance, shiftCode, high_pack hb, low_pack hj]

lemma two_columns (s : Brief (2 : V)) (dp : Graph₂ g) (k : V)
    (l : Brief k) :
    total k (fun i ↦ total 2 (g i)) =
    total k (fun i ↦ g i 0) + total k (fun i ↦ g i 1) := by
  rw [l.swap s dp]
  exact two_total s (l.family (matrix_flip dp))

lemma four_groups (s : Brief (2 : V)) (h : Brief (l - 2)) (df : Graph₁ f) :
    total (shiftLength l) f =
      (total (l - 2) (fun i ↦ f (shiftCode 0 0 i)) + total (l - 2) (fun i ↦ f (shiftCode 0 1 i))) +
      (total (l - 2) (fun i ↦ f (shiftCode 1 0 i)) +
        total (l - 2) (fun i ↦ f (shiftCode 1 1 i))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  have dr (m : V) : Graph₁ (fun x ↦ f (m + 2 * x)) := by definability
  have dm : Graph₂ (fun i j ↦ f (j + 2 * i)) := by definability
  have line (m : V) : total (2 * (l - 2)) (fun x ↦ f (m + 2 * x)) =
      total (l - 2) (fun i ↦ f (shiftCode m 0 i)) +
        total (l - 2) (fun i ↦ f (shiftCode m 1 i)) := by
    have d : Graph₂ (fun i j ↦ f (m + 2 * (j + 2 * i))) := by definability
    rw [s.pack h (dr m)]
    exact two_columns s d _ h
  unfold shiftLength
  rw [s.pack (s.mul h) df, two_columns s dm _ (s.mul h), line 0, line 1]

noncomputable def laneSum (l : V) (g : V → V → V) (b y : V) :=
  total (l - 2) (fun i ↦ g (axis (2 * l) b i) y)

noncomputable def interior (l : V) (g : V → V → V) (y : V) :=
  laneSum l g 0 y + laneSum l g 1 y

lemma lane_defined (h : Brief (l - 2)) (dr : Graph₂ g) (b : V) :
    Graph₁ (laneSum l g b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.bound
  have := dr.graph
  exact h.family (q := fun y i ↦ g (axis (2 * l) b i) y) (by unfold axis; definability)

lemma lane_bound (h : Brief (l - 2)) (dr : Graph₂ g) (hb : b < 2)
    (cap : ∀ i < 2 * l, ∀ y < N, g i y ≤ a) (hy : y < N) : laneSum l g b y ≤ (l - 2) * a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.bound
  have := dr.graph
  have d : Graph₁ (fun i ↦ g (axis (2 * l) b i) y) := by unfold axis; definability
  exact (h.tot d).bound (fun i hi ↦ cap _ (axis_lt hb (hi.trans_le (sub_le_self _ _))) y hy)

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma ShiftFamily.at_code (h : ShiftFamily l N f₁) (hb : b < 2) (hj : j < 2) (i : V) :
    BlockShear (2 * l) N (ShiftControl l b (1 - b) (1 + j)) (f₁ (shiftCode b j i)) := by
  have e := h.shear (shiftCode b j i)
  rwa [across, low_lane hb, low_distance hb hj] at e

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma ShiftFamily.at_move (h : ShiftFamily l N f₁) (hb : b < 2) (hj : j < 2) :
    BlockShear (2 * l) N (ShiftControl l b (1 - b) (1 + j)) (f₁ (shearCode b j)) := by
  simpa only [shiftCode, mul_zero, add_zero, shearCode] using h.at_code hb hj 0

lemma ShiftFamily.same_move (h : ShiftFamily l N f₁) (hn : Exponential (2 * l) N)
    (hb : b < 2) (hj : j < 2) (i : V) (hy : y < N) :
    f₁ (shiftCode b j i) y = f₁ (shearCode b j) y := by
  have e := h.at_code hb hj i _ hy
  have m := h.at_move hb hj _ hy
  exact word_ext hn e.1 m.1 (fun t ht ↦ (e.2 t ht).trans (m.2 t ht).symm)

lemma ShiftFamily.group_sum (h : ShiftFamily l N f₁) (hn : Exponential (2 * l) N)
    (hb : b < 2) (hj : j < 2) (hy : y < N) (g : V → V → V) :
    total (l - 2) (fun i ↦ moved l f₁ g (shiftCode b j i) y) =
      laneSum l g b (f₁ (shearCode b j) y) := by
  apply congrArg (total (l - 2))
  funext i
  rw [moved, sourceAxis, low_lane hb, low_source hb hj, h.same_move hn hb hj i hy]

end

section MovedTotal

variable {R : V}

variable {l N D W b i j a y : V} {f g : V → V → V}

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma interior_size (hn : Exponential (2 * l) N) (hl : 2 ≤ l) :
    Brief (2 : V) ∧ Brief (l - 2) := by
  have x := (tree_height_short hn).mono (le_self_add : 2 * l ≤ 2 * l + 1)
  have s : Brief l := x.mono (by rw [two_mul]; exact le_self_add)
  exact ⟨s.mono hl, s.mono (sub_le_self _ _)⟩

lemma ShiftFamily.moved_total (h : ShiftFamily l N g) (hn : Exponential (2 * l) N)
    (hl : 2 ≤ l) (hy : y < N) (dr : Graph₂ f) :
    vectorSum (shiftLength l) (moved l g f) y =
      (laneSum l f 0 (g (shearCode 0 0) y) + laneSum l f 0 (g (shearCode 0 1) y)) +
      (laneSum l f 1 (g (shearCode 1 0) y) + laneSum l f 1 (g (shearCode 1 1) y)) := by
  obtain ⟨s, t⟩ := interior_size hn hl
  have e := four_groups s t (matrix_row (matrix_flip (h.moved_def dr)) y)
  exact e.trans (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (h.group_sum hn zero_lt_two zero_lt_two hy f)
      (h.group_sum hn zero_lt_two one_lt_two hy f))
    (congrArg₂ (· + ·) (h.group_sum hn one_lt_two zero_lt_two hy f)
      (h.group_sum hn one_lt_two one_lt_two hy f)))

lemma ShiftFamily.total_compare (h : ShiftFamily l N g) (hn : Exponential (2 * l) N)
    (hl : 2 ≤ l) (fam : TestSupply (2 * l) N R D W)
    (dr : Graph₂ f) (cap : ∀ i < 2 * l, ∀ y < N, f i y ≤ a)
    (short : Brief ((l - 2) * a)) (room : (l - 2) * a * (2 * l + 1) ≤ R) :
    let E := (l - 2) * a * D
    Compared (2 * l) N (4 * E) (4 * (2 * l * (2 * l * (E + E))))
      (fun y ↦ W * D * (2 * interior l f y))
      (fun y ↦ W * D * vectorSum (shiftLength l) (moved l g f) y) := by
  have t := (interior_size hn hl).2
  let E := (l - 2) * a * D
  have one (b j : V) (hb : b < 2) (hj : j < 2) :
      Compared (2 * l) N E (2 * l * (2 * l * (E + E))) (fun y ↦ W * D * laneSum l f b y)
        (fun y ↦ W * D * laneSum l f b (g (shearCode b j) y)) := by
    have hc : 1 - b < 2 := (sub_le_self _ _).trans_lt one_lt_two
    have ne : b ≠ 1 - b := by
      rw [← one_add_one_eq_two, lt_succ_iff_le] at hb
      rcases le_one_iff_eq_zero_or_one.mp hb with e | e <;> simp [e]
    exact grid_chain fam hn short room (shift_block hb hc ne l (1 + j) N).stable inferInstance
      (lane_defined t dr b) (fun _ hy ↦ lane_bound t dr hb cap hy) (h.at_move hb hj)
  have e := ((one 0 0 zero_lt_two zero_lt_two).add (one 0 1 zero_lt_two one_lt_two)).add
    ((one 1 0 one_lt_two zero_lt_two).add (one 1 1 one_lt_two one_lt_two))
  have four (x : V) : 4 * x = x + x + (x + x) := by grind
  change Compared _ _ (4 * E) _ _ _
  rw [four E, four (2 * l * (2 * l * (E + E)))]
  apply e.congr
  · intro y _
    unfold interior
    grind
  · intro y hy
    rw [h.moved_total hn hl hy dr]
    simp only [mul_add]

end MovedTotal

section ShiftDiagonal

variable {R : V}

variable {l N D W b i a y : V} {f : V → V → V}

variable {g f₁ : V → V → V}

noncomputable def plusSquare (g f₁ : V → V → V) (i y : V) := g i y * g i y + f₁ i y * f₁ i y
noncomputable def minusSquare (g f₁ : V → V → V) (i y : V) := g i y * f₁ i y + f₁ i y * g i y

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma square_graphs (dp : Graph₂ g) (dq : Graph₂ f₁) :
    Graph₂ (plusSquare g f₁) ∧ Graph₂ (minusSquare g f₁) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.bound
  have := dp.graph
  have := dq.bound
  have := dq.graph
  unfold plusSquare minusSquare
  constructor <;> definability

lemma shifted_diagonal (h : ShiftFamily l N f) (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (dp : Graph₂ g) (dq : Graph₂ f₁) (y : V) :
    let k := shiftLength l
    diagonalSum k (plusGram k (moved l f g) (moved l f f₁)) y =
      vectorSum k (moved l f (plusSquare g f₁)) y ∧
    diagonalSum k (minusGram k (moved l f g) (moved l f f₁)) y =
      vectorSum k (moved l f (minusSquare g f₁)) y := by
  obtain ⟨s, t⟩ := interior_size hn hl
  have lk : Brief (shiftLength l) := s.mul (s.mul t)
  obtain ⟨da, dc⟩ := square_graphs dp dq
  constructor
  · apply lk.identify (matrix_row (matrix_flip (h.moved_def da)) y)
    intro i hi
    rw [plusGram, low_pack hi, high_pack hi]
    rfl
  · apply lk.identify (matrix_row (matrix_flip (h.moved_def dc)) y)
    intro i hi
    rw [minusGram, low_pack hi, high_pack hi]
    rfl

lemma ShiftFamily.diagonal_compare (h : ShiftFamily l N f) (hn : Exponential (2 * l) N)
    (hl : 2 ≤ l) (fam : TestSupply (2 * l) N R D W)
    (dp : Graph₂ g) (dq : Graph₂ f₁)
    (hp : ∀ i < 2 * l, ∀ y < N, g i y ≤ b) (hq : ∀ i < 2 * l, ∀ y < N, f₁ i y ≤ b)
    (short : Brief ((l - 2) * (b * b + b * b)))
    (room : (l - 2) * (b * b + b * b) * (2 * l + 1) ≤ R) :
    let E := (l - 2) * (b * b + b * b) * D
    let k := shiftLength l
    let cost := 4 * (2 * l * (2 * l * (E + E)))
    Compared (2 * l) N (4 * E) cost (fun y ↦ W * D * (2 * interior l (plusSquare g f₁) y))
      (fun y ↦ W * D * diagonalSum k (plusGram k (moved l f g) (moved l f f₁)) y) ∧
    Compared (2 * l) N (4 * E) cost (fun y ↦ W * D * (2 * interior l (minusSquare g f₁) y))
      (fun y ↦ W * D * diagonalSum k (minusGram k (moved l f g) (moved l f f₁)) y) := by
  obtain ⟨da, dc⟩ := square_graphs dp dq
  have a := h.total_compare hn hl fam da (fun i hi y hy ↦
    add_le_add (times_le (hp i hi y hy) (hp i hi y hy))
      (times_le (hq i hi y hy) (hq i hi y hy))) short room
  have c := h.total_compare hn hl fam dc (fun i hi y hy ↦
    add_le_add (times_le (hp i hi y hy) (hq i hi y hy))
      (times_le (hq i hi y hy) (hp i hi y hy))) short room
  exact ⟨a.congr (fun _ _ ↦ rfl) (fun y _ ↦ congrArg (W * D * ·)
      (shifted_diagonal h hn hl dp dq y).1.symm),
    c.congr (fun _ _ ↦ rfl) (fun y _ ↦ congrArg (W * D * ·)
      (shifted_diagonal h hn hl dp dq y).2.symm)⟩

end ShiftDiagonal

section InteriorEnergy

variable {R : V}

variable {l N D W b z i a y : V} {f g : V → V → V}

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
omit [Oracle V] in
lemma apart_reverse {a x y : V} (h : ¬ Apart a x y) : ¬ Apart a y x :=
  fun e ↦ h (Or.symm e)

omit [Oracle V] in
lemma apart_pad {a x y : V} (z : V) (h : ¬ Apart a x y) : ¬ Apart a (z + x) (z + y) := by
  have t : ¬ Apart (0 : V) z z := by simp [Apart]
  simpa only [zero_add] using apart_add t h

lemma ShiftFamily.interior_energy (h : ShiftFamily l N g) (hn : Exponential (2 * l) N)
    (hl : 2 ≤ l) (hr : SuffixOnly (2 * l) N f) (dr : Graph₂ f)
    (cap : ∀ i < 2 * l, ∀ y < N, f i y ≤ b)
    (fam : TestSupply (2 * l) N R D W) (lb : Brief (b * b + b * b))
    (room : (b * b + b * b) * (shiftLength l * shiftLength l) ≤ R)
    (space : (l - 2) * (b * b + b * b) * (2 * l + 1) ≤ R) :
    let k := shiftLength l
    let q := siblingValues hn f
    let P := moved l g f
    let Q := moved l g q
    let E := (b * b + b * b) * D
    let J := (l - 2) * (b * b + b * b) * D
    let cost := 4 * (2 * l * (2 * l * (J + J))) + 2 * l * (4 * J + k * E)
    ∃ a s t u,
      MeanTree (2 * l) N (k * k * E) (fun y ↦ W * D *
          ((vectorSum k P y) ^ 2 + (vectorSum k Q y) ^ 2)) a ∧
      MeanTree (2 * l) N (k * k * E) (fun y ↦ W * D * (2 * vectorSum k P y * vectorSum k Q y)) s ∧
      MeanTree (2 * l) N (4 * J) (fun y ↦ W * D * (2 * interior l (plusSquare f q) y)) t ∧
      MeanTree (2 * l) N (4 * J) (fun y ↦ W * D * (2 * interior l (minusSquare f q) y)) u ∧
      SuffixOnly (2 * l) N a ∧ SuffixOnly (2 * l) N s ∧
      SuffixOnly (2 * l) N t ∧ SuffixOnly (2 * l) N u ∧
      ¬ Apart (cost + k * (k * (2 * l * (E + E))) + cost)
        (a (2 * l) 0 + u (2 * l) 0) (s (2 * l) 0 + t (2 * l) 0) := by
  obtain ⟨a, s, t, u, ha, hs, ht, hu, sa, ss, _, _, eq⟩ := h.energy hn hl hr dr cap fam lb room
  obtain ⟨⟨t', _, ht', vt, st', _, et⟩, ⟨u', _, hu', vu, su', _, eu⟩⟩ :=
    h.diagonal_compare hn hl fam dr (sibling_graph hn dr) cap
      (fun i hi y _ ↦ cap i hi _ (flipAt_spec hn i y).1) ((interior_size hn hl).2.mul lb) space
  have left := apart_join eu (vu.compare_exact hu hn (fun _ _ ↦ rfl))
  have right := apart_join et (vt.compare_exact ht hn (fun _ _ ↦ rfl))
  exact ⟨a, s, t', u', ha, hs, ht', hu', sa, ss, st', su',
    apart_join (apart_join (apart_pad _ left) eq) (apart_pad _ (apart_reverse right))⟩

end InteriorEnergy

section VectorEnergy

variable {R : V}

variable {n N j k y b c D W a : V} {h : V → V → V}
  {f g : V → V}

variable {f₁ g₁ : V → V → V}

noncomputable def plusNorm (u v : V) := u ^ 2 + v ^ 2
noncomputable def minusNorm (u v : V) := 2 * u * v

def NormIdentity (n N a c w : V) (p q d e : V → V) : Prop :=
  Compared n N a c (fun y ↦ w * (plusNorm (p y) (q y) + e y))
    (fun y ↦ w * (minusNorm (p y) (q y) + d y))

lemma vector_energy (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b * b + b * b)) (room : (b * b + b * b) * (k * k) ≤ R)
    (dp : Graph₂ f₁) (dq : Graph₂ g₁)
    (hp : ∀ i < k, ∀ y < N, f₁ i y ≤ b) (hq : ∀ i < k, ∀ y < N, g₁ i y ≤ b)
    (sep : FlipSeparated n N k f₁ g₁) :
    let a := (b * b + b * b) * D
    NormIdentity n N (k * k * a + k * a) (k * (k * (n * (a + a)))) (W * D) (vectorSum k f₁)
        (vectorSum k g₁)
      (vectorSum k (plusSquare f₁ g₁)) (vectorSum k (minusSquare f₁ g₁)) := by
  obtain ⟨_, _, _, _, ha, hs, ht, hu, sa, ss, st, su, eq⟩ :=
    orthogonal_sum hn fam l lb room dp dq hp hq sep
  obtain ⟨dp', dq'⟩ := square_graphs dp dq
  have t : ∀ y, diagonalSum k (plusGram k f₁ g₁) y = vectorSum k (plusSquare f₁ g₁) y := by
    intro y
    apply l.identify (matrix_row (matrix_flip dp') y)
    intro i hi
    rw [plusGram, low_pack hi, high_pack hi]
    rfl
  have u : ∀ y, diagonalSum k (minusGram k f₁ g₁) y = vectorSum k (minusSquare f₁ g₁) y := by
    intro y
    apply l.identify (matrix_row (matrix_flip dq') y)
    intro i hi
    rw [minusGram, low_pack hi, high_pack hi]
    rfl
  exact Compared.congr ⟨_, _, ha.add hu, hs.add ht, sa.add su, ss.add st, eq⟩
    (fun y _ ↦ by rw [u, mul_add (W * D) (plusNorm _ _)]; rfl)
    (fun y _ ↦ by rw [t, mul_add (W * D) (minusNorm _ _)]; rfl)

lemma subfamily_energy (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b * b + b * b)) (room : (b * b + b * b) * (k * k) ≤ R)
    (dr : Graph₂ h) (hr : SuffixOnly n N h)
    (cap : ∀ i < n, ∀ y < N, h i y ≤ b)
    (df : Graph₁ f) (into : ∀ i < k, f i < n)
    (inj : ∀ i < k, ∀ j < k, f i = f j → i = j) :
    let a := (b * b + b * b) * D
    let q := siblingValues hn h
    let sum := fun (R : V → V → V) ↦ vectorSum k (fun i ↦ R (f i))
    NormIdentity n N (k * k * a + k * a) (k * (k * (n * (a + a)))) (W * D) (sum h) (sum q)
      (sum (plusSquare h q)) (sum (minusSquare h q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  have idx (R : V → V → V) (d : Graph₂ R) :
      Graph₂ (fun i y ↦ R (f i) y) := by
    have := d.bound
    have := d.graph
    definability
  exact vector_energy hn fam l lb room (idx h dr) (idx _ (sibling_graph hn dr))
    (fun i hi ↦ cap _ (into i hi))
    (fun i hi y _ ↦ cap _ (into i hi) _ (flipAt_spec hn _ y).1)
    (fun i hi j hj ne ↦ reveal_separated hn hr _ (into i hi) _ (into j hj)
      (fun e ↦ ne (inj i hi j hj e)))

end VectorEnergy

section ReverseInterior

variable {l N b i j y : V} {f₁ : V → V → V} {f : V → V}

variable {m n k : V}

omit [Oracle V] in
lemma reversed_in (hi : i < k) : k - (i + 1) < k := by
  apply succ_le_iff_lt.mp
  exact le_trans (add_le_add_right le_add_self _) (sub_add_self_of_le (succ_le_iff_lt.mpr hi)).le

lemma Brief.reverse_append (h : Brief n) (eq : m + k = n) (df : Graph₁ f) :
    total n f = total m f + total k (fun i ↦ f (n - (i + 1))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  have lm : m ≤ n := le_self_add.trans_eq eq
  have lk : k ≤ n := le_add_self.trans_eq eq
  have s := h.mono lk
  have d : Graph₁ (fun i ↦ f (m + i)) := by definability
  have u : Sums (m + k) f (total n f) := eq.symm ▸ h.tot df
  rw [sum_append u ((h.mono lm).tot df) (s.tot d)]
  apply congrArg (total m f + ·)
  apply s.reindex s (G := fun i j ↦ i + (j + 1) = k) (by definability) d
  · intro i hi
    refine ⟨_, ⟨reversed_in hi, ?_⟩, ?_⟩
    · exact (show i + (k - (i + 1) + 1) = k - (i + 1) + (i + 1) by ac_rfl).trans
        (sub_add_self_of_le (succ_le_iff_lt.mpr hi))
    · intro j hj
      apply add_right_cancel (b := i + 1)
      exact (show j + (i + 1) = i + (j + 1) by ac_rfl).trans
        (hj.2.trans (sub_add_self_of_le (succ_le_iff_lt.mpr hi)).symm)
  · intro j hj
    have e := sub_add_self_of_le (succ_le_iff_lt.mpr hj)
    exact ⟨_, ⟨reversed_in hj, e⟩, fun i hi ↦ add_right_cancel (hi.2.trans e.symm)⟩
  · intro i _ j hj e
    apply congrArg f
    apply add_right_cancel (b := j + 1)
    rw [add_assoc, e, eq, sub_add_self_of_le (succ_le_iff_lt.mpr (hj.trans_le lk))]

omit [Oracle V] in
lemma interior_partition (hl : 2 ≤ l) : 4 + 2 * (l - 2) = 2 * l := by
  rw [show (4 : V) = 2 * 2 by grind, ← mul_add, add_comm 2 (l - 2), sub_add_self_of_le hl]

lemma interior_order (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (dr : Graph₂ f₁) (y : V) :
    vectorSum (2 * (l - 2)) (fun i ↦ f₁ (2 * l - (i + 1))) y = interior l f₁ y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.bound
  have := dr.graph
  obtain ⟨s, t⟩ := interior_size hn hl
  have d : Graph₁ (fun i ↦ f₁ (2 * l - (i + 1)) y) := by definability
  have g : Graph₂ (fun i j ↦ f₁ (2 * l - (j + 2 * i + 1)) y) := by definability
  exact (s.pack t d).trans (two_columns s g _ t)

lemma split_reveals (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (dr : Graph₂ f₁) (y : V) :
    vectorSum (2 * l) f₁ y = vectorSum 4 f₁ y + interior l f₁ y := by
  rw [← interior_order hn hl dr y]
  exact ((tree_height_short hn).mono le_self_add).reverse_append (interior_partition hl)
    (matrix_row (matrix_flip dr) y)

end ReverseInterior

section RevealFrame

variable {R : V}

variable {l N D W b i j a y : V} {g : V → V → V} {f : V → V}

variable {k n : V}

noncomputable def squareLoss (k E : V) := k * k * E + k * E
noncomputable def crossLoss (n k E : V) := k * (k * (n * (E + E)))

structure RevealFrame (n N R D W b : V) (g : V → V → V) : Prop where
  power : Exponential n N
  family : TestSupply n N R D W
  small : Brief (b * b + b * b)
  room : (b * b + b * b) * (n * n) ≤ R
  graph : Graph₂ g
  suffix : SuffixOnly n N g
  bound : ∀ i < n, ∀ y < N, g i y ≤ b

lemma RevealFrame.subset (h : RevealFrame n N R D W b g) (hk : k ≤ n)
    (df : Graph₁ f) (into : ∀ i < k, f i < n)
    (inj : ∀ i < k, ∀ j < k, f i = f j → i = j) :
    let E := (b * b + b * b) * D
    let q := siblingValues h.power g
    let sum := fun (R : V → V → V) ↦ vectorSum k (fun i ↦ R (f i))
    NormIdentity n N (squareLoss k E) (crossLoss n k E) (W * D) (sum g) (sum q)
      (sum (plusSquare g q)) (sum (minusSquare g q)) :=
  subfamily_energy h.power h.family
    ((tree_height_short h.power).mono (hk.trans le_self_add)) h.small
    ((Arithmetic.mul_le_mul_left (times_le hk hk)).trans h.room) h.graph h.suffix h.bound df into
    inj

lemma RevealFrame.initial (h : RevealFrame n N R D W b g) (hk : k ≤ n) :
    let E := (b * b + b * b) * D
    let q := siblingValues h.power g
    NormIdentity n N (squareLoss k E) (crossLoss n k E) (W * D) (vectorSum k g) (vectorSum k q)
      (vectorSum k (plusSquare g q)) (vectorSum k (minusSquare g q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  exact h.subset hk (f := fun i ↦ i) (by definability) (fun _ hi ↦ hi.trans_le hk)
    (fun _ _ _ _ e ↦ e)

lemma RevealFrame.lane_norm (h : RevealFrame (2 * l) N R D W b g) (ha : a < 2) :
    let E := (b * b + b * b) * D
    let q := siblingValues h.power g
    let sum := fun (R : V → V → V) ↦ laneSum l R a
    NormIdentity (2 * l) N (squareLoss (l - 2) E) (crossLoss (2 * l) (l - 2) E) (W * D)
      (sum g) (sum q) (sum (plusSquare g q)) (sum (minusSquare g q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have lt : l - 2 ≤ l := sub_le_self _ _
  have small : l - 2 ≤ 2 * l := by rw [two_mul]; exact lt.trans le_self_add
  exact h.subset small (f := axis (2 * l) a) (by unfold axis; definability)
    (fun _ hi ↦ axis_lt ha (hi.trans_le lt))
    (fun _ hi _ hj e ↦ (axis_inj ha ha (hi.trans_le lt) (hj.trans_le lt) e).2)

end RevealFrame

section

variable {n N y z a b c i j : V} {f₁ g₁ : V → V → V}
  {f g : V → V}

variable {w t u v : V} {h₁ f₂ h g₂ : V → V}

def MeanLessEq (n N w c : V) (h₁ f₂ : V → V) : Prop :=
  ∃ i a f g f₁ g₁, MeanTree n N i f f₁ ∧ MeanTree n N i g g₁ ∧
    (∀ y < N, w * h₁ y + g y ≤ w * f₂ y + f y) ∧ f₁ n 0 ≤ g₁ n 0 + a ∧ c = a + n * (i + i)

noncomputable def fee (n i a : V) := a + n * (i + i)

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Compared.mean_le (d : Compared n N i a (fun y ↦ w * h₁ y) (fun y ↦ w * f₂ y)) :
    MeanLessEq n N w (fee n i a) h₁ f₂ := by
  obtain ⟨_, _, u, v, _, _, e⟩ := d
  exact ⟨_, _, _, _, _, _, u, v, fun y _ ↦ (add_comm _ _).le, le_of_not_gt fun h ↦ e (.inl h), rfl⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Compared.reverse (d : Compared n N i a f g) : Compared n N i a g f := by
  obtain ⟨_, _, u, v, l, f₁, e⟩ := d
  exact ⟨_, _, v, u, f₁, l, apart_reverse e⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma MeanLessEq.add (d : MeanLessEq n N w a h₁ f₂) (e : MeanLessEq n N w b h g₂) :
    MeanLessEq n N w (a + b) (fun y ↦ h₁ y + h y) (fun y ↦ f₂ y + g₂ y) := by
  obtain ⟨_, c, _, _, _, _, u, v, l, f₁, rfl⟩ := d
  obtain ⟨_, c', _, _, _, _, u', v', l', r', rfl⟩ := e
  refine ⟨_, c + c', _, _, _, _, u.add u', v.add v', ?_, ?_, ?_⟩
  · intro y hy
    simp only [mul_add]
    exact le_of_eq_of_le (by ac_rfl) ((add_le_add (l y hy) (l' y hy)).trans_eq (by ac_rfl))
  · exact (add_le_add f₁ r').trans_eq (by ac_rfl)
  · grind

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma MeanLessEq.scale (d : MeanLessEq n N w a h₁ f₂) (t : V) :
    MeanLessEq n N w (t * a) (fun y ↦ t * h₁ y) (fun y ↦ t * f₂ y) := by
  obtain ⟨_, c, _, _, _, _, u, v, l, f₁, rfl⟩ := d
  refine ⟨_, t * c, _, _, _, _, u.scale t, v.scale t, ?_, ?_, ?_⟩
  · intro y hy
    rw [mul_left_comm w t, mul_left_comm w t, ← mul_add, ← mul_add]
    exact Arithmetic.mul_le_mul_left (l y hy)
  · rw [← mul_add]
    exact Arithmetic.mul_le_mul_left f₁
  · grind

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma MeanLessEq.weaken (d : MeanLessEq n N w a h₁ f₂)
    (e : ∀ y < N, h y + f₂ y ≤ g₂ y + h₁ y) : MeanLessEq n N w a h g₂ := by
  obtain ⟨_, _, f, g, _, _, u, v, l, f₁, t⟩ := d
  refine ⟨_, _, _, _, _, _, u, v, ?_, f₁, t⟩
  intro y hy
  apply (add_le_add_iff_left (w * f₂ y)).mp
  calc
    _ = w * (h y + f₂ y) + g y := by simp only [mul_add]; ac_rfl
    _ ≤ w * (g₂ y + h₁ y) + g y := add_le_add_left (Arithmetic.mul_le_mul_left (e y hy)) _
    _ = w * g₂ y + (w * h₁ y + g y) := by rw [mul_add, add_assoc]
    _ ≤ w * g₂ y + (w * f₂ y + f y) := add_le_add_right (l y hy) _
    _ = _ := by ac_rfl

lemma MeanLessEq.bound (d : MeanLessEq n N w a h₁ f₂) (hn : Exponential n N)
    (u : MeanTree n N i (fun y ↦ w * h₁ y) f₁) (v : MeanTree n N j (fun y ↦ w * f₂ y) g₁) :
    f₁ n 0 ≤ g₁ n 0 + (a + n * (i + j)) := by
  obtain ⟨G, c, _, _, t, z, ut, vz, l, o, rfl⟩ := d
  have comp := (u.add vz).compare (v.add ut) hn
    (a := 0) (fun y hy ↦ by rw [add_zero]; exact l y hy) le_rfl _ hn.range_pos
  apply (add_le_add_iff_left (z n 0)).mp
  calc
    _ = f₁ n 0 + z n 0 := add_comm _ _
    _ ≤ _ := comp
    _ ≤ g₁ n 0 + (z n 0 + c) + (0 + n * ((i + G) + (j + G))) :=
      add_le_add_left (add_le_add_right o _) _
    _ = _ := by grind

noncomputable def plusDot (x c u v : V) := x * u + c * v
noncomputable def minusDot (x c u v : V) := x * v + c * u
noncomputable def plusPay (x c u v : V) := 8 * plusDot x c u v + minusNorm u v
noncomputable def minusPay (x c u v : V) := 8 * minusDot x c u v + plusNorm u v

omit [Oracle V] in
lemma square_transfer {l h : V} (u v : V) (eq : l + plusNorm u v = h + minusNorm u v) : l ≤ h := by
  apply (add_le_add_iff_right (minusNorm u v)).mp
  exact (add_le_add_right (two_mul_le_add_sq u v) _).trans_eq eq

omit [Oracle V] in
lemma shear_square (x c t u v : V) :
    plusPay t c u v + (8 * minusDot x c u v + 16 * minusNorm x t) ≤
    minusPay t c u v + (8 * plusDot x c u v + 16 * plusNorm x t) := by
  apply square_transfer (4 * x + u) (4 * t + v)
  unfold plusPay minusPay plusDot minusDot plusNorm minusNorm
  grind

omit [Oracle V] in
lemma flip_square (x c t u v : V) :
    16 * plusDot x c u v + 8 * minusNorm u v + 2 * minusNorm x t +
      (8 * minusDot x c u v + 8 * plusDot t c v u) ≤
    16 * minusDot x c u v + 8 * plusNorm u v + 2 * plusNorm x t +
      (8 * plusDot x c u v + 8 * minusDot t c v u) := by
  have sq := two_mul_le_add_sq (x + 2 * v) (t + 2 * u)
  apply (add_le_add_iff_right (2 * (2 * (x + 2 * v) * (t + 2 * u)))).mp
  refine le_trans (add_le_add_right (Arithmetic.mul_le_mul_left sq) _) ?_
  apply le_of_eq
  unfold plusDot minusDot plusNorm minusNorm
  grind

omit [Oracle V] in
lemma full_square (x c u v : V) :
    8 * plusDot x c u v + 4 * minusNorm x c + 4 * minusNorm u v ≤
    8 * minusDot x c u v + 4 * plusNorm x c + 4 * plusNorm u v := by
  have sq := two_mul_le_add_sq (x + v) (c + u)
  apply (add_le_add_iff_right (4 * (2 * (x + v) * (c + u)))).mp
  refine le_trans (add_le_add_right (Arithmetic.mul_le_mul_left sq) _) ?_
  apply le_of_eq
  unfold plusDot minusDot plusNorm minusNorm
  grind

end

section MoveCost

variable {R : V}

variable {n N j y a b D W : V} {f₁ g₁ : V → V → V}
  {f g : V → V}

variable {w t u v : V} {h₁ h : V → V}

variable {f₂ : V → V} {P : V → V → Prop}

def MoveCost (n N w a b : V) (f₂ : V → V) : Prop :=
  ∀ h₁ : V → V, Graph₁ h₁ → (∀ y < N, h₁ y ≤ b) →
    MeanLessEq n N w a h₁ (fun y ↦ h₁ (f₂ y)) ∧ MeanLessEq n N w a (fun y ↦ h₁ (f₂ y)) h₁

lemma shear_cost (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b * (n + 1) ≤ R)
    (stable : StableControls n N P) (dM : 𝚺ᴿ₀.DefinableRel P)
    (act : BlockShear n N P f₂) :
    MoveCost n N (W * D) (fee n (b * D) (n * (n * (b * D + b * D)))) b f₂ := by
  intro h₁ dp hp
  have e : Compared n N (b * D) (n * (n * (b * D + b * D))) (fun y ↦ W * D * h₁ y)
      (fun y ↦ W * D * h₁ (f₂ y)) :=
    grid_chain fam hn l room stable dM dp hp act
  exact ⟨e.mean_le, e.reverse.mean_le⟩

lemma grid_test (fam : TestSupply n N R D W) (l : Brief b) (room : b ≤ R)
    (df : Graph₁ f) (small : ∀ y < N, f y ≤ b) :
    ∃ f₁, MeanTree n N (b * D) (fun y ↦ W * D * f y) f₁ ∧ SuffixOnly n N f₁ ∧
      ∀ i ≤ n, ∀ y < N, f₁ i y ≤ W * D * b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  obtain ⟨u, h⟩ := fam.grid (g₁ := fun _ y ↦ f y) l (m := 1) (by rwa [mul_one])
    (by definability) (fun _ _ ↦ small)
  exact ⟨_, h.2 _ zero_lt_one⟩

lemma flip_cost (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b ≤ R) (hj : j < n) :
    MoveCost n N (W * D) (fee n (b * D) 0) b (flipAt hn j) := by
  obtain ⟨a, _, flip⟩ := flipAt_mask hn hj
  intro h₁ dp hp
  obtain ⟨f₁, h, g₁, _⟩ := grid_test fam l room dp hp
  have t := h.translate hn a
  have root := g₁.root hn.range_pos (xor_bits hn hn.range_pos a).1
  constructor
  · refine ⟨_, 0, _, _, _, _, h, t, ?_, by rw [root, add_zero], rfl⟩
    intro y hy
    dsimp only
    rw [flip y hy, add_comm]
  · refine ⟨_, 0, _, _, _, _, t, h, ?_, by rw [root, add_zero], rfl⟩
    intro y hy
    dsimp only
    rw [flip y hy, add_comm]

end MoveCost

section PayForms

variable {n N y a b c : V}
  {f g : V → V}

variable {w t u v : V} {f₁ g₁ h : V → V}

variable {h₁ : V → V}

noncomputable def payBound (b : V) := 8 * (b * b + b * b) + (b * b + b * b)

structure PayData (N b c : V) (f f₁ g₁ : V → V) : Prop where
  df : Graph₁ f
  dp : Graph₁ f₁
  dq : Graph₁ g₁
  hc : c ≤ b
  hf : ∀ y < N, f y ≤ b
  hp : ∀ y < N, f₁ y ≤ b
  hq : ∀ y < N, g₁ y ≤ b

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma pay_bounds (ht : t ≤ b) (hc : c ≤ b) (hu : u ≤ b) (hv : v ≤ b) :
    plusPay t c u v ≤ payBound b ∧ minusPay t c u v ≤ payBound b := by
  unfold plusPay minusPay plusDot minusDot plusNorm minusNorm payBound
  rw [two_mul, add_mul, sq, sq]
  exact ⟨add_le_add (Arithmetic.mul_le_mul_left (add_le_add (times_le ht hu) (times_le hc hv)))
    (add_le_add (times_le hu hv) (times_le hu hv)),
    add_le_add (Arithmetic.mul_le_mul_left (add_le_add (times_le ht hv) (times_le hc hu)))
    (add_le_add (times_le hu hu) (times_le hv hv))⟩

omit [Oracle V] in
lemma le_of_balance {a b x y : V} (h : x ≤ y) (e : a + y = b + x) : a ≤ b := by
  apply (add_le_add_iff_right x).mp
  exact (add_le_add_right h _).trans_eq e

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma PayData.transfer (d : PayData N b c f f₁ g₁) (m : MoveCost n N w a (payBound b) h₁) :
    MeanLessEq n N w (a + a)
      (fun y ↦ plusPay (f y) c (f₁ y) (g₁ y) + minusPay (f (h₁ y)) c (f₁ (h₁ y)) (g₁ (h₁ y)))
      (fun y ↦ minusPay (f y) c (f₁ y) (g₁ y) + plusPay (f (h₁ y)) c (f₁ (h₁ y)) (g₁ (h₁ y))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := d.df.bound
  have := d.df.graph
  have := d.dp.bound
  have := d.dp.graph
  have := d.dq.bound
  have := d.dq.graph
  have lim := fun y hy ↦ pay_bounds (d.hf y hy) d.hc (d.hp y hy) (d.hq y hy)
  have dp : Graph₁ (fun y ↦ plusPay (f y) c (f₁ y) (g₁ y)) := by
    unfold plusPay plusDot minusNorm
    definability
  have dq : Graph₁ (fun y ↦ minusPay (f y) c (f₁ y) (g₁ y)) := by
    unfold minusPay minusDot plusNorm
    simp only [sq]
    definability
  apply ((m _ dp (fun y hy ↦ (lim y hy).1)).1.add
    (m _ dq (fun y hy ↦ (lim y hy).2)).2).weaken
  intro y _
  exact le_of_eq (by ac_rfl)

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma PayData.shear (d : PayData N b c f f₁ g₁) (m : MoveCost n N w a (payBound b) h₁) :
    MeanLessEq n N w (a + a)
      (fun y ↦ plusPay (f y) c (f₁ y) (g₁ y) + (8 * minusDot (f y) c (f₁ (h₁ y)) (g₁ (h₁ y)) +
        16 * minusNorm (f y) (f (h₁ y))))
      (fun y ↦ minusPay (f y) c (f₁ y) (g₁ y) + (8 * plusDot (f y) c (f₁ (h₁ y)) (g₁ (h₁ y)) +
        16 * plusNorm (f y) (f (h₁ y)))) := by
  apply (d.transfer m).weaken
  intro y _
  apply le_of_balance (shear_square (f y) c (f (h₁ y)) (f₁ (h₁ y)) (g₁ (h₁ y)))
  ac_rfl

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma PayData.flip (d : PayData N b c f f₁ g₁) (m : MoveCost n N w a (payBound b) h₁)
    (odd : ∀ y < N, f₁ (h₁ y) = g₁ y ∧ g₁ (h₁ y) = f₁ y) :
    MeanLessEq n N w (a + a)
      (fun y ↦ 16 * plusDot (f y) c (f₁ y) (g₁ y) + 8 * minusNorm (f₁ y) (g₁ y) +
        2 * minusNorm (f y) (f (h₁ y)))
      (fun y ↦ 16 * minusDot (f y) c (f₁ y) (g₁ y) + 8 * plusNorm (f₁ y) (g₁ y) +
        2 * plusNorm (f y) (f (h₁ y))) := by
  apply (d.transfer m).weaken
  intro y hy
  rw [(odd y hy).1, (odd y hy).2]
  have sq := flip_square (f y) c (f (h₁ y)) (f₁ y) (g₁ y)
  apply le_of_balance sq
  unfold plusPay minusPay plusNorm minusNorm
  grind

end PayForms

section FourMoves

variable {n N j y a : V}
  {f g : V → V}

variable {w : V} {h : V → V}

variable {f₁ : V → V} {l : V}

variable {g₁ h₁ : V → V → V}

noncomputable def fourSum (g : V → V) :=
  (g (shearCode 0 0) + g (shearCode 0 1)) + (g (shearCode 1 0) + g (shearCode 1 1))

omit [Oracle V] in
lemma four_code {i : V} (hi : i < 2) (hj : j < 2) : shearCode i j < 4 :=
  (pack_lt hi hj).trans_eq (by grind)

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma quad_mean (d : ∀ i < 4, MeanLessEq n N w a (g₁ i) (h₁ i)) :
    MeanLessEq n N w (4 * a) (fun y ↦ fourSum fun i ↦ g₁ i y) (fun y ↦ fourSum fun i ↦ h₁ i y) := by
  rw [show 4 * a = (a + a) + (a + a) by grind]
  exact ((d _ (four_code zero_lt_two zero_lt_two)).add (d _ (four_code zero_lt_two one_lt_two))).add
    ((d _ (four_code one_lt_two zero_lt_two)).add (d _ (four_code one_lt_two one_lt_two)))

lemma total_four_eq_fourSum (l : Brief (2 : V)) (dg : Graph₁ g) : total 4 g = fourSum g := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.bound
  have := dg.graph
  have dm : Graph₂ (fun i j ↦ g (j + 2 * i)) := by definability
  have dr (m : V) : Graph₁ (fun x ↦ g (m + 2 * x)) := by definability
  rw [show (4 : V) = 2 * 2 by grind, l.pack l dg, two_columns l dm _ l,
    two_total l (dr 0), two_total l (dr 1)]
  rfl

lemma quad_vector (l : Brief (2 : V)) (d : Graph₂ g₁) (y : V) :
    vectorSum 4 g₁ y = fourSum (fun i ↦ g₁ i y) :=
  total_four_eq_fourSum l (matrix_row (matrix_flip d) y)

noncomputable def plusMotion (f₁ : V → V → V) (f : V → V) (y : V) :=
  fourSum (fun i ↦ plusNorm (f y) (f (f₁ i y)))

noncomputable def minusMotion (f₁ : V → V → V) (f : V → V) (y : V) :=
  fourSum (fun i ↦ minusNorm (f y) (f (f₁ i y)))

noncomputable def plusLanes (l : V) (g₁ h₁ : V → V → V) (y : V) :=
  plusNorm (laneSum l g₁ 0 y) (laneSum l h₁ 0 y) + plusNorm (laneSum l g₁ 1 y) (laneSum l h₁ 1 y)

noncomputable def minusLanes (l : V) (g₁ h₁ : V → V → V) (y : V) :=
  minusNorm (laneSum l g₁ 0 y) (laneSum l h₁ 0 y) + minusNorm (laneSum l g₁ 1 y) (laneSum l h₁ 1 y)

noncomputable def pull (l : V) (f₁ g₁ : V → V → V) (y : V) :=
  fourSum (fun i ↦ laneSum l g₁ (lane i) (f₁ i y))

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma lane_quad (g : V → V) : fourSum (fun i ↦ g (lane i)) = 2 * (g 0 + g 1) := by
  unfold fourSum shearCode lane
  dsimp only
  rw [low_pack (V := V) zero_lt_two, low_pack (V := V) zero_lt_two,
    low_pack (V := V) one_lt_two, low_pack (V := V) one_lt_two]
  grind

lemma ShiftFamily.pull_eq {f₁ : V → V → V} (h : ShiftFamily l N f₁)
    (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (d : Graph₂ g₁) (hy : y < N) :
    vectorSum (shiftLength l) (moved l f₁ g₁) y = pull l f₁ g₁ y := by
  rw [h.moved_total hn hl hy d]
  unfold pull fourSum lane shearCode
  dsimp only
  rw [low_pack (V := V) zero_lt_two, low_pack (V := V) zero_lt_two,
    low_pack (V := V) one_lt_two, low_pack (V := V) one_lt_two]

end FourMoves

section

variable {n N y a c : V}
  {f g : V → V}

variable {w t : V} {h f₁ : V → V}

variable {l B : V} {g₁ h₁ f₂ : V → V → V}

omit [Oracle V] in
lemma four_add (h f₁ : V → V) :
    fourSum (fun i ↦ h i + f₁ i) = fourSum h + fourSum f₁ := by
  unfold fourSum
  dsimp only
  ac_rfl

omit [Oracle V] in
lemma four_scale (t : V) (h : V → V) :
    fourSum (fun i ↦ t * h i) = t * fourSum h := by simp only [fourSum, mul_add]

omit [Oracle V] in
lemma four_pos (x c : V) (h f₁ : V → V) :
    fourSum (fun i ↦ plusDot x c (h i) (f₁ i)) = plusDot x c (fourSum h) (fourSum f₁) := by
  unfold plusDot
  rw [four_add, four_scale, four_scale]

omit [Oracle V] in
lemma four_neg (x c : V) (h f₁ : V → V) :
    fourSum (fun i ↦ minusDot x c (h i) (f₁ i)) = minusDot x c (fourSum h) (fourSum f₁) := by
  unfold minusDot
  rw [four_add, four_scale, four_scale]

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma lane_plusPay (l x c : V) (g₁ h₁ : V → V → V) (y : V) :
    fourSum (fun i ↦ plusPay x c (laneSum l g₁ (lane i) y) (laneSum l h₁ (lane i) y)) =
    16 * plusDot x c (interior l g₁ y) (interior l h₁ y) + 2 * minusLanes l g₁ h₁ y := by
  rw [lane_quad (fun i ↦ plusPay x c (laneSum l g₁ i y) (laneSum l h₁ i y))]
  unfold plusPay plusDot interior minusLanes
  grind

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma lane_minusPay (l x c : V) (g₁ h₁ : V → V → V) (y : V) :
    fourSum (fun i ↦ minusPay x c (laneSum l g₁ (lane i) y) (laneSum l h₁ (lane i) y)) =
    16 * minusDot x c (interior l g₁ y) (interior l h₁ y) + 2 * plusLanes l g₁ h₁ y := by
  rw [lane_quad (fun i ↦ minusPay x c (laneSum l g₁ i y) (laneSum l h₁ i y))]
  unfold minusPay minusDot interior plusLanes
  grind

lemma plus_quad (hl : Brief (2 : V)) (dp : Graph₂ g₁)
    (dq : Graph₂ h₁) (y : V) :
    fourSum (fun i ↦ plusNorm (g₁ i y) (h₁ i y)) = vectorSum 4 (plusSquare g₁ h₁) y ∧
    fourSum (fun i ↦ minusNorm (g₁ i y) (h₁ i y)) = vectorSum 4 (minusSquare g₁ h₁) y := by
  obtain ⟨h, f₁⟩ := square_graphs dp dq
  rw [quad_vector hl h, quad_vector hl f₁]
  constructor
  · simp only [plusNorm, plusSquare, sq]
  · apply congrArg fourSum
    funext i
    unfold minusNorm minusSquare
    grind

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma four_shears
    (data : ∀ i < 4, PayData N B c f (laneSum l g₁ (lane i)) (laneSum l h₁ (lane i)))
    (moves : ∀ i < 4, MoveCost n N w a (payBound B) (f₂ i)) :
    MeanLessEq n N w (4 * (a + a))
      (fun y ↦ (16 * plusDot (f y) c (interior l g₁ y) (interior l h₁ y)
          + 2 * minusLanes l g₁ h₁ y) +
        (8 * minusDot (f y) c (pull l f₂ g₁ y) (pull l f₂ h₁ y) + 16 * minusMotion f₂ f y))
      (fun y ↦ (16 * minusDot (f y) c (interior l g₁ y) (interior l h₁ y)
          + 2 * plusLanes l g₁ h₁ y) +
        (8 * plusDot (f y) c (pull l f₂ g₁ y) (pull l f₂ h₁ y) + 16 * plusMotion f₂ f y)) := by
  have e := quad_mean
    (g₁ := fun i y ↦ plusPay (f y) c (laneSum l g₁ (lane i) y) (laneSum l h₁ (lane i) y) +
        (8 * minusDot (f y) c (laneSum l g₁ (lane i) (f₂ i y)) (laneSum l h₁ (lane i) (f₂ i y)) +
        16 * minusNorm (f y) (f (f₂ i y))))
    (h₁ := fun i y ↦ minusPay (f y) c (laneSum l g₁ (lane i) y) (laneSum l h₁ (lane i) y) +
        (8 * plusDot (f y) c (laneSum l g₁ (lane i) (f₂ i y)) (laneSum l h₁ (lane i) (f₂ i y)) +
        16 * plusNorm (f y) (f (f₂ i y))))
    (fun i hi ↦ (data i hi).shear (moves i hi))
  simp only [four_add, lane_plusPay, lane_minusPay, four_scale, four_neg, four_pos] at e
  exact e

lemma four_boundary (hl : Brief (2 : V))
    (dp : Graph₂ g₁) (dq : Graph₂ h₁)
    (data : ∀ i < 4, PayData N B c f (g₁ i) (h₁ i))
    (moves : ∀ i < 4, MoveCost n N w a (payBound B) (f₂ i))
    (odd : ∀ i < 4, ∀ y < N, g₁ i (f₂ i y) = h₁ i y ∧ h₁ i (f₂ i y) = g₁ i y) :
    MeanLessEq n N w (4 * (a + a))
      (fun y ↦ 16 * plusDot (f y) c (vectorSum 4 g₁ y) (vectorSum 4 h₁ y) +
        8 * vectorSum 4 (minusSquare g₁ h₁) y + 2 * minusMotion f₂ f y)
      (fun y ↦ 16 * minusDot (f y) c (vectorSum 4 g₁ y) (vectorSum 4 h₁ y) +
        8 * vectorSum 4 (plusSquare g₁ h₁) y + 2 * plusMotion f₂ f y) := by
  have e := quad_mean
    (g₁ := fun i y ↦ 16 * plusDot (f y) c (g₁ i y) (h₁ i y) + 8 * minusNorm (g₁ i y) (h₁ i y) +
        2 * minusNorm (f y) (f (f₂ i y)))
    (h₁ := fun i y ↦ 16 * minusDot (f y) c (g₁ i y) (h₁ i y) + 8 * plusNorm (g₁ i y) (h₁ i y) +
        2 * plusNorm (f y) (f (f₂ i y)))
    (fun i hi ↦ (data i hi).flip (moves i hi) (odd i hi))
  have h := fun y ↦ (plus_quad hl dp dq y).1
  have f₁ := fun y ↦ (plus_quad hl dp dq y).2
  simp only [four_add, four_scale, four_neg, four_pos, h, f₁,
    ← quad_vector hl dp, ← quad_vector hl dq] at e
  exact e

end

/-! ## Gap -/

section

variable {R : V}

variable {n N k y a b c D W x : V}
  {f g : V → V}

variable {w t : V} {f₁ g₁ h k : V → V}

variable {l B : V} {h₁ f₂ g₂ : V → V → V}

structure MotionFrame (l N R D W b B c : V) (f : V → V) (h₁ : V → V → V)
    : Prop extends RevealFrame (2 * l) N R D W b h₁ where
  length : 2 ≤ l
  df : Graph₁ f
  hf : ∀ y < N, f y ≤ B
  hc : c ≤ B
  single : b ≤ B
  many : (l - 2) * b ≤ B
  brief : Brief (payBound B)
  space : payBound B * (2 * l + 1) ≤ R

noncomputable def shearFee (n B D : V) :=
  let x := payBound B * D
  fee n x (n * (n * (x + x)))

noncomputable def flipFee (n B D : V) := fee n (payBound B * D) 0

lemma RevealFrame.sibling_bound (h : RevealFrame n N R D W b h₁) :
    ∀ i < n, ∀ y < N, siblingValues h.power h₁ i y ≤ b :=
  fun i hi y _ ↦ h.bound i hi _ (flipAt_spec h.power i y).1

lemma MotionFrame.shear_group (h : MotionFrame l N R D W b B c f h₁) (sh : ShiftFamily l N g₂) :
    let f₂ := siblingValues h.power h₁
    let a := shearFee (2 * l) B D
    MeanLessEq (2 * l) N (W * D) (4 * (a + a))
      (fun y ↦ (16 * plusDot (f y) c (interior l h₁ y) (interior l f₂ y)
          + 2 * minusLanes l h₁ f₂ y) +
        (8 * minusDot (f y) c (pull l g₂ h₁ y) (pull l g₂ f₂ y) + 16 * minusMotion g₂ f y))
      (fun y ↦ (16 * minusDot (f y) c (interior l h₁ y) (interior l f₂ y)
          + 2 * plusLanes l h₁ f₂ y) +
        (8 * plusDot (f y) c (pull l g₂ h₁ y) (pull l g₂ f₂ y) + 16 * plusMotion g₂ f y)) := by
  have t := (interior_size h.power h.length).2
  have g := sibling_graph h.power h.graph
  apply four_shears (B := B)
  · intro i _
    exact ⟨h.df, lane_defined t h.graph _, lane_defined t g _, h.hc, h.hf,
      fun y hy ↦ (lane_bound t h.graph (lane_range i) h.bound hy).trans h.many,
      fun y hy ↦ (lane_bound t g (lane_range i) h.sibling_bound hy).trans h.many⟩
  · intro i _
    exact shear_cost h.family h.power h.brief h.space
      (shift_block (lane_range i) (across_range i) (lane_diff i) l (distance i) N).stable
      inferInstance (sh.shear i)

lemma MotionFrame.flip_group (h : MotionFrame l N R D W b B c f h₁) :
    let f₂ := siblingValues h.power h₁
    let a := flipFee (2 * l) B D
    MeanLessEq (2 * l) N (W * D) (4 * (a + a))
      (fun y ↦ 16 * plusDot (f y) c (vectorSum 4 h₁ y) (vectorSum 4 f₂ y) +
        8 * vectorSum 4 (minusSquare h₁ f₂) y + 2 * minusMotion (flipAt h.power) f y)
      (fun y ↦ 16 * minusDot (f y) c (vectorSum 4 h₁ y) (vectorSum 4 f₂ y) +
        8 * vectorSum 4 (plusSquare h₁ f₂) y + 2 * plusMotion (flipAt h.power) f y) := by
  have k : 4 ≤ 2 * l := le_self_add.trans_eq (interior_partition h.length)
  have room : payBound B ≤ R := by
    have e := h.space
    rw [mul_add, mul_one] at e
    exact le_add_self.trans e
  apply four_boundary (B := B) (interior_size h.power h.length).1 h.graph
    (sibling_graph h.power h.graph)
  · intro i hi
    have lt := hi.trans_le k
    exact ⟨h.df, matrix_row h.graph i, matrix_row (sibling_graph h.power h.graph) i, h.hc, h.hf,
      fun y hy ↦ (h.bound i lt y hy).trans h.single,
      fun y hy ↦ (h.sibling_bound i lt y hy).trans h.single⟩
  · exact fun i hi ↦ flip_cost h.family h.power h.brief room (hi.trans_le k)
  · intro i hi y hy
    have lt := hi.trans_le k
    have e := (h.suffix.reveal h.power lt).odd y hy _ (flipAt_spec h.power i y).1
      (flipAt_axis h.power lt y)
    exact ⟨e.2.symm, e.1.symm⟩

noncomputable def plusDirection (hn : Exponential n N) (g₂ : V → V → V) (f : V → V) (y : V) :=
  16 * plusMotion g₂ f y + 2 * plusMotion (flipAt hn) f y

noncomputable def minusDirection (hn : Exponential n N) (g₂ : V → V → V) (f : V → V) (y : V) :=
  16 * minusMotion g₂ f y + 2 * minusMotion (flipAt hn) f y

noncomputable def motionCost (n B D : V) :=
  4 * (shearFee n B D + shearFee n B D) + 4 * (flipFee n B D + flipFee n B D)

lemma MotionFrame.combined (h : MotionFrame l N R D W b B c f h₁) (sh : ShiftFamily l N g₂) :
    let f₂ := siblingValues h.power h₁
    MeanLessEq (2 * l) N (W * D) (motionCost (2 * l) B D)
      (fun y ↦ 16 * plusDot (f y) c (vectorSum (2 * l) h₁ y) (vectorSum (2 * l) f₂ y) +
        4 * minusNorm (f y) c +
        (2 * minusLanes l h₁ f₂ y + 4 * minusNorm (pull l g₂ h₁ y) (pull l g₂ f₂ y)) +
        8 * vectorSum 4 (minusSquare h₁ f₂) y + minusDirection h.power g₂ f y)
      (fun y ↦ 16 * minusDot (f y) c (vectorSum (2 * l) h₁ y) (vectorSum (2 * l) f₂ y) +
        4 * plusNorm (f y) c +
        (2 * plusLanes l h₁ f₂ y + 4 * plusNorm (pull l g₂ h₁ y) (pull l g₂ f₂ y)) +
        8 * vectorSum 4 (plusSquare h₁ f₂) y + plusDirection h.power g₂ f y) := by
  apply ((h.shear_group sh).add h.flip_group).weaken
  intro y hy
  rw [split_reveals h.power h.length h.graph,
    split_reveals h.power h.length (sibling_graph h.power h.graph)]
  apply le_of_balance
    (full_square (f y) c (pull l g₂ h₁ y) (pull l g₂ (siblingValues h.power h₁) y))
  unfold plusDot minusDot plusDirection minusDirection
  grind only

noncomputable def normFee (n k b D : V) :=
  let x := (b * b + b * b) * D
  fee n (squareLoss k x) (crossLoss n k x)

noncomputable def pullFee (l b D : V) :=
  let k := shiftLength l
  let x := (b * b + b * b) * D
  let J := (l - 2) * (b * b + b * b) * D
  let cost := 4 * (2 * l * (2 * l * (J + J))) + 2 * l * (4 * J + k * x)
  fee (2 * l) (k * k * x + 4 * J) (cost + crossLoss (2 * l) k x + cost)

lemma MotionFrame.pull_le (h : MotionFrame l N R D W b B c f h₁) (sh : ShiftFamily l N g₂)
    (room : (b * b + b * b) * (shiftLength l * shiftLength l) ≤ R)
    (space : (l - 2) * (b * b + b * b) * (2 * l + 1) ≤ R) :
    let f₂ := siblingValues h.power h₁
    MeanLessEq (2 * l) N (W * D) (pullFee l b D)
      (fun y ↦ plusNorm (pull l g₂ h₁ y) (pull l g₂ f₂ y) + 2 * interior l (minusSquare h₁ f₂) y)
      (fun y ↦ minusNorm (pull l g₂ h₁ y) (pull l g₂ f₂ y)
          + 2 * interior l (plusSquare h₁ f₂) y) := by
  obtain ⟨_, _, _, _, ha, hs, ht, hu, sa, ss, st, su, eq⟩ :=
    sh.interior_energy h.power h.length h.suffix h.graph h.bound h.family h.small room space
  apply Compared.mean_le
  apply Compared.congr ⟨_, _, ha.add hu, hs.add ht, sa.add su, ss.add st, eq⟩
  · intro y hy
    rw [sh.pull_eq h.power h.length h.graph hy, sh.pull_eq h.power h.length
      (sibling_graph h.power h.graph) hy, mul_add (W * D) (plusNorm _ _)]
    rfl
  · intro y hy
    rw [sh.pull_eq h.power h.length h.graph hy, sh.pull_eq h.power h.length
      (sibling_graph h.power h.graph) hy, mul_add (W * D) (minusNorm _ _)]
    rfl

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma NormIdentity.upper (d : NormIdentity n N x a w f g f₁ g₁) :
    MeanLessEq n N w (fee n x a) (fun y ↦ plusNorm (f y) (g y) + g₁ y)
      (fun y ↦ minusNorm (f y) (g y) + f₁ y) := Compared.mean_le d

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma NormIdentity.lower (d : NormIdentity n N x a w f g f₁ g₁) :
    MeanLessEq n N w (fee n x a) (fun y ↦ minusNorm (f y) (g y) + f₁ y)
      (fun y ↦ plusNorm (f y) (g y) + g₁ y) := Compared.mean_le (Compared.reverse d)

lemma MotionFrame.lanes_le (h : MotionFrame l N R D W b B c f h₁) :
    let f₂ := siblingValues h.power h₁
    let a := normFee (2 * l) (l - 2) b D
    MeanLessEq (2 * l) N (W * D) (a + a)
      (fun y ↦ plusLanes l h₁ f₂ y + interior l (minusSquare h₁ f₂) y)
      (fun y ↦ minusLanes l h₁ f₂ y + interior l (plusSquare h₁ f₂) y) := by
  apply ((h.lane_norm zero_lt_two).upper.add (h.lane_norm one_lt_two).upper).weaken
  intro y _
  unfold plusLanes minusLanes interior
  dsimp only
  exact le_of_eq (by ac_rfl)

noncomputable def assemblyFee (l b B D : V) :=
  let a := normFee (2 * l) (l - 2) b D
  motionCost (2 * l) B D + 2 * (a + a) + 4 * pullFee l b D

noncomputable def gapFee (l b B D : V) :=
  assemblyFee l b B D + 10 * normFee (2 * l) (2 * l) b D

lemma diag_positive {m : V} (hk : Brief m) (dp : Graph₂ h₁)
    (dq : Graph₂ f₂) (y : V) :
    vectorSum m (minusSquare h₁ f₂) y ≤ vectorSum m (plusSquare h₁ f₂) y := by
  obtain ⟨f₁, g₁⟩ := square_graphs dp dq
  apply hk.compare (matrix_row (matrix_flip g₁) y) (matrix_row (matrix_flip f₁) y)
  intro i _
  unfold plusSquare minusSquare
  exact le_of_balance (two_mul_le_add_sq (h₁ i y) (f₂ i y)) (by grind)

lemma MotionFrame.diagonal (h : MotionFrame l N R D W b B c f h₁) (sh : ShiftFamily l N g₂)
    (room : (b * b + b * b) * (shiftLength l * shiftLength l) ≤ R)
    (space : (l - 2) * (b * b + b * b) * (2 * l + 1) ≤ R) :
    let f₂ := siblingValues h.power h₁
    MeanLessEq (2 * l) N (W * D) (assemblyFee l b B D)
      (fun y ↦ 16 * plusDot (f y) c (vectorSum (2 * l) h₁ y) (vectorSum (2 * l) f₂ y) +
        4 * minusNorm (f y) c +
        10 * interior l (minusSquare h₁ f₂) y + 8 * vectorSum 4 (minusSquare h₁ f₂) y +
          minusDirection h.power g₂ f y)
      (fun y ↦ 16 * minusDot (f y) c (vectorSum (2 * l) h₁ y) (vectorSum (2 * l) f₂ y) +
        4 * plusNorm (f y) c +
        10 * interior l (plusSquare h₁ f₂) y + 8 * vectorSum 4 (plusSquare h₁ f₂) y +
          plusDirection h.power g₂ f y) := by
  apply (((h.combined sh).add (h.lanes_le.scale 2)).add
    ((h.pull_le sh room space).scale 4)).weaken
  intro y _
  exact le_of_eq (by grind only)

lemma MotionFrame.full_diagonal (h : MotionFrame l N R D W b B c f h₁) (sh : ShiftFamily l N g₂)
    (room : (b * b + b * b) * (shiftLength l * shiftLength l) ≤ R)
    (space : (l - 2) * (b * b + b * b) * (2 * l + 1) ≤ R) :
    let f₂ := siblingValues h.power h₁
    MeanLessEq (2 * l) N (W * D) (assemblyFee l b B D)
      (fun y ↦ 16 * plusDot (f y) c (vectorSum (2 * l) h₁ y) (vectorSum (2 * l) f₂ y) +
        4 * minusNorm (f y) c +
        10 * vectorSum (2 * l) (minusSquare h₁ f₂) y + minusDirection h.power g₂ f y)
      (fun y ↦ 16 * minusDot (f y) c (vectorSum (2 * l) h₁ y) (vectorSum (2 * l) f₂ y) +
        4 * plusNorm (f y) c +
        10 * vectorSum (2 * l) (plusSquare h₁ f₂) y + plusDirection h.power g₂ f y) := by
  apply (h.diagonal sh room space).weaken
  intro y _
  have g := sibling_graph h.power h.graph
  obtain ⟨f₁, g₁⟩ := square_graphs h.graph g
  have two := (interior_size h.power h.length).1
  have small : Brief (4 : V) := by rw [show (4 : V) = 2 * 2 by grind]; exact two.mul two
  have pos := diag_positive small h.graph g y
  rw [split_reveals h.power h.length f₁, split_reveals h.power h.length g₁]
  apply le_of_balance (add_le_add pos pos)
  grind only

lemma MotionFrame.full_energy (h : MotionFrame l N R D W b B c f h₁) (sh : ShiftFamily l N g₂)
    (room : (b * b + b * b) * (shiftLength l * shiftLength l) ≤ R)
    (space : (l - 2) * (b * b + b * b) * (2 * l + 1) ≤ R) :
    let f₂ := siblingValues h.power h₁
    MeanLessEq (2 * l) N (W * D) (gapFee l b B D)
      (fun y ↦ 16 * plusDot (f y) c (vectorSum (2 * l) h₁ y) (vectorSum (2 * l) f₂ y) +
        4 * minusNorm (f y) c +
        10 * minusNorm (vectorSum (2 * l) h₁ y) (vectorSum (2 * l) f₂ y) +
            minusDirection h.power g₂ f y)
      (fun y ↦ 16 * minusDot (f y) c (vectorSum (2 * l) h₁ y) (vectorSum (2 * l) f₂ y) +
        4 * plusNorm (f y) c +
        10 * plusNorm (vectorSum (2 * l) h₁ y) (vectorSum (2 * l) f₂ y)
            + plusDirection h.power g₂ f y)
            := by
  apply ((h.full_diagonal sh room space).add ((h.initial le_rfl).lower.scale 10)).weaken
  intro y _
  exact le_of_eq (by grind only)

end

section GapResidual

variable {n N y z a c b : V} {f₁ : V → V → V}
  {f g : V → V}

variable {w t u v : V} {g₁ h₁ h : V → V}

variable {B : V}

noncomputable def residual (B b : V) := b * (4 * B + 10 * b)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma positive_residual (x c z d B b : V) (hx : x ≤ B) (hd : d ≤ b) :
    4 * plusDot x c (z + d) z + 10 * plusNorm (z + d) z ≤
    4 * minusDot x c (z + d) z + 10 * minusNorm (z + d) z + residual B b := by
  have t : d * (4 * x + 10 * d) ≤ b * (4 * B + 10 * b) :=
    times_le hd (add_le_add (Arithmetic.mul_le_mul_left hx) (Arithmetic.mul_le_mul_left hd))
  have f₁ := t.trans (le_self_add : _ ≤ b * (4 * B + 10 * b) + 4 * c * d)
  apply le_of_balance f₁
  unfold plusDot minusDot plusNorm minusNorm residual
  grind only

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma signed_residual {x : V} (hx : x ≤ B) (hc : c ≤ B) (near : ¬ Apart b u v) :
    4 * plusDot x c u v + 10 * plusNorm u v ≤
    4 * minusDot x c u v + 10 * minusNorm u v + residual B b := by
  rcases le_total v u with h | h
  · have e := (add_comm v (u - v)).trans (sub_add_self_of_le h)
    have d : u - v ≤ b := (add_le_add_iff_left v).mp
      (e.le.trans (le_of_not_gt fun t ↦ near (.inl t)))
    rw [← e]
    exact positive_residual _ _ _ _ _ _ hx d
  · have e := (add_comm u (v - u)).trans (sub_add_self_of_le h)
    have d : v - u ≤ b := (add_le_add_iff_left u).mp
      (e.le.trans (le_of_not_gt fun t ↦ near (.inr t)))
    rw [← e]
    apply le_of_balance (positive_residual c x u (v - u) B b hc d)
    unfold plusDot minusDot plusNorm minusNorm
    grind only

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma telescope_residual {x : V} (hx : x ≤ B) (hc : c ≤ B)
    (near : ¬ Apart b (u + c) (v + x)) :
    2 * plusNorm x c + (16 * minusDot x c u v + 4 * plusNorm x c + 10 * plusNorm u v) ≤
    2 * minusNorm x c + (16 * plusDot x c u v + 4 * minusNorm x c + 10 * minusNorm u v) +
        residual B b := by
  apply le_of_balance (signed_residual hx hc near)
  unfold plusDot minusDot plusNorm minusNorm
  grind only

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma MeanLessEq.allowance {p' q' : V → V} (d : MeanLessEq n N w a g₁ h₁) (e : V)
    (close : ∀ y < N, p' y + h₁ y ≤ q' y + g₁ y + e) :
    MeanLessEq n N w (a + w * e) p' q' := by
  have t : MeanLessEq n N w (w * e) (fun _ ↦ e) (fun _ ↦ 0) := by
    refine ⟨_, w * e, _, _, _, _, constant_tree n N (w * e), constant_tree n N 0,
      ?_, ?_, ?_⟩ <;> simp
  apply (d.add t).weaken
  intro y hy
  rw [add_zero, ← add_assoc]
  exact close y hy

end GapResidual

section

variable {R : V}

variable {n N y b c D W e : V} {f₁ : V → V → V}
  {f g : V → V}

variable {t v : V} {h : V → V}

variable {l B : V} {g₁ h₁ : V → V → V}

lemma MotionFrame.gap (h : MotionFrame l N R D W b B c f g₁) (sh : ShiftFamily l N h₁)
    (room : (b * b + b * b) * (shiftLength l * shiftLength l) ≤ R)
    (space : (l - 2) * (b * b + b * b) * (2 * l + 1) ≤ R)
    (near : ∀ y < N, ¬ Apart e (vectorSum (2 * l) g₁ y + c)
      (vectorSum (2 * l) (siblingValues h.power g₁) y + f y)) :
    MeanLessEq (2 * l) N (W * D) (gapFee l b B D + W * D * residual B e)
      (fun y ↦ 2 * plusNorm (f y) c + minusDirection h.power h₁ f y)
      (fun y ↦ 2 * minusNorm (f y) c + plusDirection h.power h₁ f y) := by
  apply (h.full_energy sh room space).allowance
  intro y hy
  apply le_of_balance (telescope_residual (h.hf y hy) h.hc (near y hy))
  ac_rfl

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma payBound_short (t : Brief (2 : V)) (f₁ : Brief B) : Brief (payBound B) := by
  have two : Brief (B * B + B * B) := by rw [← two_mul]; exact t.mul (f₁.mul f₁)
  have m : (8 : V) + 1 ≤ 2 * 2 * (2 * 2) := by
    exact le_of_eq_of_le (by grind only : (8 : V) + 1 = 9)
      (show (9 : V) ≤ 2 * 2 * (2 * 2) from
        le_self_add.trans_eq (show (9 : V) + 7 = 2 * 2 * (2 * 2) by grind))
  unfold payBound
  rw [show 8 * (B * B + B * B) + (B * B + B * B) = (8 + 1) * (B * B + B * B) by grind]
  exact (((t.mul t).mul (t.mul t)).mono m).mul two

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma test_room {m : V} (hm : m ≤ 2 * n) :
    (b * b + b * b) * (m * m) ≤ payBound (n * b) := by
  have lt : (b * b + b * b) * (m * m) ≤ (b * b + b * b) * (2 * n * (2 * n)) :=
    Arithmetic.mul_le_mul_left (times_le hm hm)
  apply le_trans lt
  exact le_self_add.trans_eq (show (b * b + b * b) * (2 * n * (2 * n)) + 5 *
      (n * b * (n * b) + n * b * (n * b))
      = payBound (n * b) by unfold payBound; grind)

omit [Oracle V] in
lemma motion_size (hl : 2 ≤ l) :
    2 ≤ 2 * l ∧ l - 2 ≤ 2 * l ∧ shiftLength l ≤ 2 * (2 * l) := by
  have t : l ≤ 2 * l := by rw [two_mul]; exact le_self_add
  exact ⟨hl.trans t, (sub_le_self l 2).trans t,
    Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (sub_le_self l 2))⟩

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma pay_space (hl : 2 ≤ l) (space : payBound (2 * l * b) * (2 * l + 1) ≤ R) :
    payBound (2 * l * b) ≤ R ∧ (l - 2) * (b * b + b * b) * (2 * l + 1) ≤ R := by
  have t := (motion_size hl).2.1
  have h : 2 * l ≤ 2 * (2 * l) := by rw [two_mul (2 * l)]; exact le_self_add
  have v := test_room (b := b) h
  have one : 1 ≤ 2 * l := one_lt_two.le.trans (motion_size hl).1
  have le : l - 2 ≤ 2 * l * (2 * l) := t.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
  have short : (l - 2) * (b * b + b * b) ≤ payBound (2 * l * b) := by
    rw [mul_comm (l - 2)]
    exact (Arithmetic.mul_le_mul_left le).trans v
  refine ⟨?_, (Arithmetic.mul_le_mul_right short).trans space⟩
  rw [mul_add, mul_one] at space
  exact le_add_self.trans space

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma MeanTree.motion_frame (tree : MeanTree (2 * l) N e f g₁) (suf : SuffixOnly (2 * l) N g₁)
    (hn : Exponential (2 * l) N) (hl : 2 ≤ l) (fam : TestSupply (2 * l) N R D W)
    (small : Brief b) (cap : ∀ i ≤ 2 * l, ∀ y < N, g₁ i y ≤ b)
    (space : payBound (2 * l * b) * (2 * l + 1) ≤ R) :
    MotionFrame l N R D W b (2 * l * b) (2 * g₁ (2 * l) 0) (fun y ↦ 2 * g₁ 0 y) g₁ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have t := (motion_size hl).1
  have l₂ := (interior_size hn hl).1
  have ln := (tree_height_short hn).mono (le_self_add : 2 * l ≤ 2 * l + 1)
  have lq : Brief (b * b + b * b) := by rw [← two_mul]; exact l₂.mul (small.mul small)
  have h : 2 * l ≤ 2 * (2 * l) := by rw [two_mul (2 * l)]; exact le_self_add
  have room := (test_room (b := b) h).trans (pay_space hl space).1
  have := tree.graph.bound
  have := tree.graph.graph
  exact ⟨⟨hn, fam, lq, room, tree.graph, suf, fun i hi ↦ cap i hi.le⟩, hl, by definability,
    fun y hy ↦ times_le t (cap _ (Arithmetic.zero_le _) y hy),
    times_le t (cap _ le_rfl _ hn.range_pos),
    le_mul_of_one_le_left (Arithmetic.zero_le _) (one_lt_two.le.trans t),
    Arithmetic.mul_le_mul_right (motion_size hl).2.1, payBound_short l₂ (ln.mul small), space⟩

noncomputable def spectralError (l b D W e : V) :=
  gapFee l b (2 * l * b) D + W * D * residual (2 * l * b) (2 * l * (2 * e))

end

section WideSupply

variable {n N R D W x K a : V}

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma TestSupply.restrict (h : TestSupply n N K D W) (le : R ≤ K) :
    TestSupply n N R D W := by
  intro P dp
  obtain ⟨u, h⟩ := h P dp
  exact ⟨u, h.1, fun t ht ↦ h.2 t (ht.trans_le le)⟩

lemma arbitrary_supply (hn : Exponential n N) (short : Brief a) (R : V) :
    ∃ D W, 0 < D ∧ 0 < W ∧ Brief D ∧ Brief W ∧ a ≤ W ∧ TestSupply n N R D W := by
  obtain ⟨x, d, _, le⟩ := short
  let L : V := ((2 ^ curveThreshold 2 d : ℕ) : V)
  let Y := x + N + 2 * R + L + 2
  have two : (2 : V) ≤ Y := le_add_self
  have xx : x ≤ Y := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have nx : N ≤ Y := le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have rx : 2 * R ≤ Y := le_add_self.trans (le_self_add.trans le_self_add)
  have lx : L ≤ Y := le_add_self.trans le_self_add
  have pos : 0 < log Y := pos_iff_one_le.mpr (log_two.ge.trans (log_monotone two))
  have large := (standard_power (V := V) (curveThreshold 2 d)).log_eq_of_exp.ge.trans
    (log_monotone lx)
  have width : n + log Y ≤ ((2 : ℕ) : V) * log Y := by
    rw [Nat.cast_ofNat, two_mul]
    exact add_le_add_left (hn.log_eq_of_exp.ge.trans (log_monotone nx)) _
  obtain ⟨M, K, D, hm, hk, _, dp, bd, s⟩ := uniform_counting 2 d (by decide) large width
  have eq := hm.uniq hn
  subst M
  obtain ⟨k, _, h, e⟩ := log_pos (zero_lt_two.trans_le two)
  have ek := h.uniq hk
  subst k
  have rk : R ≤ K := le_of_not_gt fun t ↦
    (rx.trans_lt e).not_ge (Arithmetic.mul_le_mul_left t.le)
  exact ⟨D, (log Y) ^ d, dp, pow_pos pos _, brief_of_bound bd,
    brief_of_bound (X := Y) (d := d) le_rfl,
    le.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone xx) _),
    TestSupply.restrict s rk⟩

end WideSupply

section SpectralRate

variable {n a b D W c : V}
  {f g : V → V}

variable {t : V} {f₁ g₁ h : V → V}

variable {l : V}

variable {R : V}

omit [Oracle V] in
lemma gap_polynomial (t b D : V) :
    gapFee (t + 2) b (2 * (t + 2) * b) D ≤ 512 * (2 * (t + 2)) ^ 4 * b ^ 2 * D := by
  let slack := 3584 * t ^ 4 + 21824 * t ^ 3 + 49728 * t ^ 2 + 48192 * t + 14720
  apply le_trans (le_self_add : _ ≤ gapFee (t + 2) b (2 * (t + 2) * b) D + slack * b ^ 2 * D)
  apply le_of_eq
  unfold gapFee assemblyFee motionCost shearFee flipFee pullFee normFee fee squareLoss
    crossLoss payBound shiftLength slack
  have ht : t + 2 - 2 = t := add_right_cancel (sub_add_self_of_le le_add_self)
  rw [ht]
  grind only

omit [Oracle V] in
lemma gap_polynomial_bound (hl : 2 ≤ l) :
    gapFee l b (2 * l * b) D ≤ 512 * (2 * l) ^ 4 * b ^ 2 * D := by
  have t := gap_polynomial (l - 2) b D
  rwa [sub_add_self_of_le hl] at t

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma residual_bound (one : 1 ≤ n) (le : a * c ≤ b) :
    a * residual (n * b) (n * (2 * c)) ≤ 48 * n ^ 4 * b ^ 2 := by
  have he : c ≤ b ∨ a = 0 := by
    rcases (Arithmetic.zero_le a).eq_or_lt with h | h
    · exact .inr h.symm
    · exact .inl ((le_mul_of_one_le_left (Arithmetic.zero_le _) (pos_iff_one_le.mp h)).trans le)
  rcases he with e | e
  · have t : n ^ 2 ≤ n ^ 4 := by
      have n2 : 1 ≤ n ^ 2 := by
        rw [sq]
        exact one.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
      rw [pow_four_eq_sq_sq, sq (n ^ 2)]
      exact le_mul_of_one_le_right (Arithmetic.zero_le _) n2
    calc
      _ = 2 * n * (a * c) * (4 * (n * b) + 10 * (n * (2 * c))) := by unfold residual; grind only
      _ ≤ 2 * n * b * (4 * (n * b) + 10 * (n * (2 * b))) :=
        times_le (Arithmetic.mul_le_mul_left le)
          (add_le_add_right (Arithmetic.mul_le_mul_left
            (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left e))) _)
      _ = 48 * n ^ 2 * b ^ 2 := by grind only
      _ ≤ _ := Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left t)
  · rw [e, zero_mul]
    exact Arithmetic.zero_le _

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma spectral_error_bound (hl : 2 ≤ l) (le : a * c ≤ b) (prec : a ≤ W) :
    a * spectralError l b D W c ≤ 560 * (2 * l) ^ 4 * b ^ 2 * (W * D) := by
  have f₁ := times_le prec (gap_polynomial_bound (b := b) (D := D) hl)
  have g₁ := residual_bound (one_lt_two.le.trans (motion_size hl).1) le
  have t : W * D * (a * residual (2 * l * b) (2 * l * (2 * c))) ≤ W * D *
      (48 * (2 * l) ^ 4 * b ^ 2) :=
    Arithmetic.mul_le_mul_left g₁
  apply le_of_balance (add_le_add f₁ t)
  unfold spectralError
  grind only

end SpectralRate

end FFL.FirstOrder.Arithmetic.Relativized
