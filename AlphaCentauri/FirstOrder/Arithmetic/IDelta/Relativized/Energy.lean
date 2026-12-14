import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Moments
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Comparison

/-!
# Energy

Energy, moves and spectral gap estimates for relativized counting.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

/-! ## Energy -/

section GridFamily

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {m : V} {u : V → V → V → V} {v : V → V → V}

lemma lift_pair_rows (du : Graph₂ v) :
    Graph₃ (fun t j y => v ⟪t,j⟫ y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

theorem Brief.threshold_rows (l : Brief b) (du : Graph₃ u) (W : V) :
    Graph₃ (fun t j y => total b (fun i => W*u (i+b*t) j y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  have dg : Graph₃ (fun z y i => W*u (i+b*π₁ z) (π₂ z) y) := by definability
  apply (lift_pair_rows (l.family₂ dg)).of_iff
  intro t
  exact congrArg (total b) (funext fun i => by simp)

def GridFamily (v : V → V → V) (m n N b D W : V) (u : V → V → V → V) : Prop :=
  Graph₃ u ∧ ∀ t < m,
    MeanTree n N (b*D) (fun y => W*D*v t y) (u t) ∧ SuffixOnly n N (u t) ∧
    ∀ j ≤ n, ∀ y < N, u t j y ≤ W*D*b

lemma reindex_rows (du : Graph₃ u) (b t : V) :
    Graph₃ (fun i j y => u (i+b*t) j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

/-- The parameter in the high bits may have a different width from the vertex. -/
def TestSupply (n N R D W : V) : Prop :=
  ∀ P : V → V → Prop, Relativized.level.DefinableRel P → ∃ u, FamilyTree P n N R D W u

theorem TestSupply.grid (fam : TestSupply n N R D W) (l : Brief b)
    (room : b*m ≤ R) (dv : Graph₂ v)
    (small : ∀ t < m, ∀ y < N, v t y ≤ b) :
    ∃ u, GridFamily v m n N b D W u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dv.1
  have := dv.2
  obtain ⟨u,h⟩ := fam (fun z y => z%b < v (z/b) y) (by definability)
  refine ⟨_,l.threshold_rows h.1 W,?_⟩
  intro t ht
  have row : FamilyTree (fun i y => i < v t y) n N b D W (fun i j y => u (i+b*t) j y) := by
    refine ⟨reindex_rows h.1 b t,?_⟩
    intro i hi
    have e := h.2 _ ((pack_lt hi ht).trans_le room)
    dsimp only at e
    rwa [low_pack hi,high_pack hi] at e
  have d : Graph₃ (fun i j y => W*u (i+b*t) j y) := by
    have := h.1.1
    have := h.1.2
    definability
  have x := l.mean_sum (v := fun i y => W*D*truthBit (i < v t y)) d
    (e := fun _ => D) (by definability) (fun i hi => (row.2 i hi).1.mean_tree)
  rw [(sum_constant b D).total_eq] at x
  refine ⟨⟨x.graph,?_,x.upper,x.lower⟩,?_,?_⟩
  · intro y hy
    exact (x.leaf y hy).trans (Sums.total_eq (Sums.scale
      (count_initial_segment l (small t ht y hy)) (W*D)))
  · intro j hj y hy z hz eq
    apply l.identify (family_column d j z)
    intro i hi
    exact congrArg (W*·) ((row.2 i hi).2 j hj _ hy _ hz eq).symm
  · intro j hj y hy
    rw [mul_comm (W*D) b]
    exact (l.tot (family_column d j y)).bound
      (fun i hi => Arithmetic.mul_le_mul_left ((row.2 i hi).1.range j hj y hy))

theorem HasFamilies.grid (fam : HasFamilies n N D W) (l : Brief b)
    (room : b*m ≤ N) (dv : Graph₂ v)
    (small : ∀ t < m, ∀ y < N, v t y ≤ b) :
    ∃ u, GridFamily v m n N b D W u :=
  TestSupply.grid (R := N) fam l room dv small

end GridFamily

section DiagonalError

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma Brief.cross_row (l : Brief k) (df : Graph₁ f)
    (dg : Graph₁ g) (hj : j < k)
    (off : ∀ i < k, i ≠ j → f i ≤ g i+E) :
    total k f + g j ≤ total k g + f j + k*E := by
  have one (u : V → V) : Sums k (fun i => u j*truthBit (i = j)) (u j) := by
    simpa only [mul_one] using Sums.scale (count_singleton hj) (u j)
  apply ((l.tot df).add (one g)).mono (((l.tot dg).add (one f)).add (sum_constant k E))
  intro i hi
  by_cases e : i = j
  · subst i
    simp only [truthBit,ite_true,mul_one]
    exact (add_comm _ _).le.trans le_self_add
  · simpa only [truthBit,e,ite_false,mul_zero,add_zero] using off i hi e

lemma Brief.cross_bound (l : Brief k) (df : Graph₁ f)
    (dg : Graph₁ g)
    (off : ∀ i < k, ∀ j < k, i ≠ j → f (i+k*j) ≤ g (i+k*j)+E) :
    total (k*k) f + total k (fun j => g (j+k*j)) ≤
      total (k*k) g + total k (fun j => f (j+k*j)) + k*(k*E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have rows {u : V → V} (du : Graph₁ u) :
      Graph₂ (fun j i => u (i+k*j)) ∧
        Graph₁ (fun j => u (j+k*j)) := by
    have := du.1
    have := du.2
    constructor <;> definability
  obtain ⟨f₁,f₂⟩ := rows df
  obtain ⟨g₁,g₂⟩ := rows dg
  rw [l.pack l df,l.pack l dg]
  apply ((l.tot (l.family f₁)).add (l.tot g₂)).mono
    (((l.tot (l.family g₁)).add (l.tot f₂)).add (sum_constant _ _))
  intro j hj
  exact l.cross_row (matrix_row f₁ j) (matrix_row g₁ j) hj (fun i hi => off i hi j hj)

theorem Brief.diagonal_error (l : Brief k) (df : Graph₁ f)
    (dg : Graph₁ g)
    (off : ∀ i < k, ∀ j < k, i ≠ j → ¬ Apart E (f (i+k*j)) (g (i+k*j))) :
    ¬ Apart (k*(k*E)) (total (k*k) f + total k (fun j => g (j+k*j)))
      (total (k*k) g + total k (fun j => f (j+k*j))) := by
  have h := l.cross_bound df dg (E := E)
    (fun i hi j hj ne => le_of_not_gt fun e => off i hi j hj ne (.inl e))
  have g' := l.cross_bound dg df (E := E)
    (fun i hi j hj ne => le_of_not_gt fun e => off i hi j hj ne (.inr e))
  exact fun e => e.elim h.not_gt g'.not_gt

end DiagonalError

section SignedProduct

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {P Q : V → V → V} {U T : V → V → V → V}

noncomputable def plusGram (k : V) (P Q : V → V → V) (z y : V) :=
  P (z%k) y * P (z/k) y + Q (z%k) y * Q (z/k) y

noncomputable def minusGram (k : V) (P Q : V → V → V) (z y : V) :=
  P (z%k) y * Q (z/k) y + Q (z%k) y * P (z/k) y

noncomputable def vectorSum (k : V) (P : V → V → V) (y : V) := total k (fun i => P i y)

theorem gram_graphs (dp : Graph₂ P) (dq : Graph₂ Q) (k : V) :
    Graph₂ (plusGram k P Q) ∧ Graph₂ (minusGram k P Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  unfold plusGram minusGram
  constructor <;> definability

lemma packed_product_column (df : Graph₁ f)
    (dg : Graph₁ g) (k : V) :
    Graph₁ (fun z => f (z%k)*g (z/k)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  definability

theorem gram_totals (l : Brief k) (dp : Graph₂ P)
    (dq : Graph₂ Q) (y : V) :
    total (k*k) (fun z => plusGram k P Q z y) = (vectorSum k P y)^2 + (vectorSum k Q y)^2 ∧
    total (k*k) (fun z => minusGram k P Q z y) = 2*vectorSum k P y*vectorSum k Q y := by
  have f := matrix_row (matrix_flip dp) y
  have g := matrix_row (matrix_flip dq) y
  unfold plusGram minusGram vectorSum
  constructor
  · rw [(l.mul l).plus (packed_product_column f f k) (packed_product_column g g k),
      l.product l f f,l.product l g g,sq,sq]
  · rw [(l.mul l).plus (packed_product_column f g k) (packed_product_column g f k),
      l.product l f g,l.product l g f,two_mul,add_mul,mul_comm (total k (fun i => Q i y))]

end SignedProduct

section OrthogonalError

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {P Q : V → V → V} {U T : V → V → V → V}

def FlipSeparated (n N k : V) (P Q : V → V → V) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j → CancelAxis n N (P i) (Q i) (P j) (Q j)

theorem CancelAxis.scale {u v : V → V} (h : CancelAxis n N f g u v) (a : V) :
    CancelAxis n N (fun y => a*f y) (fun y => a*g y) u v := by
  obtain ⟨i,hi,e⟩ := h
  refine ⟨i,hi,?_⟩
  rcases e with ⟨o,w⟩ | ⟨o,w⟩
  · exact .inl ⟨fun y hy z hz x => ⟨congrArg (a*·) (o y hy z hz x).1,
      congrArg (a*·) (o y hy z hz x).2⟩,w⟩
  · exact .inr ⟨o,fun y hy z hz x => ⟨congrArg (a*·) (w y hy z hz x).1,
      congrArg (a*·) (w y hy z hz x).2⟩⟩

theorem orthogonal_error (hn : Exponential n N) (l : Brief k) (sep : FlipSeparated n N k P Q)
    (pos : GridFamily (plusGram k P Q) (k*k) n N b D W U)
    (neg : GridFamily (minusGram k P Q) (k*k) n N b D W T) :
    ¬ Apart (k*(k*(n*(b*D+b*D))))
      (total (k*k) (fun z => U z n 0) + total k (fun j => T (j+k*j) n 0))
      (total (k*k) (fun z => T z n 0) + total k (fun j => U (j+k*j) n 0)) := by
  apply l.diagonal_error (family_column pos.1 n 0) (family_column neg.1 n 0)
  intro i hi j hj ne
  obtain ⟨a,hr,_⟩ := pos.2 _ (pack_lt hi hj)
  obtain ⟨w,hs,_⟩ := neg.2 _ (pack_lt hi hj)
  apply ((sep i hi j hj ne).scale (W*D)).orthogonal hn _ _ hr hs
  · simpa only [plusGram,low_pack hi,high_pack hi,mul_add,mul_assoc] using a
  · simpa only [minusGram,low_pack hi,high_pack hi,mul_add,mul_assoc] using w

end OrthogonalError

section GridSumTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {P Q : V → V → V} {U T : V → V → V → V}

lemma tree_select {m : V} (h : GridFamily P m n N b D W U)
    (df : Graph₁ f) (sel : ∀ i < k, f i < m) :
    GridFamily (fun i y => P (f i) y) k n N b D W (fun i j y => U (f i) j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.1.1
  have := h.1.2
  have := df.1
  have := df.2
  exact ⟨by definability,fun i hi => h.2 _ (sel i hi)⟩

theorem grid_sum (l : Brief k) (dp : Graph₂ P)
    (h : GridFamily P k n N b D W U) :
    let r := fun j y => total k (fun i => U i j y)
    MeanTree n N (k*(b*D)) (fun y => W*D*vectorSum k P y) r ∧ SuffixOnly n N r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : Graph₁ (fun _ : V => b*D) := by definability
  have a := l.mean_sum (v := fun i y => W*D*P i y) h.1 de (fun i hi => (h.2 i hi).1)
  rw [(sum_constant k (b*D)).total_eq] at a
  refine ⟨⟨a.graph,?_,a.upper,a.lower⟩,?_⟩
  · intro y hy
    exact (a.leaf y hy).trans (l.times (matrix_row (matrix_flip dp) y) (W*D))
  · intro j hj y hy z hz e
    apply l.identify (family_column h.1 j z)
    exact fun i hi => ((h.2 i hi).2.1 j hj _ hy _ hz e).symm

noncomputable def diagonalSum (k : V) (P : V → V → V) (y : V) :=
  total k (fun j => P (j+k*j) y)

theorem grid_diag (l : Brief k) (dp : Graph₂ P)
    (h : GridFamily P (k*k) n N b D W U) :
    let r := fun j y => total k (fun i => U (i+k*i) j y)
    MeanTree n N (k*(b*D)) (fun y => W*D*diagonalSum k P y) r ∧ SuffixOnly n N r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have df : Graph₁ (fun i => i+k*i) := by definability
  have dq : Graph₂ (fun i y => P (i+k*i) y) := by definability
  exact grid_sum l dq (tree_select h df (fun i hi => pack_lt hi hi))

end GridSumTree

section OrthogonalSum

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {P Q : V → V → V} {U T : V → V → V → V}

lemma gram_bound (hp : ∀ i < k, ∀ y < N, P i y ≤ b)
    (hq : ∀ i < k, ∀ y < N, Q i y ≤ b) {z : V} (hz : z < k*k) (hy : y < N) :
    plusGram k P Q z y ≤ b*b+b*b ∧ minusGram k P Q z y ≤ b*b+b*b := by
  have pos : 0 < k := lt_of_not_ge (fun h => by
    rw [le_antisymm h (Arithmetic.zero_le k),zero_mul] at hz
    exact (Arithmetic.zero_le z).not_gt hz)
  have lo := mod_lt z pos
  have hi := div_lt_of_lt_mul hz
  exact ⟨add_le_add (times_le (hp _ lo _ hy) (hp _ hi _ hy))
    (times_le (hq _ lo _ hy) (hq _ hi _ hy)),
    add_le_add (times_le (hp _ lo _ hy) (hq _ hi _ hy))
    (times_le (hq _ lo _ hy) (hp _ hi _ hy))⟩

theorem orthogonal_sum (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b*b+b*b)) (room : (b*b+b*b)*(k*k) ≤ R)
    (dp : Graph₂ P) (dq : Graph₂ Q)
    (hp : ∀ i < k, ∀ y < N, P i y ≤ b) (hq : ∀ i < k, ∀ y < N, Q i y ≤ b)
    (sep : FlipSeparated n N k P Q) :
    let E := (b*b+b*b)*D
    ∃ r s t u,
      MeanTree n N (k*k*E) (fun y => W*D*((vectorSum k P y)^2+(vectorSum k Q y)^2)) r ∧
      MeanTree n N (k*k*E) (fun y => W*D*(2*vectorSum k P y*vectorSum k Q y)) s ∧
      MeanTree n N (k*E) (fun y => W*D*diagonalSum k (plusGram k P Q) y) t ∧
      MeanTree n N (k*E) (fun y => W*D*diagonalSum k (minusGram k P Q) y) u ∧
      SuffixOnly n N r ∧ SuffixOnly n N s ∧ SuffixOnly n N t ∧ SuffixOnly n N u ∧
      ¬ Apart (k*(k*(n*(E+E)))) (r n 0 + u n 0) (s n 0 + t n 0) := by
  obtain ⟨da,dc⟩ := gram_graphs dp dq k
  obtain ⟨U,hu⟩ := fam.grid lb room da (fun _ hz _ hy => (gram_bound hp hq hz hy).1)
  obtain ⟨T,ht⟩ := fam.grid lb room dc (fun _ hz _ hy => (gram_bound hp hq hz hy).2)
  obtain ⟨a,ar⟩ := grid_sum (l.mul l) da hu
  obtain ⟨c,cr⟩ := grid_sum (l.mul l) dc ht
  obtain ⟨e,er⟩ := grid_diag l da hu
  obtain ⟨g,gr⟩ := grid_diag l dc ht
  refine ⟨_,_,_,_,⟨a.graph,?_,a.upper,a.lower⟩,⟨c.graph,?_,c.upper,c.lower⟩,
    e,g,ar,cr,er,gr,orthogonal_error hn l sep hu ht⟩
  · intro y hy
    exact (a.leaf y hy).trans (congrArg (W*D*·) (gram_totals l dp dq y).1)
  · intro y hy
    exact (c.leaf y hy).trans (congrArg (W*D*·) (gram_totals l dp dq y).2)

end OrthogonalSum

section AxisFunction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i l u v : V} {F₀ F₁ G₀ G₁ : V → V}

def BitComplement (n N j y z : V) : Prop :=
  z < N ∧ ∀ i < n, digit i z = 1 ↔ ((digit i y = 1) ↔ i ≠ j)

theorem complement_exists (hn : Exponential n N) (j y : V) : ∃! z, BitComplement n N j y z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun i => (digit i y = 1) ↔ i ≠ j) := by definability
  exact bit_comprehension (P := fun i => (digit i y = 1) ↔ i ≠ j) hn

noncomputable def flipAt (hn : Exponential n N) (j y : V) := Classical.choose! (complement_exists hn j y)

lemma flipAt_spec (hn : Exponential n N) (j y : V) : BitComplement n N j y (flipAt hn j y) :=
  (Classical.choose!_eq_iff_right (complement_exists hn j y)).mp rfl

theorem flipAt_defined (hn : Exponential n N) : Graph₂ (flipAt hn) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel₃ (fun z j y => BitComplement n N j y z) := by
    unfold BitComplement
    definability
  exact ⟨⟨&N,fun v => (flipAt_spec hn (v 0) (v 1)).1.le⟩,
    d.of_iff (fun _ => Classical.choose!_eq_iff_right _)⟩

lemma flipAt_axis (hn : Exponential n N) (hj : j < n) (y : V) : AxisFlip n j y (flipAt hn j y) := by
  have e := (flipAt_spec hn j y).2
  constructor
  · intro i hi ne
    symm
    apply same_digit_by_one
    exact (e i hi).trans ⟨fun h => h.mpr ne,fun h => ⟨fun _ => ne,fun _ => h⟩⟩
  · intro eq
    have q := e j hj
    rw [eq] at q
    simp at q

lemma flipAt_mask (hn : Exponential n N) (hj : j < n) :
    ∃ a < N, ∀ y < N, flipAt hn j y = xorWord n N y a := by
  obtain ⟨a,ha,flip⟩ := axis_mask hn hj
  refine ⟨a,ha,?_⟩
  intro y hy
  apply word_ext hn (flipAt_spec hn _ _).1 (xor_bits hn hy a).1
  intro i hi
  have f := flipAt_axis hn hj y
  by_cases e : i = j
  · subst i; rw [flip_distinct f.2 (flip y hy).2]
  · rw [← f.1 i hi e,← (flip y hy).1 i hi e]

theorem SuffixOnly.reveal (h : SuffixOnly n N r) (hn : Exponential n N) (hj : j < n) :
    RevealAt n N j (r j) (fun y => r j (flipAt hn j y)) := by
  obtain ⟨a,_,eq⟩ := flipAt_mask hn hj
  have flip (y : V) (hy : y < N) : AxisFlip n j y (xorWord n N y a) := by
    rw [← eq y hy]
    exact flipAt_axis hn hj y
  intro y hy z hz prior
  dsimp only
  rw [eq y hy,eq z hz]
  exact suffix_difference hn hj h flip y hy z hz prior

end AxisFunction

section ShiftTotal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma tree_height_short (hn : Exponential n N) : Brief (n+1) := by
  apply brief_of_bound (X := 2*N) (d := 1)
  rw [pow_one,hn.succ.log_eq_of_exp]

lemma sum_endpoints (hn : Exponential n N) (df : Graph₁ f) :
    total n (fun j => f (j+1))+f 0 = total n f+f n := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have l := tree_height_short hn
  have h := l.mono (le_self_add : n ≤ n+1)
  have st := l.tot df
  have one (g : V → V) : Sums 1 g (g 0) := by
    have e := sum_single (f := g) zero_lt_one (fun i hi ne =>
      False.elim (ne (lt_one_iff_eq_zero.mp hi)))
    exact e
  have endpt := sum_append st (h.tot df) (one (fun i => f (n+i)))
  have shift : Graph₁ (fun j => f (j+1)) := by definability
  have t : Sums (1+n) f (total (n+1) f) := by rw [add_comm 1 n]; exact st
  have e := sum_append t (one f) ((h.tot shift).congr (g := fun j => f (1+j))
    (fun j _ => congrArg f (add_comm _ _)))
  rw [add_zero] at endpt
  rw [add_comm _ (f 0),← e,endpt]

lemma total_close (l : Brief n) (df : Graph₁ f)
    (dg : Graph₁ g) (point : ∀ i < n, ¬ Apart E (f i) (g i)) :
    ¬ Apart (n*E) (total n f) (total n g) := by
  have left := (l.tot df).mono ((l.tot dg).add (sum_constant n E))
    (fun i hi => le_of_not_gt fun e => point i hi (.inl e))
  have right := (l.tot dg).mono ((l.tot df).add (sum_constant n E))
    (fun i hi => le_of_not_gt fun e => point i hi (.inr e))
  exact fun bad => bad.elim left.not_gt right.not_gt

end ShiftTotal

section Telescope

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma telescope_cancel {p q t : V} (eq : t+a = p+b)
    (close : ¬ Apart E (2*t) (p+q)) : ¬ Apart E (p+2*b) (q+2*a) := by
  have l := le_of_not_gt fun h => close (.inl h)
  have w := le_of_not_gt fun h => close (.inr h)
  have left : p+2*b ≤ q+2*a+E := by
    apply (add_le_add_iff_left p).mp
    calc
      _ = 2*(p+b) := by grind
      _ = 2*t+2*a := by rw [← eq,mul_add]
      _ ≤ p+q+E+2*a := add_le_add_left l _
      _ = _ := by ac_rfl
  have right : q+2*a ≤ p+2*b+E := by
    apply (add_le_add_iff_left p).mp
    calc
      _ = p+q+2*a := by ac_rfl
      _ ≤ 2*t+E+2*a := add_le_add_left w _
      _ = 2*(t+a)+E := by grind
      _ = _ := by rw [eq]; grind
  exact fun bad => bad.elim left.not_gt right.not_gt

theorem telescope_rows (hn : Exponential n N)
    (df : Graph₁ f) (dg : Graph₁ g)
    (step : ∀ i < n, ¬ Apart E (2*f (i+1)) (f i+g i)) :
    ¬ Apart (n*E) (total n f+2*f n) (total n g+2*f 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  have l := (tree_height_short hn).mono (le_self_add : n ≤ n+1)
  have shift : Graph₁ (fun i => f (i+1)) := by definability
  have sum : Graph₁ (fun i => f i+g i) := by definability
  have c := total_close l (tree_scale_def shift 2) sum step
  rw [l.times shift,l.plus df dg] at c
  exact telescope_cancel (sum_endpoints hn df) c

lemma MeanTree.sibling (h : MeanTree n N E f r) (hn : Exponential n N)
    (hj : j < n) (hy : y < N) : ¬ Apart (2*E) (2*r (j+1) y)
      (r j y+r j (flipAt hn j y)) := by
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
      ¬ Apart (2*E) (2*r (j+1) y) (r j l + r j u) :=
    fun bad => bad.elim (h.upper _ hj _ hy _ hl _ hu lo hi).not_gt
      (h.lower _ hj _ hy _ hl _ hu lo hi).not_gt
  by_cases on : digit j y = 1
  · rw [add_comm (r j y)]
    simp only [on,ne_eq,not_true_eq_false] at same opp
    exact pair e.1 hy opp same
  · simp only [on,ne_eq,not_false_eq_true] at same opp
    exact pair hy e.1 same opp

theorem MeanTree.telescope (h : MeanTree n N E f r) (hr : SuffixOnly n N r)
    (hn : Exponential n N) (hy : y < N) :
    ¬ Apart (n*(2*E)) (total n (fun i => r i y)+2*r n 0)
      (total n (fun i => r i (flipAt hn i y))+2*f y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := (flipAt_defined hn).1
  have := (flipAt_defined hn).2
  rw [← hr.root hy hn.range_pos,← h.leaf y hy]
  exact telescope_rows hn (f := fun i => r i y) (g := fun i => r i (flipAt hn i y))
    (by definability) (by definability) (fun _ hi => h.sibling hn hi hy)

end Telescope

section Reveals

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

noncomputable def siblingValues (hn : Exponential n N) (r : V → V → V) (j y : V) :=
  r j (flipAt hn j y)

lemma sibling_graph (hn : Exponential n N) (dr : Graph₂ r) :
    Graph₂ (siblingValues hn r) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  have := (flipAt_defined hn).1
  have := (flipAt_defined hn).2
  unfold siblingValues
  definability

theorem reveal_separated (hn : Exponential n N) (hr : SuffixOnly n N r) :
    FlipSeparated n N n r (siblingValues hn r) := by
  intro i hi j hj ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨i,hi,.inl ⟨(hr.reveal hn hi).odd,(hr.reveal hn hj).even hj lt⟩⟩
  · exact ⟨j,hj,.inr ⟨(hr.reveal hn hj).odd,(hr.reveal hn hi).even hi gt⟩⟩

theorem reveal_energy (hn : Exponential n N) (fam : HasFamilies n N D W)
    (lb : Brief (b*b+b*b)) (room : (b*b+b*b)*(n*n) ≤ N)
    (h : MeanTree n N E f r) (hr : SuffixOnly n N r) (cap : ∀ i < n, ∀ y < N, r i y ≤ b) :
    let Q := siblingValues hn r
    let J := (b*b+b*b)*D
    (∀ y < N, ¬ Apart (n*(2*E)) (vectorSum n r y+2*r n 0) (vectorSum n Q y+2*f y)) ∧
    ∃ a s t u,
      MeanTree n N (n*n*J) (fun y => W*D*((vectorSum n r y)^2+(vectorSum n Q y)^2)) a ∧
      MeanTree n N (n*n*J) (fun y => W*D*(2*vectorSum n r y*vectorSum n Q y)) s ∧
      MeanTree n N (n*J) (fun y => W*D*diagonalSum n (plusGram n r Q) y) t ∧
      MeanTree n N (n*J) (fun y => W*D*diagonalSum n (minusGram n r Q) y) u ∧
      SuffixOnly n N a ∧ SuffixOnly n N s ∧ SuffixOnly n N t ∧ SuffixOnly n N u ∧
      ¬ Apart (n*(n*(n*(J+J)))) (a n 0 + u n 0) (s n 0 + t n 0) := by
  have l := (tree_height_short hn).mono (le_self_add : n ≤ n+1)
  exact ⟨fun _ hy => h.telescope hr hn hy,
    orthogonal_sum hn fam l lb room h.graph (sibling_graph hn h.graph) cap
      (fun i hi y _ => cap i hi _ (flipAt_spec hn i y).1) (reveal_separated hn hr)⟩

end Reveals

section ShiftIndex

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {l N D W b z i j : V} {r T : V → V → V}

noncomputable def lane (z : V) := z%2
noncomputable def across (z : V) := 1-lane z
noncomputable def distance (z : V) := 1+z/2%2
noncomputable def sourceIndex (z : V) := z/2/2
noncomputable def shiftLength (l : V) := 2*(2*(l-2))
noncomputable def sourceAxis (l z : V) := axis (2*l) (lane z) (sourceIndex z)

lemma lane_range (z : V) : lane z < 2 := mod_lt _ zero_lt_two
lemma across_range (z : V) : across z < 2 := (sub_le_self _ _).trans_lt one_lt_two
lemma lane_diff (z : V) : lane z ≠ across z := by
  have h := lane_range z
  rw [← one_add_one_eq_two,lt_succ_iff_le] at h
  rcases le_one_iff_eq_zero_or_one.mp h with e | e <;> simp [across,e]

lemma distance_range (z : V) : 0 < distance z ∧ distance z ≤ 2 := by
  have h : z/2%2 ≤ 1 := lt_succ_iff_le.mp ((mod_lt (z/2) zero_lt_two).trans_eq one_add_one_eq_two.symm)
  exact ⟨pos_iff_one_le.mpr le_self_add,(add_le_add_right h _).trans_eq one_add_one_eq_two⟩

lemma source_top (hl : 2 ≤ l) (hz : z < shiftLength l) :
    sourceIndex z + distance z < l := by
  have x : z/2 < 2*(l-2) := div_lt_of_lt_mul (by rw [mul_comm]; exact hz)
  have y : sourceIndex z < l-2 := div_lt_of_lt_mul (by rw [mul_comm]; exact x)
  exact (add_lt_add_of_lt_of_le y (distance_range z).2).trans_eq (sub_add_self_of_le hl)

lemma source_inside (hl : 2 ≤ l) (hz : z < shiftLength l) : sourceIndex z < l :=
  le_self_add.trans_lt (source_top hl hz)

lemma shift_index_inj (a : lane i = lane j) (b : sourceIndex i = sourceIndex j)
    (c : distance i = distance j) : i = j := by
  have e : i/2%2 = j/2%2 := add_left_cancel c
  have d : i/2 = j/2 := by
    calc
      _ = 2*(i/2/2)+i/2%2 := (div_add_mod _ _).symm
      _ = 2*(j/2/2)+j/2%2 := by unfold sourceIndex at b; rw [b,e]
      _ = _ := div_add_mod _ _
  calc
    _ = 2*(i/2)+i%2 := (div_add_mod _ _).symm
    _ = 2*(j/2)+j%2 := by unfold lane at a; rw [a,d]
    _ = _ := div_add_mod _ _

end ShiftIndex

section ShiftFamily

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {l N D W b z i j : V} {r T : V → V → V}

structure ShiftFamily (l N : V) (T : V → V → V) : Prop where
  graph : Graph₂ T
  shear : ∀ z, BlockShear (2*l) N (ShiftControl l (lane z) (across z) (distance z)) (T z)

def FamilyImage (l N z y x : V) : Prop :=
  ChangePrefix (2*l) N (ShiftControl l (lane z) (across z) (distance z)) (2*l) y x

lemma family_image (hn : Exponential (2*l) N) (z y : V) : ∃! x, FamilyImage l N z y x := by
  obtain ⟨T,_,run⟩ := prefix_map hn (M := ShiftControl l (lane z) (across z) (distance z)) inferInstance
  refine ⟨_,run (2*l) y,?_⟩
  intro x hx
  apply word_ext hn hx.1 (run _ _).1
  exact fun i hi => (hx.2 i hi).trans ((run _ _).2 i hi).symm

theorem shift_family (hn : Exponential (2*l) N) : ∃ T, ShiftFamily l N T := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let T := fun z y => Classical.choose! (family_image hn z y)
  have spec (z y x : V) : x = T z y ↔ FamilyImage l N z y x := Classical.choose!_eq_iff_right _
  have dg : Relativized.level.DefinableRel₃ (fun x z y => FamilyImage l N z y x) := by
    unfold FamilyImage ChangePrefix ShiftControl axis across distance lane
    definability
  exact ⟨T,⟨⟨⟨&N,fun v => ((spec (v 0) (v 1) _).mp rfl).1.le⟩,
    dg.of_iff (fun v => spec (v 1) (v 2) (v 0))⟩,fun z y _ => (spec z y _).mp rfl⟩⟩

noncomputable def moved (l : V) (T r : V → V → V) (z y : V) := r (sourceAxis l z) (T z y)

theorem ShiftFamily.moved_def (h : ShiftFamily l N T) (dr : Graph₂ r) :
    Graph₂ (moved l T r) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := dr.1
  have := dr.2
  unfold moved sourceAxis axis sourceIndex lane
  definability

end ShiftFamily

section ShiftEnergy

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {l N D W b z i j : V} {r T : V → V → V}

lemma ShiftFamily.separated (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (hr : SuffixOnly (2*l) N r) :
    FlipSeparated (2*l) N (shiftLength l) (moved l T r) (moved l T (siblingValues hn r)) := by
  intro i hi j hj ne
  exact shift_cancel (T := T i) (U := T j) (f := r (sourceAxis l i)) (f' := r (sourceAxis l j))
    (g := siblingValues hn r (sourceAxis l i)) (g' := siblingValues hn r (sourceAxis l j))
    (h.shear i) (h.shear j)
    (lane_range i) (across_range i) (lane_diff i) (distance_range i).1 (source_top hl hi)
    (lane_range j) (across_range j) (lane_diff j) (distance_range j).1 (source_top hl hj)
    (hr.reveal hn (axis_lt (lane_range i) (source_inside hl hi)))
    (hr.reveal hn (axis_lt (lane_range j) (source_inside hl hj)))
    (fun e => ne (shift_index_inj e.1 e.2.1 e.2.2))

theorem ShiftFamily.energy (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (hr : SuffixOnly (2*l) N r) (dr : Graph₂ r)
    (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ b)
    (fam : TestSupply (2*l) N R D W) (lb : Brief (b*b+b*b))
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R) :
    let k := shiftLength l
    let P := moved l T r
    let Q := moved l T (siblingValues hn r)
    let E := (b*b+b*b)*D
    ∃ a s t u,
      MeanTree (2*l) N (k*k*E) (fun y => W*D*((vectorSum k P y)^2+(vectorSum k Q y)^2)) a ∧
      MeanTree (2*l) N (k*k*E) (fun y => W*D*(2*vectorSum k P y*vectorSum k Q y)) s ∧
      MeanTree (2*l) N (k*E) (fun y => W*D*diagonalSum k (plusGram k P Q) y) t ∧
      MeanTree (2*l) N (k*E) (fun y => W*D*diagonalSum k (minusGram k P Q) y) u ∧
      SuffixOnly (2*l) N a ∧ SuffixOnly (2*l) N s ∧
      SuffixOnly (2*l) N t ∧ SuffixOnly (2*l) N u ∧
      ¬ Apart (k*(k*(2*l*(E+E)))) (a (2*l) 0 + u (2*l) 0) (s (2*l) 0 + t (2*l) 0) := by
  have height := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  have short : Brief (shiftLength l) := by
    have le : 2 ≤ 2*l := le_mul_of_one_le_right (Arithmetic.zero_le _) (one_lt_two.le.trans hl)
    exact (height.mono le).mul
      (height.mono (Arithmetic.mul_le_mul_left (sub_le_self l 2)))
  apply orthogonal_sum hn fam short lb room (h.moved_def dr)
    (h.moved_def (sibling_graph hn dr)) _ _ (h.separated hn hl hr)
  · exact fun i hi y hy => cap _ (axis_lt (lane_range i) (source_inside hl hi)) _
      (h.shear i y hy).1
  · exact fun i hi y _ => cap _ (axis_lt (lane_range i) (source_inside hl hi)) _
      (flipAt_spec hn _ _).1

end ShiftEnergy

/-! ## Moves -/

section ControlledGrid

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

theorem grid_chain (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b*(n+1) ≤ R)
    (stable : StableControls n N M) (dM : Relativized.level.DefinableRel M)
    (df : Graph₁ f) (small : ∀ y < N, f y ≤ b)
    {U : V → V} (act : BlockShear n N M U) :
    ∃ r s, MeanTree n N (b*D) (fun y => W*D*f y) r ∧
      MeanTree n N (b*D) (fun y => W*D*f (U y)) s ∧ SuffixOnly n N r ∧ SuffixOnly n N s ∧
      ¬ Apart (n*(n*(b*D+b*D))) (r n 0) (s n 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨T,dt,run⟩ := prefix_map hn dM
  have := dt.1
  have := dt.2
  have := df.1
  have := df.2
  have dp : Graph₂ (fun i y => f (T i y)) := by definability
  obtain ⟨u,h⟩ := fam.grid l room dp (fun i _ y _ => small _ (run i y).1)
  have e := controlled_mean hn stable run h.1 (f := fun z => W*D*f z)
    (fun t ht => ⟨(h.2 t (lt_succ_iff_le.mpr ht)).1,(h.2 t (lt_succ_iff_le.mpr ht)).2.1⟩)
  obtain ⟨a,hr,_⟩ := h.2 0 (lt_succ_iff_le.mpr (Arithmetic.zero_le n))
  obtain ⟨c,hs,_⟩ := h.2 n (lt_add_one n)
  refine ⟨u 0,u n,⟨a.graph,?_,a.upper,a.lower⟩,⟨c.graph,?_,c.upper,c.lower⟩,hr,hs,e⟩
  · intro y hy
    exact (a.leaf y hy).trans (congrArg (fun z => W*D*f z) ((run 0 y).start hn hy))
  · intro y hy
    have eq : T n y = U y := word_ext hn (run n y).1 (act y hy).1
      (fun i hi => ((run n y).2 i hi).trans ((act y hy).2 i hi).symm)
    exact (c.leaf y hy).trans (congrArg (fun z => W*D*f z) eq)

end ControlledGrid

section Compared

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

def Compared (n N E a : V) (f g : V → V) : Prop :=
  ∃ r s, MeanTree n N E f r ∧ MeanTree n N E g s ∧ SuffixOnly n N r ∧ SuffixOnly n N s ∧
    ¬ Apart a (r n 0) (s n 0)

lemma apart_add {x y u v : V} (h : ¬ Apart a x y) (k : ¬ Apart b u v) :
    ¬ Apart (a+b) (x+u) (y+v) := by
  have t := add_le_add (le_of_not_gt fun e => h (.inl e)) (le_of_not_gt fun e => k (.inl e))
  have w := add_le_add (le_of_not_gt fun e => h (.inr e)) (le_of_not_gt fun e => k (.inr e))
  have left : x+u ≤ y+v+(a+b) := t.trans_eq (by ac_rfl)
  have right : y+v ≤ x+u+(a+b) := w.trans_eq (by ac_rfl)
  exact fun bad => bad.elim left.not_gt right.not_gt

lemma SuffixOnly.add (h : SuffixOnly n N r) (k : SuffixOnly n N s) :
    SuffixOnly n N (fun j y => r j y+s j y) :=
  fun i hi y hy z hz e => congrArg₂ (·+·) (h i hi y hy z hz e) (k i hi y hy z hz e)

lemma Compared.add {p q : V → V} (h : Compared n N E a f g) (k : Compared n N F b p q) :
    Compared n N (E+F) (a+b) (fun y => f y+p y) (fun y => g y+q y) := by
  obtain ⟨_,_,u,v,i,j,e⟩ := h
  obtain ⟨_,_,w,t,l,r,d⟩ := k
  exact ⟨_,_,u.add w,v.add t,i.add l,j.add r,apart_add e d⟩

lemma Compared.congr {p q : V → V} (h : Compared n N E a f g)
    (left : ∀ y < N, f y = p y) (right : ∀ y < N, g y = q y) : Compared n N E a p q := by
  obtain ⟨r,s,u,v,i,j,e⟩ := h
  exact ⟨r,s,⟨u.graph,fun y hy => (u.leaf y hy).trans (left y hy),u.upper,u.lower⟩,
    ⟨v.graph,fun y hy => (v.leaf y hy).trans (right y hy),v.upper,v.lower⟩,i,j,e⟩

theorem Compared.bound (h : Compared n N E a f g) (hn : Exponential n N)
    (u : MeanTree n N F f r) (v : MeanTree n N F g s) :
    ¬ Apart (n*(F+E)+a+n*(E+F)) (r n 0) (s n 0) := by
  obtain ⟨_,_,x,y,_,_,e⟩ := h
  exact apart_join (apart_join (u.compare_exact x hn (fun _ _ => rfl)) e)
    (y.compare_exact v hn (fun _ _ => rfl))

end Compared

section PackFour

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

lemma two_total (l : Brief (2 : V)) (df : Graph₁ f) :
    total 2 f = f 0 + f 1 := by
  obtain ⟨u,h,e⟩ := l.tot df
  have t := h.next 0 zero_lt_two
  rw [zero_add,h.zero,zero_add] at t
  have s := h.next 1 one_lt_two
  rw [one_add_one_eq_two,t] at s
  exact e.symm.trans s

noncomputable def shearCode (b j : V) := b+2*j
noncomputable def shiftCode (b j i : V) := b+2*(j+2*i)

lemma low_lane (hb : b < 2) (j i : V) : lane (shiftCode b j i) = b := low_pack hb _
lemma low_source (hb : b < 2) (hj : j < 2) (i : V) : sourceIndex (shiftCode b j i) = i := by
  rw [sourceIndex,shiftCode,high_pack hb,high_pack hj]
lemma low_distance (hb : b < 2) (hj : j < 2) (i : V) :
    distance (shiftCode b j i) = 1+j := by
  rw [distance,shiftCode,high_pack hb,low_pack hj]

lemma two_columns (s : Brief (2 : V)) (dp : Graph₂ r) (k : V)
    (l : Brief k) :
    total k (fun i => total 2 (r i)) =
    total k (fun i => r i 0) + total k (fun i => r i 1) := by
  rw [l.swap s dp]
  exact two_total s (l.family (matrix_flip dp))

theorem four_groups (s : Brief (2 : V)) (h : Brief (l-2)) (df : Graph₁ f) :
    total (shiftLength l) f =
      (total (l-2) (fun i => f (shiftCode 0 0 i)) + total (l-2) (fun i => f (shiftCode 0 1 i))) +
      (total (l-2) (fun i => f (shiftCode 1 0 i)) + total (l-2) (fun i => f (shiftCode 1 1 i))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have dr (m : V) : Graph₁ (fun x => f (m+2*x)) := by definability
  have dm : Graph₂ (fun i j => f (j+2*i)) := by definability
  have line (m : V) : total (2*(l-2)) (fun x => f (m+2*x)) =
      total (l-2) (fun i => f (shiftCode m 0 i)) + total (l-2) (fun i => f (shiftCode m 1 i)) := by
    have d : Graph₂ (fun i j => f (m+2*(j+2*i))) := by definability
    rw [s.pack h (dr m)]
    exact two_columns s d _ h
  unfold shiftLength
  rw [s.pack (s.mul h) df,two_columns s dm _ (s.mul h),line 0,line 1]

end PackFour

section LaneSums

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

noncomputable def laneSum (l : V) (r : V → V → V) (b y : V) :=
  total (l-2) (fun i => r (axis (2*l) b i) y)

noncomputable def interior (l : V) (r : V → V → V) (y : V) :=
  laneSum l r 0 y+laneSum l r 1 y

theorem lane_defined (h : Brief (l-2)) (dr : Graph₂ r) (b : V) :
    Graph₁ (laneSum l r b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  exact h.family (q := fun y i => r (axis (2*l) b i) y) (by unfold axis; definability)

theorem lane_bound (h : Brief (l-2)) (dr : Graph₂ r) (hb : b < 2)
    (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ a) (hy : y < N) : laneSum l r b y ≤ (l-2)*a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  have d : Graph₁ (fun i => r (axis (2*l) b i) y) := by unfold axis; definability
  exact (h.tot d).bound (fun i hi => cap _ (axis_lt hb (hi.trans_le (sub_le_self _ _))) y hy)

lemma ShiftFamily.at_code (h : ShiftFamily l N T) (hb : b < 2) (hj : j < 2) (i : V) :
    BlockShear (2*l) N (ShiftControl l b (1-b) (1+j)) (T (shiftCode b j i)) := by
  have e := h.shear (shiftCode b j i)
  rwa [across,low_lane hb,low_distance hb hj] at e

lemma ShiftFamily.at_move (h : ShiftFamily l N T) (hb : b < 2) (hj : j < 2) :
    BlockShear (2*l) N (ShiftControl l b (1-b) (1+j)) (T (shearCode b j)) := by
  simpa only [shiftCode,mul_zero,add_zero,shearCode] using h.at_code hb hj 0

lemma ShiftFamily.same_move (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hb : b < 2) (hj : j < 2) (i : V) (hy : y < N) :
    T (shiftCode b j i) y = T (shearCode b j) y := by
  have e := h.at_code hb hj i _ hy
  have m := h.at_move hb hj _ hy
  exact word_ext hn e.1 m.1 (fun t ht => (e.2 t ht).trans (m.2 t ht).symm)

theorem ShiftFamily.group_sum (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hb : b < 2) (hj : j < 2) (hy : y < N) (r : V → V → V) :
    total (l-2) (fun i => moved l T r (shiftCode b j i) y) =
      laneSum l r b (T (shearCode b j) y) := by
  apply congrArg (total (l-2))
  funext i
  rw [moved,sourceAxis,low_lane hb,low_source hb hj,h.same_move hn hb hj i hy]

end LaneSums

section MovedTotal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

lemma interior_size (hn : Exponential (2*l) N) (hl : 2 ≤ l) :
    Brief (2 : V) ∧ Brief (l-2) := by
  have x := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  have s : Brief l := x.mono (by rw [two_mul]; exact le_self_add)
  exact ⟨s.mono hl,s.mono (sub_le_self _ _)⟩

theorem ShiftFamily.moved_total (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (hy : y < N) (dr : Graph₂ r) :
    vectorSum (shiftLength l) (moved l T r) y =
      (laneSum l r 0 (T (shearCode 0 0) y)+laneSum l r 0 (T (shearCode 0 1) y)) +
      (laneSum l r 1 (T (shearCode 1 0) y)+laneSum l r 1 (T (shearCode 1 1) y)) := by
  obtain ⟨s,t⟩ := interior_size hn hl
  have e := four_groups s t (matrix_row (matrix_flip (h.moved_def dr)) y)
  exact e.trans (congrArg₂ (·+·)
    (congrArg₂ (·+·) (h.group_sum hn zero_lt_two zero_lt_two hy r)
      (h.group_sum hn zero_lt_two one_lt_two hy r))
    (congrArg₂ (·+·) (h.group_sum hn one_lt_two zero_lt_two hy r)
      (h.group_sum hn one_lt_two one_lt_two hy r)))

theorem ShiftFamily.total_compare (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (dr : Graph₂ r) (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ a)
    (short : Brief ((l-2)*a)) (room : (l-2)*a*(2*l+1) ≤ R) :
    let E := (l-2)*a*D
    Compared (2*l) N (4*E) (4*(2*l*(2*l*(E+E))))
      (fun y => W*D*(2*interior l r y)) (fun y => W*D*vectorSum (shiftLength l) (moved l T r) y) := by
  have t := (interior_size hn hl).2
  let E := (l-2)*a*D
  have one (b j : V) (hb : b < 2) (hj : j < 2) :
      Compared (2*l) N E (2*l*(2*l*(E+E))) (fun y => W*D*laneSum l r b y)
        (fun y => W*D*laneSum l r b (T (shearCode b j) y)) := by
    have hc : 1-b < 2 := (sub_le_self _ _).trans_lt one_lt_two
    have ne : b ≠ 1-b := by
      rw [← one_add_one_eq_two,lt_succ_iff_le] at hb
      rcases le_one_iff_eq_zero_or_one.mp hb with e | e <;> simp [e]
    exact grid_chain fam hn short room (shift_block hb hc ne l (1+j) N).stable inferInstance
      (lane_defined t dr b) (fun _ hy => lane_bound t dr hb cap hy) (h.at_move hb hj)
  have e := ((one 0 0 zero_lt_two zero_lt_two).add (one 0 1 zero_lt_two one_lt_two)).add
    ((one 1 0 one_lt_two zero_lt_two).add (one 1 1 one_lt_two one_lt_two))
  have four (x : V) : 4*x = x+x+(x+x) := by grind
  change Compared _ _ (4*E) _ _ _
  rw [four E,four (2*l*(2*l*(E+E)))]
  apply e.congr
  · intro y _
    unfold interior
    grind
  · intro y hy
    rw [h.moved_total hn hl hy dr]
    simp only [mul_add]

end MovedTotal

section ShiftDiagonal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

variable {P Q : V → V → V}

noncomputable def plusSq (P Q : V → V → V) (i y : V) := P i y*P i y + Q i y*Q i y
noncomputable def minusSq (P Q : V → V → V) (i y : V) := P i y*Q i y + Q i y*P i y

lemma square_graphs (dp : Graph₂ P) (dq : Graph₂ Q) :
    Graph₂ (plusSq P Q) ∧ Graph₂ (minusSq P Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  unfold plusSq minusSq
  constructor <;> definability

lemma shifted_diagonal (h : ShiftFamily l N T) (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (dp : Graph₂ P) (dq : Graph₂ Q) (y : V) :
    let k := shiftLength l
    diagonalSum k (plusGram k (moved l T P) (moved l T Q)) y =
      vectorSum k (moved l T (plusSq P Q)) y ∧
    diagonalSum k (minusGram k (moved l T P) (moved l T Q)) y =
      vectorSum k (moved l T (minusSq P Q)) y := by
  obtain ⟨s,t⟩ := interior_size hn hl
  have lk : Brief (shiftLength l) := s.mul (s.mul t)
  obtain ⟨da,dc⟩ := square_graphs dp dq
  constructor
  · apply lk.identify (matrix_row (matrix_flip (h.moved_def da)) y)
    intro i hi
    rw [plusGram,low_pack hi,high_pack hi]
    rfl
  · apply lk.identify (matrix_row (matrix_flip (h.moved_def dc)) y)
    intro i hi
    rw [minusGram,low_pack hi,high_pack hi]
    rfl

theorem ShiftFamily.diagonal_compare (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (dp : Graph₂ P) (dq : Graph₂ Q)
    (hp : ∀ i < 2*l, ∀ y < N, P i y ≤ b) (hq : ∀ i < 2*l, ∀ y < N, Q i y ≤ b)
    (short : Brief ((l-2)*(b*b+b*b))) (room : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let E := (l-2)*(b*b+b*b)*D
    let k := shiftLength l
    let cost := 4*(2*l*(2*l*(E+E)))
    Compared (2*l) N (4*E) cost (fun y => W*D*(2*interior l (plusSq P Q) y))
      (fun y => W*D*diagonalSum k (plusGram k (moved l T P) (moved l T Q)) y) ∧
    Compared (2*l) N (4*E) cost (fun y => W*D*(2*interior l (minusSq P Q) y))
      (fun y => W*D*diagonalSum k (minusGram k (moved l T P) (moved l T Q)) y) := by
  obtain ⟨da,dc⟩ := square_graphs dp dq
  have a := h.total_compare hn hl fam da (fun i hi y hy =>
    add_le_add (times_le (hp i hi y hy) (hp i hi y hy))
      (times_le (hq i hi y hy) (hq i hi y hy))) short room
  have c := h.total_compare hn hl fam dc (fun i hi y hy =>
    add_le_add (times_le (hp i hi y hy) (hq i hi y hy))
      (times_le (hq i hi y hy) (hp i hi y hy))) short room
  exact ⟨a.congr (fun _ _ => rfl) (fun y _ => congrArg (W*D*·)
      (shifted_diagonal h hn hl dp dq y).1.symm),
    c.congr (fun _ _ => rfl) (fun y _ => congrArg (W*D*·)
      (shifted_diagonal h hn hl dp dq y).2.symm)⟩

end ShiftDiagonal

section InteriorEnergy

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme] in
lemma apart_reverse {a x y : V} (h : ¬ Apart a x y) : ¬ Apart a y x :=
  fun e => h (Or.symm e)

lemma apart_pad {a x y : V} (z : V) (h : ¬ Apart a x y) : ¬ Apart a (z+x) (z+y) := by
  have t : ¬ Apart (0 : V) z z := by simp [Apart]
  simpa only [zero_add] using apart_add t h

theorem ShiftFamily.interior_energy (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (hr : SuffixOnly (2*l) N r) (dr : Graph₂ r)
    (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ b)
    (fam : TestSupply (2*l) N R D W) (lb : Brief (b*b+b*b))
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let k := shiftLength l
    let q := siblingValues hn r
    let P := moved l T r
    let Q := moved l T q
    let E := (b*b+b*b)*D
    let J := (l-2)*(b*b+b*b)*D
    let cost := 4*(2*l*(2*l*(J+J))) + 2*l*(4*J+k*E)
    ∃ a s t u,
      MeanTree (2*l) N (k*k*E) (fun y => W*D*((vectorSum k P y)^2+(vectorSum k Q y)^2)) a ∧
      MeanTree (2*l) N (k*k*E) (fun y => W*D*(2*vectorSum k P y*vectorSum k Q y)) s ∧
      MeanTree (2*l) N (4*J) (fun y => W*D*(2*interior l (plusSq r q) y)) t ∧
      MeanTree (2*l) N (4*J) (fun y => W*D*(2*interior l (minusSq r q) y)) u ∧
      SuffixOnly (2*l) N a ∧ SuffixOnly (2*l) N s ∧
      SuffixOnly (2*l) N t ∧ SuffixOnly (2*l) N u ∧
      ¬ Apart (cost+k*(k*(2*l*(E+E)))+cost)
        (a (2*l) 0 + u (2*l) 0) (s (2*l) 0 + t (2*l) 0) := by
  obtain ⟨a,s,t,u,ha,hs,ht,hu,sa,ss,_,_,eq⟩ := h.energy hn hl hr dr cap fam lb room
  obtain ⟨⟨t',_,ht',vt,st',_,et⟩,⟨u',_,hu',vu,su',_,eu⟩⟩ :=
    h.diagonal_compare hn hl fam dr (sibling_graph hn dr) cap
      (fun i hi y _ => cap i hi _ (flipAt_spec hn i y).1) ((interior_size hn hl).2.mul lb) space
  have left := apart_join eu (vu.compare_exact hu hn (fun _ _ => rfl))
  have right := apart_join et (vt.compare_exact ht hn (fun _ _ => rfl))
  exact ⟨a,s,t',u',ha,hs,ht',hu',sa,ss,st',su',
    apart_join (apart_join (apart_pad _ left) eq) (apart_pad _ (apart_reverse right))⟩

end InteriorEnergy

section VectorEnergy

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {P Q : V → V → V} {U T : V → V → V → V}

noncomputable def posNorm (u v : V) := u^2+v^2
noncomputable def negNorm (u v : V) := 2*u*v

def NormIdentity (n N E c w : V) (p q d e : V → V) : Prop :=
  Compared n N E c (fun y => w*(posNorm (p y) (q y)+e y))
    (fun y => w*(negNorm (p y) (q y)+d y))

theorem vector_energy (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b*b+b*b)) (room : (b*b+b*b)*(k*k) ≤ R)
    (dp : Graph₂ P) (dq : Graph₂ Q)
    (hp : ∀ i < k, ∀ y < N, P i y ≤ b) (hq : ∀ i < k, ∀ y < N, Q i y ≤ b)
    (sep : FlipSeparated n N k P Q) :
    let E := (b*b+b*b)*D
    NormIdentity n N (k*k*E+k*E) (k*(k*(n*(E+E)))) (W*D) (vectorSum k P) (vectorSum k Q)
      (vectorSum k (plusSq P Q)) (vectorSum k (minusSq P Q)) := by
  obtain ⟨_,_,_,_,ha,hs,ht,hu,sa,ss,st,su,eq⟩ := orthogonal_sum hn fam l lb room dp dq hp hq sep
  obtain ⟨dp',dq'⟩ := square_graphs dp dq
  have t : ∀ y, diagonalSum k (plusGram k P Q) y = vectorSum k (plusSq P Q) y := by
    intro y
    apply l.identify (matrix_row (matrix_flip dp') y)
    intro i hi
    rw [plusGram,low_pack hi,high_pack hi]
    rfl
  have u : ∀ y, diagonalSum k (minusGram k P Q) y = vectorSum k (minusSq P Q) y := by
    intro y
    apply l.identify (matrix_row (matrix_flip dq') y)
    intro i hi
    rw [minusGram,low_pack hi,high_pack hi]
    rfl
  exact Compared.congr ⟨_,_,ha.add hu,hs.add ht,sa.add su,ss.add st,eq⟩
    (fun y _ => by rw [u,mul_add (W*D) (posNorm _ _)]; rfl)
    (fun y _ => by rw [t,mul_add (W*D) (negNorm _ _)]; rfl)

theorem subfamily_energy (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b*b+b*b)) (room : (b*b+b*b)*(k*k) ≤ R)
    (dr : Graph₂ r) (hr : SuffixOnly n N r)
    (cap : ∀ i < n, ∀ y < N, r i y ≤ b)
    (df : Graph₁ f) (into : ∀ i < k, f i < n)
    (inj : ∀ i < k, ∀ j < k, f i = f j → i = j) :
    let E := (b*b+b*b)*D
    let q := siblingValues hn r
    let sum := fun (R : V → V → V) => vectorSum k (fun i => R (f i))
    NormIdentity n N (k*k*E+k*E) (k*(k*(n*(E+E)))) (W*D) (sum r) (sum q)
      (sum (plusSq r q)) (sum (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have idx (R : V → V → V) (d : Graph₂ R) :
      Graph₂ (fun i y => R (f i) y) := by
    have := d.1
    have := d.2
    definability
  exact vector_energy hn fam l lb room (idx r dr) (idx _ (sibling_graph hn dr))
    (fun i hi => cap _ (into i hi))
    (fun i hi y _ => cap _ (into i hi) _ (flipAt_spec hn _ y).1)
    (fun i hi j hj ne => reveal_separated hn hr _ (into i hi) _ (into j hj)
      (fun e => ne (inj i hi j hj e)))

end VectorEnergy

section ReverseInterior

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

variable {m n k : V}

lemma reversed_in (hi : i < k) : k-(i+1) < k := by
  apply succ_le_iff_lt.mp
  exact le_trans (add_le_add_right le_add_self _) (sub_add_self_of_le (succ_le_iff_lt.mpr hi)).le

lemma reversed_inj (hi : i < k) (hj : j < k) (e : k-(i+1) = k-(j+1)) : i = j := by
  have t := sub_add_self_of_le (succ_le_iff_lt.mpr hi)
  rw [e] at t
  exact add_right_cancel (add_left_cancel (t.trans (sub_add_self_of_le (succ_le_iff_lt.mpr hj)).symm))

lemma Brief.reverse_append (h : Brief n) (eq : m+k = n) (df : Graph₁ f) :
    total n f = total m f + total k (fun i => f (n-(i+1))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have lm : m ≤ n := le_self_add.trans_eq eq
  have lk : k ≤ n := le_add_self.trans_eq eq
  have s := h.mono lk
  have d : Graph₁ (fun i => f (m+i)) := by definability
  have u : Sums (m+k) f (total n f) := eq.symm ▸ h.tot df
  rw [sum_append u ((h.mono lm).tot df) (s.tot d)]
  apply congrArg (total m f + ·)
  apply s.reindex s (G := fun i j => i+(j+1) = k) (by definability) d
  · intro i hi
    refine ⟨_,⟨reversed_in hi,?_⟩,?_⟩
    · exact (show i + (k-(i+1)+1) = k-(i+1)+(i+1) by ac_rfl).trans
        (sub_add_self_of_le (succ_le_iff_lt.mpr hi))
    · intro j hj
      apply add_right_cancel (b := i+1)
      exact (show j+(i+1) = i+(j+1) by ac_rfl).trans
        (hj.2.trans (sub_add_self_of_le (succ_le_iff_lt.mpr hi)).symm)
  · intro j hj
    have e := sub_add_self_of_le (succ_le_iff_lt.mpr hj)
    exact ⟨_,⟨reversed_in hj,e⟩,fun i hi => add_right_cancel (hi.2.trans e.symm)⟩
  · intro i _ j hj e
    apply congrArg f
    apply add_right_cancel (b := j+1)
    rw [add_assoc,e,eq,sub_add_self_of_le (succ_le_iff_lt.mpr (hj.trans_le lk))]

lemma interior_partition (hl : 2 ≤ l) : 4+2*(l-2) = 2*l := by
  rw [show (4 : V) = 2*2 by grind,← mul_add,add_comm 2 (l-2),sub_add_self_of_le hl]

lemma interior_order (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (dr : Graph₂ r) (y : V) :
    vectorSum (2*(l-2)) (fun i => r (2*l-(i+1))) y = interior l r y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  obtain ⟨s,t⟩ := interior_size hn hl
  have d : Graph₁ (fun i => r (2*l-(i+1)) y) := by definability
  have g : Graph₂ (fun i j => r (2*l-(j+2*i+1)) y) := by definability
  exact (s.pack t d).trans (two_columns s g _ t)

theorem split_reveals (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (dr : Graph₂ r) (y : V) :
    vectorSum (2*l) r y = vectorSum 4 r y + interior l r y := by
  rw [← interior_order hn hl dr y]
  exact ((tree_height_short hn).mono le_self_add).reverse_append (interior_partition hl)
    (matrix_row (matrix_flip dr) y)

end ReverseInterior

section RevealFrame

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

variable {k n : V}

noncomputable def squareLoss (k E : V) := k*k*E+k*E
noncomputable def crossLoss (n k E : V) := k*(k*(n*(E+E)))

structure RevealFrame (n N R D W b : V) (r : V → V → V) : Prop where
  power : Exponential n N
  family : TestSupply n N R D W
  small : Brief (b*b+b*b)
  room : (b*b+b*b)*(n*n) ≤ R
  graph : Graph₂ r
  suffix : SuffixOnly n N r
  bound : ∀ i < n, ∀ y < N, r i y ≤ b

lemma RevealFrame.subset (h : RevealFrame n N R D W b r) (hk : k ≤ n)
    (df : Graph₁ f) (into : ∀ i < k, f i < n)
    (inj : ∀ i < k, ∀ j < k, f i = f j → i = j) :
    let E := (b*b+b*b)*D
    let q := siblingValues h.power r
    let sum := fun (R : V → V → V) => vectorSum k (fun i => R (f i))
    NormIdentity n N (squareLoss k E) (crossLoss n k E) (W*D) (sum r) (sum q)
      (sum (plusSq r q)) (sum (minusSq r q)) :=
  subfamily_energy h.power h.family
    ((tree_height_short h.power).mono (hk.trans le_self_add)) h.small
    ((Arithmetic.mul_le_mul_left (times_le hk hk)).trans h.room) h.graph h.suffix h.bound df into inj

theorem RevealFrame.initial (h : RevealFrame n N R D W b r) (hk : k ≤ n) :
    let E := (b*b+b*b)*D
    let q := siblingValues h.power r
    NormIdentity n N (squareLoss k E) (crossLoss n k E) (W*D) (vectorSum k r) (vectorSum k q)
      (vectorSum k (plusSq r q)) (vectorSum k (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  exact h.subset hk (f := fun i => i) (by definability) (fun _ hi => hi.trans_le hk)
    (fun _ _ _ _ e => e)

theorem RevealFrame.lane_norm (h : RevealFrame (2*l) N R D W b r) (ha : a < 2) :
    let E := (b*b+b*b)*D
    let q := siblingValues h.power r
    let sum := fun (R : V → V → V) => laneSum l R a
    NormIdentity (2*l) N (squareLoss (l-2) E) (crossLoss (2*l) (l-2) E) (W*D)
      (sum r) (sum q) (sum (plusSq r q)) (sum (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have lt : l-2 ≤ l := sub_le_self _ _
  have small : l-2 ≤ 2*l := by rw [two_mul]; exact lt.trans le_self_add
  exact h.subset small (f := axis (2*l) a) (by unfold axis; definability)
    (fun _ hi => axis_lt ha (hi.trans_le lt))
    (fun _ hi _ hj e => (axis_inj ha ha (hi.trans_le lt) (hj.trans_le lt) e).2)

theorem RevealFrame.interior_norm (h : RevealFrame (2*l) N R D W b r) (hl : 2 ≤ l) :
    let E := (b*b+b*b)*D
    let k := 2*(l-2)
    let q := siblingValues h.power r
    NormIdentity (2*l) N (squareLoss k E) (crossLoss (2*l) k E) (W*D)
      (interior l r) (interior l q) (interior l (plusSq r q)) (interior l (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hk : 2*(l-2) ≤ 2*l := Arithmetic.mul_le_mul_left (sub_le_self _ _)
  have e := h.subset hk (f := fun i => 2*l-(i+1)) (by definability)
    (fun _ hi => reversed_in (hi.trans_le hk))
    (fun _ hi _ hj => reversed_inj (hi.trans_le hk) (hj.trans_le hk))
  have g := sibling_graph h.power h.graph
  obtain ⟨p,q⟩ := square_graphs h.graph g
  apply Compared.congr e
  · intro y _
    dsimp only
    rw [interior_order h.power hl h.graph,interior_order h.power hl g,interior_order h.power hl q]
  · intro y _
    dsimp only
    rw [interior_order h.power hl h.graph,interior_order h.power hl g,interior_order h.power hl p]

end RevealFrame

section MeanLE

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

def MeanLE (n N w c : V) (p q : V → V) : Prop :=
  ∃ E a f g r s, MeanTree n N E f r ∧ MeanTree n N E g s ∧
    (∀ y < N, w*p y + g y ≤ w*q y + f y) ∧ r n 0 ≤ s n 0 + a ∧ c = a + n*(E+E)

noncomputable def fee (n E a : V) := a+n*(E+E)

theorem Compared.mean_le (d : Compared n N E a (fun y => w*p y) (fun y => w*q y)) :
    MeanLE n N w (fee n E a) p q := by
  obtain ⟨_,_,u,v,_,_,e⟩ := d
  exact ⟨_,_,_,_,_,_,u,v,fun y _ => (add_comm _ _).le,le_of_not_gt fun h => e (.inl h),rfl⟩

lemma Compared.reverse (d : Compared n N E a f g) : Compared n N E a g f := by
  obtain ⟨_,_,u,v,l,r,e⟩ := d
  exact ⟨_,_,v,u,r,l,apart_reverse e⟩

lemma MeanLE.add (d : MeanLE n N w a p q) (e : MeanLE n N w b h k) :
    MeanLE n N w (a+b) (fun y => p y+h y) (fun y => q y+k y) := by
  obtain ⟨_,c,_,_,_,_,u,v,l,r,rfl⟩ := d
  obtain ⟨_,c',_,_,_,_,u',v',l',r',rfl⟩ := e
  refine ⟨_,c+c',_,_,_,_,u.add u',v.add v',?_,?_,?_⟩
  · intro y hy
    simp only [mul_add]
    exact le_of_eq_of_le (by ac_rfl) ((add_le_add (l y hy) (l' y hy)).trans_eq (by ac_rfl))
  · exact (add_le_add r r').trans_eq (by ac_rfl)
  · grind

lemma MeanLE.scale (d : MeanLE n N w a p q) (t : V) :
    MeanLE n N w (t*a) (fun y => t*p y) (fun y => t*q y) := by
  obtain ⟨_,c,_,_,_,_,u,v,l,r,rfl⟩ := d
  refine ⟨_,t*c,_,_,_,_,u.scale t,v.scale t,?_,?_,?_⟩
  · intro y hy
    rw [mul_left_comm w t,mul_left_comm w t,← mul_add,← mul_add]
    exact Arithmetic.mul_le_mul_left (l y hy)
  · rw [← mul_add]
    exact Arithmetic.mul_le_mul_left r
  · grind

theorem MeanLE.weaken (d : MeanLE n N w a p q)
    (e : ∀ y < N, h y + q y ≤ k y + p y) : MeanLE n N w a h k := by
  obtain ⟨_,_,f,g,_,_,u,v,l,r,t⟩ := d
  refine ⟨_,_,_,_,_,_,u,v,?_,r,t⟩
  intro y hy
  apply (add_le_add_iff_left (w*q y)).mp
  calc
    _ = w*(h y+q y)+g y := by rw [mul_add]; ac_rfl
    _ ≤ w*(k y+p y)+g y := add_le_add_left (Arithmetic.mul_le_mul_left (e y hy)) _
    _ = w*k y+(w*p y+g y) := by rw [mul_add,add_assoc]
    _ ≤ w*k y+(w*q y+f y) := add_le_add_right (l y hy) _
    _ = _ := by ac_rfl

theorem MeanLE.bound (d : MeanLE n N w a p q) (hn : Exponential n N)
    (u : MeanTree n N E (fun y => w*p y) r) (v : MeanTree n N F (fun y => w*q y) s) :
    r n 0 ≤ s n 0 + (a+n*(E+F)) := by
  obtain ⟨G,c,_,_,t,z,ut,vz,l,o,rfl⟩ := d
  have comp := (u.add vz).compare (v.add ut) hn
    (a := 0) (fun y hy => by rw [add_zero]; exact l y hy) le_rfl _ hn.range_pos
  apply (add_le_add_iff_left (z n 0)).mp
  calc
    _ = r n 0+z n 0 := add_comm _ _
    _ ≤ _ := comp
    _ ≤ s n 0+(z n 0+c)+(0+n*((E+G)+(F+G))) :=
      add_le_add_left (add_le_add_right o _) _
    _ = _ := by grind

end MeanLE

section GapSquares

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

noncomputable def posDot (x c u v : V) := x*u+c*v
noncomputable def negDot (x c u v : V) := x*v+c*u
noncomputable def payP (x c u v : V) := 8*posDot x c u v + negNorm u v
noncomputable def payN (x c u v : V) := 8*negDot x c u v + posNorm u v

lemma square_transfer {l h : V} (u v : V) (eq : l+posNorm u v = h+negNorm u v) : l ≤ h := by
  apply (add_le_add_iff_right (negNorm u v)).mp
  exact (add_le_add_right (two_mul_le_add_sq u v) _).trans_eq eq

lemma shear_square (x c t u v : V) :
    payP t c u v + (8*negDot x c u v + 16*negNorm x t) ≤
    payN t c u v + (8*posDot x c u v + 16*posNorm x t) := by
  apply square_transfer (4*x+u) (4*t+v)
  unfold payP payN posDot negDot posNorm negNorm
  grind

lemma flip_square (x c t u v : V) :
    16*posDot x c u v + 8*negNorm u v + 2*negNorm x t +
      (8*negDot x c u v + 8*posDot t c v u) ≤
    16*negDot x c u v + 8*posNorm u v + 2*posNorm x t +
      (8*posDot x c u v + 8*negDot t c v u) := by
  have sq := two_mul_le_add_sq (x+2*v) (t+2*u)
  apply (add_le_add_iff_right (2*(2*(x+2*v)*(t+2*u)))).mp
  refine le_trans (add_le_add_right (Arithmetic.mul_le_mul_left sq) _) ?_
  apply le_of_eq
  unfold posDot negDot posNorm negNorm
  grind

lemma full_square (x c u v : V) :
    8*posDot x c u v + 4*negNorm x c + 4*negNorm u v ≤
    8*negDot x c u v + 4*posNorm x c + 4*posNorm u v := by
  have sq := two_mul_le_add_sq (x+v) (c+u)
  apply (add_le_add_iff_right (4*(2*(x+v)*(c+u)))).mp
  refine le_trans (add_le_add_right (Arithmetic.mul_le_mul_left sq) _) ?_
  apply le_of_eq
  unfold posDot negDot posNorm negNorm
  grind

end GapSquares

section MoveCost

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {T : V → V} {M : V → V → Prop}

def MoveCost (n N w a b : V) (T : V → V) : Prop :=
  ∀ p : V → V, Graph₁ p → (∀ y < N, p y ≤ b) →
    MeanLE n N w a p (fun y => p (T y)) ∧ MeanLE n N w a (fun y => p (T y)) p

theorem shear_cost (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b*(n+1) ≤ R)
    (stable : StableControls n N M) (dM : Relativized.level.DefinableRel M)
    (act : BlockShear n N M T) :
    MoveCost n N (W*D) (fee n (b*D) (n*(n*(b*D+b*D)))) b T := by
  intro p dp hp
  have e : Compared n N (b*D) (n*(n*(b*D+b*D))) (fun y => W*D*p y) (fun y => W*D*p (T y)) :=
    grid_chain fam hn l room stable dM dp hp act
  exact ⟨e.mean_le,e.reverse.mean_le⟩

theorem grid_test (fam : TestSupply n N R D W) (l : Brief b) (room : b ≤ R)
    (df : Graph₁ f) (small : ∀ y < N, f y ≤ b) :
    ∃ r, MeanTree n N (b*D) (fun y => W*D*f y) r ∧ SuffixOnly n N r ∧
      ∀ i ≤ n, ∀ y < N, r i y ≤ W*D*b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  obtain ⟨u,h⟩ := fam.grid (v := fun _ y => f y) l (m := 1) (by rwa [mul_one])
    (by definability) (fun _ _ => small)
  exact ⟨_,h.2 _ zero_lt_one⟩

theorem flip_cost (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b ≤ R) (hj : j < n) :
    MoveCost n N (W*D) (fee n (b*D) 0) b (flipAt hn j) := by
  obtain ⟨a,_,flip⟩ := flipAt_mask hn hj
  intro p dp hp
  obtain ⟨r,h,s,_⟩ := grid_test fam l room dp hp
  have t := h.translate hn a
  have root := s.root hn.range_pos (xor_bits hn hn.range_pos a).1
  constructor
  · refine ⟨_,0,_,_,_,_,h,t,?_,by rw [root,add_zero],rfl⟩
    intro y hy
    dsimp only
    rw [flip y hy,add_comm]
  · refine ⟨_,0,_,_,_,_,t,h,?_,by rw [root,add_zero],rfl⟩
    intro y hy
    dsimp only
    rw [flip y hy,add_comm]

end MoveCost

section PayForms

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {T : V → V} {l B : V}

noncomputable def payBound (b : V) := 8*(b*b+b*b)+(b*b+b*b)

structure PayData (N b c : V) (f p q : V → V) : Prop where
  df : Graph₁ f
  dp : Graph₁ p
  dq : Graph₁ q
  hc : c ≤ b
  hf : ∀ y < N, f y ≤ b
  hp : ∀ y < N, p y ≤ b
  hq : ∀ y < N, q y ≤ b

lemma pay_bounds (ht : t ≤ b) (hc : c ≤ b) (hu : u ≤ b) (hv : v ≤ b) :
    payP t c u v ≤ payBound b ∧ payN t c u v ≤ payBound b := by
  unfold payP payN posDot negDot posNorm negNorm payBound
  rw [two_mul,add_mul,sq,sq]
  exact ⟨add_le_add (Arithmetic.mul_le_mul_left (add_le_add (times_le ht hu) (times_le hc hv)))
    (add_le_add (times_le hu hv) (times_le hu hv)),
    add_le_add (Arithmetic.mul_le_mul_left (add_le_add (times_le ht hv) (times_le hc hu)))
    (add_le_add (times_le hu hu) (times_le hv hv))⟩

lemma le_of_balance {a b x y : V} (h : x ≤ y) (e : a+y = b+x) : a ≤ b := by
  apply (add_le_add_iff_right x).mp
  exact (add_le_add_right h _).trans_eq e

theorem PayData.transfer (d : PayData N b c f p q) (m : MoveCost n N w a (payBound b) T) :
    MeanLE n N w (a+a)
      (fun y => payP (f y) c (p y) (q y) + payN (f (T y)) c (p (T y)) (q (T y)))
      (fun y => payN (f y) c (p y) (q y) + payP (f (T y)) c (p (T y)) (q (T y))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := d.df.1
  have := d.df.2
  have := d.dp.1
  have := d.dp.2
  have := d.dq.1
  have := d.dq.2
  have lim := fun y hy => pay_bounds (d.hf y hy) d.hc (d.hp y hy) (d.hq y hy)
  have dp : Graph₁ (fun y => payP (f y) c (p y) (q y)) := by
    unfold payP posDot negNorm
    definability
  have dq : Graph₁ (fun y => payN (f y) c (p y) (q y)) := by
    unfold payN negDot posNorm
    simp only [sq]
    definability
  apply ((m _ dp (fun y hy => (lim y hy).1)).1.add
    (m _ dq (fun y hy => (lim y hy).2)).2).weaken
  intro y _
  exact le_of_eq (by ac_rfl)

theorem PayData.shear (d : PayData N b c f p q) (m : MoveCost n N w a (payBound b) T) :
    MeanLE n N w (a+a)
      (fun y => payP (f y) c (p y) (q y) + (8*negDot (f y) c (p (T y)) (q (T y)) +
        16*negNorm (f y) (f (T y))))
      (fun y => payN (f y) c (p y) (q y) + (8*posDot (f y) c (p (T y)) (q (T y)) +
        16*posNorm (f y) (f (T y)))) := by
  apply (d.transfer m).weaken
  intro y _
  apply le_of_balance (shear_square (f y) c (f (T y)) (p (T y)) (q (T y)))
  ac_rfl

theorem PayData.flip (d : PayData N b c f p q) (m : MoveCost n N w a (payBound b) T)
    (odd : ∀ y < N, p (T y) = q y ∧ q (T y) = p y) :
    MeanLE n N w (a+a)
      (fun y => 16*posDot (f y) c (p y) (q y) + 8*negNorm (p y) (q y) +
        2*negNorm (f y) (f (T y)))
      (fun y => 16*negDot (f y) c (p y) (q y) + 8*posNorm (p y) (q y) +
        2*posNorm (f y) (f (T y))) := by
  apply (d.transfer m).weaken
  intro y hy
  rw [(odd y hy).1,(odd y hy).2]
  have sq := flip_square (f y) c (f (T y)) (p y) (q y)
  apply le_of_balance sq
  unfold payP payN posNorm negNorm
  grind

end PayForms

section FourMoves

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {T : V → V} {l B : V}

variable {P Q : V → V → V}

noncomputable def fourSum (g : V → V) :=
  (g (shearCode 0 0)+g (shearCode 0 1)) + (g (shearCode 1 0)+g (shearCode 1 1))

lemma four_code {i : V} (hi : i < 2) (hj : j < 2) : shearCode i j < 4 :=
  (pack_lt hi hj).trans_eq (by grind)

theorem quad_mean (d : ∀ i < 4, MeanLE n N w a (P i) (Q i)) :
    MeanLE n N w (4*a) (fun y => fourSum fun i => P i y) (fun y => fourSum fun i => Q i y) := by
  rw [show 4*a = (a+a)+(a+a) by grind]
  exact ((d _ (four_code zero_lt_two zero_lt_two)).add (d _ (four_code zero_lt_two one_lt_two))).add
    ((d _ (four_code one_lt_two zero_lt_two)).add (d _ (four_code one_lt_two one_lt_two)))

theorem quad_total (l : Brief (2 : V)) (dg : Graph₁ g) : total 4 g = fourSum g := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  have dm : Graph₂ (fun i j => g (j+2*i)) := by definability
  have dr (m : V) : Graph₁ (fun x => g (m+2*x)) := by definability
  rw [show (4 : V) = 2*2 by grind,l.pack l dg,two_columns l dm _ l,
    two_total l (dr 0),two_total l (dr 1)]
  rfl

lemma quad_vector (l : Brief (2 : V)) (d : Graph₂ P) (y : V) :
    vectorSum 4 P y = fourSum (fun i => P i y) :=
  quad_total l (matrix_row (matrix_flip d) y)

noncomputable def motionP (T : V → V → V) (f : V → V) (y : V) :=
  fourSum (fun i => posNorm (f y) (f (T i y)))

noncomputable def motionN (T : V → V → V) (f : V → V) (y : V) :=
  fourSum (fun i => negNorm (f y) (f (T i y)))

noncomputable def lanesP (l : V) (P Q : V → V → V) (y : V) :=
  posNorm (laneSum l P 0 y) (laneSum l Q 0 y) + posNorm (laneSum l P 1 y) (laneSum l Q 1 y)

noncomputable def lanesN (l : V) (P Q : V → V → V) (y : V) :=
  negNorm (laneSum l P 0 y) (laneSum l Q 0 y) + negNorm (laneSum l P 1 y) (laneSum l Q 1 y)

noncomputable def pull (l : V) (T P : V → V → V) (y : V) :=
  fourSum (fun i => laneSum l P (lane i) (T i y))

lemma lane_quad (g : V → V) : fourSum (fun i => g (lane i)) = 2*(g 0+g 1) := by
  unfold fourSum shearCode lane
  dsimp only
  rw [low_pack (V := V) zero_lt_two,low_pack (V := V) zero_lt_two,
    low_pack (V := V) one_lt_two,low_pack (V := V) one_lt_two]
  grind

lemma ShiftFamily.pull_eq {T : V → V → V} (h : ShiftFamily l N T)
    (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (d : Graph₂ P) (hy : y < N) :
    vectorSum (shiftLength l) (moved l T P) y = pull l T P y := by
  rw [h.moved_total hn hl hy d]
  unfold pull fourSum lane shearCode
  dsimp only
  rw [low_pack (V := V) zero_lt_two,low_pack (V := V) zero_lt_two,
    low_pack (V := V) one_lt_two,low_pack (V := V) one_lt_two]

end FourMoves

section FourAlgebra

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

lemma four_add (p q : V → V) :
    fourSum (fun i => p i+q i) = fourSum p+fourSum q := by
  unfold fourSum
  dsimp only
  ac_rfl

lemma four_scale (t : V) (p : V → V) :
    fourSum (fun i => t*p i) = t*fourSum p := by simp only [fourSum,mul_add]

lemma four_pos (x c : V) (p q : V → V) :
    fourSum (fun i => posDot x c (p i) (q i)) = posDot x c (fourSum p) (fourSum q) := by
  unfold posDot
  rw [four_add,four_scale,four_scale]

lemma four_neg (x c : V) (p q : V → V) :
    fourSum (fun i => negDot x c (p i) (q i)) = negDot x c (fourSum p) (fourSum q) := by
  unfold negDot
  rw [four_add,four_scale,four_scale]

lemma lane_payP (l x c : V) (P Q : V → V → V) (y : V) :
    fourSum (fun i => payP x c (laneSum l P (lane i) y) (laneSum l Q (lane i) y)) =
    16*posDot x c (interior l P y) (interior l Q y) + 2*lanesN l P Q y := by
  rw [lane_quad (fun i => payP x c (laneSum l P i y) (laneSum l Q i y))]
  unfold payP posDot interior lanesN
  grind

lemma lane_payN (l x c : V) (P Q : V → V → V) (y : V) :
    fourSum (fun i => payN x c (laneSum l P (lane i) y) (laneSum l Q (lane i) y)) =
    16*negDot x c (interior l P y) (interior l Q y) + 2*lanesP l P Q y := by
  rw [lane_quad (fun i => payN x c (laneSum l P i y) (laneSum l Q i y))]
  unfold payN negDot interior lanesP
  grind

lemma plus_quad (hl : Brief (2 : V)) (dp : Graph₂ P)
    (dq : Graph₂ Q) (y : V) :
    fourSum (fun i => posNorm (P i y) (Q i y)) = vectorSum 4 (plusSq P Q) y ∧
    fourSum (fun i => negNorm (P i y) (Q i y)) = vectorSum 4 (minusSq P Q) y := by
  obtain ⟨p,q⟩ := square_graphs dp dq
  rw [quad_vector hl p,quad_vector hl q]
  constructor
  · simp only [posNorm,plusSq,sq]
  · apply congrArg fourSum
    funext i
    unfold negNorm minusSq
    grind

end FourAlgebra

section MoveGroups

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

theorem four_shears
    (data : ∀ i < 4, PayData N B c f (laneSum l P (lane i)) (laneSum l Q (lane i)))
    (moves : ∀ i < 4, MoveCost n N w a (payBound B) (T i)) :
    MeanLE n N w (4*(a+a))
      (fun y => (16*posDot (f y) c (interior l P y) (interior l Q y) + 2*lanesN l P Q y) +
        (8*negDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionN T f y))
      (fun y => (16*negDot (f y) c (interior l P y) (interior l Q y) + 2*lanesP l P Q y) +
        (8*posDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionP T f y)) := by
  have e := quad_mean
    (P := fun i y => payP (f y) c (laneSum l P (lane i) y) (laneSum l Q (lane i) y) +
        (8*negDot (f y) c (laneSum l P (lane i) (T i y)) (laneSum l Q (lane i) (T i y)) +
        16*negNorm (f y) (f (T i y))))
    (Q := fun i y => payN (f y) c (laneSum l P (lane i) y) (laneSum l Q (lane i) y) +
        (8*posDot (f y) c (laneSum l P (lane i) (T i y)) (laneSum l Q (lane i) (T i y)) +
        16*posNorm (f y) (f (T i y))))
    (fun i hi => (data i hi).shear (moves i hi))
  simp only [four_add,lane_payP,lane_payN,four_scale,four_neg,four_pos] at e
  exact e

theorem four_boundary (hl : Brief (2 : V))
    (dp : Graph₂ P) (dq : Graph₂ Q)
    (data : ∀ i < 4, PayData N B c f (P i) (Q i))
    (moves : ∀ i < 4, MoveCost n N w a (payBound B) (T i))
    (odd : ∀ i < 4, ∀ y < N, P i (T i y) = Q i y ∧ Q i (T i y) = P i y) :
    MeanLE n N w (4*(a+a))
      (fun y => 16*posDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (minusSq P Q) y + 2*motionN T f y)
      (fun y => 16*negDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (plusSq P Q) y + 2*motionP T f y) := by
  have e := quad_mean
    (P := fun i y => 16*posDot (f y) c (P i y) (Q i y) + 8*negNorm (P i y) (Q i y) +
        2*negNorm (f y) (f (T i y)))
    (Q := fun i y => 16*negDot (f y) c (P i y) (Q i y) + 8*posNorm (P i y) (Q i y) +
        2*posNorm (f y) (f (T i y)))
    (fun i hi => (data i hi).flip (moves i hi) (odd i hi))
  have p := fun y => (plus_quad hl dp dq y).1
  have q := fun y => (plus_quad hl dp dq y).2
  simp only [four_add,four_scale,four_neg,four_pos,p,q,← quad_vector hl dp,← quad_vector hl dq] at e
  exact e

end MoveGroups

/-! ## Gap -/

section MotionFrame

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

structure MotionFrame (l N R D W b B c : V) (f : V → V) (P : V → V → V)
    : Prop extends RevealFrame (2*l) N R D W b P where
  length : 2 ≤ l
  df : Graph₁ f
  hf : ∀ y < N, f y ≤ B
  hc : c ≤ B
  single : b ≤ B
  many : (l-2)*b ≤ B
  brief : Brief (payBound B)
  space : payBound B * (2*l+1) ≤ R

noncomputable def shearFee (n B D : V) :=
  let E := payBound B*D
  fee n E (n*(n*(E+E)))

noncomputable def flipFee (n B D : V) := fee n (payBound B*D) 0

lemma RevealFrame.sibling_bound (h : RevealFrame n N R D W b P) :
    ∀ i < n, ∀ y < N, siblingValues h.power P i y ≤ b :=
  fun i hi y _ => h.bound i hi _ (flipAt_spec h.power i y).1

theorem MotionFrame.shear_group (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T) :
    let Q := siblingValues h.power P
    let a := shearFee (2*l) B D
    MeanLE (2*l) N (W*D) (4*(a+a))
      (fun y => (16*posDot (f y) c (interior l P y) (interior l Q y) + 2*lanesN l P Q y) +
        (8*negDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionN T f y))
      (fun y => (16*negDot (f y) c (interior l P y) (interior l Q y) + 2*lanesP l P Q y) +
        (8*posDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionP T f y)) := by
  have t := (interior_size h.power h.length).2
  have g := sibling_graph h.power h.graph
  apply four_shears (B := B)
  · intro i _
    exact ⟨h.df,lane_defined t h.graph _,lane_defined t g _,h.hc,h.hf,
      fun y hy => (lane_bound t h.graph (lane_range i) h.bound hy).trans h.many,
      fun y hy => (lane_bound t g (lane_range i) h.sibling_bound hy).trans h.many⟩
  · intro i _
    exact shear_cost h.family h.power h.brief h.space
      (shift_block (lane_range i) (across_range i) (lane_diff i) l (distance i) N).stable
      inferInstance (sh.shear i)

theorem MotionFrame.flip_group (h : MotionFrame l N R D W b B c f P) :
    let Q := siblingValues h.power P
    let a := flipFee (2*l) B D
    MeanLE (2*l) N (W*D) (4*(a+a))
      (fun y => 16*posDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (minusSq P Q) y + 2*motionN (flipAt h.power) f y)
      (fun y => 16*negDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (plusSq P Q) y + 2*motionP (flipAt h.power) f y) := by
  have k : 4 ≤ 2*l := le_self_add.trans_eq (interior_partition h.length)
  have room : payBound B ≤ R := by
    have e := h.space
    rw [mul_add,mul_one] at e
    exact le_add_self.trans e
  apply four_boundary (B := B) (interior_size h.power h.length).1 h.graph
    (sibling_graph h.power h.graph)
  · intro i hi
    have lt := hi.trans_le k
    exact ⟨h.df,matrix_row h.graph i,matrix_row (sibling_graph h.power h.graph) i,h.hc,h.hf,
      fun y hy => (h.bound i lt y hy).trans h.single,
      fun y hy => (h.sibling_bound i lt y hy).trans h.single⟩
  · exact fun i hi => flip_cost h.family h.power h.brief room (hi.trans_le k)
  · intro i hi y hy
    have lt := hi.trans_le k
    have e := (h.suffix.reveal h.power lt).odd y hy _ (flipAt_spec h.power i y).1
      (flipAt_axis h.power lt y)
    exact ⟨e.2.symm,e.1.symm⟩

end MotionFrame

section CombinedMoves

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def dirP (hn : Exponential n N) (T : V → V → V) (f : V → V) (y : V) :=
  16*motionP T f y + 2*motionP (flipAt hn) f y

noncomputable def dirN (hn : Exponential n N) (T : V → V → V) (f : V → V) (y : V) :=
  16*motionN T f y + 2*motionN (flipAt hn) f y

noncomputable def motionCost (n B D : V) :=
  4*(shearFee n B D+shearFee n B D)+4*(flipFee n B D+flipFee n B D)

theorem MotionFrame.combined (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (motionCost (2*l) B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        (2*lanesN l P Q y + 4*negNorm (pull l T P y) (pull l T Q y)) +
        8*vectorSum 4 (minusSq P Q) y + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        (2*lanesP l P Q y + 4*posNorm (pull l T P y) (pull l T Q y)) +
        8*vectorSum 4 (plusSq P Q) y + dirP h.power T f y) := by
  apply ((h.shear_group sh).add h.flip_group).weaken
  intro y hy
  rw [split_reveals h.power h.length h.graph,
    split_reveals h.power h.length (sibling_graph h.power h.graph)]
  apply le_of_balance (full_square (f y) c (pull l T P y) (pull l T (siblingValues h.power P) y))
  unfold posDot negDot dirP dirN
  grind only

end CombinedMoves

section NormCosts

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def normFee (n k b D : V) :=
  let E := (b*b+b*b)*D
  fee n (squareLoss k E) (crossLoss n k E)

noncomputable def pullFee (l b D : V) :=
  let k := shiftLength l
  let E := (b*b+b*b)*D
  let J := (l-2)*(b*b+b*b)*D
  let cost := 4*(2*l*(2*l*(J+J))) + 2*l*(4*J+k*E)
  fee (2*l) (k*k*E+4*J) (cost+crossLoss (2*l) k E+cost)

theorem MotionFrame.pull_le (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (pullFee l b D)
      (fun y => posNorm (pull l T P y) (pull l T Q y) + 2*interior l (minusSq P Q) y)
      (fun y => negNorm (pull l T P y) (pull l T Q y) + 2*interior l (plusSq P Q) y) := by
  obtain ⟨_,_,_,_,ha,hs,ht,hu,sa,ss,st,su,eq⟩ :=
    sh.interior_energy h.power h.length h.suffix h.graph h.bound h.family h.small room space
  apply Compared.mean_le
  apply Compared.congr ⟨_,_,ha.add hu,hs.add ht,sa.add su,ss.add st,eq⟩
  · intro y hy
    rw [sh.pull_eq h.power h.length h.graph hy,sh.pull_eq h.power h.length
      (sibling_graph h.power h.graph) hy, mul_add (W*D) (posNorm _ _)]
    rfl
  · intro y hy
    rw [sh.pull_eq h.power h.length h.graph hy,sh.pull_eq h.power h.length
      (sibling_graph h.power h.graph) hy, mul_add (W*D) (negNorm _ _)]
    rfl

theorem NormIdentity.upper (d : NormIdentity n N E a w f g p q) :
    MeanLE n N w (fee n E a) (fun y => posNorm (f y) (g y)+q y)
      (fun y => negNorm (f y) (g y)+p y) := Compared.mean_le d

theorem NormIdentity.lower (d : NormIdentity n N E a w f g p q) :
    MeanLE n N w (fee n E a) (fun y => negNorm (f y) (g y)+p y)
      (fun y => posNorm (f y) (g y)+q y) := Compared.mean_le (Compared.reverse d)

theorem MotionFrame.lanes_le (h : MotionFrame l N R D W b B c f P) :
    let Q := siblingValues h.power P
    let a := normFee (2*l) (l-2) b D
    MeanLE (2*l) N (W*D) (a+a)
      (fun y => lanesP l P Q y + interior l (minusSq P Q) y)
      (fun y => lanesN l P Q y + interior l (plusSq P Q) y) := by
  apply ((h.lane_norm zero_lt_two).upper.add (h.lane_norm one_lt_two).upper).weaken
  intro y _
  unfold lanesP lanesN interior
  dsimp only
  exact le_of_eq (by ac_rfl)

end NormCosts

section GapAssembly

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def assemblyFee (l b B D : V) :=
  let a := normFee (2*l) (l-2) b D
  motionCost (2*l) B D + 2*(a+a) + 4*pullFee l b D

noncomputable def gapFee (l b B D : V) :=
  assemblyFee l b B D + 10*normFee (2*l) (2*l) b D

lemma diag_positive {m : V} (hk : Brief m) (dp : Graph₂ P)
    (dq : Graph₂ Q) (y : V) :
    vectorSum m (minusSq P Q) y ≤ vectorSum m (plusSq P Q) y := by
  obtain ⟨p,q⟩ := square_graphs dp dq
  apply hk.compare (matrix_row (matrix_flip q) y) (matrix_row (matrix_flip p) y)
  intro i _
  unfold plusSq minusSq
  exact le_of_balance (two_mul_le_add_sq (P i y) (Q i y)) (by grind)

theorem MotionFrame.diagonal (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (assemblyFee l b B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        10*interior l (minusSq P Q) y + 8*vectorSum 4 (minusSq P Q) y + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        10*interior l (plusSq P Q) y + 8*vectorSum 4 (plusSq P Q) y + dirP h.power T f y) := by
  apply (((h.combined sh).add (h.lanes_le.scale 2)).add
    ((h.pull_le sh room space).scale 4)).weaken
  intro y _
  exact le_of_eq (by grind only)

theorem MotionFrame.full_diagonal (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (assemblyFee l b B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        10*vectorSum (2*l) (minusSq P Q) y + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        10*vectorSum (2*l) (plusSq P Q) y + dirP h.power T f y) := by
  apply (h.diagonal sh room space).weaken
  intro y _
  have g := sibling_graph h.power h.graph
  obtain ⟨p,q⟩ := square_graphs h.graph g
  have two := (interior_size h.power h.length).1
  have small : Brief (4 : V) := by rw [show (4 : V) = 2*2 by grind]; exact two.mul two
  have pos := diag_positive small h.graph g y
  rw [split_reveals h.power h.length p,split_reveals h.power h.length q]
  apply le_of_balance (add_le_add pos pos)
  grind only

theorem MotionFrame.full_energy (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (gapFee l b B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        10*negNorm (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        10*posNorm (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + dirP h.power T f y) := by
  apply ((h.full_diagonal sh room space).add ((h.initial le_rfl).lower.scale 10)).weaken
  intro y _
  exact le_of_eq (by grind only)

end GapAssembly

section GapResidual

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def residual (B E : V) := E*(4*B+10*E)

lemma positive_residual (x c z d B E : V) (hx : x ≤ B) (hd : d ≤ E) :
    4*posDot x c (z+d) z + 10*posNorm (z+d) z ≤
    4*negDot x c (z+d) z + 10*negNorm (z+d) z + residual B E := by
  have t : d*(4*x+10*d) ≤ E*(4*B+10*E) :=
    times_le hd (add_le_add (Arithmetic.mul_le_mul_left hx) (Arithmetic.mul_le_mul_left hd))
  have s := t.trans (le_self_add : _ ≤ E*(4*B+10*E) + 4*c*d)
  apply le_of_balance s
  unfold posDot negDot posNorm negNorm residual
  grind only

lemma signed_residual {x : V} (hx : x ≤ B) (hc : c ≤ B) (near : ¬ Apart E u v) :
    4*posDot x c u v + 10*posNorm u v ≤
    4*negDot x c u v + 10*negNorm u v + residual B E := by
  rcases le_total v u with h | h
  · have e := (add_comm v (u-v)).trans (sub_add_self_of_le h)
    have d : u-v ≤ E := (add_le_add_iff_left v).mp
      (e.le.trans (le_of_not_gt fun t => near (.inl t)))
    rw [← e]
    exact positive_residual _ _ _ _ _ _ hx d
  · have e := (add_comm u (v-u)).trans (sub_add_self_of_le h)
    have d : v-u ≤ E := (add_le_add_iff_left u).mp
      (e.le.trans (le_of_not_gt fun t => near (.inr t)))
    rw [← e]
    apply le_of_balance (positive_residual c x u (v-u) B E hc d)
    unfold posDot negDot posNorm negNorm
    grind only

lemma telescope_residual {x : V} (hx : x ≤ B) (hc : c ≤ B)
    (near : ¬ Apart E (u+c) (v+x)) :
    2*posNorm x c + (16*negDot x c u v + 4*posNorm x c + 10*posNorm u v) ≤
    2*negNorm x c + (16*posDot x c u v + 4*negNorm x c + 10*negNorm u v) + residual B E := by
  apply le_of_balance (signed_residual hx hc near)
  unfold posDot negDot posNorm negNorm
  grind only

theorem MeanLE.allowance {p' q' : V → V} (d : MeanLE n N w a p q) (e : V)
    (close : ∀ y < N, p' y + q y ≤ q' y + p y + e) :
    MeanLE n N w (a+w*e) p' q' := by
  have t : MeanLE n N w (w*e) (fun _ => e) (fun _ => 0) := by
    refine ⟨_,w*e,_,_,_,_,constant_tree n N (w*e),constant_tree n N 0,?_,?_,?_⟩ <;> simp
  apply (d.add t).weaken
  intro y hy
  rw [add_zero,← add_assoc]
  exact close y hy

end GapResidual

section GapBound

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

theorem MotionFrame.gap (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R)
    (near : ∀ y < N, ¬ Apart E (vectorSum (2*l) P y+c)
      (vectorSum (2*l) (siblingValues h.power P) y+f y)) :
    MeanLE (2*l) N (W*D) (gapFee l b B D+W*D*residual B E)
      (fun y => 2*posNorm (f y) c + dirN h.power T f y)
      (fun y => 2*negNorm (f y) c + dirP h.power T f y) := by
  apply (h.full_energy sh room space).allowance
  intro y hy
  apply le_of_balance (telescope_residual (h.hf y hy) h.hc (near y hy))
  ac_rfl

lemma payBound_short (t : Brief (2 : V)) (s : Brief B) : Brief (payBound B) := by
  have two : Brief (B*B+B*B) := by rw [← two_mul]; exact t.mul (s.mul s)
  have m : (8 : V)+1 ≤ 2*2*(2*2) := by
    exact le_of_eq_of_le (by grind only : (8 : V)+1 = 9)
      (show (9 : V) ≤ 2*2*(2*2) from
        le_self_add.trans_eq (show (9 : V)+7 = 2*2*(2*2) by grind))
  unfold payBound
  rw [show 8*(B*B+B*B)+(B*B+B*B) = (8+1)*(B*B+B*B) by grind]
  exact (((t.mul t).mul (t.mul t)).mono m).mul two

lemma test_room {m : V} (hm : m ≤ 2*n) :
    (b*b+b*b)*(m*m) ≤ payBound (n*b) := by
  have lt : (b*b+b*b)*(m*m) ≤ (b*b+b*b)*(2*n*(2*n)) :=
    Arithmetic.mul_le_mul_left (times_le hm hm)
  apply le_trans lt
  exact le_self_add.trans_eq (show (b*b+b*b)*(2*n*(2*n)) + 5*(n*b*(n*b)+n*b*(n*b))
      = payBound (n*b) by unfold payBound; grind)

end GapBound

section SpectralGap

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

lemma motion_size (hl : 2 ≤ l) :
    2 ≤ 2*l ∧ l-2 ≤ 2*l ∧ shiftLength l ≤ 2*(2*l) := by
  have t : l ≤ 2*l := by rw [two_mul]; exact le_self_add
  exact ⟨hl.trans t,(sub_le_self l 2).trans t,
    Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (sub_le_self l 2))⟩

lemma pay_space (hl : 2 ≤ l) (space : payBound (2*l*b)*(2*l+1) ≤ R) :
    payBound (2*l*b) ≤ R ∧ (l-2)*(b*b+b*b)*(2*l+1) ≤ R := by
  have t := (motion_size hl).2.1
  have h : 2*l ≤ 2*(2*l) := by rw [two_mul (2*l)]; exact le_self_add
  have v := test_room (b := b) h
  have one : 1 ≤ 2*l := one_lt_two.le.trans (motion_size hl).1
  have le : l-2 ≤ 2*l*(2*l) := t.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
  have short : (l-2)*(b*b+b*b) ≤ payBound (2*l*b) := by
    rw [mul_comm (l-2)]
    exact (Arithmetic.mul_le_mul_left le).trans v
  refine ⟨?_,(Arithmetic.mul_le_mul_right short).trans space⟩
  rw [mul_add,mul_one] at space
  exact le_add_self.trans space

theorem MeanTree.motion_frame (tree : MeanTree (2*l) N E f P) (suf : SuffixOnly (2*l) N P)
    (hn : Exponential (2*l) N) (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (small : Brief b) (cap : ∀ i ≤ 2*l, ∀ y < N, P i y ≤ b)
    (space : payBound (2*l*b)*(2*l+1) ≤ R) :
    MotionFrame l N R D W b (2*l*b) (2*P (2*l) 0) (fun y => 2*P 0 y) P := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have t := (motion_size hl).1
  have l₂ := (interior_size hn hl).1
  have ln := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  have lq : Brief (b*b+b*b) := by rw [← two_mul]; exact l₂.mul (small.mul small)
  have h : 2*l ≤ 2*(2*l) := by rw [two_mul (2*l)]; exact le_self_add
  have room := (test_room (b := b) h).trans (pay_space hl space).1
  have := tree.graph.1
  have := tree.graph.2
  exact ⟨⟨hn,fam,lq,room,tree.graph,suf,fun i hi => cap i hi.le⟩,hl,by definability,
    fun y hy => times_le t (cap _ (Arithmetic.zero_le _) y hy),
    times_le t (cap _ le_rfl _ hn.range_pos),
    le_mul_of_one_le_left (Arithmetic.zero_le _) (one_lt_two.le.trans t),
    Arithmetic.mul_le_mul_right (motion_size hl).2.1,payBound_short l₂ (ln.mul small),space⟩

noncomputable def spectralError (l b D W E : V) :=
  gapFee l b (2*l*b) D + W*D*residual (2*l*b) (2*l*(2*E))

theorem spectral_gap (hn : Exponential (2*l) N) (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (tree : MeanTree (2*l) N E f P) (suf : SuffixOnly (2*l) N P)
    (small : Brief b) (cap : ∀ i ≤ 2*l, ∀ y < N, P i y ≤ b)
    (space : payBound (2*l*b)*(2*l+1) ≤ R) (sh : ShiftFamily l N T) :
    let c := 2*P (2*l) 0
    let x := fun y => 2*f y
    MeanLE (2*l) N (W*D) (spectralError l b D W E)
      (fun y => 2*posNorm (x y) c + dirN hn T x y)
      (fun y => 2*negNorm (x y) c + dirP hn T x y) := by
  have h := tree.motion_frame suf hn hl fam small cap space
  have g := h.gap sh ((test_room (motion_size hl).2.2).trans (pay_space hl space).1)
    (pay_space hl space).2 (E := 2*l*(2*E)) (fun y hy => by
      rw [tree.leaf y hy]
      exact tree.telescope suf hn hy)
  apply g.weaken
  intro y hy
  have z (i : V) := tree.leaf _ (sh.shear i y hy).1
  have s (i : V) := tree.leaf _ (flipAt_spec hn i y).1
  simp only [dirP,dirN,motionP,motionN,fourSum,tree.leaf y hy,z,s]
  exact (add_comm _ _).le

end SpectralGap

section WideSupply

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N R D W X K a b : V}

theorem TestSupply.restrict (h : TestSupply n N K D W) (le : R ≤ K) :
    TestSupply n N R D W := by
  intro P dp
  obtain ⟨u,h⟩ := h P dp
  exact ⟨u,h.1,fun t ht => h.2 t (ht.trans_le le)⟩

theorem arbitrary_supply (hn : Exponential n N) (short : Brief a) (R : V) :
    ∃ D W, 0 < D ∧ 0 < W ∧ Brief D ∧ Brief W ∧ a ≤ W ∧ TestSupply n N R D W := by
  obtain ⟨X,d,_,le⟩ := short
  let L : V := ((2^curveThreshold 2 d : ℕ) : V)
  let Y := X+N+2*R+L+2
  have two : (2 : V) ≤ Y := le_add_self
  have xx : X ≤ Y := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have nx : N ≤ Y := le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have rx : 2*R ≤ Y := le_add_self.trans (le_self_add.trans le_self_add)
  have lx : L ≤ Y := le_add_self.trans le_self_add
  have pos : 0 < log Y := pos_iff_one_le.mpr (log_two.ge.trans (log_monotone two))
  have large := (standard_power (V := V) (curveThreshold 2 d)).log_eq_of_exp.ge.trans
    (log_monotone lx)
  have width : n+log Y ≤ ((2 : ℕ) : V)*log Y := by
    rw [Nat.cast_ofNat,two_mul]
    exact add_le_add_left (hn.log_eq_of_exp.ge.trans (log_monotone nx)) _
  obtain ⟨M,K,D,hm,hk,_,dp,bd,s⟩ := uniform_counting 2 d (by decide) large width
  have eq := hm.uniq hn
  subst M
  obtain ⟨k,_,h,e⟩ := log_pos (zero_lt_two.trans_le two)
  have ek := h.uniq hk
  subst k
  have rk : R ≤ K := le_of_not_gt fun t =>
    (rx.trans_lt e).not_ge (Arithmetic.mul_le_mul_left t.le)
  exact ⟨D,(log Y)^d,dp,pow_pos pos _,brief_of_bound bd,
    brief_of_bound (X := Y) (d := d) le_rfl,
    le.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone xx) _),
    TestSupply.restrict s rk⟩

end WideSupply

section SpectralRate

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

lemma gap_polynomial (t b D : V) :
    gapFee (t+2) b (2*(t+2)*b) D ≤ 512*(2*(t+2))^4*b^2*D := by
  let slack := 3584*t^4+21824*t^3+49728*t^2+48192*t+14720
  apply le_trans (le_self_add : _ ≤ gapFee (t+2) b (2*(t+2)*b) D+slack*b^2*D)
  apply le_of_eq
  unfold gapFee assemblyFee motionCost shearFee flipFee pullFee normFee fee squareLoss
    crossLoss payBound shiftLength slack
  have ht : t+2-2 = t := add_right_cancel (sub_add_self_of_le le_add_self)
  simp only [ht]
  grind only

theorem gap_polynomial_bound (hl : 2 ≤ l) :
    gapFee l b (2*l*b) D ≤ 512*(2*l)^4*b^2*D := by
  have t := gap_polynomial (l-2) b D
  rwa [sub_add_self_of_le hl] at t

lemma residual_bound (one : 1 ≤ n) (le : a*E ≤ b) :
    a*residual (n*b) (n*(2*E)) ≤ 48*n^4*b^2 := by
  have he : E ≤ b ∨ a = 0 := by
    rcases (Arithmetic.zero_le a).eq_or_lt with h | h
    · exact .inr h.symm
    · exact .inl ((le_mul_of_one_le_left (Arithmetic.zero_le _) (pos_iff_one_le.mp h)).trans le)
  rcases he with e | e
  · have t : n^2 ≤ n^4 := by
      have n2 : 1 ≤ n^2 := by rw [sq]; exact one.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
      rw [pow_four_eq_sq_sq,sq (n^2)]
      exact le_mul_of_one_le_right (Arithmetic.zero_le _) n2
    calc
      _ = 2*n*(a*E)*(4*(n*b)+10*(n*(2*E))) := by unfold residual; grind only
      _ ≤ 2*n*b*(4*(n*b)+10*(n*(2*b))) :=
        times_le (Arithmetic.mul_le_mul_left le)
          (add_le_add_right (Arithmetic.mul_le_mul_left
            (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left e))) _)
      _ = 48*n^2*b^2 := by grind only
      _ ≤ _ := Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left t)
  · rw [e,zero_mul]
    exact Arithmetic.zero_le _

theorem spectral_error_bound (hl : 2 ≤ l) (le : a*E ≤ b) (prec : a ≤ W) :
    a*spectralError l b D W E ≤ 560*(2*l)^4*b^2*(W*D) := by
  have p := times_le prec (gap_polynomial_bound (b := b) (D := D) hl)
  have q := residual_bound (one_lt_two.le.trans (motion_size hl).1) le
  have t : W*D*(a*residual (2*l*b) (2*l*(2*E))) ≤ W*D*(48*(2*l)^4*b^2) :=
    Arithmetic.mul_le_mul_left q
  apply le_of_balance (add_le_add p t)
  unfold spectralError
  grind only

end SpectralRate

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
