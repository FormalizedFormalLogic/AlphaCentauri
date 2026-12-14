import BoundedPrimes.Relativized.Moments
import BoundedPrimes.Relativized.Reveals

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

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

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
