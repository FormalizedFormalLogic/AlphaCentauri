import BoundedPrimes.Relativized.Curves
import BoundedPrimes.Relativized.Comparison

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section MaskAverage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {m : V → V} {u : V → V → V → V} {v : V → V → V}

lemma translated_graph (h : MeanTree n N E f r) (dm : Graph₁ m) :
    Graph₃ (fun t j y => r j (xorWord n N y (m t))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := dm.1
  have := dm.2
  unfold xorWord
  definability

theorem MeanTree.mask_sum (h : MeanTree n N E f r) (hn : Exponential n N)
    (l : Brief k) (dm : Graph₁ m) :
    MeanTree n N (k*E) (fun y => total k (fun t => f (xorWord n N y (m t))))
      (fun j y => total k (fun t => r j (xorWord n N y (m t)))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  rw [← (sum_constant k E).total_eq]
  exact l.mean_sum (v := fun t y => f (xorWord n N y (m t))) (translated_graph h dm)
    (by definability) (fun t _ => h.translate hn (m t))

theorem MeanTree.compare_exact (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hn : Exponential n N) (e : ∀ y < N, f y = g y) :
    ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  have l := h.compare k hn (a := 0) (fun i hi => by rw [e i hi,add_zero]) le_rfl _ hn.range_pos
  have t := k.compare h hn (a := 0) (fun i hi => by rw [e i hi,add_zero]) le_rfl _ hn.range_pos
  rw [zero_add] at l
  rw [zero_add,add_comm F E] at t
  exact fun bad => bad.elim l.not_gt t.not_gt

theorem mask_section_average (hn : Exponential n N) (l : Brief k)
    (h : MeanTree n N E f r) (hr : SuffixOnly n N r)
    (dm : Graph₁ m) (du : Graph₃ u)
    (trees : ∀ t < k, MeanTree n N F (v t) (u t))
    (exact_rows : ∀ y < N, total k (fun t => f (xorWord n N y (m t))) =
      total k (fun t => v t y)) :
    ¬ Apart (n*(k*E+k*F)) (k*r n 0) (total k (fun t => u t n 0)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : Graph₁ (fun _ : V => F) := by definability
  have g := l.mean_sum du de trees
  rw [(sum_constant k F).total_eq] at g
  have e := (h.mask_sum hn l dm).compare_exact g hn exact_rows
  have root : total k (fun t => r n (xorWord n N 0 (m t))) = k*r n 0 :=
    ((sum_constant k (r n 0)).congr (fun t _ =>
      hr.root hn.range_pos (xor_bits hn hn.range_pos (m t)).1)).total_eq
  change ¬ Apart _ (total k (fun t => r n (xorWord n N 0 (m t)))) _ at e
  rwa [root] at e

end MaskAverage

section FillBlock

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {p : V → V} {T : V → V → V} {t i : V}

def Filled (n N k : V) (p : V → V) (t y z : V) : Prop :=
  z < N ∧ Outside p k n y z ∧ ∀ i < k, digit (p i) z = 1 ↔ digit i t = 1

lemma filled_unique (hn : Exponential n N) {x : V} (a : Filled n N k p t y z)
    (b : Filled n N k p t y x) : z = x := by
  apply word_ext hn a.1 b.1
  intro i hi
  by_cases e : ∃ j < k, p j = i
  · obtain ⟨j,hj,rfl⟩ := e
    exact (a.2.2 _ hj).trans (b.2.2 _ hj).symm
  · rw [← a.2.1 i hi e,← b.2.1 i hi e]

theorem fill_exists (hn : Exponential n N) (pos : Positions p k n)
    (dp : Graph₁ p) (t y : V) : ∃! z, Filled n N k p t y z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  let C := fun i => (∃ j < k, p j = i ∧ digit j t = 1) ∨
    ((¬ ∃ j < k, p j = i) ∧ digit i y = 1)
  have dc : Relativized.level.DefinablePred C := by unfold C; definability
  obtain ⟨z,⟨hz,bits⟩,_⟩ := bit_comprehension (P := C) hn
  have spec : Filled n N k p t y z := by
    refine ⟨hz,?_,?_⟩
    · intro i hi out
      have e : digit i z = 1 ↔ digit i y = 1 := by
        rw [bits i hi]
        have ne : ¬ ∃ j < k, p j = i ∧ digit j t = 1 :=
          fun ⟨j,hj,h,_⟩ => out ⟨_,hj,h⟩
        simp only [C,ne,out,not_false_eq_true,true_and,false_or]
      rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with f | f <;>
        rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with g | g <;> simp [f,g] at e ⊢
    · intro i hi
      rw [bits _ (pos.inside i hi)]
      constructor
      · rintro (⟨j,hj,eq,e⟩ | ⟨no,_⟩)
        · rwa [pos.inj _ hj _ hi eq] at e
        · exact (no ⟨_,hi,rfl⟩).elim
      · exact fun e => .inl ⟨i,hi,rfl,e⟩
  exact ⟨z,spec,fun _ e => filled_unique hn e spec⟩

theorem fill_map (hn : Exponential n N) (pos : Positions p k n)
    (dp : Graph₁ p) :
    ∃ T : V → V → V, Graph₂ T ∧ ∀ t y, Filled n N k p t y (T t y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  let T := fun t y => Classical.choose! (fill_exists hn pos dp t y)
  have e (t y z : V) : z = T t y ↔ Filled n N k p t y z := Classical.choose!_eq_iff_right _
  have dg : Relativized.level.DefinableRel₃ (fun z t y => Filled n N k p t y z) := by
    unfold Filled Outside
    definability
  exact ⟨T,⟨⟨&N,fun v => ((e (v 0) (v 1) _).mp rfl).1.le⟩,
    dg.of_iff (fun v => e (v 1) (v 2) (v 0))⟩,fun t y => (e t y _).mp rfl⟩

end FillBlock

section BlockPermutation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {p : V → V} {T : V → V → V} {t i : V}

lemma read_block (hk : Exponential k K) (dp : Graph₁ p)
    (z : V) : ∃! t, t < K ∧ ∀ i < k, digit (p i) z = 1 ↔ digit i t = 1 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have d : Relativized.level.DefinablePred (fun i => digit (p i) z = 1) := by definability
  obtain ⟨t,⟨ht,e⟩,un⟩ := bit_comprehension (P := fun i => digit (p i) z = 1) hk
  exact ⟨t,⟨ht,fun i hi => (e i hi).symm⟩,fun a ha =>
    un a ⟨ha.1,fun i hi => (ha.2 i hi).symm⟩⟩

theorem block_permutation (hn : Exponential n N) (hk : Exponential k K)
    [Bounded₁ p] [Relativized.level.DefinableFunction₁ p] (pos : Positions p k n)
    (dt : Graph₂ T) (fill : ∀ t y, Filled n N k p t y (T t y))
    (hy : y < N) : PermutationGraph K
      (fun a t => xorWord n N y (interleave hn k p a) = T t y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dt.1
  have := dt.2
  obtain ⟨forward,back⟩ := subcube_bijection hn hk pos hy
  refine ⟨?_,?_,fun t _ => back _ (fill t y).1 (fill t y).2.1⟩
  · unfold xorWord
    definability
  intro a ha
  obtain ⟨hz,out⟩ := forward a ha
  obtain ⟨t,⟨ht,e⟩,un⟩ := read_block hk (p := p) ⟨inferInstance,inferInstance⟩
    (xorWord n N y (interleave hn k p a))
  refine ⟨t,⟨ht,filled_unique hn ⟨hz,out,e⟩ (fill t y)⟩,?_⟩
  rintro t' ⟨ht',eq⟩
  apply un t'
  rw [eq]
  exact ⟨ht',(fill t' y).2.2⟩

end BlockPermutation

section SectionAverage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {p : V → V} {T : V → V → V} {t i : V}

theorem block_average (hn : Exponential n N) (hk : Exponential k K)
    (l : Brief K) (pos : Positions p k n) (dp : Graph₁ p)
    (dt : Graph₂ T) (fill : ∀ t y, Filled n N k p t y (T t y))
    (df : Graph₁ f) (h : MeanTree n N E f r) (hr : SuffixOnly n N r)
    {u : V → V → V → V} (du : Graph₃ u)
    (trees : ∀ t < K, MeanTree n N F (fun y => f (T t y)) (u t)) :
    ¬ Apart (n*(K*E+K*F)) (K*r n 0) (total K (fun t => u t n 0)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have := df.1
  have := df.2
  have dm : Graph₁ (interleave hn k p) := ⟨inferInstance,inferInstance⟩
  apply mask_section_average hn l h hr dm du (v := fun t y => f (T t y)) trees
  intro y hy
  have perm := block_permutation hn hk pos dt fill hy
  have d : Graph₁ (fun a => f (xorWord n N y (interleave hn k p a))) := by
    unfold xorWord
    definability
  exact l.reindex l perm.formula d perm.forward perm.backward (fun _ _ _ _ e => congrArg f e)

theorem indicator_sections (hn : Exponential n N) (hk : Exponential k K)
    (l : Brief K) (pos : Positions p k n) (dp : Graph₁ p)
    (dt : Graph₂ T) (fill : ∀ t y, Filled n N k p t y (T t y))
    (dA : Relativized.level.DefinablePred A) (h : Estimates A n N D W r) (hr : SuffixOnly n N r)
    {u : V → V → V → V} (trees : FamilyTree (fun t y => A (T t y)) n N K D W u) :
    ¬ Apart (n*(K*D+K*D)) (K*(W*r n 0)) (W*total K (fun t => u t n 0)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := trees.1.1
  have := trees.1.2
  have du : Graph₃ (fun t j y => W*u t j y) := by definability
  have df : Graph₁ (fun y => W*D*truthBit (A y)) := by
    have scale {g : V → V} (dg : Graph₁ g) :
        Graph₁ (fun y => W*D*g y) := by
      have := dg.1
      have := dg.2
      definability
    exact scale (bit_defined A)
  rw [← l.times (family_column trees.1 n 0)]
  exact block_average hn hk l pos dp dt fill df h.mean_tree
    (fun j hj _ hy _ hz eq => congrArg (W*·) (hr j hj _ hy _ hz eq)) du
    (fun t ht => (trees.2 t ht).1.mean_tree)

end SectionAverage

section TreeScale

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma AverageTree.times (h : AverageTree N E f) (a : V) :
    AverageTree N (a*E) (fun z => a*f z) := by
  constructor
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := a) (h.1 z hz lz)
    simpa only [mul_add,mul_zero,add_zero,zero_add,mul_left_comm] using le
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := a) (h.2 z hz lz)
    simpa only [mul_add,mul_zero,add_zero,zero_add,mul_left_comm] using le

lemma AverageTree.gap (h : AverageTree N E f) (k : AverageTree N F g) :
    GapTree N (E+F) f g := by
  have t := h.1.add k.2
  simpa only [add_zero,zero_add] using t

lemma AverageTree.bound (hn : Exponential n N)
    (df : Graph₁ f) (dg : Graph₁ g)
    (h : AverageTree N E f) (k : AverageTree N F g)
    (eq : ∀ i < N, f (N+i) = g (N+i)) : ¬ Apart (n*(E+F)) (f 1) (g 1) := by
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  have leaf (z : V) (hz : N ≤ z) (lt : z < 2*N) : f z = g z := by
    have e : N+(z-N) = z := by rw [add_comm,sub_add_self_of_le hz]
    have hi : z-N < N := (add_lt_add_iff_left N).mp (by rwa [e,← two_mul])
    simpa only [e] using eq (z-N) hi
  have left := (h.gap k).root hn (d := 0) (fun i hi l => (leaf i hi l).le.trans le_self_add)
  have right := (k.gap h).root hn (d := 0) (fun i hi l => (leaf i hi l).ge.trans le_self_add)
  rw [zero_add] at left
  rw [zero_add,add_comm F E] at right
  exact fun bad => bad.elim left.not_gt right.not_gt

end TreeScale

section ExactComparison

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma tree_scale_def (df : Graph₁ f) (a : V) :
    Graph₁ (fun i => a*f i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  definability

theorem Estimates.exact_count (h : Estimates A n N D W r) (hr : SuffixOnly n N r)
    (hn : Exponential n N) (cnt : CountOf N A b) :
    ¬ Apart (n*(N*D)) (N*(W*r n 0)) ((W*D)*b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨R,run,rfl⟩ := cnt
  have := run.bounded
  have := run.formula
  have := h.bounded
  have := h.formula
  have dn := node_defined (R := R) N
  have dr : Graph₁ (asTree hn W r) := by unfold asTree; definability
  have ex : AverageTree N 0 (node N R) := by
    constructor <;> intro z hz lz <;> simp [node_step hn.range_pow2 run hz lz]
  have e := AverageTree.bound hn (tree_scale_def dr N) (tree_scale_def dn (W*D))
    ((h.tree hn).tree.times N) (times_exact ex (W*D)) (fun i hi => by
      rw [(h.tree hn).leaf _ hi,node_leaf hn.range_pow2 run hi]
      ac_rfl)
  have root : asTree hn W r 1 = W*r n 0 := by
    rw [asTree,log_one,sub_zero,hr.root (padded_spec hn 1).1 hn.range_pos]
  rwa [add_zero,root,node_root run] at e

end ExactComparison

section InitialDensity

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma full_initial_count (ha : a ≤ N) : CountOf N (fun i => i < a) a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dg : Relativized.level.DefinableRel (fun z i => (i ≤ a ∧ z=i) ∨ (a<i ∧ z=a)) := by definability
  have d : Relativized.level.DefinableFunction₁ (fun i => min i a) := by
    apply dg.of_iff
    intro w
    rcases le_or_gt (w 1) a with l | l
    · simp [l,l.not_gt]
    · simp [l,l.not_ge,min_eq_right l.le]
  have db : Bounded₁ (fun i => min i a) := ⟨&a,fun w => min_le_right _ _⟩
  refine ⟨_,⟨db,d,by simp,?_⟩,min_eq_right ha⟩
  intro i _
  rcases lt_or_ge i a with l | l
  · rw [min_eq_left (succ_le_iff_lt.mpr l),min_eq_left l.le]
    simp [truthBit,l]
  · rw [min_eq_right (l.trans le_self_add),min_eq_right l]
    simp [truthBit,l.not_gt]

theorem initial_density (hn : Exponential n N) (ha : a ≤ N)
    (h : Estimates (fun i => i < a) n N D W r) (hr : SuffixOnly n N r) :
    ¬ Apart (n*(N*D)) (N*(W*r n 0)) ((W*D)*a) :=
  h.exact_count hr hn (full_initial_count ha)

theorem point_density (hn : Exponential n N) (ha : a < N)
    (h : Estimates (fun i => i = a) n N D W r) (hr : SuffixOnly n N r) :
    ¬ Apart (n*(N*D)) (N*(W*r n 0)) (W*D) := by
  simpa only [mul_one] using h.exact_count hr hn (count_singleton ha)

theorem subsingleton_density (hn : Exponential n N) (h : Estimates A n N D W r)
    (hr : SuffixOnly n N r) (thin : ∀ i < N, ∀ j < N, A i → A j → i=j) :
    N*(W*r n 0) ≤ W*D+n*(N*D) := by
  by_cases hit : ∃ i < N, A i
  · obtain ⟨a,ha,e⟩ := hit
    have cnt : CountOf N A 1 := by
      apply Sums.congr (count_singleton ha)
      intro i hi
      have eq : i = a ↔ A i := ⟨by rintro rfl; exact e,fun f => thin i hi a ha f e⟩
      exact congrArg _ (propext eq)
    have cap := h.exact_count hr hn cnt
    rw [mul_one] at cap
    exact le_of_not_gt fun bad => cap (.inl bad)
  · have cnt : CountOf N A 0 := (sum_zero N).congr (fun i hi => by
      simp [truthBit,show ¬ A i from fun e => hit ⟨_,hi,e⟩])
    have cap := h.exact_count hr hn cnt
    rw [mul_zero] at cap
    exact (le_of_not_gt (fun bad => cap (.inl bad))).trans
      (add_le_add_left (Arithmetic.zero_le _) _)

end InitialDensity

section OddProduct

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i l u v : V} {F₀ F₁ G₀ G₁ : V → V}

def AxisFlip (n j y z : V) : Prop := DiffersOnly n j y z ∧ digit j y ≠ digit j z

def OddAt (n N j : V) (f g : V → V) : Prop :=
  ∀ y < N, ∀ z < N, AxisFlip n j y z → f y = g z ∧ g y = f z

def EvenAt (n N j : V) (f g : V → V) : Prop :=
  ∀ y < N, ∀ z < N, AxisFlip n j y z → f y = f z ∧ g y = g z

lemma axis_mask (hn : Exponential n N) (hj : j < n) :
    ∃ a < N, ∀ y < N, AxisFlip n j y (xorWord n N y a) := by
  obtain ⟨a,ha,flip⟩ := one_flip hn hj
  refine ⟨a,ha,fun y hy => ⟨(flip y hy).1,?_⟩⟩
  have e := (flip y hy).2
  intro eq
  rw [← eq] at e
  exact iff_not_self e

lemma odd_even_pair (hn : Exponential n N) (hj : j < n)
    (odd : OddAt n N j F₀ F₁) (even : EvenAt n N j G₀ G₁) :
    ∃ a, PairEqual n N a (fun y => F₀ y*G₀ y+F₁ y*G₁ y)
      (fun y => F₀ y*G₁ y+F₁ y*G₀ y) := by
  obtain ⟨a,_,flip⟩ := axis_mask hn hj
  refine ⟨a,?_⟩
  intro y hy
  obtain ⟨e,h⟩ := odd y hy _ (xor_bits hn hy a).1 (flip y hy)
  obtain ⟨p,q⟩ := even y hy _ (xor_bits hn hy a).1 (flip y hy)
  dsimp only
  rw [p,q,e,h]
  ac_rfl

theorem flip_orthogonal (hn : Exponential n N) (hj : j < n)
    (cancel : (OddAt n N j F₀ F₁ ∧ EvenAt n N j G₀ G₁) ∨
      (OddAt n N j G₀ G₁ ∧ EvenAt n N j F₀ F₁))
    (h : MeanTree n N E (fun y => F₀ y*G₀ y+F₁ y*G₁ y) r)
    (k : MeanTree n N F (fun y => F₀ y*G₁ y+F₁ y*G₀ y) s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s) :
    ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  rcases cancel with ⟨o,e⟩ | ⟨o,e⟩
  · obtain ⟨a,t⟩ := odd_even_pair hn hj o e
    exact h.pair_compare k hr hs hn t
  · obtain ⟨a,t⟩ := odd_even_pair hn hj o e
    apply h.pair_compare k hr hs hn (a := a)
    intro y hy
    exact (Eq.trans (by dsimp only; ac_rfl) ((t y hy).trans (by dsimp only; ac_rfl)))

end OddProduct

section RevealDifference

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i l u v : V} {F₀ F₁ G₀ G₁ : V → V}

def RevealAt (n N j : V) (f g : V → V) : Prop :=
  ∀ y < N, ∀ z < N, (∀ i < n, j < i → digit i y = digit i z) →
    (digit j y = digit j z → f y = f z ∧ g y = g z) ∧
    (digit j y ≠ digit j z → f y = g z ∧ g y = f z)

lemma flip_distinct {x : V} (h : digit i x ≠ digit i y) (k : digit i x ≠ digit i z) :
    digit i y = digit i z := by
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with a | a <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with b | b <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with c | c <;>
      simp [a,b,c] at h k ⊢

theorem suffix_difference (hn : Exponential n N) (hj : j < n) (hr : SuffixOnly n N r)
    (flip : ∀ y < N, AxisFlip n j y (xorWord n N y a)) :
    RevealAt n N j (r j) (fun y => r j (xorWord n N y a)) := by
  intro y hy z hz prior
  have cmp {x t : V} (hx : x < N) (ht : t < N)
      (ex : ∀ i < n, j < i → digit i y = digit i x)
      (et : ∀ i < n, j < i → digit i z = digit i t)
      (eq : digit j x = digit j t) : r j x = r j t := by
    apply hr j hj.le x hx t ht
    intro i hi le
    rcases le.eq_or_lt with rfl | l
    · rw [eq]
    · rw [← ex i hi l,← et i hi l,prior i hi l]
  have fy := flip y hy
  have fz := flip z hz
  have ey := fun i hi (l : j < i) => fy.1 i hi l.ne'
  have ez := fun i hi (l : j < i) => fz.1 i hi l.ne'
  have ly := (xor_bits hn hy a).1
  have lz := (xor_bits hn hz a).1
  constructor
  · intro e
    exact ⟨cmp hy hz (fun _ _ _ => rfl) (fun _ _ _ => rfl) e,
      cmp ly lz ey ez (flip_distinct fy.2 (e.symm ▸ fz.2))⟩
  · intro e
    exact ⟨cmp hy lz (fun _ _ _ => rfl) ez (flip_distinct e.symm fz.2),
      cmp ly hz ey (fun _ _ _ => rfl) (flip_distinct fy.2 e)⟩

lemma RevealAt.odd (h : RevealAt n N j f g) : OddAt n N j f g :=
  fun y hy z hz e => (h y hy z hz (fun _ hi lt => e.1 _ hi lt.ne')).2 e.2

lemma RevealAt.even (h : RevealAt n N j f g) (hj : j < n) (lt : i < j) : EvenAt n N i f g :=
  fun y hy z hz e => (h y hy z hz (fun _ hi l => e.1 _ hi (lt.trans l).ne')).1 (e.1 j hj lt.ne')

end RevealDifference

section RevealOrder

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}

noncomputable def axis (n b i : V) := n-(b+2*i+1)

lemma axis_rank (hb : b < 2) (hi : i < l) :
    axis (2*l) b i+(b+2*i+1) = 2*l :=
  sub_add_self_of_le (succ_le_iff_lt.mpr (pack_lt hb hi))

lemma axis_lt (hb : b < 2) (hi : i < l) : axis (2*l) b i < 2*l := by
  apply succ_le_iff_lt.mp
  apply le_trans _ (axis_rank hb hi).le
  exact add_le_add_right le_add_self _

lemma axis_order (hb : b < 2) (hc : c < 2) (hi : i < j) (hj : j < l) :
    axis (2*l) c j < axis (2*l) b i := by
  have rank : b+2*i < c+2*j := (pack_lt hb hi).trans_le le_add_self
  by_contra! h
  have bad := add_lt_add_of_le_of_lt h (add_lt_add_left rank 1)
  rw [axis_rank hb (hi.trans hj),axis_rank hc hj] at bad
  exact lt_irrefl _ bad

lemma axis_inj (hb : b < 2) (hc : c < 2) (hi : i < l) (hj : j < l)
    (eq : axis (2*l) b i = axis (2*l) c j) : b = c ∧ i = j := by
  have left := axis_rank hb hi
  rw [eq] at left
  have h : b+2*i = c+2*j := add_right_cancel (add_left_cancel (left.trans (axis_rank hc hj).symm))
  exact ⟨(low_pack hb i).symm.trans ((congrArg (·%2) h).trans (low_pack hc j)),
    (high_pack hb i).symm.trans ((congrArg (·/2) h).trans (high_pack hc j))⟩

lemma axis_ne (hb : b < 2) (hc : c < 2) (hi : i < l) (hj : j < l)
    (ne : b ≠ c) : axis (2*l) b i ≠ axis (2*l) c j :=
  fun eq => ne (axis_inj hb hc hi hj eq).1

lemma axis_before (hb : b < 2) (hj : j < l)
    (e : axis (2*l) b i ≤ axis (2*l) b j) : j ≤ i :=
  le_of_not_gt (fun h => e.not_gt (axis_order hb hb h hj))

end RevealOrder

section ShiftShear

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}

def InWord (l b x : V) : Prop := ∃ i < l, x = axis (2*l) b i

def ShiftControl (l b c d x y : V) : Prop :=
  ∃ i < l, x = axis (2*l) b i ∧ i+d < l ∧ digit (axis (2*l) c (i+d)) y = 1

instance shift_defined (l b c d : V) : Relativized.level.DefinableRel (ShiftControl l b c d) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ShiftControl axis
  definability

theorem shift_block (hb : b < 2) (hc : c < 2) (ne : b ≠ c) (l d N : V) :
    BlockControl (2*l) N (InWord l b) (ShiftControl l b c d) := by
  constructor
  · rintro _ _ _ _ ⟨i,hi,e,_⟩
    exact ⟨i,hi,e⟩
  intro y _ z _ same x _
  have unchanged {t : V} (ht : t < l) :
      digit (axis (2*l) c t) y = digit (axis (2*l) c t) z := by
    apply same _ (axis_lt hc ht)
    rintro ⟨i,hi,e⟩
    exact axis_ne hc hb ht hi ne.symm e
  constructor
  · rintro ⟨i,hi,e,lt,on⟩
    exact ⟨i,hi,e,lt,(unchanged lt).symm.trans on⟩
  · rintro ⟨i,hi,e,lt,on⟩
    exact ⟨i,hi,e,lt,(unchanged lt).trans on⟩

theorem shift_shear (hn : Exponential (2*l) N) (hb : b < 2) (hc : c < 2)
    (ne : b ≠ c) (d : V) :
    ∃ T, Graph₁ T ∧ BlockShear (2*l) N (ShiftControl l b c d) T ∧
      ∀ y < N, T (T y) = y :=
  block_shear_exists hn inferInstance (shift_block hb hc ne l d N)

theorem shift_control_iff (hb : b < 2) (hi : i < l) (c d y : V) :
    ShiftControl l b c d (axis (2*l) b i) y ↔
      i+d < l ∧ digit (axis (2*l) c (i+d)) y = 1 := by
  constructor
  · rintro ⟨j,hj,e,v⟩
    rwa [← (axis_inj hb hb hi hj e).2] at v
  · exact fun h => ⟨i,hi,rfl,h⟩

end ShiftShear

section ShiftSupport

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}

lemma same_digit_by_one {x : V} (h : digit x y = 1 ↔ digit x z = 1) :
    digit x y = digit x z := by
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one x y) with a | a <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one x z) with b | b <;> simp [a,b] at h ⊢

lemma shift_preserves_bit (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hc : c < 2) (hy : y < N) (hz : z < N) (flip : AxisFlip (2*l) j y z)
    (hi : i < 2*l) (other : i ≠ j)
    (clear : ∀ k < l, i = axis (2*l) b k → k+d < l → axis (2*l) c (k+d) ≠ j) :
    digit i (T y) = digit i (T z) := by
  have ctrl : ShiftControl l b c d i y ↔ ShiftControl l b c d i z := by
    constructor
    · rintro ⟨k,hk,e,lt,on⟩
      exact ⟨k,hk,e,lt,(flip.1 _ (axis_lt hc lt) (clear _ hk e lt)).symm.trans on⟩
    · rintro ⟨k,hk,e,lt,on⟩
      exact ⟨k,hk,e,lt,(flip.1 _ (axis_lt hc lt) (clear _ hk e lt)).trans on⟩
  apply same_digit_by_one
  rw [(act y hy).2 i hi,(act z hz).2 i hi,ctrl,flip.1 i hi other]

theorem shift_prefix (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hc : c < 2)
    (hy : y < N) (hz : z < N) (flip : AxisFlip (2*l) j y z)
    (src : j ≤ axis (2*l) b i)
    (miss : ∀ k < i, k+d < l → axis (2*l) c (k+d) ≠ j) :
    ∀ x < 2*l, axis (2*l) b i < x → digit x (T y) = digit x (T z) := by
  intro x hx gt
  apply shift_preserves_bit act hc hy hz flip hx (src.trans_lt gt).ne'
  rintro k hk rfl lt
  have le := axis_before hb hk gt.le
  exact miss k (lt_of_le_of_ne le (by rintro rfl; exact lt_irrefl _ gt)) lt

theorem shift_toggle (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hi : i < l) (top : i+d < l) (hy : y < N) :
    digit (axis (2*l) b i) (T y) = 1 ↔
      digit (axis (2*l) b i) y ≠ digit (axis (2*l) c (i+d)) y := by
  rw [(act y hy).2 _ (axis_lt hb hi),shift_control_iff hb hi]
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one (axis (2*l) b i) y) with f | f <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one (axis (2*l) c (i+d)) y) with g | g <;>
      simp [f,g,top,axis_lt hb hi]

end ShiftSupport

section ShiftOdd

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}

lemma xor_change_left {x y z : V} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ne : x ≠ y) : ¬ (x ≠ z ↔ y ≠ z) := by
  rcases le_one_iff_eq_zero_or_one.mp hx with a | a <;>
    rcases le_one_iff_eq_zero_or_one.mp hy with t | t <;>
    rcases le_one_iff_eq_zero_or_one.mp hz with w | w <;> simp [a,t,w] at ne ⊢

theorem shift_odd (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hc : c < 2) (ne : b ≠ c) (hd : 0 < d) (top : i+d < l)
    (h : RevealAt (2*l) N (axis (2*l) b i) f g)
    (which : j = axis (2*l) b i ∨ j = axis (2*l) c (i+d)) :
    OddAt (2*l) N j (fun y => f (T y)) (fun y => g (T y)) := by
  have early : i < i+d := by simpa using add_lt_add_right hd i
  have hi := early.trans top
  have diff := axis_ne hb hc hi top ne
  intro y hy z hz flip
  have src : j ≤ axis (2*l) b i := by
    rcases which with rfl | rfl
    · exact le_rfl
    · exact (axis_order hb hc early top).le
  have miss (k : V) (hk : k < i) (lt : k+d < l) : axis (2*l) c (k+d) ≠ j := by
    rcases which with rfl | rfl
    · exact axis_ne hc hb lt hi ne.symm
    · exact (axis_order hc hc (add_lt_add_left hk d) top).ne'
  apply (h _ (act y hy).1 _ (act z hz).1 (shift_prefix act hb hc hy hz flip src miss)).2
  intro eq
  have q : digit (axis (2*l) b i) (T y) = 1 ↔ digit (axis (2*l) b i) (T z) = 1 := by rw [eq]
  rw [shift_toggle act hb hi top hy,shift_toggle act hb hi top hz] at q
  rcases which with rfl | rfl
  · rw [flip.1 _ (axis_lt hc top) diff.symm] at q
    exact xor_change_left (digit_le_one _ _) (digit_le_one _ _) (digit_le_one _ _) flip.2 q
  · rw [flip.1 _ (axis_lt hb hi) diff,ne_comm (a := digit (axis (2*l) b i) z),
      ne_comm (a := digit (axis (2*l) b i) z)] at q
    exact xor_change_left (digit_le_one _ _) (digit_le_one _ _) (digit_le_one _ _) flip.2 q

end ShiftOdd

section ShiftEven

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}

theorem shift_even (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hc : c < 2) (hd : 0 < d) (top : i+d < l)
    (h : RevealAt (2*l) N (axis (2*l) b i) f g)
    (late : j < axis (2*l) b i)
    (miss : ∀ k ≤ i, k+d < l → axis (2*l) c (k+d) ≠ j) :
    EvenAt (2*l) N j (fun y => f (T y)) (fun y => g (T y)) := by
  have early : i < i+d := by simpa using add_lt_add_right hd i
  have hi := early.trans top
  intro y hy z hz flip
  have prior := shift_prefix act hb hc hy hz flip late.le (fun k hk => miss k hk.le)
  apply (h _ (act y hy).1 _ (act z hz).1 prior).1
  apply shift_preserves_bit act hc hy hz flip (axis_lt hb hi) late.ne'
  intro k hk eq lt
  exact miss k (axis_before hb hk eq.le) lt

theorem shift_even_later (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hc : c < 2) (hd : 0 < d) (top : i+d < l)
    (h : RevealAt (2*l) N (axis (2*l) b i) f g)
    (late : j < axis (2*l) c (i+d)) :
    EvenAt (2*l) N j (fun y => f (T y)) (fun y => g (T y)) := by
  have early : i < i+d := by simpa using add_lt_add_right hd i
  apply shift_even act hb hc hd top h (late.trans (axis_order hb hc early top))
  intro k hk _
  rcases hk.eq_or_lt with rfl | lt
  · exact late.ne'
  · exact (late.trans (axis_order hc hc (add_lt_add_left lt d) top)).ne'

theorem shift_even_source (act : BlockShear (2*l) N (ShiftControl l b c d) T)
    (hb : b < 2) (hc : c < 2) (ne : b ≠ c) (hd : 0 < d) (top : i+d < l)
    (h : RevealAt (2*l) N (axis (2*l) b i) f g)
    (later : i < j) (hj : j < l) :
    EvenAt (2*l) N (axis (2*l) b j) (fun y => f (T y)) (fun y => g (T y)) :=
  shift_even act hb hc hd top h (axis_order hb hb later hj)
    (fun _ _ lt => axis_ne hc hb lt hj ne.symm)

end ShiftEven

section ShiftCancellation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}

lemma other_lane_unique (hb : b < 2) (hc : c < 2) (hu : u < 2) (ne : b ≠ c) (nu : u ≠ c) :
    b = u := by
  rw [← one_add_one_eq_two,lt_succ_iff_le] at hb hc hu
  rcases le_one_iff_eq_zero_or_one.mp hb with t | t <;>
    rcases le_one_iff_eq_zero_or_one.mp hc with r | r <;>
    rcases le_one_iff_eq_zero_or_one.mp hu with w | w <;> grind

def CancelAxis (n N : V) (f g f' g' : V → V) : Prop :=
  ∃ k < n, (OddAt n N k f g ∧ EvenAt n N k f' g') ∨
    (OddAt n N k f' g' ∧ EvenAt n N k f g)

theorem shift_cancel
    (t : BlockShear (2*l) N (ShiftControl l b c d) T)
    (w : BlockShear (2*l) N (ShiftControl l u v e) U)
    (hb : b < 2) (hc : c < 2) (bc : b ≠ c) (hd : 0 < d) (ti : i+d < l)
    (hu : u < 2) (hv : v < 2) (uv : u ≠ v) (he : 0 < e) (tj : j+e < l)
    (h : RevealAt (2*l) N (axis (2*l) b i) f g)
    (q : RevealAt (2*l) N (axis (2*l) u j) f' g')
    (diff : ¬ (b=u ∧ i=j ∧ d=e)) :
    CancelAxis (2*l) N (fun y => f (T y)) (fun y => g (T y))
      (fun y => f' (U y)) (fun y => g' (U y)) := by
  rcases lt_trichotomy (axis (2*l) c (i+d)) (axis (2*l) v (j+e)) with lt | eq | gt
  · exact ⟨_,axis_lt hc ti,.inl ⟨shift_odd t hb hc bc hd ti h (.inr rfl),
      shift_even_later w hu hv he tj q lt⟩⟩
  · obtain ⟨rfl,same⟩ := axis_inj hc hv ti tj eq
    have := other_lane_unique hb hc hu bc uv
    subst u
    rcases lt_trichotomy i j with lt | rfl | gt
    · have hj : j < l := le_self_add.trans_lt tj
      exact ⟨_,axis_lt hb hj,.inr ⟨shift_odd w hb hc bc he tj q (.inl rfl),
        shift_even_source t hb hc bc hd ti h lt hj⟩⟩
    · exact (diff ⟨rfl,rfl,add_left_cancel same⟩).elim
    · have hi : i < l := le_self_add.trans_lt ti
      exact ⟨_,axis_lt hb hi,.inl ⟨shift_odd t hb hc bc hd ti h (.inl rfl),
        shift_even_source w hb hc bc he tj q gt hi⟩⟩
  · exact ⟨_,axis_lt hv tj,.inr ⟨shift_odd w hu hv uv he tj q (.inr rfl),
      shift_even_later t hb hc hd ti h gt⟩⟩

theorem CancelAxis.orthogonal (h : CancelAxis n N f g f' g') (hn : Exponential n N)
    (a : MeanTree n N E (fun y => f y*f' y+g y*g' y) r)
    (w : MeanTree n N F (fun y => f y*g' y+g y*f' y) s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s) :
    ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  obtain ⟨_,hk,cancel⟩ := h
  exact flip_orthogonal hn hk cancel a w hr hs

end ShiftCancellation

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
