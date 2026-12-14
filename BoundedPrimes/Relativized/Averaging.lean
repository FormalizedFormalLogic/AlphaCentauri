import BoundedPrimes.Relativized.Fields
import BoundedPrimes.Relativized.PackSum
import BoundedPrimes.Relativized.Passes
import BoundedPrimes.Relativized.Totals

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section SuffixTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N D W j y z : V} {A : V → Prop} {r : V → V → V}

def SameSuffix (n j y z : V) : Prop :=
  ∀ i < n, j ≤ i → (digit i y = 1 ↔ digit i z = 1)

def SuffixOnly (n N : V) (r : V → V → V) : Prop :=
  ∀ j ≤ n, ∀ y < N, ∀ z < N, SameSuffix n j y z → r j y = r j z

def ClearLow (n N j y z : V) : Prop :=
  z < N ∧ ∀ i < n, digit i z = 1 ↔ j ≤ i ∧ digit i y = 1

theorem clear_exists (hn : Exponential n N) (j y : V) : ∃! z, ClearLow n N j y z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun i => j ≤ i ∧ digit i y = 1) := by definability
  exact bit_comprehension (P := fun i => j ≤ i ∧ digit i y = 1) hn

noncomputable def clearLow (hn : Exponential n N) (j y : V) :=
  Classical.choose! (clear_exists hn j y)

lemma clear_spec (hn : Exponential n N) (j y : V) : ClearLow n N j y (clearLow hn j y) :=
  (Classical.choose!_eq_iff_right (clear_exists hn j y)).mp rfl

theorem clear_defined (hn : Exponential n N) : Graph₂ (clearLow hn) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel₃ (fun z j y => ClearLow n N j y z) := by unfold ClearLow; definability
  exact ⟨⟨&N,fun v => (clear_spec hn (v 0) (v 1)).1.le⟩,
    d.of_iff (fun _ => Classical.choose!_eq_iff_right _)⟩

lemma clear_force (hn : Exponential n N) {b : Prop} (h : Force n j y z b) :
    Force n j (clearLow hn (j+1) y) (clearLow hn j z) b := by
  intro i hi
  rw [(clear_spec hn _ _).2 i hi,(clear_spec hn _ _).2 i hi,h i hi]
  rcases lt_trichotomy i j with l | rfl | l
  · simp [l.not_ge,l.ne,(l.trans (lt_add_one j)).not_ge]
  · simp
  · simp [l.le,l.ne',succ_le_iff_lt.mpr l]

theorem Estimates.canonical (h : Estimates A n N D W r) (hn : Exponential n N) :
    ∃ t, Estimates A n N D W t ∧ SuffixOnly n N t := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  have := (clear_defined hn).1
  have := (clear_defined hn).2
  have d : Graph₂ (fun j y => r j (clearLow hn j y)) := by definability
  refine ⟨fun j y => r j (clearLow hn j y),⟨d.1,d.2,fun j hj _ _ => h.range j hj _ (clear_spec hn _ _).1,?_,?_⟩,?_⟩
  · intro y hy
    have e : clearLow hn 0 y = y := (clear_exists hn 0 y).unique (clear_spec hn _ _)
      ⟨hy,fun i _ => by simp⟩
    rw [e,h.leaves y hy]
  · intro j hj y _ l _ u _ hl hu
    exact h.step j hj _ (clear_spec hn _ _).1 _ (clear_spec hn _ _).1 _ (clear_spec hn _ _).1
      (clear_force hn hl) (clear_force hn hu)
  · intro j _ y _ z _ same
    apply congrArg (r j)
    apply word_ext hn (clear_spec hn _ _).1 (clear_spec hn _ _).1
    intro i hi
    rw [(clear_spec hn _ _).2 i hi,(clear_spec hn _ _).2 i hi]
    exact and_congr_right (same i hi)

end SuffixTree

section ParameterTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N k K j i t y z D W X : V} {A : V → V → Prop} {r : V → V → V}

lemma low_digit (hn : Exponential n N) (hy : y < N) (hi : i < n) (t : V) :
    digit i (y+N*t) = digit i y := by
  rw [← digit_mod_field hn hi,low_pack hy]

lemma high_digit (hn : Exponential n N) (hk : Exponential k K) (hy : y < N)
    (lo : n ≤ i) (hi : i < n+k) (t : V) : digit i (y+N*t) = digit (i-n) t := by
  have eq : n+(i-n) = i := by rw [add_comm,sub_add_self_of_le lo]
  have lt : i-n < k := (add_lt_add_iff_left n).mp (by rwa [eq])
  obtain ⟨u,⟨_,hu⟩,_⟩ := power_initial_segment hk lt.le
  have h : digit (i-n) ((y+N*t)/N) = digit (n+(i-n)) (y+N*t) := by
    rw [digit_eq hu,digit_eq (hn.add_mul hu),Arithmetic.div_mul]
  rwa [high_pack hy,eq,eq_comm] at h

lemma pack_force (hn : Exponential n N) (hk : Exponential k K) (hj : j < n)
    (hy : y < N) (hz : z < N) {b : Prop} (e : Force n j y z b) (t : V) :
    Force (n+k) j (y+N*t) (z+N*t) b := by
  intro i hi
  rcases lt_or_ge i n with h | h
  · rw [low_digit hn hy h,low_digit hn hz h]
    exact e i h
  · have ne := (hj.trans_le h).ne'
    rw [high_digit hn hk hy h hi,high_digit hn hk hz h hi]
    simp [ne]

lemma pack_suffix (hn : Exponential n N) (hk : Exponential k K)
    (hy : y < N) (hz : z < N) (e : SameSuffix n j y z) (t : V) :
    SameSuffix (n+k) j (y+N*t) (z+N*t) := by
  intro i hi ge
  rcases lt_or_ge i n with h | h
  · rw [low_digit hn hy h,low_digit hn hz h]
    exact e i h ge
  · rw [high_digit hn hk hy h hi,high_digit hn hk hz h hi]

def FamilyTree (A : V → V → Prop) (n N K D W : V) (u : V → V → V → V) : Prop :=
  Graph₃ u ∧ ∀ t < K, Estimates (A t) n N D W (u t) ∧ SuffixOnly n N (u t)

theorem slice_tree (hn : Exponential n N) (hk : Exponential k K)
    (h : Estimates (fun z => A (z/N) (z%N)) (n+k) (N*K) D W r)
    (suffix : SuffixOnly (n+k) (N*K) r) :
    FamilyTree A n N K D W (fun t j y => r j (y+N*t)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  refine ⟨by definability,?_⟩
  intro t ht
  have dt : Graph₂ (fun j y => r j (y+N*t)) := by definability
  refine ⟨⟨dt.1,dt.2,?_,?_,?_⟩,?_⟩
  · exact fun j hj _ hy => h.range j (hj.trans le_self_add) _ (pack_lt hy ht)
  · intro y hy
    change r 0 (y+N*t) = _
    rw [h.leaves _ (pack_lt hy ht),high_pack hy,low_pack hy]
  · intro j hj y hy l hl u hu el eu
    exact h.step j (hj.trans_le le_self_add) _ (pack_lt hy ht) _ (pack_lt hl ht) _
      (pack_lt hu ht) (pack_force hn hk hj hy hl el t) (pack_force hn hk hj hy hu eu t)
  · intro j hj y hy z hz e
    exact suffix j (hj.trans le_self_add) _ (pack_lt hy ht) _ (pack_lt hz ht)
      (pack_suffix hn hk hy hz e t)

end ParameterTree

section MeanTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

structure MeanTree (n N E : V) (f : V → V) (r : V → V → V) : Prop where
  graph : Graph₂ r
  leaf : ∀ y < N, r 0 y = f y
  upper : ∀ j < n, ∀ y < N, ∀ l < N, ∀ h < N, Force n j y l False → Force n j y h True →
    2*r (j+1) y ≤ r j l + r j h + 2*E
  lower : ∀ j < n, ∀ y < N, ∀ l < N, ∀ h < N, Force n j y l False → Force n j y h True →
    r j l + r j h ≤ 2*r (j+1) y + 2*E

theorem Estimates.mean_tree (h : Estimates A n N D W r) :
    MeanTree n N D (fun y => W*D*truthBit (A y)) (fun j y => W*r j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  refine ⟨by definability,?_,?_,?_⟩
  · intro y hy
    rw [h.leaves y hy,mul_assoc]
  · intro j hj y hy l hl u hu lo hi
    exact le_of_not_gt fun e => h.step j hj y hy l hl u hu lo hi (.inl e)
  · intro j hj y hy l hl u hu lo hi
    exact le_of_not_gt fun e => h.step j hj y hy l hl u hu lo hi (.inr e)

lemma constant_tree (n N a : V) : MeanTree n N 0 (fun _ => a) (fun _ _ => a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  exact ⟨by definability,fun _ _ => rfl,by simp [two_mul],by simp [two_mul]⟩

theorem MeanTree.scale (h : MeanTree n N E f r) (a : V) :
    MeanTree n N (a*E) (fun y => a*f y) (fun j y => a*r j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  refine ⟨by definability,fun y hy => congrArg (a*·) (h.leaf y hy),?_,?_⟩
  · intro j hj y hy l hl u hu lo hi
    simpa only [mul_add,mul_left_comm a 2] using
      (Arithmetic.mul_le_mul_left (h.upper j hj y hy l hl u hu lo hi) :
        a*(2*r (j+1) y) ≤ a*(r j l+r j u+2*E))
  · intro j hj y hy l hl u hu lo hi
    simpa only [mul_add,mul_left_comm a 2] using
      (Arithmetic.mul_le_mul_left (h.lower j hj y hy l hl u hu lo hi) :
        a*(r j l+r j u) ≤ a*(2*r (j+1) y+2*E))

end MeanTree

section MeanComparison

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma propagate_pair {l u v w : V} (left : 2*y ≤ l+u+2*E)
    (right : v+w ≤ 2*z+2*F) (lo : l ≤ v+(a+j*(E+F))) (hi : u ≤ w+(a+j*(E+F))) :
    y ≤ z+(a+(j+1)*(E+F)) := by
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  calc
    _ ≤ _ := left
    _ ≤ (v+(a+j*(E+F)))+(w+(a+j*(E+F)))+2*E := add_le_add_left (add_le_add lo hi) _
    _ = (v+w)+(2*(a+j*(E+F))+2*E) := by grind
    _ ≤ (2*z+2*F)+(2*(a+j*(E+F))+2*E) := add_le_add_left right _
    _ = _ := by grind

theorem MeanTree.compare (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hn : Exponential n N) (base : ∀ y < N, f y ≤ g y+a) (hj : j ≤ n) :
    ∀ y < N, r j y ≤ s j y + (a+j*(E+F)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := k.graph.1
  have := k.graph.2
  induction j using Relativized.succ_induction
  · definability
  case zero =>
    intro y hy
    simpa only [h.leaf y hy,k.leaf y hy,zero_mul,add_zero] using base y hy
  case succ i ih =>
    intro y hy
    have lt := succ_le_iff_lt.mp hj
    obtain ⟨l,⟨hl,lo⟩,_⟩ := force_exists hn i y False
    obtain ⟨u,⟨hu,hi⟩,_⟩ := force_exists hn i y True
    exact propagate_pair (h.upper i lt y hy l hl u hu lo hi)
      (k.lower i lt y hy l hl u hu lo hi) (ih lt.le l hl) (ih lt.le u hu)

theorem Estimates.monotone {B : V → Prop} (h : Estimates A n N D W r)
    (k : Estimates B n N D W s) (hn : Exponential n N)
    (incl : ∀ y < N, A y → B y) (hj : j ≤ n) (hy : y < N) :
    W*r j y ≤ W*s j y + j*(D+D) := by
  have base (i : V) (hi : i < N) : W*D*truthBit (A i) ≤ W*D*truthBit (B i)+0 := by
    by_cases e : A i
    · simp [truthBit,e,incl i hi e]
    · simp [truthBit,e]
  simpa only [zero_add] using h.mean_tree.compare k.mean_tree hn base hj y hy

end MeanComparison

section MeanSum

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {u : V → V → V → V} {v : V → V → V} {e : V → V}

lemma permute_family (du : Graph₃ u) :
    Graph₃ (fun j y t => u t j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

lemma family_column (du : Graph₃ u) (j y : V) :
    Graph₁ (fun t => u t j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

theorem Brief.mean_sum (l : Brief k) (du : Graph₃ u)
    (de : Graph₁ e) (h : ∀ t < k, MeanTree n N (e t) (v t) (u t)) :
    MeanTree n N (total k e) (fun y => total k (fun t => v t y))
      (fun j y => total k (fun t => u t j y)) := by
  have sum (j y : V) := l.tot (family_column du j y)
  refine ⟨l.family₂ (permute_family du),?_,?_,?_⟩
  · intro y hy
    exact ((sum 0 y).congr (g := fun t => v t y) (fun t ht => (h t ht).leaf y hy)).total_eq.symm
  · intro j hj y hy a ha b hb lo hi
    exact ((sum (j+1) y).scale 2).mono
      (((sum j a).add (sum j b)).add ((l.tot de).scale 2))
      (fun t ht => (h t ht).upper j hj y hy a ha b hb lo hi)
  · intro j hj y hy a ha b hb lo hi
    exact ((sum j a).add (sum j b)).mono
      (((sum (j+1) y).scale 2).add ((l.tot de).scale 2))
      (fun t ht => (h t ht).lower j hj y hy a ha b hb lo hi)

theorem Brief.weighted_tree (l : Brief k) (du : Graph₃ u)
    (df : Graph₁ f) (h : ∀ t < k, MeanTree n N E (v t) (u t)) :
    MeanTree n N (total k f * E) (fun y => total k (fun t => f t*v t y))
      (fun j y => total k (fun t => f t*u t j y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  have := df.1
  have := df.2
  rw [← l.right_times df E]
  exact l.mean_sum (v := fun t y => f t*v t y) (u := fun t j y => f t*u t j y)
    (by definability) (by definability) (fun t ht => (h t ht).scale (f t))

end MeanSum

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
