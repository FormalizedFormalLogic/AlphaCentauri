import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Fields
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Moments
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Hardness
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Curves

/-!
# Comparison

Fixed-point averaging, supply, comparison and reveal estimates for relativized counting.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

/-! ## Averaging -/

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

end MeanSum

/-! ## Supply -/

section AdditiveCounting

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X n : V} {d C : ℕ}

theorem local_bounds (X : V) (C d : ℕ) : LocalBounds X C d :=
  fun _ _ _ _ S F => ⟨S.miss_bound F,S.list_bound F⟩

theorem additive_counting (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V)*log X) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r :=
  section_six_from_bounds C d hc large length (local_bounds _ _ _) (local_bounds _ _ _)

end AdditiveCounting

section UniformCounting

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N k K j i t y z D W X : V} {A : V → V → Prop} {r : V → V → V}

theorem suffix_counting (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V)*log X) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A →
        ∃ r, Estimates A n N D ((log X)^d) r ∧ SuffixOnly n N r := by
  obtain ⟨N,D,hn,le,pos,cap,mk⟩ := additive_counting C d hc large length
  refine ⟨N,D,hn,le,pos,cap,?_⟩
  intro A dA
  obtain ⟨_,tree⟩ := mk A dA
  exact tree.canonical hn

lemma packed_predicate (dA : Relativized.level.DefinableRel A) (N : V) :
    Relativized.level.DefinablePred (fun z => A (z/N) (z%N)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

theorem uniform_counting (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n+k ≤ (C : V)*log X) :
    ∃ N K D, Exponential n N ∧ Exponential k K ∧ N*K ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → V → Prop, Relativized.level.DefinableRel A →
        ∃ u, FamilyTree A n N K D ((log X)^d) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨M,D,hm,le,pos,cap,mk⟩ := suffix_counting C d hc large length
  obtain ⟨N,⟨_,hn⟩,_⟩ := power_initial_segment hm le_self_add
  obtain ⟨K,⟨_,hk⟩,_⟩ := power_initial_segment hm le_add_self
  have eq := hm.uniq (hn.add_mul hk)
  subst M
  refine ⟨N,K,D,hn,hk,le,pos,cap,?_⟩
  intro A dA
  obtain ⟨r,h,e⟩ := mk (fun z => A (z/N) (z%N)) (packed_predicate dA N)
  exact ⟨_,slice_tree (A := A) hn hk h e⟩

end UniformCounting

/-! ## Comparison -/

section GridAverage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma count_initial_segment (l : Brief k) (ha : a ≤ k) :
    CountOf k (fun t => t < a) a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun t => t < a) := by definability
  have whole := l.choose_count (fun t => t < a)
  have length : a+(k-a) = k := by rw [add_comm,sub_add_self_of_le ha]
  have first : CountOf a (fun t => t < a) (a*1) := (sum_constant a 1).congr
    (fun t ht => by simp [truthBit,ht])
  have last : CountOf (k-a) (fun t => a+t < a) 0 :=
    (sum_zero _).congr (fun t _ => by simp [truthBit,not_lt.mpr (le_self_add : a ≤ a+t)])
  have shifted : CountOf (a+(k-a)) (fun t => t < a) (tally k (fun t => t < a)) := by
    rw [length]; exact whole
  have e := sum_append shifted first last
  rw [mul_one,add_zero] at e
  have count : CountOf k (fun t => t < a) (tally k (fun t => t < a)) := whole
  rwa [e] at count

variable {u : V → V → V → V}

end GridAverage

section XorForce

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma xor_involution (hn : Exponential n N) (hy : y < N) (a : V) :
    xorWord n N (xorWord n N y a) a = y := by
  have ht := (xor_bits hn hy a).1
  apply (xor_difference hn ht hy a).mpr
  have e := (xor_difference hn hy ht a).mp rfl
  exact fun i hi => (e i hi).trans ne_comm

lemma xor_unchanged {i : V} (hn : Exponential n N) (hy : y < N)
    (hi : i < n) (no : digit i a ≠ 1) : digit i (xorWord n N y a) = digit i y := by
  have ht := (xor_bits hn hy a).1
  exact (of_not_not fun h => no (((xor_difference hn hy ht a).mp rfl i hi).mpr (Ne.symm h)))

lemma xor_force (hn : Exponential n N) (hy : y < N) (hz : z < N)
    {b : Prop} (h : Force n j y z b) (a : V) :
    Force n j (xorWord n N y a) (xorWord n N z a) (b ↔ digit j a ≠ 1) := by
  intro i hi
  rw [(xor_bits hn hz a).2 i hi,(xor_bits hn hy a).2 i hi]
  have e := h i hi
  by_cases ij : i = j
  · subst i
    simp only [ne_eq,not_true_eq_false,false_and,true_and,or_false] at e ⊢
    rw [← e]
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j z) with f | f <;>
      rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j a) with g | g <;> simp [f,g]
  · have eq : digit i z = digit i y := by
      rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with f | f <;>
        rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with g | g <;>
          simp [f,g,ij] at e ⊢
    simp [ij,eq]

lemma xor_pair (hn : Exponential n N) (hy : y < N) {l u : V}
    (hl : l < N) (hu : u < N) (lo : Force n j y l False) (hi : Force n j y u True) (a : V) :
    (Force n j (xorWord n N y a) (xorWord n N l a) False ∧
     Force n j (xorWord n N y a) (xorWord n N u a) True) ∨
    (Force n j (xorWord n N y a) (xorWord n N u a) False ∧
     Force n j (xorWord n N y a) (xorWord n N l a) True) := by
  have h := xor_force hn hy hl lo a
  have g := xor_force hn hy hu hi a
  by_cases e : digit j a = 1
  · right; constructor <;> simp [e] at h g <;> assumption
  · left; constructor <;> simp [e] at h g <;> assumption

end XorForce

section XorTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

theorem MeanTree.translate (h : MeanTree n N E f r) (hn : Exponential n N) (a : V) :
    MeanTree n N E (fun y => f (xorWord n N y a)) (fun j y => r j (xorWord n N y a)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  refine ⟨?_,fun _ hy => h.leaf _ (xor_bits hn hy a).1,?_,?_⟩
  · unfold xorWord
    definability
  · intro j hj y hy l hl u hu lo hi
    have e := h.upper j hj _ (xor_bits hn hy a).1
    rcases xor_pair hn hy hl hu lo hi a with ⟨e₀,e₁⟩ | ⟨e₁,e₀⟩
    · exact e _ (xor_bits hn hl a).1 _ (xor_bits hn hu a).1 e₀ e₁
    · rw [add_comm (r j _) (r j _)]
      exact e _ (xor_bits hn hu a).1 _ (xor_bits hn hl a).1 e₁ e₀
  · intro j hj y hy l hl u hu lo hi
    have e := h.lower j hj _ (xor_bits hn hy a).1
    rcases xor_pair hn hy hl hu lo hi a with ⟨e₀,e₁⟩ | ⟨e₁,e₀⟩
    · exact e _ (xor_bits hn hl a).1 _ (xor_bits hn hu a).1 e₀ e₁
    · rw [add_comm (r j _) (r j _)]
      exact e _ (xor_bits hn hu a).1 _ (xor_bits hn hl a).1 e₁ e₀

theorem MeanTree.add (h : MeanTree n N E f r) (k : MeanTree n N F g s) :
    MeanTree n N (E+F) (fun y => f y+g y) (fun j y => r j y+s j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := k.graph.1
  have := k.graph.2
  refine ⟨by definability,fun y hy => congrArg₂ (·+·) (h.leaf y hy) (k.leaf y hy),?_,?_⟩
  · intro j hj y hy l hl u hu lo hi
    rw [mul_add,mul_add 2 E]
    exact (add_le_add (h.upper j hj y hy l hl u hu lo hi)
      (k.upper j hj y hy l hl u hu lo hi)).trans_eq (by ac_rfl)
  · intro j hj y hy l hl u hu lo hi
    rw [mul_add,mul_add 2 E]
    apply le_trans (le_of_eq _) ((add_le_add (h.lower j hj y hy l hl u hu lo hi)
      (k.lower j hj y hy l hl u hu lo hi)).trans_eq (by ac_rfl))
    ac_rfl

end XorTree

section PairComparison

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma SuffixOnly.root (hr : SuffixOnly n N r) (hy : y < N) (hz : z < N) : r n y = r n z :=
  hr n le_rfl _ hy _ hz (fun _ hi he => (hi.not_ge he).elim)

def PairEqual (n N a : V) (f g : V → V) : Prop :=
  ∀ y < N, f y+f (xorWord n N y a) = g y+g (xorWord n N y a)

theorem MeanTree.pair_le (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s)
    (hn : Exponential n N) (eq : PairEqual n N a f g) : r n 0 ≤ s n 0+n*(E+F) := by
  have cmp := (h.add (h.translate hn a)).compare (k.add (k.translate hn a)) hn
    (a := 0) (fun y hy => by rw [add_zero]; exact (eq y hy).le) le_rfl 0 hn.range_pos
  have ha := (xor_bits hn hn.range_pos a).1
  change r n 0+r n (xorWord n N 0 a) ≤ s n 0+s n (xorWord n N 0 a) + _ at cmp
  rw [hr.root ha hn.range_pos,hs.root ha hn.range_pos,zero_add] at cmp
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  rw [two_mul]
  exact cmp.trans_eq (by grind)

theorem MeanTree.pair_compare (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s)
    (hn : Exponential n N) (eq : PairEqual n N a f g) : ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  have x := h.pair_le k hr hs hn eq
  have y := k.pair_le h hs hr hn (a := a) (fun i hi => (eq i hi).symm)
  rw [add_comm F E] at y
  exact fun e => e.elim x.not_gt y.not_gt

def PairAction (n N a : V) (T : V → V) : Prop :=
  ∀ y < N, (T y = y ∧ T (xorWord n N y a) = xorWord n N y a) ∨
    (T y = xorWord n N y a ∧ T (xorWord n N y a) = y)

theorem PairAction.equal {T : V → V} (act : PairAction n N a T)
    (relation : ∀ y < N, g y = f (T y)) (hn : Exponential n N) : PairEqual n N a f g := by
  intro y hy
  rw [relation y hy,relation _ (xor_bits hn hy a).1]
  rcases act y hy with ⟨e,h⟩ | ⟨e,h⟩
  · rw [e,h]
  · rw [e,h,add_comm]

end PairComparison

section ControlledXor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

open Classical in
noncomputable def toggleBy (n N a : V) (P : V → Prop) (y : V) :=
  if P y then xorWord n N y a else y

theorem toggle_action (hn : Exponential n N)
    (control : ∀ y < N, A (xorWord n N y a) ↔ A y) :
    PairAction n N a (toggleBy n N a A) := by
  intro y hy
  by_cases e : A y
  · right; simp [toggleBy,control y hy,e,xor_involution hn hy]
  · left; simp [toggleBy,control y hy,e]

end ControlledXor

section Reorder

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {σ : V → V}

open Classical in
noncomputable def exchange (u v i : V) : V := if i=u then v else if i=v then u else i

end Reorder

section SwapMean

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V}

end SwapMean

section MeanChain

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma apart_chain {u : V → V} (du : Graph₁ u)
    (step : ∀ i < k, ¬ Apart E (u i) (u (i+1))) :
    ¬ Apart (k*E) (u 0) (u k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  suffices ∀ j ≤ k, u 0 ≤ u j + j*E ∧ u j ≤ u 0 + j*E by
    exact fun e => e.elim (this k le_rfl).1.not_gt (this k le_rfl).2.not_gt
  intro j
  induction j using Relativized.succ_induction
  · definability
  case zero => simp
  case succ i ih =>
    intro top
    have lt := succ_le_iff_lt.mp top
    obtain ⟨le,ge⟩ := ih lt.le
    have left := le_of_not_gt (fun e => step i lt (.inl e))
    have right := le_of_not_gt (fun e => step i lt (.inr e))
    rw [add_mul,one_mul]
    exact ⟨le.trans ((add_le_add_left left _).trans_eq (by ac_rfl)),
      right.trans ((add_le_add_left ge _).trans_eq (by ac_rfl))⟩

theorem pair_chain (hn : Exponential n N) {u : V → V → V → V} {v : V → V → V}
    (du : Graph₃ u)
    (trees : ∀ t ≤ k, MeanTree n N E (v t) (u t) ∧ SuffixOnly n N (u t))
    (step : ∀ i < k, ∃ a, PairEqual n N a (v i) (v (i+1))) :
    ¬ Apart (k*(n*(E+E))) (u 0 n 0) (u k n 0) := by
  apply apart_chain (k := k) (family_column du n 0)
  intro i hi
  obtain ⟨a,e⟩ := step i hi
  obtain ⟨h,hr⟩ := trees i hi.le
  obtain ⟨g,hs⟩ := trees _ (succ_le_iff_lt.mpr hi)
  exact h.pair_compare g hr hs hn e

theorem FamilyTree.chain {P : V → V → Prop} {u : V → V → V → V}
    (h : FamilyTree P n N K D W u) (hn : Exponential n N) (hk : k < K)
    (step : ∀ i < k, ∃ a, PairEqual n N a (fun y => (truthBit (P i y) : V))
      (fun y => truthBit (P (i+1) y))) :
    ¬ Apart (k*(n*(D+D))) (W*u 0 n 0) (W*u k n 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.1.1
  have := h.1.2
  have du : Graph₃ (fun t j y => W*u t j y) := by definability
  apply pair_chain hn (v := fun t y => W*D*truthBit (P t y)) du
  · intro t ht
    obtain ⟨s,e⟩ := h.2 t (ht.trans_lt hk)
    exact ⟨s.mean_tree,fun j hj _ hy _ hz eq => congrArg (W*·) (e j hj _ hy _ hz eq)⟩
  · intro i hi
    obtain ⟨a,e⟩ := step i hi
    refine ⟨a,fun y hy => ?_⟩
    exact (mul_add _ _ _).symm.trans ((congrArg (W*D*·) (e y hy)).trans (mul_add _ _ _))

end MeanChain

section ControlledBits

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

def DiffersOnly (n j y z : V) : Prop :=
  ∀ i < n, i ≠ j → digit i y = digit i z

def StableControls (n N : V) (M : V → V → Prop) : Prop :=
  ∀ j < n, ∀ y < N, ∀ z < N, DiffersOnly n j y z →
    (M j y ↔ M j z) ∧ (M j y → ∀ i ≤ j, (M i y ↔ M i z))

def ChangePrefix (n N : V) (M : V → V → Prop) (j y z : V) : Prop :=
  z < N ∧ ∀ i < n, digit i z = 1 ↔ ((digit i y = 1) ↔ ¬ (i < j ∧ M i y))

theorem prefix_map (hn : Exponential n N) (dM : Relativized.level.DefinableRel M) :
    ∃ T : V → V → V, Graph₂ T ∧ ∀ j y, ChangePrefix n N M j y (T j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ex (j y : V) : ∃! z, ChangePrefix n N M j y z := by
    have d : Relativized.level.DefinablePred (fun i => (digit i y = 1) ↔ ¬ (i < j ∧ M i y)) := by definability
    exact bit_comprehension (P := fun i => (digit i y = 1) ↔ ¬ (i < j ∧ M i y)) hn
  let T := fun j y => Classical.choose! (ex j y)
  have spec (j y z : V) : z = T j y ↔ ChangePrefix n N M j y z := Classical.choose!_eq_iff_right _
  have dg : Relativized.level.DefinableRel₃ (fun z j y => ChangePrefix n N M j y z) := by
    unfold ChangePrefix
    definability
  exact ⟨T,⟨⟨&N,fun v => ((spec (v 0) (v 1) _).mp rfl).1.le⟩,
    dg.of_iff (fun v => spec (v 1) (v 2) (v 0))⟩,fun j y => (spec j y _).mp rfl⟩

lemma ChangePrefix.start (hn : Exponential n N) (h : ChangePrefix n N M 0 y z)
    (hy : y < N) : z = y := by
  apply word_ext hn h.1 hy
  intro i hi
  simp [h.2 i hi]

lemma one_flip (hn : Exponential n N) (hj : j < n) :
    ∃ a < N, ∀ y < N, DiffersOnly n j y (xorWord n N y a) ∧
      (digit j (xorWord n N y a) = 1 ↔ digit j y ≠ 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun i => i = j) := by definability
  obtain ⟨a,⟨ha,bits⟩,_⟩ := bit_comprehension (P := fun i => i=j) hn
  refine ⟨a,ha,fun y hy => ⟨fun i hi ne =>
    (xor_unchanged hn hy hi (mt (bits i hi).mp ne)).symm,?_⟩⟩
  rw [(xor_bits hn hy a).2 j hj,(bits j hj).mpr rfl]

end ControlledBits

section ControlledStep

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

theorem change_step (hn : Exponential n N) (stable : StableControls n N M)
    (run : ∀ j y, ChangePrefix n N M j y (T j y)) (hj : j < n) :
    ∃ a < N, ∃ U : V → V, PairAction n N a U ∧ ∀ y < N, T (j+1) y = T j (U y) := by
  obtain ⟨a,ha,flip⟩ := one_flip hn hj
  have preserve (y : V) (hy : y < N) :=
    stable j hj y hy _ (xor_bits hn hy a).1 (flip y hy).1
  refine ⟨a,ha,toggleBy n N a (M j),toggle_action hn
    (fun y hy => (preserve y hy).1.symm),?_⟩
  intro y hy
  apply word_ext hn (run _ _).1 (run _ _).1
  intro i hi
  rw [(run _ _).2 i hi,(run _ _).2 i hi]
  by_cases e : M j y
  · rw [show toggleBy n N a (M j) y = xorWord n N y a by simp [toggleBy,e]]
    rcases lt_trichotomy i j with l | rfl | l
    · rw [← (flip y hy).1 i hi l.ne,← (preserve y hy).2 e i l.le]
      simp [l,l.trans (lt_add_one j)]
    · simp [e,(flip y hy).2]
    · rw [← (flip y hy).1 i hi l.ne']
      simp [(succ_le_iff_lt.mpr l).not_gt,l.not_gt]
  · rw [show toggleBy n N a (M j) y = y by simp [toggleBy,e]]
    rcases lt_trichotomy i j with l | rfl | l
    · simp [l,l.trans (lt_add_one j)]
    · simp [e]
    · simp [(succ_le_iff_lt.mpr l).not_gt,l.not_gt]

theorem controlled_mean (hn : Exponential n N) (stable : StableControls n N M)
    (run : ∀ j y, ChangePrefix n N M j y (T j y))
    {u : V → V → V → V} (du : Graph₃ u)
    (trees : ∀ t ≤ n, MeanTree n N E (fun y => f (T t y)) (u t) ∧ SuffixOnly n N (u t)) :
    ¬ Apart (n*(n*(E+E))) (u 0 n 0) (u n n 0) := by
  apply pair_chain hn (v := fun t y => f (T t y)) du trees
  intro j hj
  obtain ⟨a,_,U,action,e⟩ := change_step hn stable run hj
  exact ⟨a,action.equal (fun y hy => congrArg f (e y hy)) hn⟩

end ControlledStep

section ShearMap

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

def BlockControl (n N : V) (B : V → Prop) (M : V → V → Prop) : Prop :=
  (∀ i < n, ∀ y < N, M i y → B i) ∧
  ∀ y < N, ∀ z < N, (∀ i < n, ¬ B i → digit i y = digit i z) →
    ∀ i < n, (M i y ↔ M i z)

variable {B : V → Prop}

theorem BlockControl.stable (h : BlockControl n N B M) : StableControls n N M := by
  intro j hj y hy z hz e
  by_cases b : B j
  · have c := h.2 y hy z hz (fun i hi nb => e i hi (by rintro rfl; exact nb b))
    exact ⟨c j hj,fun _ i hi => c i (hi.trans_lt hj)⟩
  · exact ⟨iff_of_false (mt (h.1 j hj y hy) b) (mt (h.1 j hj z hz) b),
      fun u => (b (h.1 j hj y hy u)).elim⟩

lemma ChangePrefix.unchanged (h : ChangePrefix n N M j y z) (hi : i < n) (e : ¬ M i y) :
    digit i y = digit i z := by
  have b := h.2 i hi
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with f | f <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with g | g <;> simp [e,f,g] at b ⊢

theorem BlockControl.involution (h : BlockControl n N B M) (hn : Exponential n N)
    (hy : y < N) (e : ChangePrefix n N M j y z) (t : ChangePrefix n N M j z a) : a = y := by
  have same := h.2 y hy z e.1 (fun i hi nb => e.unchanged hi (mt (h.1 i hi y hy) nb))
  apply word_ext hn t.1 hy
  intro i hi
  rw [t.2 i hi,e.2 i hi,← same i hi]
  by_cases on : i < j ∧ M i y <;> simp [on]

def BlockShear (n N : V) (M : V → V → Prop) (U : V → V) : Prop :=
  ∀ y < N, ChangePrefix n N M n y (U y)

end ShearMap

section ShearComparison

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

lemma apart_join {x : V} (h : ¬ Apart a x y) (k : ¬ Apart b y z) :
    ¬ Apart (a+b) x z := by
  have l := le_of_not_gt fun e => h (.inl e)
  have m := le_of_not_gt fun e => k (.inl e)
  have r := le_of_not_gt fun e => h (.inr e)
  have w := le_of_not_gt fun e => k (.inr e)
  have left : x ≤ z+(a+b) := l.trans ((add_le_add_left m _).trans_eq (by ac_rfl))
  have right : z ≤ x+(a+b) := w.trans ((add_le_add_left r _).trans_eq (by ac_rfl))
  exact fun e => e.elim left.not_gt right.not_gt

lemma Estimates.equivalent {P : V → Prop} (h : Estimates A n N D W r)
    (k : Estimates P n N D W s) (hn : Exponential n N)
    (e : ∀ y < N, A y ↔ P y) : ¬ Apart (n*(D+D)) (W*r n 0) (W*s n 0) :=
  fun hbad => hbad.elim (h.monotone k hn (fun i hi => (e i hi).mp) le_rfl hn.range_pos).not_gt
    (k.monotone h hn (fun i hi => (e i hi).mpr) le_rfl hn.range_pos).not_gt

def HasFamilies (n N D W : V) : Prop :=
  ∀ P : V → V → Prop, Relativized.level.DefinableRel P → ∃ u, FamilyTree P n N N D W u

end ShearComparison

section ShearCounting

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

lemma HasFamilies.indicator (fam : HasFamilies n N D W) (hn : Exponential n N)
    (dA : Relativized.level.DefinablePred A) : ∃ r, Estimates A n N D W r ∧ SuffixOnly n N r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u,h⟩ := fam (fun _ y => A y) (by definability)
  exact ⟨_,h.2 0 hn.range_pos⟩

end ShearCounting

/-! ## Reveals -/

section MaskAverage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {m : V → V} {u : V → V → V → V} {v : V → V → V}

theorem MeanTree.compare_exact (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hn : Exponential n N) (e : ∀ y < N, f y = g y) :
    ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  have l := h.compare k hn (a := 0) (fun i hi => by rw [e i hi,add_zero]) le_rfl _ hn.range_pos
  have t := k.compare h hn (a := 0) (fun i hi => by rw [e i hi,add_zero]) le_rfl _ hn.range_pos
  rw [zero_add] at l
  rw [zero_add,add_comm F E] at t
  exact fun bad => bad.elim l.not_gt t.not_gt

end MaskAverage

section FillBlock

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {p : V → V} {T : V → V → V} {t i : V}

end FillBlock

section BlockPermutation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {p : V → V} {T : V → V → V} {t i : V}

end BlockPermutation

section SectionAverage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {p : V → V} {T : V → V → V} {t i : V}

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
