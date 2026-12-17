module

public import AlphaCentauri.FirstOrder.Arithmetic.Exponential.Iterated
public import AlphaCentauri.FirstOrder.Arithmetic.IDelta.LogarithmicCut
public import AlphaCentauri.FirstOrder.ConstantExtension
public import AlphaCentauri.Logic.Compact
public import Foundation.FirstOrder.Arithmetic.Collection.Equiv
public import Foundation.FirstOrder.Arithmetic.EA.Basic
/-! # `𝚷ᴬ₂` theorems of `𝗘𝗔 ∪ 𝗕𝚺₁` below iterated exponentials in models of `𝗜𝚺₀` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment Semiformula
open Semantics (modelsSet_iff)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section iteratedExponentialCut

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {d : M}
  (hd : ∀ k, ∃ y, IteratedExponential k d y)

include hd in
private lemma exists_iteratedExponential_exponential (k : ℕ) :
    ∃ y y', IteratedExponential k d y ∧ IteratedExponential (k + 1) d y' ∧ Exponential y y' := by
  obtain ⟨y', hy'⟩ := hd (k + 1)
  obtain ⟨y, hy, hyy'⟩ := IteratedExponential.succ_iff.mp hy'
  use y, y'

include hd in
private lemma exists_exponential_above {x x' : M} (hx : ∃ k y, IteratedExponential k d y ∧ x < y)
    (hx' : ∃ k y, IteratedExponential k d y ∧ x' < y) :
    ∃ k b c, IteratedExponential (k + 1) d c ∧ Exponential b c ∧ x < b ∧ x' < b := by
  obtain ⟨k, y, hy, hxy⟩ := hx
  obtain ⟨k', y', hy', hx'y'⟩ := hx'
  obtain ⟨b, c, hb, hc, he⟩ := exists_iteratedExponential_exponential hd (max k k')
  obtain ⟨y₁, hy₁b, hy₁⟩ := hb.of_height_le (le_max_left k k')
  obtain ⟨y₂, hy₂b, hy₂⟩ := hb.of_height_le (le_max_right k k')
  obtain rfl := hy.uniq hy₁
  obtain rfl := hy'.uniq hy₂
  use max k k', b, c, hc, he, lt_of_lt_of_le hxy hy₁b, lt_of_lt_of_le hx'y' hy₂b

variable (d) in
/-- The elements of `M` below an iterate of `x ↦ 2 ^ x` at `d`, all of which exist. -/
def iteratedExponentialCut : ClosedCut M where
  carrier := {x | ∃ k y, IteratedExponential k d y ∧ x < y}
  succ_mem := by
    rintro x ⟨k, y, hy, hxy⟩
    obtain ⟨y₁, y₂, hy₁, hy₂, he⟩ := exists_iteratedExponential_exponential hd k
    obtain rfl := hy.uniq hy₁
    use k + 1, y₂, hy₂
    exact lt_of_le_of_lt (succ_le_iff_lt.mpr hxy) he.lt
  mem_of_lt := by
    rintro x x' hxx' ⟨k, y, hy, hx'y⟩
    use k, y, hy
    exact hxx'.trans hx'y
  zero_mem := by
    obtain ⟨y₁, y₂, -, hy₂, he⟩ := exists_iteratedExponential_exponential hd 0
    use 1, y₂, hy₂
    exact he.range_pos
  one_mem := by
    obtain ⟨y₁, y₂, hy₁, -, he₁⟩ := exists_iteratedExponential_exponential hd 0
    obtain ⟨y₃, y₄, hy₃, hy₄, he₂⟩ := exists_iteratedExponential_exponential hd 1
    obtain rfl : y₂ = y₃ := (IteratedExponential.succ_iff.mpr ⟨y₁, hy₁, he₁⟩).uniq hy₃
    use 2, y₄, hy₄
    exact lt_of_le_of_lt (pos_iff_one_le.mp he₁.range_pos) he₂.lt
  add_mem := by
    rintro x x' hx hx'
    obtain ⟨k, b, c, hc, he, hxb, hx'b⟩ := exists_exponential_above hd hx hx'
    use k + 1, c, hc
    calc x + x' < b + b := _root_.add_lt_add hxb hx'b
      _ = 2 * b := (two_mul b).symm
      _ ≤ c := he.two_mul_le
  mul_mem := by
    rintro x x' hx hx'
    obtain ⟨k, b, c, hc, he, hxb, hx'b⟩ := exists_exponential_above hd hx hx'
    obtain ⟨c₁, e, hc₁, he', hce⟩ := exists_iteratedExponential_exponential hd (k + 1)
    obtain rfl := hc.uniq hc₁
    use k + 1 + 1, e, he'
    calc x * x' < b * b := mul_lt_mul'' hxb hx'b zero_le zero_le
      _ ≤ c * c := mul_le_mul' he.lt.le he.lt.le
      _ ≤ e := (he.add_mul he).monotone_le hce (by simpa [two_mul] using he.two_mul_le)

lemma iteratedExponentialCut.models_ElementaryArithmetic :
    (iteratedExponentialCut d hd).carrier↓[ℒₒᵣ] ⊧* 𝗘𝗔 := by
  set K := iteratedExponentialCut d hd
  have : K.carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := K.endExtension.models_ISigma0
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact this
  · apply Semantics.ModelsSet.singleton_iff.mpr
    apply models_expAxiom_iff.mpr
    rintro ⟨x, k, y, hy, hxy⟩
    obtain ⟨y₁, c, hy₁, hc, he⟩ := exists_iteratedExponential_exponential hd k
    obtain rfl := hy.uniq hy₁
    obtain ⟨c₁, e, hc₁, he', hce⟩ := exists_iteratedExponential_exponential hd (k + 1)
    obtain rfl := hc.uniq hc₁
    obtain ⟨z, hz⟩ := (brange_exists_unique c x (by
      simpa [he.length_eq] using lt_trans hxy (lt_add_one y))).exists
    have hzc : z ≤ c := hz.monotone_le he hxy.le
    use ⟨z, k + 1 + 1, e, he', lt_of_le_of_lt hzc hce.lt⟩
    apply (IsElementary.exponential_iff (ι := K.endExtension.emb)
      (fun hφ e f ↦ (Bounding.bounded_absolute _ hφ e f).symm) _ _).mp
    exact hz

/-- The elements below the iterates at `d` model `𝗕𝚷 0` when some `e` bounds all the iterates. -/
lemma iteratedExponentialCut.models_BPi0 {e : M} (he : ∀ k y, IteratedExponential k d y → y < e) :
    (iteratedExponentialCut d hd).carrier↓[ℒₒᵣ] ⊧* 𝗕𝚷 0 := by
  set K := iteratedExponentialCut d hd
  have : K.carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := K.endExtension.models_ISigma0
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact this
  apply models_of_ss (CollectionScheme.models_of_collection (Γ := 𝚷) (s := 0) ?_)
    (CollectionScheme_subset (·.hierarchy))
  intro R hR a h
  obtain ⟨π, hπ⟩ := hR.definable
  set S : M → M → Prop := fun x y ↦ π.val.Eval ![x, y] K.endExtension.emb
  have habs (x y : K.carrier) : R x y ↔ S x y := by
    simpa [S, Matrix.comp_vecCons'', Matrix.empty_eq] using (hπ ![x, y]).symm.trans <|
      Bounding.bounded_absolute K.endExtension.emb
        (Bounding.Hierarchy.zero_iff_bounded.mp π.pi_prop) ![x, y] id
  have hS : 𝚺ᴬ₀.DefinableRel S := (Bounding.definableRel_of_hierarchy π.pi_prop _).of_zero
  clear_value S
  have hP : 𝚺ᴬ₀.DefinablePred fun w ↦ ∀ x < (a : M), ∃ y < w, S x y := by definability
  -- Witnesses for all `x < a` lie below `e`; the least bound of them is in `K`.
  obtain ⟨w, hw, hmin⟩ := ISigma0.least_number hP (x := e) <| by
    intro x hx
    obtain ⟨y, hy⟩ := h ⟨x, K.mem_of_lt hx a.property⟩ hx
    obtain ⟨k, z, hz, hyz⟩ := y.property
    use y, hyz.trans (he k z hz), (habs _ _).mp hy
  by_cases hwK : w ∈ K.carrier
  · use ⟨w, hwK⟩
    intro x hx
    obtain ⟨y, hyw, hy⟩ := hw x hx
    use ⟨y, K.mem_of_lt hyw hwK⟩, hyw, (habs _ ⟨y, _⟩).mpr hy
  have hw₀ : w ≠ 0 := by
    rintro rfl
    exact hwK K.zero_mem
  obtain ⟨w', rfl⟩ := exists_succ_of_ne_zero hw₀
  have hw' : w' ∉ K.carrier := fun h' ↦ hwK (K.succ_mem h')
  exfalso
  apply hmin w' (lt_add_one w')
  intro x hx
  obtain ⟨y, hy⟩ := h ⟨x, K.mem_of_lt hx a.property⟩ hx
  use y,
    lt_of_not_ge fun hwy ↦ hw' <| hwy.lt_or_eq.elim (K.mem_of_lt · y.property) (· ▸ y.property),
    (habs _ _).mp hy

end iteratedExponentialCut

variable {k : ℕ}

/-- The counterexample to the bound below the `j`-th iterate of `x ↦ 2 ^ x` at `d`: every
`x i ≤ d`, the iterate exists below `e`, and `θ(y, x⃗)` fails below it. -/
private def boundCounterexample (θ : ℬ[<, ℒₒᵣ].Semisentence (k + 1)) (j : ℕ) :
    ArithmeticSemisentence (k + 2) :=
  “d e. (⋀ i, #((i : Fin k).succ.succ) ≤ d) ∧
    ∃ z < e, !(iteratedExponentialDef j) d z ∧ ∀ y < z, ¬!θ.val y ⋯”

private lemma evalb_boundCounterexample {θ : ℬ[<, ℒₒᵣ].Semisentence (k + 1)} {j : ℕ}
    {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (v : Fin (k + 2) → M) :
    (boundCounterexample θ j).Evalb v ↔ (∀ i : Fin k, v i.succ.succ ≤ v 0) ∧
      ∃ z < v 1, IteratedExponential j (v 0) z ∧
        ∀ y < z, ¬θ.val.Evalb (y :> fun i ↦ v i.succ.succ) := by
  simp [boundCounterexample, (IteratedExponential.defined j).iff, Matrix.comp_vecCons'']
  simp [Function.comp_def]

/-- If `𝗘𝗔 ∪ 𝗕𝚺₁` proves `∀ x⃗, ∃ y, θ(y, x⃗)`, then for some `m`, in every model of `𝗜𝚺₀`, a
witness `y` exists below the `m`-th iterate of `x ↦ 2 ^ x` at any bound `u` of `x⃗` at which that
iterate exists.
- [HP98, Lemma V.5.25] -/
theorem exists_iteratedExponential_bound_of_provable_ElementaryArithmetic_union_BSigma1
    (θ : ℬ[<, ℒₒᵣ].Semisentence (k + 1)) (h : 𝗘𝗔 ∪ 𝗕𝚺₁ ⊢ ∀¹* ∃¹ θ.val) :
    ∃ m : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (x : Fin k → M) (u z : M),
      (∀ i, x i ≤ u) → IteratedExponential m u z → ∃ y < z, θ.val.Evalb (y :> x) := by
  by_contra! hcon
  -- In the language with `k + 2` new constants `d, e, c₀, …`, the `n`-th theory is `𝗜𝚺₀` plus
  -- the counterexamples below the first `n` iterates at `d`.
  set Tn : ℕ → Theory (Language.oringConst (k + 2)) := fun n ↦
    𝗘𝗤 _
    ∪ Semiformula.lMap (Language.Hom.add₁ ℒₒᵣ _) '' 𝗜𝚺₀
    ∪ (fun j ↦ lift (boundCounterexample θ j)) '' {j | j < n}
  have : Cumulative Tn := by
    intro n
    apply Set.union_subset_union_right
    apply Set.image_mono
    intro _ hj
    exact Nat.lt_succ_of_lt hj
  -- A counterexample for `n` is one for every smaller height, so each `Tn n` is satisfiable.
  have sat : Satisfiable (⋃ n, Tn n) := Compact.satisfiable_iUnion ‹_› <| by
    intro n
    obtain ⟨M, _, _, x, u, z, hxu, hz, hθz⟩ := hcon n
    use strucOfTuple M (u :> (z + 1) :> x)
    apply modelsSet_iff.mpr
    rintro σ ((hσ | hσ) | ⟨j, hj, rfl⟩)
    · exact modelsSet_iff.mp (strucOfTuple_models_eq M _) hσ
    · exact modelsSet_iff.mp (strucOfTuple_models_lMap_image M _ inferInstance) hσ
    · obtain ⟨z', hz'z, hz'⟩ := hz.of_height_le (le_of_lt hj)
      apply (strucOfTuple_models_lift_iff M _ _).mpr
      apply evalb_boundCounterexample _ |>.mpr
      and_intros
      · simpa using hxu
      · use z', lt_succ_iff_le.mpr hz'z, hz'
        intro y hy
        simpa using hθz y (lt_of_lt_of_le hy hz'z)
  have : 𝗘𝗤 (Language.oringConst (k + 2)) ⪯ ⋃ n, Tn n := WeakerThan.ofSubset
    <| Set.subset_iUnion_of_subset 0
    <| Set.subset_union_of_subset_left Set.subset_union_left _
  have : (ModelOfSatEq sat)↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_lMap_image_subset sat
    <| Set.subset_iUnion_of_subset 0
    <| Set.subset_union_of_subset_left Set.subset_union_right _
  set d := cstVal sat 0
  set e := cstVal sat 1
  set c : Fin k → ModelOfSatEq sat := fun i ↦ cstVal sat i.succ.succ
  have hcounter (j : ℕ) : (∀ i, c i ≤ d) ∧
      ∃ z < e, IteratedExponential j d z ∧ ∀ y < z, ¬θ.val.Evalb (y :> c) := by
    have := (models_lift_iff sat _).mp <| modelsSet_iff.mp (ModelOfSatEq.models sat)
      <| Set.mem_iUnion_of_mem (j + 1) <| Set.mem_union_right _ ⟨j, Nat.lt_succ_self j, rfl⟩
    exact evalb_boundCounterexample _ |>.mp this
  have hd (j : ℕ) : ∃ y, IteratedExponential j d y := by
    obtain ⟨z, -, hz, -⟩ := (hcounter j).2
    use z
  have he (j : ℕ) (y : ModelOfSatEq sat) (hy : IteratedExponential j d y) : y < e := by
    obtain ⟨z, hze, hz, -⟩ := (hcounter j).2
    exact hy.uniq hz ▸ hze
  -- The elements below the iterates at `d` form a model of `𝗘𝗔 ∪ 𝗕𝚺₁` containing `c⃗`, where a
  -- witness exists; `θ` being bounded, it is also a witness in the whole model.
  set K := iteratedExponentialCut d hd
  have : K.carrier↓[ℒₒᵣ] ⊧* 𝗕𝚷 0 := iteratedExponentialCut.models_BPi0 hd he
  have : K.carrier↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁ := Semantics.ModelsSet.union_iff.mpr
    ⟨iteratedExponentialCut.models_ElementaryArithmetic hd, inferInstance⟩
  obtain ⟨y₁, hy₁, hdy₁⟩ : ∃ y, IteratedExponential 1 d y ∧ d < y := by
    obtain ⟨y, hy⟩ := hd 1
    obtain ⟨z, -, hz, he⟩ := id hy
    use y, hy
    exact IteratedExponential.zero_iff.mp hz ▸ he.lt
  have hwit : ∀ w : Fin k → K.carrier, ∃ b, θ.val.Evalb (b :> w) := by
    simpa [models_iff, eval_allClosure] using models_of_provable this h
  obtain ⟨b, hb⟩ := hwit fun i ↦ ⟨c i, 1, y₁, hy₁, lt_of_le_of_lt ((hcounter 0).1 i) hdy₁⟩
  have hbM : θ.val.Evalb ((b : ModelOfSatEq sat) :> c) := by
    have := (Bounding.bounded_absolute K.endExtension.emb θ.bounded _ Empty.elim).mp hb
    simp only [Matrix.comp_vecCons'', Empty.eq_elim] at this
    exact this
  obtain ⟨j, y, hy, hby⟩ := b.property
  obtain ⟨z, -, hz, hθz⟩ := (hcounter j).2
  obtain rfl := hy.uniq hz
  exact hθz b hby hbM

private lemma ClosedCut.exists_ge_of_mem {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {I : ClosedCut M} {x : Fin k → M} (hx : ∀ i, x i ∈ I.carrier) :
    ∃ u ∈ I.carrier, ∀ i, x i ≤ u := by
  induction k with
  | zero =>
    use 0, I.zero_mem
    exact finZeroElim
  | succ k ih =>
    obtain ⟨u, hu, hxu⟩ := ih (x := fun i ↦ x i.succ) fun i ↦ hx i.succ
    use x 0 + u, I.add_mem (hx 0) hu
    intro i
    cases i using Fin.cases with
    | zero => exact le_self_add
    | succ i => exact le_trans (hxu i) le_add_self

/-- If in every model of `𝗘𝗔 ∪ 𝗕𝚺₁` the bounded `H` at `x⃗` gives some `y` with the bounded
`C(y, x⃗)`, then for some `m`, in every model of `𝗜𝚺₀`, `H` at `x⃗` in the `m`-th logarithm of a
closed cut `I` gives such a `y` in `I`. -/
theorem exists_mem_closedCut_of_models_ElementaryArithmetic_union_BSigma1
    (H : ℬ[<, ℒₒᵣ].Semisentence k) (C : ℬ[<, ℒₒᵣ].Semisentence (k + 1))
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁] (x : Fin k → V),
      H.val.Evalb x → ∃ y, C.val.Evalb (y :> x)) :
    ∃ m : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (I : ClosedCut M)
      (x : Fin k → M), (∀ i, x i ∈ (ClosedCut.log^[m] I).carrier) → H.val.Evalb x →
        ∃ y ∈ I.carrier, C.val.Evalb (y :> x) := by
  set θ : ℬ[<, ℒₒᵣ].Semisentence (k + 1) :=
    ⟨(Rew.bShift ▹ H.val) 🡒 C.val, by simp [H.bounded.rew, C.bounded]⟩
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔 ∪ 𝗕𝚺₁ :=
    WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance (WeakerThan.ofSubset Set.subset_union_left)
  have hθ : 𝗘𝗔 ∪ 𝗕𝚺₁ ⊢ ∀¹* ∃¹ θ.val := by
    apply Arithmetic.complete.{0}
    intro V _ _
    have key (x : Fin k → V) : ∃ y, θ.val.Evalb (y :> x) := by
      by_cases hH : H.val.Evalb x
      · obtain ⟨y, hy⟩ := h V x hH
        use y
        simp [θ, hy]
      · use 0
        simp [θ, hH]
    simpa [models_iff] using key
  obtain ⟨m, hm⟩ :=
    exists_iteratedExponential_bound_of_provable_ElementaryArithmetic_union_BSigma1 θ hθ
  use m
  intro M _ _ I x hx hH
  obtain ⟨u, hu, hxu⟩ := ClosedCut.exists_ge_of_mem hx
  obtain ⟨z, hz, huz⟩ := ClosedCut.exists_iteratedExponential_of_mem_log_iterate m hu
  obtain ⟨y, hyz, hy⟩ := hm M x u z hxu huz
  use y, I.mem_of_lt hyz hz
  simp only [θ, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq] at hy
  exact hy (by simpa using hH)

/-- If the bounded `H` is false at every `x⃗` in every model of `𝗘𝗔 ∪ 𝗕𝚺₁`, then for some `m`, in
every model of `𝗜𝚺₀`, `H` is false at every `x⃗` in the `m`-th logarithm of a closed cut. -/
theorem exists_not_evalb_of_models_ElementaryArithmetic_union_BSigma1
    (H : ℬ[<, ℒₒᵣ].Semisentence k)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁] (x : Fin k → V), ¬H.val.Evalb x) :
    ∃ m : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (I : ClosedCut M)
      (x : Fin k → M), (∀ i, x i ∈ (ClosedCut.log^[m] I).carrier) → ¬H.val.Evalb x := by
  obtain ⟨m, hm⟩ := exists_mem_closedCut_of_models_ElementaryArithmetic_union_BSigma1 H
    ⟨⊥, by simp⟩ <| by
    intro V _ _ x hx
    exact (h V x hx).elim
  use m
  intro M _ _ I x hx hH
  obtain ⟨y, -, hy⟩ := hm M I x hx hH
  simp at hy

instance ElementaryArithmetic_union_BSigma1.models_ElementaryArithmetic {V : Type*}
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁] : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 :=
  ModelsTheory.of_add_left V 𝗘𝗔 𝗕𝚺₁

private instance : 𝗕𝚺₁ ⪯ 𝗘𝗔 ∪ 𝗕𝚺₁ := WeakerThan.ofSubset Set.subset_union_right

private lemma evalb_iff_exists_matrix {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁]
    {φ : ArithmeticSemisentence k} {θ : ℬ[<, ℒₒᵣ].Semisentence (k + 1)}
    (h : 𝗘𝗔 ∪ 𝗕𝚺₁ ⊢ ∀¹* (φ 🡘 θ.val.toPrenex 𝚺 1)) (x : Fin k → V) :
    φ.Evalb x ↔ ∃ w, θ.val.Evalb (w :> x) := by
  have := models_of_provable (M := V) inferInstance h
  simp only [models_iff, eval_allClosure, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq] at this
  simpa using this x

/-- A `𝚫ᴬ₁` formula `φ` proper in every model of `𝗘𝗔 ∪ 𝗕𝚺₁` has a bounded matrix `θ` and a height
`m` such that, in every model of `𝗘𝗔 ∪ 𝗕𝚺₁`, `φ(x⃗)` holds if and only if `θ(w, x⃗)` holds for some
`w` below the `m`-th iterate of `x ↦ 2 ^ x` at any bound `u` of `x⃗`. -/
theorem exists_iteratedExponential_bound_of_properOn (φ : 𝚫ᴬ₁.Semisentence k)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁], φ.ProperOn V) :
    ∃ (θ : ℬ[<, ℒₒᵣ].Semisentence (k + 1)) (m : ℕ), ∀ (M : Type) [ORingStructure M]
      [M↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁] (x : Fin k → M) (u z : M), (∀ i, x i ≤ u) →
        IteratedExponential m u z → (φ.val.Evalb x ↔ ∃ w < z, θ.val.Evalb (w :> x)) := by
  obtain ⟨θσ, hσ⟩ := exists_matrix_provable (𝗘𝗔 ∪ 𝗕𝚺₁) φ.sigma.sigma_prop
  obtain ⟨θπ, hπ⟩ := exists_matrix_provable (𝗘𝗔 ∪ 𝗕𝚺₁) φ.pi.negPi.sigma_prop
  have hM (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁] (x : Fin k → V) :
      (φ.val.Evalb x ↔ ∃ w, θσ.val.Evalb (w :> x)) ∧
        (¬φ.val.Evalb x ↔ ∃ w, θπ.val.Evalb (w :> x)) := by
    constructor
    · simpa [Bounding.HierarchySymbol.Semiformula.val_sigma] using evalb_iff_exists_matrix hσ x
    · simpa [(h V).iff'] using evalb_iff_exists_matrix hπ x
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔 ∪ 𝗕𝚺₁ :=
    WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance (WeakerThan.ofSubset Set.subset_union_left)
  obtain ⟨m, hm⟩ := exists_iteratedExponential_bound_of_provable_ElementaryArithmetic_union_BSigma1
    ⟨θσ.val ⋎ θπ.val, by simp [θσ.bounded, θπ.bounded]⟩ <| by
      apply Arithmetic.complete.{0}
      intro V _ _
      have key (x : Fin k → V) : ∃ w, θσ.val.Evalb (w :> x) ∨ θπ.val.Evalb (w :> x) := by
        by_cases hx : φ.val.Evalb x
        · obtain ⟨w, hw⟩ := (hM V x).1.mp hx
          exact ⟨w, Or.inl hw⟩
        · obtain ⟨w, hw⟩ := (hM V x).2.mp hx
          exact ⟨w, Or.inr hw⟩
      simpa [models_iff] using key
  use θσ, m
  intro M _ _ x u z hxu hz
  constructor
  · intro hx
    obtain ⟨w, hw, hθ⟩ := hm M x u z hxu hz
    have hθ : θσ.val.Evalb (w :> x) ∨ θπ.val.Evalb (w :> x) := by simpa using hθ
    rcases hθ with hθ | hθ
    · exact ⟨w, hw, hθ⟩
    · exact absurd hx <| (hM M x).2.mpr ⟨w, hθ⟩
  · rintro ⟨w, -, hw⟩
    exact (hM M x).1.mpr ⟨w, hw⟩

end FFL.FirstOrder.Arithmetic
