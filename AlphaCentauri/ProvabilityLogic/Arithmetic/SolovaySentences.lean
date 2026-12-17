module

public import AlphaCentauri.FirstOrder.Incompleteness.ElementaryProvability
public import Foundation.ProvabilityLogic.Arithmetic.SolovaySentences
public import Mathlib.Order.Prod.Lex.Basic

/-! # Solovay sentences over `𝗘𝗔` -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment

namespace FFL.FirstOrder.Arithmetic.EA.SolovaySentences

open ProvabilityLogic Kripke Kripke.Model Kripke.Model.World
open Bootstrapping.SolovaySentences (WChain)
open Fintype (equivFin)

variable {κ α : Type*} [Nonempty κ] (T : ArithmeticTheory) [T.ElementaryPresented]

section stx

/-- `y` witnessing `a` with `y ≤ w` and no witness of `b` below `y`. -/
noncomputable def comparisonLE : ℬ[<, ℒₒᵣ].Semisentence 3 :=
  ⟨“w a b. ∃ y <⁺ w, !T.elementaryProvableMatrix.val y a ∧
      ∀ z < y, ¬!T.elementaryProvableMatrix.val z b”,
    Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺) |>.mp <| by simp⟩

/-- `y` witnessing `a` with `y ≤ w` and no witness of `b` up to `y`. -/
noncomputable def comparisonLT : ℬ[<, ℒₒᵣ].Semisentence 3 :=
  ⟨“w a b. ∃ y <⁺ w, !T.elementaryProvableMatrix.val y a ∧
      ∀ z <⁺ y, ¬!T.elementaryProvableMatrix.val z b”,
    Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺) |>.mp <| by simp⟩

variable (M : RootedModel κ α) [Fintype M.World]

/-- The first `T`-proof of the refutation of `j` precedes that of `k`, bounded by `#0`. -/
noncomputable def comparison (j k : M.World) :
    ℬ[<, ℒₒᵣ].Semisentence (Fintype.card M.World + 1) :=
  (if equivFin M.World k < equivFin M.World j then comparisonLT T
    else comparisonLE T).rew
    (Rew.subst ![#0, #(equivFin M.World j).succ, #(equivFin M.World k).succ])

open Classical in
/-- The traveler may move from `i` to `j`, bounded by `#0`. -/
noncomputable def move (i j : M.World) : ArithmeticSemisentence (Fintype.card M.World + 1) :=
  ⩕ k ∈ { k : M.World | i ≺ k }, (comparison T M j k).val

/-- The traveler moves along a list of worlds, bounded by `#0`. -/
noncomputable def chain : List M.World → ArithmeticSemisentence (Fintype.card M.World + 1)
  |          [] => ⊥
  |         [_] => ⊤
  | j :: i :: ε => chain (i :: ε) ⋏ move T M i j

variable [M.IsGL]

/-- The traveler reaches `i`, bounded by `#0`. -/
noncomputable def reach (i : M.World) : ArithmeticSemisentence (Fintype.card M.World + 1) :=
  haveI := Fintype.ofFinite (WChain M M.root i);
  ⩖ ε : WChain M M.root i, chain T M ε

lemma reach_bounded (i : M.World) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (reach T M i) := by
  have h (ε : List M.World) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (chain T M ε) := by
    induction ε with
    | nil => simp [chain]
    | cons j ε ih =>
      rcases ε with _ | ⟨i, ε⟩
      · simp [chain]
      · simp only [chain, Bounding.Hierarchy.and_iff]
        exact ⟨ih, by simp [move]⟩
  simp [reach, h]

open Classical in
/-- The traveler reaches `i` and no world above `i` is refuted. -/
noncomputable def body (i : M.World) : ArithmeticSemisentence (Fintype.card M.World) :=
  (∃¹ reach T M i) ⋏
    ⩕ j ∈ { j : M.World | i ≺ j }, ∼(T.elementaryProvable.val)/[#(equivFin M.World j)]

/-- The negation of the Solovay sentence of `i`. -/
noncomputable def refutation (i : M.World) : ArithmeticSentence :=
  multifixedpoint (fun n ↦ ∼body T M ((equivFin M.World).symm n))
    (equivFin M.World i)

/-- The Solovay sentence of `i`: the traveler's final stop is `i`. -/
noncomputable def solovay (i : M.World) : ArithmeticSentence := ∼refutation T M i

end stx

section model

variable {V : Type*} [ORingStructure V]

variable (M : RootedModel κ α) [Fintype M.World] (c : M.World → V)

/-- The first witness of `c j` precedes that of `c k`. -/
def Comparison (j k : M.World) : Prop :=
  if equivFin M.World k < equivFin M.World j then
    ∃ y, T.elementaryProvableMatrix.val.Evalb ![y, c j] ∧
      ∀ z ≤ y, ¬T.elementaryProvableMatrix.val.Evalb ![z, c k]
  else
    ∃ y, T.elementaryProvableMatrix.val.Evalb ![y, c j] ∧
      ∀ z < y, ¬T.elementaryProvableMatrix.val.Evalb ![z, c k]

def ComparisonLE (w : V) (j k : M.World) : Prop :=
  if equivFin M.World k < equivFin M.World j then
    ∃ y ≤ w, T.elementaryProvableMatrix.val.Evalb ![y, c j] ∧
      ∀ z ≤ y, ¬T.elementaryProvableMatrix.val.Evalb ![z, c k]
  else
    ∃ y ≤ w, T.elementaryProvableMatrix.val.Evalb ![y, c j] ∧
      ∀ z < y, ¬T.elementaryProvableMatrix.val.Evalb ![z, c k]

/-- The traveler may move from `i` to `j`. -/
def Next (i j : M.World) : Prop := ∀ k, i ≺ k → Comparison T M c j k

/-- The traveler moves along `ε`, listed from its last world. -/
inductive Chain : List M.World → Prop where
  | singleton (i : M.World) : Chain [i]
  | cons {i j : M.World} {ε : List M.World} : Next T M c i j → Chain (i :: ε) → Chain (j :: i :: ε)

attribute [simp] Chain.singleton

variable {T M c}

@[simp]
lemma Chain.not_nil : ¬Chain T M c [] := by rintro ⟨⟩

lemma Chain.cons_cons_iff {i j : M.World} {ε} :
    Chain T M c (j :: i :: ε) ↔ Chain T M c (i :: ε) ∧ Next T M c i j := by
  constructor
  · rintro ⟨⟩; simp_all
  · rintro ⟨ih, h⟩; exact .cons h ih

lemma Chain.doubleton_iff {i j : M.World} : Chain T M c [j, i] ↔ Next T M c i j := by
  simp [Chain.cons_cons_iff]

lemma Chain.cons_cons_iff' {i j : M.World} {ε} :
    Chain T M c (j :: i :: ε) ↔ Chain T M c [j, i] ∧ Chain T M c (i :: ε) := by
  rw [Chain.cons_cons_iff, Chain.doubleton_iff, and_comm]

lemma Chain.append_iff {i : M.World} {ε₁ ε₂ : List M.World} :
    Chain T M c (ε₁ ++ i :: ε₂) ↔ Chain T M c (ε₁ ++ [i]) ∧ Chain T M c (i :: ε₂) := by
  match ε₁ with
  |           [] => simp
  |          [x] => simp [Chain.cons_cons_iff' (ε := ε₂)]
  | x :: y :: ε₁ =>
    have : Chain T M c (y :: (ε₁ ++ i :: ε₂)) ↔
        Chain T M c (y :: (ε₁ ++ [i])) ∧ Chain T M c (i :: ε₂) :=
      append_iff (ε₁ := y :: ε₁) (ε₂ := ε₂) (i := i)
    simp [cons_cons_iff' (ε := ε₁ ++ i :: ε₂), cons_cons_iff' (ε := ε₁ ++ [i]), and_assoc, this]

lemma Comparison.exists_of_self {j : M.World} (h : Comparison T M c j j) :
    ∃ y, T.elementaryProvableMatrix.val.Evalb ![y, c j] := by
  unfold Comparison at h
  simp only [lt_self_iff_false, ↓reduceIte] at h
  obtain ⟨y, hy, -⟩ := h
  exact ⟨y, hy⟩

variable (T M c) in
/-- The traveler reaches `i`. -/
def Reach (i : M.World) : Prop :=
  ∃ ε : List M.World, ε.ChainI (fun x y ↦ y ≺ x) i M.root ∧ Chain T M c ε

variable (T M c) in
/-- The traveler's final stop is `i`. -/
def Solovay (i : M.World) : Prop :=
  Reach T M c i ∧ ∀ j, i ≺ j → ¬∃ y, T.elementaryProvableMatrix.val.Evalb ![y, c j]

lemma eval_elementaryProvable (a : V) :
    T.elementaryProvable.val.Evalb ![a] ↔ ∃ y, T.elementaryProvableMatrix.val.Evalb ![y, a] := by
  simp [Theory.elementaryProvable_val, Semiformula.Evalb]

lemma Solovay.refute {i : M.World} (ne : M.root ≠ i) :
    Solovay T M c i → ∃ y, T.elementaryProvableMatrix.val.Evalb ![y, c i] := by
  rintro ⟨⟨ε, hε, cε⟩, _⟩
  obtain ⟨ε', i', hii', rfl, _⟩ := List.ChainI.prec_exists_of_ne hε ne.symm
  exact ((Chain.cons_cons_iff.mp cε).2 i hii').exists_of_self

private lemma Solovay.exclusive.comparable {i₁ i₂ r : M.World} {ε₁ ε₂ : List M.World}
    (ne : i₁ ≠ i₂) (h : ε₁ <:+ ε₂)
    (Hi₁ : ∀ j, i₁ ≺ j → ¬∃ y, T.elementaryProvableMatrix.val.Evalb ![y, c j])
    (cε₁ : List.ChainI (fun x y ↦ y ≺ x) i₁ r ε₁) (cε₂ : List.ChainI (fun x y ↦ y ≺ x) i₂ r ε₂)
    (Θε₂ : Chain T M c ε₂) : False := by
  obtain ⟨j, hj⟩ : ∃ a, a :: ε₁ <:+ ε₂ := by
    rcases List.IsSuffix.eq_or_cons_suffix h with rfl | h
    · exact absurd (List.ChainI.eq_of cε₁ cε₂).1 ne
    · exact h
  have hji₁ε₂ : [j, i₁] <:+: ε₂ := by
    obtain ⟨ε₁', rfl⟩ := cε₁.tail_exists
    exact List.infix_iff_prefix_suffix.mpr ⟨j :: i₁ :: ε₁', by simp, hj⟩
  have hij₁ : i₁ ≺ j := cε₂.rel_of_infix j i₁ hji₁ε₂
  have : Chain T M c [j, i₁] := by
    obtain ⟨η₁, η₂, rfl⟩ := hji₁ε₂
    exact (Chain.cons_cons_iff'.mp (Chain.append_iff.mp (by simpa using! Θε₂)).2).1
  exact Hi₁ j hij₁ (Chain.doubleton_iff.mp this j hij₁).exists_of_self

variable (T M c) [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

lemma eval_comparison (j k : M.World) (w : V) (v : Fin (Fintype.card M.World) → V) :
    (comparison T M j k).val.Evalb (w :> v) ↔
      ComparisonLE T M (fun j ↦ v (equivFin M.World j)) w j k := by
  unfold comparison ComparisonLE
  split_ifs with h <;> simp [comparisonLT, comparisonLE, Semiformula.Evalb]

lemma ComparisonLE.mono {w w' : V} (h : w ≤ w') {j k : M.World} :
    ComparisonLE T M c w j k → ComparisonLE T M c w' j k := by
  unfold ComparisonLE
  split_ifs
  · rintro ⟨y, hy, h'⟩; exact ⟨y, hy.trans h, h'⟩
  · rintro ⟨y, hy, h'⟩; exact ⟨y, hy.trans h, h'⟩

lemma comparison_iff_exists_comparisonLE {j k : M.World} :
    Comparison T M c j k ↔ ∃ w, ComparisonLE T M c w j k := by
  unfold Comparison ComparisonLE
  split_ifs
  · exact ⟨fun ⟨y, h⟩ ↦ ⟨y, y, le_rfl, h⟩, fun ⟨_, y, _, h⟩ ↦ ⟨y, h⟩⟩
  · exact ⟨fun ⟨y, h⟩ ↦ ⟨y, y, le_rfl, h⟩, fun ⟨_, y, _, h⟩ ↦ ⟨y, h⟩⟩

lemma eval_move (i j : M.World) (w : V) (v : Fin (Fintype.card M.World) → V) :
    (move T M i j).Evalb (w :> v) ↔
      ∀ k, i ≺ k → ComparisonLE T M (fun j ↦ v (equivFin M.World j)) w j k := by
  simp [move, eval_comparison]

lemma next_iff_exists (i j : M.World) (v : Fin (Fintype.card M.World) → V) :
    Next T M (fun j ↦ v (equivFin M.World j)) i j ↔ ∃ w, (move T M i j).Evalb (w :> v) := by
  simp only [eval_move, Next, comparison_iff_exists_comparisonLE]
  constructor
  · intro h
    have (k : M.World) : ∃ w : V, i ≺ k → ComparisonLE T M (v ∘ equivFin M.World) w j k := by
      by_cases hik : i ≺ k
      · obtain ⟨w, hw⟩ := h k hik
        exact ⟨w, fun _ ↦ hw⟩
      · exact ⟨0, fun h ↦ absurd h hik⟩
    choose f hf using this
    obtain ⟨w, hw⟩ := Finite.exists_le f
    exact ⟨w, fun k hik ↦ (hf k hik).mono T M _ (hw k)⟩
  · rintro ⟨w, hw⟩ k hik
    exact ⟨w, hw k hik⟩

variable {T M c}

lemma eval_chain_mono {w w' : V} (hw : w ≤ w') (v : Fin (Fintype.card M.World) → V) :
    (ε : List M.World) → (chain T M ε).Evalb (w :> v) → (chain T M ε).Evalb (w' :> v)
  |          [] => by simp [chain]
  |         [_] => by simp [chain]
  | j :: i :: ε => by
    simp only [chain, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, eval_move]
    exact fun ⟨h₁, h₂⟩ ↦ ⟨eval_chain_mono hw v (i :: ε) h₁, fun k hk ↦ (h₂ k hk).mono T M _ hw⟩

lemma chain_iff_exists (v : Fin (Fintype.card M.World) → V) :
    (ε : List M.World) →
      (Chain T M (fun j ↦ v (equivFin M.World j)) ε ↔ ∃ w, (chain T M ε).Evalb (w :> v))
  |          [] => by simp [chain]
  |         [_] => by simp [chain]
  | j :: i :: ε => by
    rw [Chain.cons_cons_iff, chain_iff_exists v (i :: ε), next_iff_exists]
    simp only [chain, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
    constructor
    · rintro ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩
      exact ⟨max w₁ w₂, eval_chain_mono (le_max_left _ _) v _ h₁,
        (eval_move T M i j _ v).mpr fun k hk ↦ ((eval_move T M i j _ v).mp h₂ k hk).mono T M _
          (le_max_right _ _)⟩
    · rintro ⟨w, h₁, h₂⟩
      exact ⟨⟨w, h₁⟩, ⟨w, h₂⟩⟩

lemma Comparison.antisymm {j k : M.World} (h₁ : Comparison T M c j k)
    (h₂ : Comparison T M c k j) : j = k := by
  unfold Comparison at h₁ h₂
  rcases lt_trichotomy (equivFin M.World j) (equivFin M.World k) with h | h | h
  · simp only [not_lt.mpr h.le, h, ↓reduceIte] at h₁ h₂
    obtain ⟨y, hy, hy'⟩ := h₁
    obtain ⟨z, hz, hz'⟩ := h₂
    rcases le_or_gt y z with hyz | hzy
    · exact absurd hy (hz' y hyz)
    · exact absurd hz (hy' z hzy)
  · exact (equivFin M.World).injective h
  · simp only [not_lt.mpr h.le, h, ↓reduceIte] at h₁ h₂
    obtain ⟨y, hy, hy'⟩ := h₁
    obtain ⟨z, hz, hz'⟩ := h₂
    rcases le_or_gt z y with hzy | hyz
    · exact absurd hz (hy' z hzy)
    · exact absurd hy (hz' y hyz)

lemma exists_next {i : M.World}
    (h : ∃ j, i ≺ j ∧ ∃ y, T.elementaryProvableMatrix.val.Evalb ![y, c j]) :
    ∃ j, i ≺ j ∧ Next T M c i j := by
  classical
  have hR : 𝚺ᴬ₀.DefinableRel fun y a : V ↦ T.elementaryProvableMatrix.val.Evalb ![y, a] :=
    Bounding.definableRel_of_hierarchy (Γ := 𝚺)
      (Bounding.Hierarchy.zero_iff_bounded.mpr T.elementaryProvableMatrix.bounded) Empty.elim
  set R : V → V → Prop := fun y a ↦ T.elementaryProvableMatrix.val.Evalb ![y, a]
  have hP (a : V) : 𝚺ᴬ₀.DefinablePred fun y ↦ R y a :=
    (hR.retractiont ![#0, &a]).of_iff fun v ↦ by simp
  have least (k : M.World) (hk : ∃ y, R y (c k)) : ∃ y, R y (c k) ∧ ∀ z < y, ¬R z (c k) := by
    obtain ⟨y, hy⟩ := hk
    exact ISigma0.least_number (hP (c k)) hy
  choose! y hy using least
  set s := Finset.univ.filter fun k ↦ i ≺ k ∧ ∃ y, R y (c k)
  have hs : s.Nonempty := by
    obtain ⟨j, hij, hj⟩ := h
    exact ⟨j, by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hij, hj⟩⟩
  obtain ⟨j, hjs, hj⟩ := s.exists_min_image (fun k ↦ toLex (y k, equivFin M.World k)) hs
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hjs
  obtain ⟨hij, hjP⟩ := hjs
  obtain ⟨hyj, hyj'⟩ := hy j hjP
  use j, hij
  intro k hik
  have key (z : V) (hz : R z (c k)) :
      toLex (y j, equivFin M.World j) ≤ toLex (y k, equivFin M.World k) ∧ y k ≤ z := by
    constructor
    · apply hj k
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hik, z, hz⟩
    · exact not_lt.mp fun lt ↦ (hy k ⟨z, hz⟩).2 z lt hz
  unfold Comparison
  split_ifs with hkj
  · use y j, hyj
    intro z hz hR
    obtain ⟨h₁, h₂⟩ := key z hR
    rcases Prod.Lex.le_iff.mp h₁ with h₁ | ⟨_, h₁⟩
    · exact absurd (h₂.trans hz) (not_le.mpr h₁)
    · exact absurd hkj (not_lt.mpr h₁)
  · use y j, hyj
    intro z hz hR
    obtain ⟨h₁, h₂⟩ := key z hR
    rcases Prod.Lex.le_iff.mp h₁ with h₁ | ⟨h₁, -⟩
    · exact absurd (h₂.trans_lt hz) (not_lt.mpr h₁.le)
    · exact absurd (h₂.trans_lt hz) (not_lt.mpr (le_of_eq h₁))

lemma Solovay.exclusive {i₁ i₂ : M.World} (ne : i₁ ≠ i₂) :
    Solovay T M c i₁ → ¬Solovay T M c i₂ := by
  rintro ⟨⟨ε₁, cε₁, Θε₁⟩, Hi₁⟩
  by_contra h₂
  obtain ⟨⟨ε₂, cε₂, Θε₂⟩, Hi₂⟩ := h₂
  by_cases hε₁₂ : ε₁ <:+ ε₂
  · exact Solovay.exclusive.comparable ne hε₁₂ Hi₁ cε₁ cε₂ Θε₂
  by_cases hε₂₁ : ε₂ <:+ ε₁
  · exact Solovay.exclusive.comparable ne.symm hε₂₁ Hi₂ cε₂ cε₁ Θε₁
  obtain ⟨ε, k, j₁, j₂, nej, hj₁, hj₂⟩ :
      ∃ ε k j₁ j₂, j₁ ≠ j₂ ∧ j₁ :: k :: ε <:+ ε₁ ∧ j₂ :: k :: ε <:+ ε₂ := by
    obtain ⟨ε', j₁, j₂, nej, h₁, h₂⟩ := List.suffix_trichotomy hε₁₂ hε₂₁
    match ε' with
    |     [] =>
      exact absurd ((List.single_suffix_uniq h₁ cε₁.prefix_suffix.2).trans
        (List.single_suffix_uniq h₂ cε₂.prefix_suffix.2).symm) nej
    | k :: ε => exact ⟨ε, k, j₁, j₂, nej, h₁, h₂⟩
  have P {j j' : M.World} {ε' : List M.World} (hj : j :: k :: ε <:+ ε') (Θ : Chain T M c ε')
      (hkj' : k ≺ j') : Comparison T M c j j' := by
    obtain ⟨_, rfl⟩ := hj
    exact Chain.doubleton_iff.mp (Chain.cons_cons_iff'.mp (Chain.append_iff.mp Θ).2).1 j' hkj'
  exact nej <| Comparison.antisymm
    (P hj₁ Θε₁ <| cε₂.rel_of_infix _ _ <| List.infix_iff_prefix_suffix.mpr ⟨_, by simp, hj₂⟩)
    (P hj₂ Θε₂ <| cε₁.rel_of_infix _ _ <| List.infix_iff_prefix_suffix.mpr ⟨_, by simp, hj₁⟩)

variable [M.IsGL]

lemma eval_reach (i : M.World) (v : Fin (Fintype.card M.World) → V) :
    (∃¹ reach T M i).Evalb v ↔ Reach T M (fun j ↦ v (equivFin M.World j)) i := by
  simp only [Reach, chain_iff_exists]
  simp only [Semiformula.Evalb, reach, Semiformula.eval_ex, Finset.map_udisj_prop, Subtype.exists,
    exists_prop]
  exact ⟨fun ⟨w, ε, hε, h⟩ ↦ ⟨ε, hε, w, h⟩, fun ⟨ε, hε, w, h⟩ ↦ ⟨w, ε, hε, h⟩⟩

lemma eval_body (i : M.World) (v : Fin (Fintype.card M.World) → V) :
    (body T M i).Evalb v ↔ Solovay T M (fun j ↦ v (equivFin M.World j)) i := by
  simp [body, Solovay, ← eval_reach, Semiformula.eval_substs, eval_elementaryProvable]

lemma val_solovay (i : M.World) :
    V ⊧/![] (solovay T M i) ↔ Solovay T M (fun j ↦ ((⌜refutation T M j⌝ : ℕ) : V)) i := by
  have h := consequence_iff.mp (Theory.Proof.sound <|
    EA.multidiagonal (T := 𝗘𝗔) (fun n ↦ ∼body T M ((equivFin M.World).symm n))
      (i := equivFin M.World i)) V inferInstance
  simp only [Equiv.symm_apply_apply, LogicalConnective.HomClass.map_neg, Semantics.models_iff,
    models_iff, Semantics.Not.models_not, Semiformula.eval_substs, Function.comp_def,
    EA.val_quote_eq_natCast] at h
  have hb := eval_body (T := T) (M := M) i
    fun n ↦ ((⌜multifixedpoint (fun n ↦ ∼body T M ((equivFin M.World).symm n)) n⌝ : ℕ) : V)
  rw [Semiformula.Evalb] at hb
  have h' : Semiformula.Evalb (![] : Fin 0 → V) (solovay T M i) ↔ ¬Semiformula.Realize V
      (multifixedpoint (fun n ↦ ∼body T M ((equivFin M.World).symm n))
        (equivFin M.World i)) := by
    simp [solovay, refutation, Semiformula.Realize, Semiformula.Evalb]
  exact h'.trans <| (not_congr h).trans <| not_not.trans hb

lemma Reach.disjunction (i : M.World) (hΘ : Reach T M c i) :
    Solovay T M c i ∨ ∃ j, i ≺ j ∧ Solovay T M c j := by
  induction i using (IsConverseWellFounded.cwf (rel := M.Rel)).induction with
  | h i ih =>
    by_cases hS : Solovay T M c i
    · simp [hS]
    right
    obtain ⟨j, hij, hj⟩ : ∃ j, i ≺ j ∧ Next T M c i j := by
      apply exists_next
      simpa using not_and.mp hS hΘ
    have hΘj : Reach T M c j := by
      obtain ⟨ε, hε, cε⟩ := hΘ
      use j :: ε, hε.cons hij
      rcases hε <;> exact .cons hj cε
    rcases ih j hij hΘj with hSj | ⟨k, hjk, hSk⟩
    · exact ⟨j, hij, hSj⟩
    · exact ⟨k, IsTrans.trans _ _ _ hij hjk, hSk⟩

lemma exists_solovay : ∃ i : M.World, Solovay T M c i := by
  rcases Reach.disjunction (T := T) (c := c) M.root ⟨[M.root], by simp⟩ with H | ⟨_, _, H⟩ <;>
    exact ⟨_, H⟩

end model

section theory

open Theory.ElementaryPresented ElementaryArithmetic

variable {T} {M : RootedModel κ α} [Fintype M.World] [M.IsGL]

variable (T M) in
/-- The sentence saying that the traveler reaches `i`. -/
noncomputable def reachSentence (i : M.World) : ArithmeticSentence :=
  (Rew.subst fun n ↦ ⌜refutation T M ((equivFin M.World).symm n)⌝) ▹ (∃¹ reach T M i)

lemma val_reachSentence {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (i : M.World) :
    V ⊧/![] (reachSentence T M i) ↔ Reach T M (fun j ↦ ((⌜refutation T M j⌝ : ℕ) : V)) i := by
  rw [reachSentence, Semiformula.eval_substs, Function.comp_def]
  simp only [EA.val_quote_eq_natCast]
  simpa using eval_reach (T := T) (M := M) i fun n ↦
    ((⌜refutation T M ((equivFin M.World).symm n)⌝ : ℕ) : V)

lemma models_elementaryProvability_iff {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
    (σ : ArithmeticSentence) :
    V↓[ℒₒᵣ] ⊧ T.elementaryProvability σ ↔
      ∃ y, T.elementaryProvableMatrix.val.Evalb ![y, ((⌜σ⌝ : ℕ) : V)] :=
  letI := toΔ₁ T
  haveI := locallyDelta0Axioms T (V := V)
  models_elementaryProvable_iff_provable.trans
    (exists_elementaryProvableMatrix_iff_provable T V _).symm

/-- - [AB05, Lemma 34] -/
lemma provable_solovay_imp_not_solovay {i j : M.World} (ne : i ≠ j) :
    𝗘𝗔 ⊢ solovay T M i 🡒 ∼solovay T M j :=
  complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    simpa [models_iff, val_solovay] using Solovay.exclusive ne

/-- - [AB05, Lemma 34] -/
lemma provable_solovay_imp_consistent {i j : M.World} (h : i ≺ j) :
    𝗘𝗔 ⊢ solovay T M i 🡒 T.elementaryProvability.dia (solovay T M j) :=
  complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    apply Semantics.Imp.models_imply.mpr
    intro hi
    have := ((val_solovay (T := T) (M := M) (V := V) i).mp (models_iff.mp hi)).2 j h
    simpa [solovay, models_elementaryProvability_iff] using this

variable (T M) in
/-- - [AB05, Lemma 34] -/
lemma provable_disjunction_solovay : 𝗘𝗔 ⊢ ⩖ j, solovay T M j :=
  complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    simpa [models_iff, val_solovay] using exists_solovay (T := T) (M := M)

lemma provable_solovay_imp_refutation {i : M.World} (ne : M.root ≠ i) :
    𝗘𝗔 ⊢ solovay T M i 🡒 T.elementaryProvability (∼solovay T M i) :=
  complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    apply Semantics.Imp.models_imply.mpr
    intro hi
    simpa [solovay, models_elementaryProvability_iff] using
      Solovay.refute ne ((val_solovay (T := T) (M := M) (V := V) i).mp (models_iff.mp hi))

lemma provable_solovay_imp_reachSentence (i : M.World) :
    𝗘𝗔 ⊢ solovay T M i 🡒 reachSentence T M i :=
  complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    apply Semantics.Imp.models_imply.mpr
    intro hi
    exact models_iff.mpr <| (val_reachSentence i).mpr
      ((val_solovay (T := T) (M := M) (V := V) i).mp (models_iff.mp hi)).1

open Classical in
lemma provable_reachSentence_imp (i : M.World) :
    𝗘𝗔 ⊢ reachSentence T M i 🡒 solovay T M i ⋎ ⩖ j ∈ {j : M.World | i ≺ j}, solovay T M j :=
  complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    apply Semantics.Imp.models_imply.mpr
    intro h
    have := Reach.disjunction i ((val_reachSentence i).mp (models_iff.mp h))
    simpa [models_iff, val_solovay] using this

lemma reachSentence_sigma1 (i : M.World) :
    ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 (reachSentence T M i) := by
  simpa [reachSentence] using Bounding.PrenexHierarchy.exs
    (Bounding.PrenexHierarchy.zero_iff_bounded.mpr
      ((Bounding.Hierarchy.zero_iff_bounded.mp (reach_bounded T M i)).rew _))

variable [𝗘𝗔 ⪯ T]

open Classical in
/-- - [AB05, Lemma 34] -/
lemma provable_solovay_imp_box_disjunction {i : M.World} (ne : M.root ≠ i) :
    𝗘𝗔 ⊢ solovay T M i 🡒
      T.elementaryProvability (⩖ j ∈ {j : M.World | i ≺ j}, solovay T M j) := by
  have : 𝗣𝗔⁻ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance inferInstance
  set D := ⩖ j ∈ {j : M.World | i ≺ j}, solovay T M j
  set R := reachSentence T M i
  set 𝔅 := T.elementaryProvability
  have h₁ := provable_solovay_imp_reachSentence (T := T) (M := M) i
  have h₂ : 𝗘𝗔 ⊢ R 🡒 𝔅 R := provable_sigma1_complete (reachSentence_sigma1 i)
  have h₃ := provable_solovay_imp_refutation (T := T) ne
  have h₄ : 𝗘𝗔 ⊢ 𝔅 (R 🡒 ∼solovay T M i 🡒 D) := by
    apply 𝔅.D1
    have := Entailment.WeakerThan.pbl (𝓢 := 𝗘𝗔) (𝓣 := T)
      (provable_reachSentence_imp (T := T) (M := M) i)
    cl_prover [this]
  have h₅ : 𝗘𝗔 ⊢ 𝔅 (R 🡒 ∼solovay T M i 🡒 D) 🡒 𝔅 R 🡒 𝔅 (∼solovay T M i 🡒 D) := 𝔅.D2
  have h₆ : 𝗘𝗔 ⊢ 𝔅 (∼solovay T M i 🡒 D) 🡒 𝔅 (∼solovay T M i) 🡒 𝔅 D := 𝔅.D2
  exact mdp₁ (C_trans (C_trans h₁ h₂) (C_trans (h₅ ⨀ h₄) h₆)) h₃

variable (T M) in
open Classical in
/-- The realization sending each atom to the disjunction of the Solovay sentences of the worlds
forcing it. -/
noncomputable def solovayRealization : Realization α ℒₒᵣ :=
  ⟨fun a ↦ ⩖ i ∈ { i : M.World | i ⊩ (.atom a) }, solovay T M i⟩

variable {i : M.World} {A : ProvabilityLogic.Formula α}

private lemma mainlemma_aux (hri : M.root ≠ i) :
    (i ⊩ A → 𝗘𝗔 ⊢ solovay T M i 🡒 A.interpret (solovayRealization T M) T.elementaryProvability) ∧
    (i ⊮ A →
      𝗘𝗔 ⊢ solovay T M i 🡒 ∼A.interpret (solovayRealization T M) T.elementaryProvability) := by
  induction A generalizing i with
  | falsum => simp
  | atom a =>
    constructor
    · exact fun h ↦ right_Fdisj'_intro _ _ (by simpa using h)
    · exact fun h ↦ CN_of_CN_right <| left_Fdisj'_intro _ _ fun j hj ↦
        provable_solovay_imp_not_solovay <| by
          rintro rfl
          simp_all
  | imp A B ihA ihB => exact Formula.interpret_imp_of (ihA hri) (ihB hri)
  | box A ihA =>
    have hrj {j : M.World} (Rij : i ≺ j) : M.root ≠ j := by
      rintro rfl
      exact Std.Irrefl.irrefl i <| IsTrans.trans _ _ _ Rij (M.root_rel i hri.symm)
    constructor
    · intro h
      exact C_trans (provable_solovay_imp_box_disjunction hri) <|
        T.elementaryProvability.mono' <| left_Fdisj'_intro _ _ fun j hj ↦
          (ihA (hrj (by simpa using hj))).1 (forces_box.mp h j (by simpa using hj))
    · intro h
      obtain ⟨j, Rij, hA⟩ := not_forces_box.mp h
      exact C_trans (provable_solovay_imp_consistent Rij) <| contra <|
        T.elementaryProvability.mono' <| CN_of_CN_right <| (ihA (hrj Rij)).2 hA

/-- - [AB05, Lemma 35] -/
lemma mainlemma (hri : M.root ≠ i) :
    i ⊩ A → 𝗘𝗔 ⊢ solovay T M i 🡒 A.interpret (solovayRealization T M) T.elementaryProvability :=
  (mainlemma_aux hri).1

/-- - [AB05, Lemma 35] -/
lemma mainlemma_neg (hri : M.root ≠ i) :
    i ⊮ A → 𝗘𝗔 ⊢ solovay T M i 🡒 ∼A.interpret (solovayRealization T M) T.elementaryProvability :=
  (mainlemma_aux hri).2

lemma theory_height (h : M.root ⊩ ◇(∼A))
    (b : T ⊢ A.interpret (solovayRealization T M) T.elementaryProvability) :
    T.elementaryProvability.height < M.height := by
  classical
  have : 𝗣𝗔⁻ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance inferInstance
  obtain ⟨i, hi, hiA⟩ := forces_dia.mp h
  apply T.elementaryProvability.height_lt_pos_of_boxBot
    (T.elementaryProvability.syntactical_sound ℕ) (n := M.height)
    (Nat.zero_lt_of_lt (Model.rank_lt_of_rel hi))
  have h₁ : 𝗘𝗔 ⊢ (⩖ j, solovay T M j) 🡒 ∼solovay T M M.root 🡒
      T.elementaryProvability^[M.height] ⊥ := by
    apply left_Udisj_intro
    intro j
    rcases eq_or_ne j M.root with rfl | hj
    · cl_prover
    · have : 𝗘𝗔 ⊢ solovay T M j 🡒 T.elementaryProvability^[M.height] ⊥ := by
        simpa using mainlemma (T := T) hj.symm (A := □^[M.height] ⊥) <|
          Model.forces_boxItr_bot_iff.mpr <| RootedModel.rank_lt_height <| M.root_rel j hj
      cl_prover [this]
  have h₂ : 𝗘𝗔 ⊢ T.elementaryProvability.dia (solovay T M i) 🡒
      ∼T.elementaryProvability (A.interpret (solovayRealization T M) T.elementaryProvability) := by
    simpa [ProvabilityAbstraction.Provability.dia] using!
      T.elementaryProvability.dia_mono <| Entailment.WeakerThan.pbl <|
        mainlemma_neg (ne_of_irrefl hi) (forces_neg.mp hiA)
  cl_prover [T.elementaryProvability.D1 b, h₁, provable_disjunction_solovay T M,
    provable_solovay_imp_consistent (T := T) hi, h₂]

end theory

end FFL.FirstOrder.Arithmetic.EA.SolovaySentences

namespace FFL.ProvabilityLogic

open FirstOrder Arithmetic EA.SolovaySentences ProvabilityAbstraction
open Kripke Kripke.Model.World

universe u

variable {α : Type u} {A : Formula α} {T : ArithmeticTheory} [T.ElementaryPresented] [𝗘𝗔 ⪯ T]

theorem unprovable_realization_exists_of_elementaryArithmetic {κ : Type*} [Nonempty κ]
    (M : RootedModel κ α) [Fintype M.World] [M.IsGL] (hA : M.root ⊮ A)
    (h : M.height < T.elementaryProvability.height) :
    ∃ f : Realization α ℒₒᵣ, T ⊬ A.interpret f T.elementaryProvability := by
  use solovayRealization T M.extendRoot
  contrapose! h
  apply Order.le_of_lt_add_one
  calc
    T.elementaryProvability.height < M.extendRoot.height := theory_height
      (forces_dia.mpr ⟨some M.root, trivial, RootedModel.extendRoot.forces_some.not.mpr hA⟩) h
    _ = M.height + 1 := by simp [RootedModel.extendRoot.height_extendRoot]

end FFL.ProvabilityLogic
