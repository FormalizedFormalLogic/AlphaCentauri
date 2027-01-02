module

public meta import AlphaCentauri.Zoo.Attribute
public import AlphaCentauri.FirstOrder.Arithmetic.NumberTheory.Pigeonhole
public import AlphaCentauri.FirstOrder.Arithmetic.Pigeonhole.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Prenex

/-! # Pigeonhole principles and collection

The pigeonhole scheme `𝗣𝗛𝗣 𝚺 (n + 2)` is equivalent to `𝗕𝚺(n + 2)`, and `𝗣𝗛𝗣 𝚺 1` implies `𝗕𝚺₁`.

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bounding.HierarchySymbol
open _root_.FFL.Entailment

attribute [-simp] Semantics.ModelsSet.setOf_iff Semantics.ModelsSet.union_iff

-- `definability` knows these only for the ranks `0` and `n + 1`, not for a variable rank.
attribute [local aesop 6 (rule_sets := [Definability]) safe]
  Definable.arithmetic_bounded_comp₁
  Definable.arithmetic_bounded_comp₂
attribute [local aesop 8 (rule_sets := [Definability]) safe]
  Definable.arithmetic_ball_blt
  Definable.arithmetic_ball_ble
  Definable.arithmetic_bexs_blt
  Definable.arithmetic_bexs_ble

section

variable {V : Type*} [ORingStructure V] {n : ℕ} {R Q : V → V → Prop}

lemma models_ISigma_of_models_PigeonholeOnPrenexHierarchy_succ [V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 1)] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝚺 n := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 1))
  have hPA : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := 0)
  apply Semantics.ModelsSet.union_iff.mpr ⟨hPA, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  suffices ∀ f : ℕ → V, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [succInd, Matrix.constant_eq_singleton] using this
  intro f zero succ
  by_contra! hcon
  obtain ⟨a, ha⟩ := hcon
  have hP : PrenexDefinablePred 𝚺 n fun x : V ↦ φ.Eval ![x] f :=
    ⟨Rew.rewriteMap f ▹ φ, hφ.rew _, fun v ↦ by
      rw [Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_one (v := v)]
      simp⟩
  have hN : PrenexDefinablePred 𝚷 n fun x : V ↦ ¬φ.Eval ![x] f := hP.not
  have h₁ : PrenexDefinableRel 𝚺 (n + 1) fun x y : V ↦ y + 1 = x :=
    .of_definable_zero (by definability)
  have h₂ : PrenexDefinableRel 𝚺 (n + 1) fun x y : V ↦ y = x :=
    .of_definable_zero (by definability)
  have hR : PrenexDefinableRel 𝚺 (n + 1) fun x y : V ↦
      φ.Eval ![x] f ∧ y = x ∨ ¬φ.Eval ![x] f ∧ y + 1 = x :=
    (((hP.retraction ![0]).of_lt n.lt_succ_self 𝚺).and h₂).or <|
      ((hN.retraction ![0]).of_lt n.lt_succ_self 𝚺).and h₁
  obtain ⟨x, hx, x', hx', y, hy, hne, h⟩ :=
    PigeonholeOnPrenexHierarchy.pigeonhole hR a <| by
      intro x hx
      by_cases h : φ.Eval ![x] f
      · have hxa : x ≠ a := by
          rintro rfl
          exact ha h
        exact ⟨x, (Arithmetic.lt_succ_iff_le.mp hx).lt_of_ne hxa, Or.inl ⟨h, rfl⟩⟩
      · have hx₀ : x ≠ 0 := by
          rintro rfl
          exact h zero
        obtain ⟨y, rfl⟩ := Arithmetic.exists_succ_of_ne_zero hx₀
        exact ⟨y, by simpa using hx, Or.inr ⟨h, rfl⟩⟩
  rcases h with ⟨⟨h, rfl⟩ | ⟨h, rfl⟩, ⟨h', h₃⟩ | ⟨h', h₃⟩⟩
  · exact hne h₃
  · exact h' <| h₃ ▸ succ _ h
  · exact h <| h₃ ▸ succ _ h'
  · exact hne h₃

/-- In a model of `𝗣𝗛𝗣 𝚺 (n + 1)`, a prenex `𝚺ᴬ_[n + 1]`-definable, possibly multivalued, injection
of `[0, a)` into itself is surjective. -/
lemma PigeonholeOnPrenexHierarchy.exists_of_injective [V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 1)]
    (hR : PrenexDefinableRel 𝚺 (n + 1) R) {a : V} (total : ∀ x < a, ∃ y < a, R x y)
    (inj : ∀ x < a, ∀ x' < a, ∀ y < a, R x y → R x' y → x = x') : ∀ y < a, ∃ x < a, R x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 1))
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := 0)
  intro b hb
  by_contra! hRb
  obtain ⟨a, rfl⟩ := Arithmetic.exists_succ_of_ne_zero <| (zero_le.trans_lt hb).ne'
  -- `b` takes the place of the value `a`.
  have hS : PrenexDefinableRel 𝚺 (n + 1) fun x z ↦ ∃ y, R x y ∧ (y = z ∨ y = a ∧ z = b) := by
    have h₀ : 𝚺ᴬ₀.DefinableRel fun y z : V ↦ y = z ∨ y = a ∧ z = b := by definability
    exact ((hR.retraction ![1, 0]).and <|
      PrenexDefinable.of_definable_zero h₀ |>.retraction ![0, 2]).exs
  obtain ⟨x, hx, x', hx', z, hz, hne, ⟨y, hy, h⟩, ⟨y', hy', h'⟩⟩ :=
    PigeonholeOnPrenexHierarchy.pigeonhole hS a <| by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := total x hx
      rcases (Arithmetic.lt_succ_iff_le.mp hy).lt_or_eq with hy | rfl
      · exact ⟨y, hy, y, hxy, Or.inl rfl⟩
      · have hne : b ≠ y := by
          rintro rfl
          exact hRb x hx hxy
        exact ⟨b, (Arithmetic.lt_succ_iff_le.mp hb).lt_of_ne hne, y, hxy, Or.inr ⟨rfl, rfl⟩⟩
  rcases h with rfl | ⟨rfl, rfl⟩ <;> rcases h' with rfl | ⟨rfl, h'⟩
  · exact hne <| inj x hx x' hx' _ (hz.trans (lt_add_one a)) hy hy'
  · exact hRb x hx <| h' ▸ hy
  · exact hRb x' hx' hy'
  · exact hne <| inj x hx x' hx' _ (lt_add_one _) hy hy'

private lemma exists_code [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n] (hQ : 𝚷ᴬ_[n].DefinableRel Q) (a : V) :
    ∃ D : V → V → Prop, 𝚺ᴬ_[n].DefinableRel D ∧
      ∀ y, ∃ s, ∀ x < a, D x s ↔ ∃ z ≤ y, Q x z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_IBroadSigma (n := n)
  rcases n with _ | n
  · use fun x s ↦ ∃ z ≤ s, Q x z
    have : 𝚺ᴬ₀.DefinableRel fun x s : V ↦ ∃ z ≤ s, Q x z := by
      have : 𝚺ᴬ₀.DefinableRel Q := hQ.of_zero
      definability
    exact ⟨this, fun y ↦ ⟨y, by simp⟩⟩
  · have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺(n + 1) := inferInstance
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_InductionOnPrenexHierarchy_of_le (show 1 ≤ n + 1 by omega)
    have : Fact (1 ≤ n + 1) := ⟨by omega⟩
    use fun x s ↦ x ∈ s
    and_intros
    · definability
    · intro y
      obtain ⟨s, -, hs⟩ := finset_comprehension (Γ := 𝚷) (m := n + 1)
        (P := fun x ↦ ∃ z ≤ y, Q x z) (by definability) a
      exact ⟨s, hs⟩

/-- `s` codes, through `D`, the elements of `[0, a)` with a value up to the least value of `x`. -/
private def IsStage (Q D : V → V → Prop) (a x s : V) : Prop :=
  ∃ y, ((∀ v < y, ¬Q x v) ∧ ∀ u < a, ∀ v ≤ y, Q u v → D u s) ∧
    Q x y ∧ ∀ u < a, D u s → ∃ v ≤ y, Q u v

/-- `x` has the least value among the elements of `[0, a)` not coded by `s`. -/
private def IsNext (Q D : V → V → Prop) (a x s : V) : Prop :=
  ∃ y, (∀ u < a, ∀ v < y, Q u v → D u s) ∧ Q x y ∧ ¬D x s

section

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n] {D : V → V → Prop} (hQ : 𝚷ᴬ_[n].DefinableRel Q)
  (hD : 𝚺ᴬ_[n].DefinableRel D) (a : V)

include hQ hD

private lemma prenexDefinable_isStage : PrenexDefinableRel 𝚺 (n + 1) (IsStage Q D a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_IBroadSigma (n := n)
  exact PrenexDefinable.exists_and_of_definable
    (show 𝚺ᴬ_[n].DefinableRel₃ fun y x s : V ↦
      (∀ v < y, ¬Q x v) ∧ ∀ u < a, ∀ v ≤ y, Q u v → D u s by definability)
    (show 𝚷ᴬ_[n].DefinableRel₃ fun y x s : V ↦
      Q x y ∧ ∀ u < a, D u s → ∃ v ≤ y, Q u v by definability)

private lemma prenexDefinable_isNext : PrenexDefinableRel 𝚺 (n + 1) (IsNext Q D a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_IBroadSigma (n := n)
  exact PrenexDefinable.exists_and_of_definable
    (show 𝚺ᴬ_[n].DefinableRel₃ fun y _ s : V ↦ ∀ u < a, ∀ v < y, Q u v → D u s by definability)
    (show 𝚷ᴬ_[n].DefinableRel₃ fun y x s : V ↦ Q x y ∧ ¬D x s by definability)

end

private lemma IsStage.eq_of_isNext [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {D : V → V → Prop} {a x₁ x₂ z s₁ s₂ : V}
    (inj : ∀ x x' y, Q x y → Q x' y → x = x') (hx₁ : x₁ < a) (hx₂ : x₂ < a) (hz : z < a)
    (h₁ : IsStage Q D a x₁ s₁) (h₂ : IsStage Q D a x₂ s₂) (hz₁ : IsNext Q D a z s₁)
    (hz₂ : IsNext Q D a z s₂) : x₁ = x₂ := by
  obtain ⟨y₁, ⟨hm₁, hc₁⟩, hy₁, hd₁⟩ := h₁
  obtain ⟨y₂, ⟨hm₂, hc₂⟩, hy₂, hd₂⟩ := h₂
  obtain ⟨y, hl, hy, hzs⟩ := hz₁
  obtain ⟨y', hl', hy', hzs'⟩ := hz₂
  obtain rfl : y = y' := by grind
  have h₁ : y₁ < y := by grind
  have h₂ : y₂ < y := by grind
  obtain rfl : y₁ = y₂ := by grind
  exact inj _ _ _ hy₁ hy₂

private lemma collection_of_injective [V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 1)] (hQ : 𝚷ᴬ_[n].DefinableRel Q)
    (inj : ∀ x x' y, Q x y → Q x' y → x = x') (a : V) (h : ∀ x < a, ∃ y, Q x y) :
    ∃ b, ∀ x < a, ∃ y ≤ b, Q x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 n := models_ISigma_of_models_PigeonholeOnPrenexHierarchy_succ
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := n)
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 1))
  obtain ⟨D, hDσ, hD⟩ := exists_code hQ a
  have hleast : ∀ x < a, ∃ y, Q x y ∧ ∀ v < y, ¬Q x v := by
    intro x hx
    obtain ⟨y, hy⟩ := h x hx
    exact InductionOnHierarchy.least_number 𝚷 n (P := Q x) (by definability) hy
  have hleast' : ∀ s y, (∃ x < a, Q x y ∧ ¬D x s) →
      ∃ y, (∃ x < a, Q x y ∧ ¬D x s) ∧ ∀ v < y, ¬∃ x < a, Q x v ∧ ¬D x s := by
    intro s y hy
    exact InductionOnHierarchy.least_number 𝚷 n (P := fun y ↦ ∃ x < a, Q x y ∧ ¬D x s)
      (by definability) hy
  have hleast₀ : ∀ y, (∃ x < a, Q x y) → ∃ y, (∃ x < a, Q x y) ∧ ∀ v < y, ¬∃ x < a, Q x v := by
    intro y hy
    exact InductionOnHierarchy.least_number 𝚷 n (P := fun y ↦ ∃ x < a, Q x y)
      (by definability) hy
  by_contra! hunb
  obtain ⟨x₁, hx₁, -⟩ := hunb 0
  obtain ⟨y₁, hy₁⟩ := h x₁ hx₁
  obtain ⟨y₀, ⟨x₀, hx₀, hxy₀⟩, hy₀⟩ := hleast₀ y₁ ⟨x₁, hx₁, hy₁⟩
  have hR : PrenexDefinableRel 𝚺 (n + 1) fun x x' ↦ ∃ s, IsStage Q D a x s ∧ IsNext Q D a x' s :=
    (((prenexDefinable_isStage hQ hDσ a).retraction ![1, 0]).and <|
      (prenexDefinable_isNext hQ hDσ a).retraction ![2, 0]).exs
  have total : ∀ x < a, ∃ x' < a, ∃ s, IsStage Q D a x s ∧ IsNext Q D a x' s := by
    intro x hx
    obtain ⟨y, hy, hlt⟩ := hleast x hx
    obtain ⟨s, hs⟩ := hD y
    obtain ⟨x₂, hx₂, h₂⟩ := hunb y
    obtain ⟨y₂, hy₂⟩ := h x₂ hx₂
    obtain ⟨y', ⟨x', hx', hy', hxs⟩, hlt'⟩ := hleast' s y₂ (by grind)
    exact ⟨x', hx', s, ⟨y, ⟨hlt, by grind⟩, hy, by grind⟩, y', by grind, hy', hxs⟩
  obtain ⟨x, hx, s, ⟨y, ⟨-, hs⟩, hy, -⟩, -, -, -, hx₀s⟩ :=
    PigeonholeOnPrenexHierarchy.exists_of_injective hR total (fun x hx x' hx' z hz ⟨s, hs, hz₁⟩
      ⟨s', hs', hz₂⟩ ↦ hs.eq_of_isNext inj hx hx' hz hs' hz₁ hz₂) x₀ hx₀
  exact hx₀s <| hs x₀ hx₀ y₀ (not_lt.mp fun hlt ↦ hy₀ y hlt ⟨x, hx, hy⟩) hxy₀

lemma collection_of_models_PigeonholeOnPrenexHierarchy_succ [V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 1)]
    (hQ : 𝚷ᴬ_[n].DefinableRel Q) (a : V) (h : ∀ x < a, ∃ y, Q x y) :
    ∃ b, ∀ x < a, ∃ y < b, Q x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 1))
  have hQ' : 𝚷ᴬ_[n].DefinableRel fun x p : V ↦ p = ⟪x, π₂ p⟫ ∧ Q x (π₂ p) := by definability
  obtain ⟨b, hb⟩ := collection_of_injective hQ' (by grind [pair_ext_iff]) a <| by
    intro x hx
    obtain ⟨y, hy⟩ := h x hx
    exact ⟨⟪x, y⟫, by simpa using hy⟩
  use b + 1
  intro x hx
  obtain ⟨p, hp, -, hy⟩ := hb x hx
  exact ⟨π₂ p, Arithmetic.lt_succ_iff_le.mpr <| (pi₂_le_self p).trans hp, hy⟩

lemma models_BSigma_succ_of_models_PigeonholeOnPrenexHierarchy_succ [V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 1)] :
    V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n := Semantics.ModelsSet.union_iff.mpr
    ⟨models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 1)) Set.subset_union_left,
      models_of_ss (CollectionScheme.models_of_collection (Γ := 𝚷) (n := n)
        collection_of_models_PigeonholeOnPrenexHierarchy_succ)
        (CollectionScheme_subset (·.hierarchy))⟩
  infer_instance

lemma pigeonhole_of_models_BSigma [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 2)] (hR : 𝚺ᴬ_[n + 2].DefinableRel R)
    (a : V) (total : ∀ x < a + 1, ∃ y < a, R x y) :
    ∃ x < a + 1, ∃ x' < a + 1, ∃ y < a, x ≠ x' ∧ R x y ∧ R x' y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺(n + 1) := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 2))
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_InductionOnPrenexHierarchy_of_le (show 1 ≤ n + 1 by omega)
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷(n + 1) :=
    models_CollectionOnPrenexHierarchy_of_lt (Γ' := 𝚺) (n + 1).lt_succ_self
  have : Fact (1 ≤ n + 1) := ⟨by omega⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  obtain ⟨P, hP, hRP⟩ := exists_pi_definableRel_iff (n := n + 1) (P := fun p : V ↦ R (π₁ p) (π₂ p))
    (by definability)
  replace hRP : ∀ x y, R x y ↔ ∃ w, P ⟪x, y⟫ w := by
    intro x y
    simpa using hRP ⟪x, y⟫
  obtain ⟨b, hb⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) (n := n + 1)
    (R := fun x w ↦ ∃ y < a, P ⟪x, y⟫ w) (by definability) (a + 1) <| by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := total x hx
      obtain ⟨w, hw⟩ := (hRP x y).mp hxy
      exact ⟨w, y, hy, hw⟩
  obtain ⟨c, hc⟩ := exists_set_of_definableRel (m := n + 1) (R := fun x y ↦ ∀ w < b, ¬P ⟪x, y⟫ w)
    (by definability) (a + 1) a
  obtain ⟨x, hx, x', hx', y, hy, hne, h, h'⟩ := Arithmetic.pigeonhole (m := 1)
    (R := fun x y ↦ ⟪x, y⟫ ∉ c) (by definability) a <| by
      intro x hx
      obtain ⟨w, hw, y, hy, h⟩ := hb x hx
      exact ⟨y, hy, fun hxy ↦ (hc x hx y hy).mp hxy w hw h⟩
  have hRc : ∀ x < a + 1, ⟪x, y⟫ ∉ c → R x y := by
    intro x hx h
    grind
  exact ⟨x, hx, x', hx', y, hy, hne, hRc x hx h, hRc x' hx' h'⟩

lemma models_PigeonholeOnPrenexHierarchy_of_models_BSigma [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 2)] :
    V↓[ℒₒᵣ] ⊧* 𝗣𝗛𝗣 𝚺 (n + 2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 2))
  apply Semantics.ModelsSet.union_iff.mpr ⟨this, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  apply (models_pigeonholeAxiom_iff φ).mpr
  intro f a
  exact pigeonhole_of_models_BSigma (Bounding.definableRel_of_hierarchy hφ.hierarchy f) a

end

/-- The pigeonhole scheme for prenex `𝚺ᴬ_[n + 1]` formulas implies `𝗕𝚺(n + 1)`.
- [HP98] -/
theorem BSigma_succ_weakerThan_PigeonholeOnPrenexHierarchy_succ (n : ℕ) :
    𝗕𝚺(n + 1) ⪯ 𝗣𝗛𝗣 𝚺 (n + 1) :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦
    models_BSigma_succ_of_models_PigeonholeOnPrenexHierarchy_succ

/-- The pigeonhole scheme for prenex `𝚺ᴬ_[n + 2]` formulas is equivalent to `𝗕𝚺(n + 2)`.
- [HP98] -/
theorem PigeonholeOnPrenexHierarchy_equiv_BSigma (n : ℕ) : 𝗣𝗛𝗣 𝚺 (n + 2) ≊ 𝗕𝚺(n + 2) :=
  Equiv.antisymm ⟨
    weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_PigeonholeOnPrenexHierarchy_of_models_BSigma,
    BSigma_succ_weakerThan_PigeonholeOnPrenexHierarchy_succ (n + 1)⟩

@[zoo]
instance : 𝗕𝚺₁ ⪯ 𝗣𝗛𝗣 𝚺 1 := BSigma_succ_weakerThan_PigeonholeOnPrenexHierarchy_succ 0

@[zoo]
instance : 𝗣𝗛𝗣 𝚺 2 ≊ 𝗕𝚺 2 := PigeonholeOnPrenexHierarchy_equiv_BSigma 0

end FFL.FirstOrder.Arithmetic
