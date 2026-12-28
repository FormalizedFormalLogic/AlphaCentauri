module

public import AlphaCentauri.FirstOrder.Arithmetic.Schema.DeltaLeastNumber
public import AlphaCentauri.FirstOrder.Arithmetic.Schemata
public import Foundation.FirstOrder.Arithmetic.IOpen.Basic
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv

/-! # Equivalence of `𝗟𝚫 (n + 1)` and `𝗕𝚺(n + 1)`

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bounding.HierarchySymbol
open _root_.FFL.Entailment

-- `definability` knows these only for the ranks `0` and `n + 1`, not for a variable rank.
attribute [local aesop 6 (rule_sets := [Definability]) safe]
  Definable.arithmetic_bounded_comp₁
  Definable.arithmetic_bounded_comp₂
attribute [local aesop 8 (rule_sets := [Definability]) safe]
  Definable.arithmetic_ball_blt
  Definable.arithmetic_ball_ble
  Definable.arithmetic_bexs_blt
  Definable.arithmetic_bexs_ble

variable {V : Type*} [ORingStructure V] {n : ℕ}

/-! ### The `𝚫` least number principle from collection -/

lemma least_number_of_models_BSigma_succ [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1)] {P : V → Prop}
    (hP : 𝚺ᴬ_[n + 1].DefinablePred P) (hPc : 𝚺ᴬ_[n + 1].DefinablePred (¬P ·)) {x : V} (h : P x) :
    ∃ y, P y ∧ ∀ z < y, ¬P z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1))
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n :=
    models_CollectionOnPrenexHierarchy_of_lt (Γ' := 𝚺) (Nat.lt_succ_self n)
  by_contra! hcon
  have hPp : 𝚷ᴬ_[n + 1].DefinablePred P := (Definable.not (Γ := 𝚷) hPc).of_iff (by simp)
  have h₁ : 𝚺ᴬ_[n + 1].DefinablePred fun x ↦ ∀ y ≤ x, ¬P y := by definability
  have h₂ : 𝚺ᴬ_[n + 1].DefinablePred fun x ↦ ∃ y ≤ x, P y := by definability
  obtain ⟨Q, hQ, hQP⟩ := exists_pi_definableRel_iff h₁
  obtain ⟨R, hR, hRP⟩ := exists_pi_definableRel_iff h₂
  have zero : ∀ y ≤ 0, ¬P y := by
    intro y hy hPy
    obtain ⟨z, hz, -⟩ := hcon y hPy
    simp_all
  have succ : ∀ x, (∀ y ≤ x, ¬P y) → ∀ y ≤ x + 1, ¬P y := by
    intro x ih y hy hPy
    obtain ⟨z, hz, hPz⟩ := hcon y hPy
    exact ih z (Arithmetic.lt_succ_iff_le.mp <| lt_of_lt_of_le hz hy) hPz
  exact succ_induction_of_complementary_exists_pi hQ hR hQP (fun x ↦ by simpa using hRP x)
    zero succ x x le_rfl h

lemma models_LDelta_of_models_BSigma_succ (n : ℕ) (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1)] : V↓[ℒₒᵣ] ⊧* 𝗟𝚫 (n + 1) := by
  have h₀ : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1))
  apply Semantics.ModelsSet.union_iff.mpr ⟨h₀, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, ψ, hφ, hψ, rfl⟩
  apply (models_deltaLeastNumber_iff φ ψ).mpr
  rintro f heq ⟨x, hx⟩
  exact least_number_of_models_BSigma_succ (P := fun x ↦ φ.Eval ![x] f)
    (Bounding.definablePred_of_hierarchy hφ.hierarchy f)
    ((Bounding.definablePred_of_hierarchy hψ.hierarchy f).of_iff fun x ↦ by simp [heq]) hx

/-! ### Collection from the `𝚫` least number principle -/

section

variable [V↓[ℒₒᵣ] ⊧* 𝗟𝚫 (n + 1)]

lemma models_IBroadSigma_of_models_LDelta_succ : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n := by
  have h : V↓[ℒₒᵣ] ⊧* 𝗟𝚫 (n + 1) := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_ss h Set.subset_union_left
  have hPA : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := 0)
  have : V↓[ℒₒᵣ] ⊧* 𝗟𝚺 n := by
    apply Semantics.ModelsSet.union_iff.mpr ⟨hPA, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨φ', hφ', Hφ⟩ := hφ.exists_eval_iff_of_lt 𝚺 (Nat.lt_succ_self n)
    obtain ⟨ψ, hψ, Hψ⟩ := hφ.neg.exists_eval_iff_of_lt 𝚺 (Nat.lt_succ_self n)
    have hax := (models_deltaLeastNumber_iff (V := V) φ' ψ).mp <|
      models_of_mem (T := 𝗟𝚫 (n + 1)) <| Set.mem_union_right _ <|
        mem_DeltaLeastNumberScheme_of_mem hφ' hψ
    suffices ∀ f : ℕ → V, (∃ x, φ.Eval ![x] f) → ∃ z, φ.Eval ![z] f ∧ ∀ x < z, ¬φ.Eval ![x] f by
      simpa [leastNumber, Matrix.constant_eq_singleton] using this
    rintro f ⟨x, hx⟩
    obtain ⟨z, hz, hlt⟩ := hax f (fun x ↦ by rw [← Hφ V, ← Hψ V]; simp) ⟨x, (Hφ V _ f).mp hx⟩
    exact ⟨z, (Hφ V _ f).mpr hz, fun y hy h ↦ hlt y hy <| (Hφ V _ f).mp h⟩
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚷 n :=
    models_InductionOnPrenexHierarchy_of_models_LeastNumberOnPrenexHierarchy 𝚺 n
  exact models_IBroadSigma_of_models_InductionOnPrenexHierarchy 𝚷 n V

end

section

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n]

private lemma exists_pi_definableRel_iff_of_sigma {P : V → Prop} (hP : 𝚺ᴬ_[n].DefinablePred P) :
    ∃ Q, 𝚷ᴬ_[n].DefinableRel Q ∧ ∀ x, P x ↔ ∃ w, Q x w := by
  rcases n with _ | n
  · use fun x _ ↦ P x
    and_intros
    · exact .of_iff (hP.of_zero.retraction ![0]) (by simp)
    · simp
  · have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n :=
      models_CollectionOnPrenexHierarchy_of_lt (Γ' := 𝚺) (Nat.lt_succ_self n)
    obtain ⟨Q, hQ, h⟩ := exists_pi_definableRel_iff hP
    exact ⟨Q, hQ.of_lt (by simp), h⟩

lemma prenexDefinablePred_exists_sigma_and_pi {S T : V → V → Prop}
    (hS : 𝚺ᴬ_[n].DefinableRel S) (hT : 𝚷ᴬ_[n].DefinableRel T) :
    PrenexDefinablePred 𝚺 (n + 1) fun x ↦ ∃ w, S x w ∧ T x w := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n)
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n)
  obtain ⟨Q, hQ, hSQ⟩ := exists_pi_definableRel_iff_of_sigma (n := n)
    (P := fun p : V ↦ S (π₁ p) (π₂ p)) (by definability)
  have hR : 𝚷ᴬ_[n].DefinableRel fun z x : V ↦ Q ⟪x, π₁ z⟫ (π₂ z) ∧ T x (π₁ z) := by
    definability
  obtain ⟨χ, hχ, hR⟩ := prenexDefinableRel_of_models_IBroadSigma (Γ := 𝚷) hR
  use ∃¹ χ
  constructor
  · exact hχ.exs
  · intro v
    rw [Semiformula.eval_ex]
    apply Iff.trans (exists_congr fun z ↦ hR (z :> v))
    constructor
    · rintro ⟨z, hQz, hTz⟩
      exact ⟨π₁ z, by simpa using (hSQ ⟪v 0, π₁ z⟫).mpr ⟨π₂ z, hQz⟩, hTz⟩
    · rintro ⟨w, hSw, hTw⟩
      obtain ⟨u, hu⟩ := (hSQ ⟪v 0, w⟫).mp (by simpa using hSw)
      exact ⟨⟪w, u⟫, by simpa using hu, by simpa using hTw⟩

end

section

variable [V↓[ℒₒᵣ] ⊧* 𝗟𝚫 (n + 1)] {Q : V → V → Prop}

private lemma exists_bound_of_total (hQ : 𝚷ᴬ_[n].DefinableRel Q) (h : ∀ x, ∃ y, Q x y) (a : V) :
    ∃ w, ∀ x < a, ∃ y ≤ w, Q x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n := models_IBroadSigma_of_models_LDelta_succ
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n)
  have : V↓[ℒₒᵣ] ⊧* DeltaLeastNumberScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (n + 1)) :=
    models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗟𝚫 (n + 1)) Set.subset_union_right
  have hB : ∀ w, 𝚺ᴬ_[n].DefinablePred fun x ↦ x < a ∧ ∀ y ≤ w, ¬Q x y := by
    intro w
    definability
  -- `T x w`: the bound `w` works for all arguments between `x` and `a`.
  let T : V → V → Prop := fun x w ↦ ∀ x' < a, x < x' → ∃ y ≤ w, Q x' y
  have hT : 𝚷ᴬ_[n].DefinableRel T := by
    unfold T
    definability
  -- `P x`: the least witness for `x` bounds those for all arguments between `x` and `a`.
  let P : V → Prop := fun x ↦ ∃ w, (∀ y < w, ¬Q x y) ∧ Q x w ∧ T x w
  have hmin : ∀ x, ∃ w, Q x w ∧ ∀ y < w, ¬Q x y := by
    intro x
    obtain ⟨w, hw⟩ := h x
    exact InductionOnHierarchy.least_number 𝚷 n (P := Q x) (by definability) hw
  have hPc : ∀ x, ¬P x ↔ ∃ w, ¬T x w ∧ Q x w := by
    intro x
    constructor
    · intro hx
      obtain ⟨w, hw, hlt⟩ := hmin x
      exact ⟨w, fun hTw ↦ hx ⟨w, hlt, hw, hTw⟩, hw⟩
    · rintro ⟨w, hTw, hw⟩ ⟨w', hlt, -, hTw'⟩
      have h₁ : w' ≤ w := not_lt.mp fun h ↦ hlt w h hw
      exact hTw fun x' hx' hxx' ↦ (hTw' x' hx' hxx').imp fun y hy ↦ ⟨hy.1.trans h₁, hy.2⟩
  have hPa : P a := by
    obtain ⟨w, hw, hlt⟩ := hmin a
    exact ⟨w, hlt, hw, fun x' hx' hax' ↦ absurd hx' hax'.not_gt⟩
  obtain ⟨x₀, ⟨w₀, -, hw₀, hT₀⟩, hx₀⟩ := DeltaLeastNumberScheme.least_number (P := P)
    (prenexDefinablePred_exists_sigma_and_pi (by definability) (by definability))
    ((prenexDefinablePred_exists_sigma_and_pi (S := fun x w ↦ ¬T x w) (by definability) hQ).of_iff
      fun v ↦ hPc (v 0)) hPa
  have hlt : ∀ x < a, (∀ y ≤ w₀, ¬Q x y) → x < x₀ := by
    intro x hx hbad
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · obtain ⟨y, hy, hQy⟩ := hT₀ x hx hlt
      exact hbad y hy hQy
    · exact hbad w₀ le_rfl hw₀
  use w₀
  by_contra! hcon
  obtain ⟨x, hx⟩ := hcon
  obtain ⟨x₁, ⟨hx₁, hbad₁⟩, hmax⟩ := InductionOnHierarchy.greatest_number 𝚺 n (hB w₀)
    (fun x hx ↦ (hlt x hx.1 hx.2).le) hx
  obtain ⟨w, hTw, hw⟩ := (hPc x₁).mp <| hx₀ x₁ <| hlt x₁ hx₁ hbad₁
  obtain ⟨x₂, hx₂, hlt₂, hbad₂⟩ : ∃ x₂ < a, x₁ < x₂ ∧ ∀ y ≤ w, ¬Q x₂ y := by simpa [T] using hTw
  have hw₀w : w₀ < w := not_le.mp fun h ↦ hbad₁ w h hw
  exact hmax x₂ hlt₂ ⟨hx₂, fun y hy ↦ hbad₂ y <| hy.trans hw₀w.le⟩

/-- In a model of `𝗟𝚫 (n + 1)`, `𝚷ᴬ_[n]` relations satisfy collection.
- [HP98] -/
lemma collection_of_models_LDelta_succ (hQ : 𝚷ᴬ_[n].DefinableRel Q) (a : V)
    (h : ∀ x < a, ∃ y, Q x y) : ∃ b, ∀ x < a, ∃ y < b, Q x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n := models_IBroadSigma_of_models_LDelta_succ
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n)
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n)
  have hQ' : 𝚷ᴬ_[n].DefinableRel fun x y ↦ x < a → Q x y := by definability
  have h' : ∀ x, ∃ y, x < a → Q x y := by
    intro x
    by_cases hx : x < a
    · exact (h x hx).imp fun _ hy _ ↦ hy
    · exact ⟨0, fun hxa ↦ absurd hxa hx⟩
  obtain ⟨w, hw⟩ := exists_bound_of_total hQ' h' a
  exact ⟨w + 1, fun x hx ↦ (hw x hx).imp fun y hy ↦
    ⟨Arithmetic.lt_succ_iff_le.mpr hy.1, hy.2 hx⟩⟩

end

lemma models_BSigma_succ_of_models_LDelta_succ (n : ℕ) (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗟𝚫 (n + 1)] : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n := Semantics.ModelsSet.union_iff.mpr
    ⟨models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗟𝚫 (n + 1)) Set.subset_union_left,
      models_of_ss (CollectionScheme.models_of_collection (Γ := 𝚷) (n := n)
        collection_of_models_LDelta_succ)
        (CollectionScheme_subset (·.hierarchy))⟩
  infer_instance

/-- The least number principle for `𝚫ᴬ_[n + 1]` formulas is equivalent to `𝗕𝚺(n + 1)`.
- [HP98] -/
theorem LDelta_succ_equiv_BSigma (n : ℕ) : 𝗟𝚫 (n + 1) ≊ 𝗕𝚺(n + 1) :=
  equiv_of_models.{0, 0} (fun V _ _ ↦ models_LDelta_of_models_BSigma_succ n V)
    (fun V _ _ ↦ models_BSigma_succ_of_models_LDelta_succ n V)

end FFL.FirstOrder.Arithmetic
