module

public import AlphaCentauri.FirstOrder.Arithmetic.Collection.Strong

/-! # The strong collection scheme

Strong collection for `𝚺ᴬ_[n + 1]` formulas, strong collection for `𝚷ᴬ_[n]` formulas and
`𝗜𝚺(n + 1)` are equivalent.

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bounding.HierarchySymbol
open _root_.FFL.Entailment

-- These take apart the hypotheses `V↓[ℒₒᵣ] ⊧* T` which `definability` needs as instances.
attribute [-simp] Semantics.ModelsSet.setOf_iff Semantics.ModelsSet.union_iff

-- `definability` knows these only for the ranks `0` and `n + 1`, not for a variable rank.
attribute [local aesop 6 (rule_sets := [Definability]) safe]
  Definable.arithmetic_bounded_comp₂
attribute [local aesop 8 (rule_sets := [Definability]) safe]
  Definable.arithmetic_bexs_blt

/-- Strong collection for `φ`: below every `a`, the witnesses `y` of `φ x y` are bounded at all `x`
that have one. -/
def strongCollectionAxiom {ξ : Type*} (φ : ArithmeticSemiformula ξ 2) : ArithmeticFormula ξ :=
  “∀ a, ∃ b, ∀ x < a, (∃ y, !φ x y) → ∃ y < b, !φ x y”

def StrongCollectionScheme (Γ : ArithmeticSemiformula ℕ 2 → Prop) : Set ArithmeticSentence :=
  { ψ | ∃ φ : ArithmeticSemiformula ℕ 2, Γ φ ∧ ψ = .univCl (strongCollectionAxiom φ) }

/-- Strong collection for the prenex `Γᴬ_[n]` formulas over `𝗜𝚺₀`. -/
abbrev StrongCollectionOnPrenexHierarchy (Γ : Polarity) (n : ℕ) : ArithmeticTheory :=
  𝗜𝚺₀ ∪ StrongCollectionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n)

instance (Γ : Polarity) (n : ℕ) : 𝗜𝚺₀ ⪯ StrongCollectionOnPrenexHierarchy Γ n :=
  WeakerThan.ofSubset Set.subset_union_left

instance (Γ : Polarity) (n : ℕ) : 𝗘𝗤 ℒₒᵣ ⪯ StrongCollectionOnPrenexHierarchy Γ n :=
  WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₀) inferInstance

section models

variable {V : Type*} [ORingStructure V] {Γ : Polarity} {n : ℕ}

lemma models_strongCollectionAxiom_iff (φ : ArithmeticSemiformula ℕ 2) :
    V↓[ℒₒᵣ] ⊧ .univCl (strongCollectionAxiom φ) ↔
      ∀ (f : ℕ → V) (a : V), ∃ b, ∀ x < a, (∃ y, φ.Eval ![x, y] f) → ∃ y < b, φ.Eval ![x, y] f := by
  simp [models_iff, Semiformula.eval_univCl, strongCollectionAxiom, Semiformula.eval_substs]

lemma StrongCollectionOnPrenexHierarchy.strong_collection
    [V↓[ℒₒᵣ] ⊧* StrongCollectionOnPrenexHierarchy Γ n] {R : V → V → Prop}
    (hR : PrenexDefinableRel Γ n R) (a : V) :
    ∃ b, ∀ x < a, (∃ y, R x y) → ∃ y < b, R x y := by
  obtain ⟨f, φ, hφ, hiff⟩ := hR.exists_eval_iff
  have h₁ : ∀ x y, R x y ↔ φ.Eval ![x, y] f := fun x y ↦ by simpa using hiff ![x, y]
  simpa [h₁] using (models_strongCollectionAxiom_iff φ).mp
    (models_of_mem (T := StrongCollectionOnPrenexHierarchy Γ n) <|
      Set.mem_union_right _ ⟨φ, hφ, rfl⟩) f a

lemma models_StrongCollectionOnPrenexHierarchy_pi_of_sigma_succ
    [h : V↓[ℒₒᵣ] ⊧* StrongCollectionOnPrenexHierarchy 𝚺 (n + 1)] :
    V↓[ℒₒᵣ] ⊧* StrongCollectionOnPrenexHierarchy 𝚷 n := by
  apply Semantics.ModelsSet.union_iff.mpr
    ⟨models_of_ss h Set.subset_union_left, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, H⟩ := hφ.exists_eval_iff_of_lt 𝚺 n.lt_succ_self
  replace H := H V
  apply (models_strongCollectionAxiom_iff φ).mpr
  simpa only [H] using (models_strongCollectionAxiom_iff (V := V) ψ).mp
    (models_of_mem (T := StrongCollectionOnPrenexHierarchy 𝚺 (n + 1)) <|
      Set.mem_union_right _ ⟨ψ, hψ, rfl⟩)

lemma models_BPi_of_models_StrongCollectionOnPrenexHierarchy
    [h : V↓[ℒₒᵣ] ⊧* StrongCollectionOnPrenexHierarchy Γ n] : V↓[ℒₒᵣ] ⊧* 𝗕 Γ n := by
  apply Semantics.ModelsSet.union_iff.mpr
    ⟨models_of_ss h Set.subset_union_left, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  suffices ∀ (f : ℕ → V) (a : V), (∀ x < a, ∃ y, φ.Eval ![x, y] f) →
      ∃ b, ∀ x < a, ∃ y < b, φ.Eval ![x, y] f by
    simpa [collectionAxiom] using this
  intro f a hφa
  obtain ⟨b, hb⟩ := (models_strongCollectionAxiom_iff φ).mp
    (models_of_mem (T := StrongCollectionOnPrenexHierarchy Γ n) <|
      Set.mem_union_right _ ⟨φ, hφ, rfl⟩) f a
  exact ⟨b, fun x hx ↦ hb x hx (hφa x hx)⟩

lemma models_ISigma_succ_of_models_StrongCollectionOnPrenexHierarchy_pi
    [h : V↓[ℒₒᵣ] ⊧* StrongCollectionOnPrenexHierarchy 𝚷 n] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺(n + 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n := models_BPi_of_models_StrongCollectionOnPrenexHierarchy
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (n + 1) := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n := models_IBroadSigma_of_models_BSigma_succ
  have hPA : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_IBroadSigma (n := n)
  apply Semantics.ModelsSet.union_iff.mpr ⟨hPA, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  suffices ∀ f : ℕ → V, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [succInd, Matrix.constant_eq_singleton] using this
  intro f zero succ a
  obtain ⟨Q, hQ, hφQ⟩ := exists_pi_definableRel_iff
    (Bounding.definablePred_of_hierarchy hφ.hierarchy f)
  have hQ' : PrenexDefinableRel 𝚷 n Q := .of_definable (Γ' := 𝚷) hQ
  obtain ⟨b, hb⟩ := StrongCollectionOnPrenexHierarchy.strong_collection hQ' (a + 1)
  have key : ∀ x < a + 1, ∃ y < b, Q x y := by
    apply InductionOnHierarchy.succ_induction 𝚷 n (P := fun x ↦ x < a + 1 → ∃ y < b, Q x y)
    · definability
    · intro h
      exact hb 0 h <| (hφQ 0).mp zero
    · intro x ih hx
      obtain ⟨y, -, hy⟩ := ih <| (lt_add_one x).trans hx
      exact hb (x + 1) hx <| (hφQ _).mp <| succ x <| (hφQ x).mpr ⟨y, hy⟩
  obtain ⟨y, -, hy⟩ := key a (lt_add_one a)
  exact (hφQ a).mpr ⟨y, hy⟩

lemma models_StrongCollectionOnPrenexHierarchy_sigma_succ_of_models_ISigma_succ
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺(n + 1)] :
    V↓[ℒₒᵣ] ⊧* StrongCollectionOnPrenexHierarchy 𝚺 (n + 1) := by
  apply Semantics.ModelsSet.union_iff.mpr
    ⟨models_ISigmaZero_of_models_InductionOnPrenexHierarchy V 𝚺 (n + 1),
      Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  apply (models_strongCollectionAxiom_iff φ).mpr
  intro f
  exact strong_collection (Bounding.definableRel_of_hierarchy hφ.hierarchy f)

end models

/-- Strong collection for `𝚺ᴬ_[n + 1]` formulas is equivalent to `𝗜𝚺(n + 1)`.
- [HP98] -/
theorem StrongCollectionOnPrenexHierarchy_sigma_succ_equiv_ISigma (n : ℕ) :
    StrongCollectionOnPrenexHierarchy 𝚺 (n + 1) ≊ 𝗜𝚺(n + 1) :=
  equiv_of_models.{0, 0}
    (fun _ _ _ ↦ models_StrongCollectionOnPrenexHierarchy_sigma_succ_of_models_ISigma_succ)
    (fun V _ _ ↦
      have : V↓[ℒₒᵣ] ⊧* StrongCollectionOnPrenexHierarchy 𝚷 n :=
        models_StrongCollectionOnPrenexHierarchy_pi_of_sigma_succ
      models_ISigma_succ_of_models_StrongCollectionOnPrenexHierarchy_pi)

/-- Strong collection for `𝚷ᴬ_[n]` formulas is equivalent to `𝗜𝚺(n + 1)`.
- [HP98] -/
theorem StrongCollectionOnPrenexHierarchy_pi_equiv_ISigma (n : ℕ) :
    StrongCollectionOnPrenexHierarchy 𝚷 n ≊ 𝗜𝚺(n + 1) :=
  equiv_of_models.{0, 0}
    (fun V _ _ ↦
      have : V↓[ℒₒᵣ] ⊧* StrongCollectionOnPrenexHierarchy 𝚺 (n + 1) :=
        models_StrongCollectionOnPrenexHierarchy_sigma_succ_of_models_ISigma_succ
      models_StrongCollectionOnPrenexHierarchy_pi_of_sigma_succ)
    (fun _ _ _ ↦ models_ISigma_succ_of_models_StrongCollectionOnPrenexHierarchy_pi)

end FFL.FirstOrder.Arithmetic
