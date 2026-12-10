module

public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.ProvablyTotal.FastGrowing
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Provable

/-!
# Uniform `𝚺ᴬ₁` reflection and the fast-growing hierarchy

Uniform `𝚺ᴬ₁` reflection over `𝗜𝚺 n` and the totality of `ONote.fastGrowing (ONote.omegaTower n 1)`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment

variable {n : ℕ}

namespace OrdinalNotation.FastGrowing

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {k : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺(k + 1)]

lemma progressive_iterateJump_returns : Progressive (jump^[k] Returns : V → Prop) :=
  progressive_returns.iterate_jump (n := k + 1) k (by omega) returns_definable

lemma below_iterateJump_returns_succ {c : V} (h : Below (jump^[k] Returns) (addTerm 0 0 c)) :
    Below (jump^[k] Returns) (addTerm 0 0 (c + 1)) := by
  rw [← addTerm_add_one]
  apply progressive_iterateJump_returns.jump_zero _ (nf_addTerm_zero_zero c)
  · rw [addTerm_add_one]
    exact nf_addTerm_zero_zero _
  · exact h

lemma exists_fastGrowing_of_below_iterateJump_returns {x : V}
    (h : Below (jump^[k] Returns) (addTerm 0 0 x)) :
    ∃ y, FastGrowing (⌜ONote.omegaTower (k + 1) 1⌝ : V) x y := by
  have hq := progressive_iterateJump_returns _ (nf_addTerm_zero_zero (x + 1))
    (below_iterateJump_returns_succ h)
  obtain ⟨d, hd, hr⟩ := progressive_returns.fundamentalSequence_omegaTower (n := k + 1) k
    (by omega) returns_definable hq
  obtain ⟨y, hy⟩ := hr 1 (⟪⌜ONote.omegaTower (k + 1) 1⌝, 0⟫ ∷ 0) x
  use y
  apply Reaches.of_step
  rw [show (1 : V) = 0 + 1 by simp, step_of_limit hd]
  exact hy.trans (Reaches.of_step (by simpa using Reaches.refl _))

end OrdinalNotation.FastGrowing

open OrdinalNotation OrdinalNotation.FastGrowing in
/-- For `1 ≤ n`, `𝗜𝚺₁ ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n)` proves the totality of
`ONote.fastGrowing (ONote.omegaTower n 1)`.
- [Som95, Proposition 6.8] -/
theorem ISigma.uniformReflection_provable_fastGrowingTotal (hn : 1 ≤ n) :
    𝗜𝚺₁ ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n) ⊢
      isProvablyTotal (fastGrowingGraph (ONote.omegaTower n 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨φ, hφ⟩ := ISigma1.hasPrenex (fastGrowingGraph (ONote.omegaTower (k + 1) 1)).sigma_prop.exs
  set ψ : ArithmeticSemisentence 1 := “c. ∃ a, !addTermDef a 0 0 c ∧
    !(ordinalNotationBelowDef (ordinalNotationJumpDef^[k] fastGrowingReturnsDef.val)) a”
  have hψ (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (c : W) :
      W ⊧/![c] ψ ↔ Below (jump^[k] Returns) (addTerm 0 0 c) := by
    have hB {σ : ArithmeticSemisentence 1} {P : W → Prop} (hσ : ∀ a, W ⊧/![a] σ ↔ P a) (b : W) :
        W ⊧/![b] (ordinalNotationBelowDef σ) ↔ Below P b := by
      simp [ordinalNotationBelowDef, Below, hσ]
    have hJ (j : ℕ) (a : W) :
        W ⊧/![a] (ordinalNotationJumpDef^[j] fastGrowingReturnsDef.val) ↔ (jump^[j] Returns) a := by
      induction j generalizing a with
      | zero => simp [returns_defined.iff]
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simp [ordinalNotationJumpDef, jump, hB ih]
    simp [ψ, hB (hJ k)]
  have hφW (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : W) :
      W ⊧/![x] φ.val ↔ ∃ y, FastGrowing (⌜ONote.omegaTower (k + 1) 1⌝ : W) x y := by
    have h := models_iff.mp (consequence_iff'.mp (Theory.Proof.sound hφ) W)
    replace h := (Semiformula.eval_allClosure.mp h) ![x]
    simp only [LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq] at h
    rw [← h]
    generalize ONote.omegaTower (k + 1) 1 = o
    rw [Semiformula.eval_ex]
    apply exists_congr
    intro y
    rw [fastGrowingGraph, Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      Semiformula.eval_substs, fastGrowing_defined.iff]
    simp [quote_def, numeral_eq_natCast]
  have h₀ : 𝗜𝚺 (k + 1) ⊢ ∀¹* (Rew.subst (‘0’ :> fun i ↦ #i) ▹ ψ) := by
    apply complete.{0}
    intro W _ _
    have : W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (by omega)
    apply models_iff.mpr
    apply Semiformula.eval_allClosure.mpr
    intro e
    simpa [hψ] using below_zero _
  have hall (θ : ArithmeticSemisentence 1) (h : ∀ (W : Type) [ORingStructure W]
      [W↓[ℒₒᵣ] ⊧* 𝗜𝚺(k + 1)] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : W), W ⊧/![x] θ) : 𝗜𝚺 (k + 1) ⊢ ∀¹* θ := by
    apply complete.{0}
    intro W _ _
    have : W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (by omega)
    apply models_iff.mpr
    apply Semiformula.eval_allClosure.mpr
    intro e
    rw [show e = ![e 0] from funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl]
    exact h W (e 0)
  have hs : 𝗜𝚺 (k + 1) ⊢ ∀¹* (ψ 🡒 Rew.subst (‘#0 + 1’ :> fun i ↦ #i.succ) ▹ ψ) := by
    apply hall
    intro W _ _ _ x
    have hv : (fun i ↦ Semiterm.val ![x] Empty.elim
        ((‘#0 + 1’ :> fun i ↦ #i.succ : Fin 1 → ArithmeticSemiterm Empty 1) i)) = ![x + 1] :=
      funext <| Fin.cases (by simp) (fun i ↦ i.elim0)
    simp only [LogicalConnective.HomClass.map_imply, Semiformula.eval_rew, Function.comp_def,
      Rew.subst_bvar, hv, show ∀ g : Empty → W, g = Empty.elim from fun _ ↦ funext (·.elim),
      LogicalConnective.Prop.arrow_eq]
    rw [hψ, hψ]
    exact below_iterateJump_returns_succ
  have himp : 𝗜𝚺 (k + 1) ⊢ ∀¹* (ψ 🡒 φ.val) := by
    apply hall
    intro W _ _ _ x
    have h : W ⊧/![x] ψ → W ⊧/![x] φ.val := by
      rw [hψ, hφW]
      exact exists_fastGrowing_of_below_iterateJump_returns
    simpa using h
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁ ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 (k + 1)) :=
    WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁) inferInstance
  apply complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
    ModelsTheory.of_add_left V 𝗜𝚺₁ (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 (k + 1)))
  have : V↓[ℒₒᵣ] ⊧* 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 (k + 1)) :=
    ModelsTheory.of_add_right V 𝗜𝚺₁ (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 (k + 1)))
  apply (models_isProvablyTotal _).mpr
  intro v
  suffices ∃ y, FastGrowing (⌜ONote.omegaTower (k + 1) 1⌝ : V) (v 0) y by
    obtain ⟨y, hy⟩ := this
    use y
    rw [fastGrowingGraph, Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      Semiformula.eval_substs, fastGrowing_defined.iff]
    generalize ONote.omegaTower (k + 1) 1 = o at hy ⊢
    simpa [quote_def, numeral_eq_natCast] using hy
  set x := v 0
  have hrfn : V ⊧/![] ((𝗜𝚺 (k + 1)).uniformReflectionSchema φ.val) :=
    models_iff.mp <| Semantics.ModelsSet.models _
      (show _ ∈ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 (k + 1)) from
        ⟨_, _, φ.val_prenexHierarchy, rfl⟩)
  apply (hφW V x).mp
  apply (models_uniformReflectionSchema_iff _ φ.val).mp hrfn ![x]
  apply Bootstrapping.provable_substNumerals_of_provable_imp himp
  exact Bootstrapping.provable_substNumerals_of_provable_zero_of_provable_succ ψ h₀ hs x ![]


/-- `𝗜𝚺₁` plus the totality of `ONote.fastGrowing (ONote.omegaTower 1 1)` proves
`𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] 𝗜𝚺₁`.
- [Som95, Proposition 6.8] -/
axiom ISigma1.uniformReflection_of_fastGrowingTotal :
    insert (isProvablyTotal (fastGrowingGraph (ONote.omegaTower 1 1))) 𝗜𝚺₁ ⊢*
      𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] 𝗜𝚺₁

/-- For `2 ≤ n`, `𝗜𝚺₁` plus the totality of `ONote.fastGrowing (ONote.omegaTower n 1)` proves
`𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n)`.
- [Fre15, Theorem 3.12] -/
axiom ISigma.uniformReflection_of_fastGrowingTotal (hn : 2 ≤ n) :
    insert (isProvablyTotal (fastGrowingGraph (ONote.omegaTower n 1))) 𝗜𝚺₁ ⊢*
      𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n)

/-- For `1 ≤ n`, `𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n)` and the totality of
`ONote.fastGrowing (ONote.omegaTower n 1)` are equivalent over `𝗜𝚺₁`.
- [Som95, Proposition 6.8] -/
theorem ISigma.uniformReflection_equiv_fastGrowingTotal (hn : 1 ≤ n) :
    𝗜𝚺₁ ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] (𝗜𝚺 n) ≊
      insert (isProvablyTotal (fastGrowingGraph (ONote.omegaTower n 1))) 𝗜𝚺₁ := by
  apply Equiv.antisymm
  constructor
  · apply WeakerThan.ofAxm!
    rintro σ (hσ | hσ)
    · exact by_axm (Set.mem_insert_of_mem _ hσ)
    · rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn
      · exact ISigma1.uniformReflection_of_fastGrowingTotal hσ
      · exact ISigma.uniformReflection_of_fastGrowingTotal hn hσ
  · apply WeakerThan.ofAxm!
    rintro σ (rfl | hσ)
    · exact ISigma.uniformReflection_provable_fastGrowingTotal hn
    · exact by_axm (Set.mem_union_left _ hσ)

end FFL.FirstOrder.Arithmetic
