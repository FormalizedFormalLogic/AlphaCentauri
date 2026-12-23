module

public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
/-!
# Finite axiomatizability of uniform reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {s k : ℕ}

private lemma provable_substNumerals_prenexSatisfiedPrenex {V : Type} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) Empty k) {v : Fin k → V}
    (h : Provable T (substNumerals (⌜φ.val⌝ : V) v)) :
    Provable T (substNumerals (⌜(prenexSatisfiedPrenex 𝚺 s).val⌝ : V)
      ![matrixToVec v, ⌜φ.matrix.val⌝]) := by
  have : 𝗣𝗔⁻ ⪯ T := WeakerThan.trans (inferInstance : 𝗣𝗔⁻ ⪯ 𝗜𝚺₁) inferInstance
  let c : ℕ := ⌜φ.matrix.val⌝
  let G : 𝚺ᴬ₁.Semisentence (k + 2) := .mkSigma
    “e p. !lenDef ↑k e ∧ (⋀ i, !nthDef #i.succ.succ e ↑(i : Fin k).val) ∧ p = ↑c”
  let χ : ArithmeticSemisentence (k + 2) := G.val 🡒 (Rew.subst (fun i ↦ #i.succ.succ) ▹ φ.val) 🡒
    (Rew.subst ![#0, #1] ▹ (prenexSatisfiedPrenex 𝚺 s).val)
  let w : Fin (k + 2) → V := matrixToVec v :> (c : V) :> v
  have hχ (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin (k + 2) → W) : W ⊧/e χ := by
    suffices ↑k = len (e 0) → (∀ i : Fin k, e i.succ.succ = (e 0).[↑↑i]) → e 1 = ↑c →
        W ⊧/(Semiterm.val e Empty.elim ∘ fun i ↦ #i.succ.succ) φ.val →
          W ⊧/![e 0, e 1] (prenexSatisfiedPrenex 𝚺 s).val by
      simpa [χ, G, numeral_eq_natCast, -Bounding.Prenex.val_sigmaInv]
    intro hk hnth hc hφ
    apply (eval_prenexSatisfiedPrenex 𝚺 s (e 0) (e 1)).mpr
    rw [eq_matrixToVec_iff.mpr ⟨hk, fun i ↦ (hnth i).symm⟩, hc, Sentence.coe_quote_eq_quote]
    exact (prenexSatisfied_quote_iff φ _).mpr (by simpa [Function.comp_def] using hφ)
  have h₁ : T.internalize V ⊢
      (⌜G.val⌝ : Bootstrapping.Semiformula V ℒₒᵣ (k + 2)).subst (fun i ↦ 𝕹 (w i)) 🡒
        (⌜φ.val⌝ : Bootstrapping.Semiformula V ℒₒᵣ k).subst (fun i ↦ 𝕹 (v i)) 🡒
          (⌜(prenexSatisfiedPrenex 𝚺 s).val⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst
            ![𝕹 (matrixToVec v), 𝕹 (c : V)] := by
    simpa [χ, w, LCWQIsoGödelQuote.imply, typed_quote_rew_subst,
      Bootstrapping.Semiformula.substs_substs, Matrix.comp_vecCons',
      Matrix.vecHead, Matrix.vecTail, -Bounding.Prenex.val_sigmaInv] using
      tprovable_subst_numeral_of_models (T := T) hχ w
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) G (w := w) (by
    simp [G, w, numeral_eq_natCast])
  rw [substNumerals_eq_subst] at h ⊢
  apply tprovable_iff_provable.mp
  convert h₁ ⨀ h₂ ⨀ tprovable_iff_provable.mpr h using 2
  simp [funext_iff, Fin.forall_fin_two, c, Sentence.coe_quote_eq_quote]

private lemma provable_uniformReflectionSchema_of_prenexSatisfiedPrenex
    (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) Empty k) :
    insert (T.uniformReflectionSchema (prenexSatisfiedPrenex 𝚺 s).val) T ⊢
      T.uniformReflectionSchema φ.val := by
  set U := insert (T.uniformReflectionSchema (prenexSatisfiedPrenex 𝚺 s).val) T
  have hTU : T ⪯ U := WeakerThan.ofSubset (Set.subset_insert _ _)
  have : 𝗘𝗤 ℒₒᵣ ⪯ U :=
    WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁) (WeakerThan.trans inferInstance hTU)
  apply complete U
  intro (V : Type) _ hV
  have : V↓[ℒₒᵣ] ⊧* T := models_of_subtheory hV
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory this
  have hσ := (models_uniformReflectionSchema_iff T (prenexSatisfiedPrenex 𝚺 s).val).mp
    (models_iff.mp <| hV.models_set (Set.mem_insert _ T))
  apply models_iff.mpr
  apply (models_uniformReflectionSchema_iff T φ.val).mpr
  intro v hv
  have h := hσ _ (provable_substNumerals_prenexSatisfiedPrenex φ hv)
  rwa [eval_prenexSatisfiedPrenex, prenexSatisfied_quote_iff] at h

/-- `RFN` for `𝚺ᴬ_[n]` is finitely axiomatizable over `T`, for `1 ≤ n`.
- [AB05, §4.2] -/
theorem exists_finiteAxiomatization_uniformReflectionOn_Sigma {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : ArithmeticSentence, T ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] T ≊ insert σ T := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  use T.uniformReflectionSchema (prenexSatisfiedPrenex 𝚺 s).val
  apply Equiv.antisymm
  constructor
  · apply WeakerThan.ofAxm!
    rintro _ (hσ | ⟨k, _, ⟨φ, rfl⟩, rfl⟩)
    · exact by_axm <| Set.mem_insert_of_mem _ hσ
    · exact provable_uniformReflectionSchema_of_prenexSatisfiedPrenex φ
  · apply WeakerThan.ofAxm!
    rintro _ (rfl | hσ)
    · exact by_axm <| Set.mem_union_right _ ⟨2, _, Bounding.Prenex.val_prenexHierarchy, rfl⟩
    · exact by_axm <| Set.mem_union_left _ hσ

/-- - [AB05, §4.2] -/
theorem Peano_exists_finiteAxiomatization_uniformReflectionOn_Sigma {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : ArithmeticSentence, 𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] 𝗣𝗔 ≊ insert σ 𝗣𝗔 :=
  exists_finiteAxiomatization_uniformReflectionOn_Sigma hn

end FFL.FirstOrder.Arithmetic
