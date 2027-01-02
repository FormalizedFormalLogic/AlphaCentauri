module

public import AlphaCentauri.FirstOrder.Arithmetic.PA.Induction
public import AlphaCentauri.FirstOrder.Tarski.DefinableExpansion

/-! # Expansions of models of `𝗣𝗔` by definable relations and functions

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

variable {L' : Language} {M : Type*} [ORingStructure M] [Tarski.Structure L' M]

instance : (Language.add ℒₒᵣ L').ORing := Language.ORing.mk

instance : Tarski.Structure.ORing (Language.add ℒₒᵣ L') M where
  zero := rfl
  one := rfl
  add _ _ := rfl
  mul _ _ := rfl
  eq _ _ := .rfl
  lt _ _ := .rfl

/-- An expansion of a model of `𝗣𝗔` by definable relations and functions satisfies induction for all
formulas of the expanded language.
- [Kay91] -/
theorem _root_.FFL.FirstOrder.IsDefinableExpansion.models_inductionScheme [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : IsDefinableExpansion ℒₒᵣ L' M) :
    M↓[Language.add ℒₒᵣ L'] ⊧* InductionScheme (Language.add ℒₒᵣ L') fun _ ↦ True := by
  apply models_theory_iff.mpr
  rintro _ ⟨φ, -, rfl⟩
  suffices ∀ e : ℕ → M, φ.Eval ![0] e → (∀ x, φ.Eval ![x] e → φ.Eval ![x + 1] e) →
      ∀ x, φ.Eval ![x] e by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this
  intro e
  exact Peano.succ_induction (P := fun x ↦ φ.Eval ![x] e) <|
    (h.definable_eval φ e).of_iff fun v ↦
      iff_of_eq <| congrArg (φ.Eval · e) (Matrix.fun_eq_vec_one v).symm

/-- If every model of `𝗣𝗔` has an expansion by definable relations and functions to a model of `T`,
then `𝗣𝗔` together with `T` and with induction for the expanded language is conservative over `𝗣𝗔`.
- [Kay91] -/
theorem Peano.provable_lMap_iff_of_isDefinableExpansion {T : Theory (Language.add ℒₒᵣ L')}
    (hT : ∀ (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∃ _ : Tarski.Structure L' M, IsDefinableExpansion ℒₒᵣ L' M ∧ M↓[Language.add ℒₒᵣ L'] ⊧* T)
    {σ : ArithmeticSentence} :
    𝗘𝗤 _ ∪ Theory.lMap (.add₁ ℒₒᵣ L') 𝗣𝗔 ∪ InductionScheme _ (fun _ ↦ True) ∪ T ⊢
      Semiformula.lMap (.add₁ ℒₒᵣ L') σ ↔ 𝗣𝗔 ⊢ σ := by
  constructor
  · intro h
    apply complete
    intro M _ _
    obtain ⟨_, hM, hT⟩ := hT M
    have hPA : M↓[Language.add ℒₒᵣ L'] ⊧* Theory.lMap (.add₁ ℒₒᵣ L') 𝗣𝗔 := by
      apply models_theory_iff.mpr
      rintro _ ⟨σ, hσ, rfl⟩
      have : M↓[ℒₒᵣ] ⊧ σ := Semantics.ModelsSet.models _ hσ
      exact Semiformula.models_lMap.mpr this
    have hU : M↓[Language.add ℒₒᵣ L'] ⊧* 𝗘𝗤 _ ∪ Theory.lMap (.add₁ ℒₒᵣ L') 𝗣𝗔 ∪
        InductionScheme _ (fun _ ↦ True) ∪ T := by
      simp only [Semantics.ModelsSet.union_iff]
      exact ⟨⟨⟨inferInstance, hPA⟩, hM.models_inductionScheme⟩, hT⟩
    exact Semiformula.models_lMap.mp <| models_of_provable hU h
  · intro h
    apply Theory.Proof.small_complete
    intro N hN
    apply Semiformula.models_lMap.mpr
    apply Theory.Proof.sound h
    apply Semantics.modelsSet_iff.mpr
    intro π hπ
    apply Semiformula.models_lMap.mp
    apply hN.models
    simp [Theory.lMap, Set.mem_image_of_mem _ hπ]

end FFL.FirstOrder.Arithmetic
