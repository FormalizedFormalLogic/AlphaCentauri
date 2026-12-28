module

public import AlphaCentauri.FirstOrder.Arithmetic.PA.Induction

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

variable (L' M) in
/-- The symbols of `L'` are interpreted in `M` by relations and functions definable with
parameters. -/
structure IsDefinableExpansion : Prop where
  func {k : ℕ} (f : L'.Func k) : (ℒₒᵣ).DefinableFunction (Tarski.Structure.func (M := M) f)
  rel {k : ℕ} (r : L'.Rel k) : (ℒₒᵣ).Definable (Tarski.Structure.rel (M := M) r)

namespace IsDefinableExpansion

variable {ξ : Type*} (h : IsDefinableExpansion L' M)

include h

lemma definableFunction_val {n : ℕ} (t : Semiterm (Language.add ℒₒᵣ L') ξ n) (e : ξ → M) :
    (ℒₒᵣ).DefinableFunction fun v : Fin n → M ↦ t.val v e := by
  have hf {k : ℕ} (f : (Language.add ℒₒᵣ L').Func k) :
      (ℒₒᵣ).DefinableFunction (Tarski.Structure.func (M := M) f) := by
    rcases f with f | f
    · have : (ℒₒᵣ).DefinableFunction (Tarski.Structure.func (M := M) f) :=
        ⟨“y. y = !!(.func f fun i ↦ #i.succ)”, fun v ↦ by
          simp [Semiterm.val_func, Function.comp_def]⟩
      exact this
    · exact h.func f
  induction t with
  | bvar i => exact .projection i
  | fvar x => exact .const (e x)
  | func f v ih => simpa [Semiterm.val_func, Function.comp_def] using (hf f).substitution ih

/-- A formula with the symbols of `L'` defines in `M` a relation definable in arithmetic. -/
lemma definable_eval {n : ℕ} (φ : Semiformula (Language.add ℒₒᵣ L') ξ n) (e : ξ → M) :
    (ℒₒᵣ).Definable fun v : Fin n → M ↦ φ.Eval v e := by
  have hr {k : ℕ} (r : (Language.add ℒₒᵣ L').Rel k) :
      (ℒₒᵣ).Definable (Tarski.Structure.rel (M := M) r) := by
    rcases r with r | r
    · use .rel r fun i ↦ #i
      intro v
      rfl
    · exact h.rel r
  induction φ using Semiformula.rec' with
  | hverum | hfalsum => simp
  | hrel r v =>
    simpa [Semiformula.eval_rel, Function.comp_def] using
      (hr r).substitution fun i ↦ h.definableFunction_val (v i) e
  | hnrel r v =>
    simpa [Semiformula.eval_nrel, Function.comp_def] using
      ((hr r).substitution fun i ↦ h.definableFunction_val (v i) e).not
  | hand φ ψ ihφ ihψ => simpa using ihφ.and ihψ
  | hor φ ψ ihφ ihψ => simpa using ihφ.or ihψ
  | hall φ ih => simpa [Semiformula.eval_all] using .all (by simpa using ih)
  | hexs φ ih => simpa [Semiformula.eval_ex] using .exs (by simpa using ih)

/-- An expansion of a model of `𝗣𝗔` by definable relations and functions satisfies induction for all
formulas of the expanded language.
- [Kay91] -/
theorem models_inductionScheme [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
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

end IsDefinableExpansion

/-- If every model of `𝗣𝗔` has an expansion by definable relations and functions to a model of `T`,
then `𝗣𝗔` together with `T` and with induction for the expanded language is conservative over `𝗣𝗔`.
- [Kay91] -/
theorem Peano.provable_lMap_iff_of_isDefinableExpansion {T : Theory (Language.add ℒₒᵣ L')}
    (hT : ∀ (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∃ _ : Tarski.Structure L' M, IsDefinableExpansion L' M ∧ M↓[Language.add ℒₒᵣ L'] ⊧* T)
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
