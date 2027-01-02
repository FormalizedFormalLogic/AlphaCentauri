module

public import AlphaCentauri.FirstOrder.Arithmetic.Induction.ParameterFree
public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.Shortening
public import AlphaCentauri.FirstOrder.Arithmetic.PA.Induction

/-! # Parameter-free axiomatizations of `𝗣𝗔`

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Peano

open _root_.FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M]

/-- A model of `𝗣𝗔⁻` in which every inductive set defined by a formula without parameters is the
whole model satisfies `𝗣𝗔`. -/
lemma models_of_isInductive [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (h : ∀ φ : ArithmeticSemisentence 1, IsInductive {x | M ⊧/![x] φ} → ∀ x, M ⊧/![x] φ) :
    M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  apply Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, models_theory_iff.mpr ?_⟩
  rintro _ ⟨φ, -, rfl⟩
  have h₁ (x : M) : x ∈ inductionCore φ := by
    simpa using h (inductionCoreFormula φ) (by simpa using isInductive_inductionCore) x
  suffices ∀ f : ℕ → M, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [models_iff, succInd, Semiformula.eval_substs, Matrix.constant_eq_singleton] using this
  intro f h0 hs x
  exact h₁ x f h0 fun y _ ↦ hs y

/-- `𝗣𝗔` is axiomatized over `𝗣𝗔⁻` by induction for the formulas without parameters.
- [Kay91, Exercise 8.3] -/
theorem equiv_parameterFreeInductionOn :
    𝗣𝗔 ≊ (𝗣𝗔⁻ ∪ parameterFreeInductionOn ℒₒᵣ fun _ ↦ True : ArithmeticTheory) := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ (𝗣𝗔⁻ ∪ parameterFreeInductionOn ℒₒᵣ fun _ ↦ True : ArithmeticTheory) :=
    WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance <| WeakerThan.ofSubset Set.subset_union_left
  apply Equiv.antisymm
  constructor
  · apply weakerThan_of_models.{0}
    intro M _ hM
    obtain ⟨_, hI⟩ := Semantics.ModelsSet.union_iff.mp hM
    apply models_of_isInductive
    intro φ hφ
    have h₁ := models_theory_iff.mp hI _ ⟨φ, trivial, rfl⟩
    have h₂ : M ⊧/![0] φ → (∀ x, M ⊧/![x] φ → M ⊧/![x + 1] φ) → ∀ x, M ⊧/![x] φ := by
      simpa [models_iff, parameterFreeSuccInd, succInd, Matrix.constant_eq_singleton] using h₁
    exact h₂ hφ.1 hφ.2
  · apply WeakerThan.ofSubset
    apply Set.union_subset_union_right
    rintro _ ⟨φ, -, rfl⟩
    exact ⟨Rew.emb ▹ φ, trivial, rfl⟩

/-- `𝗣𝗔` is axiomatized over `𝗣𝗔⁻` by the least number principle for the formulas without
parameters.
- [Kay91, Exercise 8.3] -/
theorem equiv_parameterFreeLeastNumberOn :
    𝗣𝗔 ≊ (𝗣𝗔⁻ ∪ parameterFreeLeastNumberOn ℒₒᵣ fun _ ↦ True : ArithmeticTheory) := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ (𝗣𝗔⁻ ∪ parameterFreeLeastNumberOn ℒₒᵣ fun _ ↦ True : ArithmeticTheory) :=
    WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance <| WeakerThan.ofSubset Set.subset_union_left
  have h₁ (M : Type) [ORingStructure M] (φ : ArithmeticSemisentence 1) :
      M↓[ℒₒᵣ] ⊧ leastNumber φ ↔
        ((∃ x, M ⊧/![x] φ) → ∃ x, M ⊧/![x] φ ∧ ∀ y < x, ¬M ⊧/![y] φ) := by
    simp [models_iff, leastNumber]
  apply Equiv.antisymm
  constructor
  · apply weakerThan_of_models.{0}
    intro M _ hM
    obtain ⟨_, hL⟩ := Semantics.ModelsSet.union_iff.mp hM
    apply models_of_isInductive
    intro φ hφ
    by_contra! hn
    obtain ⟨x, hx, hmin⟩ := (h₁ M (∼φ)).mp (models_theory_iff.mp hL _ ⟨_, trivial, rfl⟩) <| by
      simpa using hn
    rcases zero_or_succ x with rfl | ⟨y, rfl⟩
    · exact absurd hφ.1 <| by simpa using hx
    · exact absurd (hφ.2 y <| by simpa using hmin y (lt_add_one y)) <| by simpa using hx
  · apply weakerThan_of_models.{0}
    intro M _ _
    apply Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, models_theory_iff.mpr ?_⟩
    rintro _ ⟨φ, -, rfl⟩
    exact (h₁ M φ).mpr <| least_number (Defined.to_definable ⟨.of_vec_one fun _ ↦ Iff.rfl⟩)

end FFL.FirstOrder.Arithmetic.Peano
