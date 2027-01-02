module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.FormalizedBoxTranslation

/-!
# The self-completion `𝗛𝗔⋆` of `𝗛𝗔`

The theory of the sentences with a box translation provable in `𝗛𝗔`, and its presentation by a
`𝚺ᴬ₁` formula. A sentence is provable in it iff its box translation is provable in `𝗛𝗔`, and `𝗛𝗔`
proves this equivalence.

- [AM19]
- [Vis82]
- [VZ19]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping Theoryᵢ

/-- The self-completion of `𝗛𝗔`: the axioms of `𝗛𝗔` and the sentences with a box translation
provable in `𝗛𝗔`.

- [Vis82]
- [VZ19] -/
def HeytingArithmeticStar : ArithmeticTheoryᵢ := 𝗛𝗔 ∪ {σ | 𝗛𝗔 ⊢ 𝗛𝗔.boxTranslation σ}

@[inherit_doc]
notation "𝗛𝗔⋆" => HeytingArithmeticStar

instance : 𝗛𝗔 ⪯ 𝗛𝗔⋆ := Entailment.WeakerThan.ofSubset Set.subset_union_left

namespace HeytingArithmeticStar

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {σ : Sentenceᵢ ℒₒᵣ}

/-- `p` codes an axiom of `𝗛𝗔⋆`. -/
def IsAxiom (p : V) : Prop :=
  HeytingArithmetic.IsAxiom p ∨ IsSentenceᵢ ℒₒᵣ p ∧
    FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val (boxTranslationᵢ 𝗛𝗔 0 p)

noncomputable def isAxiom : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. !HeytingArithmetic.isAxiom p ∨ !(isSentenceᵢ ℒₒᵣ).sigma p ∧
    ∃ q, !(boxTranslationᵢGraph 𝗛𝗔) q 0 p ∧ !(fefermanProvableᵢ (Presentation.formula 𝗛𝗔).val) q”
  (by simp [hierarchy_fefermanProvableᵢ (m := 0) (Presentation.formula 𝗛𝗔).sigma_prop])

instance IsAxiom.defined : 𝚺ᴬ₁-Predicate (IsAxiom : V → Prop) via isAxiom := .mk fun v ↦ by
  simp [isAxiom, IsAxiom]

instance IsAxiom.definable : 𝚺ᴬ₁-Predicate (IsAxiom : V → Prop) := IsAxiom.defined.to_definable

/-- Inside a model of `𝗜𝚺₁` the code of a sentence is an axiom of `𝗛𝗔⋆` iff it is one of `𝗛𝗔` or the
code of its box translation is provable in `𝗛𝗔`. -/
theorem isAxiom_quote_iff_fefermanProvableᵢ :
    IsAxiom (⌜σ⌝ : V) ↔ HeytingArithmetic.IsAxiom (⌜σ⌝ : V) ∨
      FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val (⌜𝗛𝗔.boxTranslation σ⌝ : V) := by
  have h := fefermanEquivᵢ_boxTranslationᵢ_quote (T := 𝗛𝗔) (V := V)
    (fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔)) σ
  simp only [Nat.cast_zero] at h
  simp [IsAxiom, ← fefermanDerivableᵢ_empty_iff, h.derivable_iff_zero]

@[simp, grind =]
lemma isAxiom_quote_iff : IsAxiom (⌜σ⌝ : ℕ) ↔ σ ∈ 𝗛𝗔⋆ := by
  rw [isAxiom_quote_iff_fefermanProvableᵢ, fefermanProvableᵢ_formula_iff,
    HeytingArithmetic.isAxiom_quote_iff]
  rfl

noncomputable instance : 𝗛𝗔⋆.Presentation 𝚺 1 where
  formula := isAxiom
  mem_iff σ := by simp

end HeytingArithmeticStar

/-! ### Theorems of `𝗛𝗔⋆` -/

namespace Bootstrapping

open Bootstrapping.Arithmetic HeytingArithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {p : V} {n : ℕ}

/-- Inside a model of `𝗜𝚺₁` a coded sentence is provable in `𝗛𝗔⋆` iff its box translation is
provable in `𝗛𝗔`.

- [Vis82]
- [VZ19] -/
theorem FefermanProvableᵢ.boxTranslationᵢ_iff (hp : IsSentenceᵢ ℒₒᵣ p) :
    FefermanProvableᵢ (Presentation.formula 𝗛𝗔⋆).val p ↔
      FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val (boxTranslationᵢ 𝗛𝗔 0 p) := by
  constructor
  · apply FefermanProvableᵢ.boxTranslation_of_axioms
    intro x hx h
    rcases HeytingArithmeticStar.IsAxiom.defined.iff.mp h with h | h
    · exact boxTranslation_heytingArithmetic <| .of_axiom hx <|
        HeytingArithmetic.IsAxiom.defined.iff.mpr h
    · exact h.2
  · exact fun h ↦ .of_axiom hp <| HeytingArithmeticStar.IsAxiom.defined.iff.mpr <| .inr ⟨hp, h⟩

lemma FefermanProvableAtᵢ.boxTranslation_iff (φ : Semisentenceᵢ ℒₒᵣ n) (v : Fin n → V) :
    FefermanProvableAtᵢ (Presentation.formula 𝗛𝗔⋆).val φ v ↔
      FefermanProvableAtᵢ (Presentation.formula 𝗛𝗔).val (𝗛𝗔.boxTranslation φ) v := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔) (V := V)
  have hv : IsSemitermVec ℒₒᵣ (n : V) 0 (matrixToVec fun i ↦ numeral (v i)) :=
    .matrixToVec fun i ↦ by simp
  have h₁ := fefermanEquivᵢ_boxTranslationᵢ_substᵢ (T := 𝗛𝗔) H
    (Sentenceᵢ.quote_isSemiformulaᵢ φ) hv
  have h₂ := (fefermanEquivᵢ_boxTranslationᵢ_quote (T := 𝗛𝗔) H φ).subst hv
  apply (FefermanProvableᵢ.boxTranslationᵢ_iff (isSentenceᵢ_substNumeralsᵢ φ v)).trans
  rw [FefermanProvableAtᵢ, ProvableAtᵢ]
  simp only [← fefermanDerivableᵢ_empty_iff]
  exact (h₁.trans h₂).derivable_iff_zero

/-- Inside a model of `𝗜𝚺₁` the code of `σ` is provable in `𝗛𝗔⋆` iff the code of its box translation
is provable in `𝗛𝗔`.

- [Vis82]
- [VZ19] -/
theorem FefermanProvableᵢ.boxTranslation_iff {σ : Sentenceᵢ ℒₒᵣ} :
    FefermanProvableᵢ (Presentation.formula 𝗛𝗔⋆).val (⌜σ⌝ : V) ↔
      FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val (⌜𝗛𝗔.boxTranslation σ⌝ : V) := by
  simpa using FefermanProvableAtᵢ.boxTranslation_iff σ (![] : Fin 0 → V)

end Bootstrapping

namespace HeytingArithmeticStar

open FFL.Entailment HeytingArithmetic

variable {σ : Sentenceᵢ ℒₒᵣ}

/-- `𝗛𝗔` proves that a formula is provable in `𝗛𝗔⋆` iff its box translation is provable in `𝗛𝗔`.

- [Vis82]
- [VZ19] -/
theorem provable_standardProvabilityAt_iff {n : ℕ} (φ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (𝗛𝗔⋆.standardProvabilityAt φ 🡘 𝗛𝗔.standardProvabilityAt (𝗛𝗔.boxTranslation φ)) := by
  apply provable_allClosure_and_iff.mpr
  constructor
  · exact provable_imp_of_models.{0}
      (hierarchy_fefermanProvableAtᵢ (Presentation.formula 𝗛𝗔).sigma_prop _)
      fun M _ _ v ↦ by simpa using (FefermanProvableAtᵢ.boxTranslation_iff φ v).mp
  · exact provable_imp_of_models.{0}
      (hierarchy_fefermanProvableAtᵢ (Presentation.formula 𝗛𝗔⋆).sigma_prop _)
      fun M _ _ v ↦ by simpa using (FefermanProvableAtᵢ.boxTranslation_iff φ v).mpr

/-- `𝗛𝗔` proves that a sentence is provable in `𝗛𝗔⋆` iff its box translation is provable in `𝗛𝗔`.

- [Vis82]
- [VZ19] -/
theorem provable_standardProvability_iff (σ : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ 𝗛𝗔⋆.standardProvability σ 🡘 𝗛𝗔.standardProvability (𝗛𝗔.boxTranslation σ) :=
  E_trans (E_symm (𝗛𝗔⋆.provable_standardProvabilityAt_zero σ)) <|
    E_trans (provable_standardProvabilityAt_iff (n := 0) σ)
      (𝗛𝗔.provable_standardProvabilityAt_zero _)

/-- A sentence is provable in `𝗛𝗔⋆` iff its box translation is provable in `𝗛𝗔`.

- [Vis82]
- [VZ19] -/
@[grind =]
theorem provable_iff : 𝗛𝗔⋆ ⊢ σ ↔ 𝗛𝗔 ⊢ 𝗛𝗔.boxTranslation σ := by
  rw [← fefermanProvableᵢ_formula_iff, FefermanProvableᵢ.boxTranslation_iff,
    fefermanProvableᵢ_formula_iff]

end HeytingArithmeticStar

/-- `𝗛𝗔` proves the box translations of its theorems.

- [AM19]
- [Vis82]
- [VZ19] -/
@[grind ←]
theorem HeytingArithmetic.provable_boxTranslation {σ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ⊢ σ) :
    𝗛𝗔 ⊢ 𝗛𝗔.boxTranslation σ :=
  HeytingArithmeticStar.provable_iff.mp <| Entailment.WeakerThan.pbl h

end FFL.FirstOrder.Arithmetic
