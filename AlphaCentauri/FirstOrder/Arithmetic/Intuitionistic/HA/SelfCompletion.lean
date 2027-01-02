module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.CodedBoxTranslation

/-!
# The self-completion `𝗛𝗔⋆` of `𝗛𝗔`

The theory of the sentences with a box translation provable in `𝗛𝗔`, and its presentation by a
`𝚺ᴬ₁` formula.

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

end FFL.FirstOrder.Arithmetic
