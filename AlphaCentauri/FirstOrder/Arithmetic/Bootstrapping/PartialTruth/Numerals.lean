module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Conservativity

/-!
# Partial truth of the instances of a formula at numerals

Every formula of a class of the arithmetical hierarchy is equivalent to the partial truth of its
instances at numerals, as a function of the numbers they stand for, in models of arithmetic and in
`𝗛𝗔`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Bootstrapping.Arithmetic

namespace Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {Γ : Polarity} {s k : ℕ}

@[simp, grind =]
theorem partialTrue_substNumerals_quote_iff (φ : ℬ[<, ℒₒᵣ].Prenex Γ s Empty k) (v : Fin k → V) :
    PartialTrue Γ s (substNumerals ⌜φ.val⌝ v) ↔ V ⊧/v φ.val := by
  have hw : IsSemitermVec ℒₒᵣ (k : V) 0 (matrixToVec fun i ↦ numeral (v i)) :=
    SemitermVec.isSemitermVec (V := V) (L := ℒₒᵣ) (k := k) (n := 0) fun i ↦ typedNumeral (v i)
  have hθ : IsSemiformula ℒₒᵣ (k + s : V) (⌜φ.matrix.val⌝ : V) := by
    simpa using Language.IsSemisentence.quote (V := V) φ.matrix.val |>.isSemiformula
  have hb : IsBounded (⌜φ.matrix.val⌝ : V) := (isBounded_quote_iff _).mpr φ.matrix.bounded
  have e : termValVec 0 (k : V) (matrixToVec fun i ↦ numeral (v i)) = matrixToVec v := by
    simp [termValVec_eq_matrixToVec hw]
  rw [← prenexSatisfied_quote_iff φ v, ← e, ← PrenexSatisfied.subst hw hθ hb, substNumerals,
    Bounding.Prenex.val, quote_toPrenex, subst_qqToPrenex hθ.isUFormula]
  simp [PartialTrue]

variable {φ : ArithmeticSemisentence k} (hφ : ℬ[<, ℒₒᵣ].Hierarchy Γ (s + 1) φ)

/-- The code of the sentence obtained from a prenex form of `φ` by substituting the numerals of
`v`. -/
noncomputable def prenexNumerals (v : Fin k → V) : V := substNumerals ⌜hφ.prenex.val⌝ v

noncomputable def prenexNumeralsDef : 𝚺ᴬ₁.Semisentence (k + 1) := .mkSigma
  (ssnums.val ⇜ (#0 :> ⌜hφ.prenex.val⌝ :> fun i ↦ #i.succ)) (ssnums.sigma_prop.rew _)

instance prenexNumerals_defined :
    𝚺ᴬ₁.DefinedFunction (prenexNumerals hφ : (Fin k → V) → V) (prenexNumeralsDef hφ) :=
  .mk fun v ↦ by
    simp [prenexNumeralsDef, prenexNumerals, Semiformula.eval_substs, Function.comp_def,
      Matrix.comp_vecCons']

instance prenexNumerals_definable :
    𝚺ᴬ₁.DefinableFunction (prenexNumerals hφ : (Fin k → V) → V) :=
  (prenexNumerals_defined hφ).to_definable

@[simp, grind =]
theorem partialTrue_prenexNumerals_iff [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1)] (v : Fin k → V) :
    PartialTrue Γ (s + 1) (prenexNumerals hφ v) ↔ V ⊧/v φ :=
  (partialTrue_substNumerals_quote_iff _ v).trans
    (models_iff_of_provable_iff (hφ.provable_prenex (𝗕𝚺(s + 1))) V v).symm

end Bootstrapping

namespace HeytingArithmetic

open Bootstrapping Theoryᵢ

variable {Γ : Polarity} {s k : ℕ} {φ : ArithmeticSemisentence k}

/-- `𝗛𝗔` proves that `prenexNumerals hφ` is total. -/
@[grind .]
lemma provable_exs_prenexNumerals (hφ : ℬ[<, ℒₒᵣ].Hierarchy Γ (s + 1) φ) :
    𝗛𝗔 ⊢ ∀¹* ∃¹ (prenexNumeralsDef hφ).valⁱ :=
  provable_of_models_pi2.{0} (ψ := ∃¹ (prenexNumeralsDef hφ).val) (by simp) fun M _ _ v ↦ by simp

/-- `𝗛𝗔` proves for every `𝚺ᴬ₁` formula `φ` that `φⁱ x` is equivalent to the truth of the sentence
with the code `prenexNumerals hφ x`. -/
@[grind .]
theorem provable_prenexNumerals_imp_partialTrue_iff (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    𝗛𝗔 ⊢ ∀¹* ((prenexNumeralsDef hφ).valⁱ 🡒
      ((partialTrue 𝚺 0).valⁱ/[#0] 🡘 φⁱ ⇜ fun i ↦ #i.succ)) := by
  have e (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin (k + 1) → M)
      (hv : M ⊧/v (prenexNumeralsDef hφ).val) :
      M ⊧/v ((partialTrue 𝚺 0).val/[#0]) ↔ M ⊧/v (φ ⇜ fun i ↦ #i.succ) := by
    have h₁ : v 0 = prenexNumerals hφ (v ·.succ) := by simpa using hv
    have h₂ := partialTrue_prenexNumerals_iff hφ (V := M) (v ·.succ)
    rw [← h₁] at h₂
    simpa [Semiformula.eval_substs, Function.comp_def, Matrix.constant_eq_singleton,
      (PartialTrue.sigma_defined 0).df] using h₂
  have h₁ := provable_imp_of_models.{0}
    (φ := (prenexNumeralsDef hφ).val ⋏ (partialTrue 𝚺 0).val/[#0])
    (ψ := φ ⇜ fun i ↦ #i.succ) (hφ.rew _) fun M _ _ v h ↦ by
      rw [LogicalConnective.HomClass.map_and] at h
      exact (e M v h.1).mp h.2
  have h₂ := provable_imp_of_models.{0}
    (φ := (prenexNumeralsDef hφ).val ⋏ φ ⇜ fun i ↦ #i.succ)
    (ψ := (partialTrue 𝚺 0).val/[#0]) ((partialTrue 𝚺 0).sigma_prop.rew _) fun M _ _ v h ↦ by
      rw [LogicalConnective.HomClass.map_and] at h
      exact (e M v h.1).mpr h.2
  simp only [Semiformula.toIntuitionistic_and, Rewriting.subst,
    Semiformula.toIntuitionistic_rew] at h₁ h₂
  exact provable_allClosure_imp_and_iff.mpr
    ⟨provable_allClosure_imp_imp_iff.mp h₁, provable_allClosure_imp_imp_iff.mp h₂⟩

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
