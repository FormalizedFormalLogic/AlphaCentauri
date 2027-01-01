module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.FormalizedSlash.HeytingArithmetic
public import AlphaCentauri.FirstOrder.Arithmetic.HA.FixedPoint

/-!
# Provable disjunctions and existential sentences of `𝗛𝗔` in `𝗛𝗔`

What `𝗛𝗔` proves about the provability in `𝗛𝗔` of a disjunction or an existential sentence, in
place of the formalized disjunction property, which it does not prove.

- [AM18]
- [Vis82]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment ProvabilityAbstraction Bootstrapping Theoryᵢ

variable {σ τ : Sentenceᵢ ℒₒᵣ}

private lemma provable_slashTranslation_or_imp :
    𝗛𝗔 ⊢ 𝗛𝗔.slashTranslation (σ ⋎ τ) 🡒
      (σ ⋏ 𝗛𝗔.standardProvability σ) ⋎ (τ ⋏ 𝗛𝗔.standardProvability τ) :=
  CAA_of_C_of_C (𝗛𝗔.provable_slashTranslation_imp_zero σ) (𝗛𝗔.provable_slashTranslation_imp_zero τ)

/-- `𝗛𝗔` proves that, if `σ ⋎ τ` is provable, then it is provable that one of `σ` and `τ` is true
and provable.

- [AM18]
- [Vis82] -/
@[simp, grind .]
theorem provable_standardProvability_or_and :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (σ ⋎ τ) 🡒
      𝗛𝗔.standardProvability ((σ ⋏ 𝗛𝗔.standardProvability σ) ⋎ (τ ⋏ 𝗛𝗔.standardProvability τ)) :=
  C_trans (provable_standardProvability_slashTranslation (σ ⋎ τ)) <|
    Provabilityᵢ.mono provable_slashTranslation_or_imp

/-- `𝗛𝗔 ⊢ □ (σ ⋎ τ) 🡒 □ (σ ⋎ □ τ)` for the provability predicate `□` of `𝗛𝗔`.

- [AM18]
- [Vis02] -/
@[simp, grind .]
theorem provable_standardProvability_or :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (σ ⋎ τ) 🡒 𝗛𝗔.standardProvability (σ ⋎ 𝗛𝗔.standardProvability τ) :=
  C_trans provable_standardProvability_or_and <| Provabilityᵢ.mono <| CAA_of_C_of_C and₁ and₂

/-- Leivant's principle. -/
alias leivant := provable_standardProvability_or

/-- `provable_standardProvability_or_and` under the assumption of the intuitionistic reading of a
`𝚺ᴬ₁` sentence. The class is that of `Hierarchy`, which contains the formulas with bounded
quantifiers.

- [AM18] -/
@[grind .]
theorem provable_standardProvability_imp_or {ρ : ArithmeticSentence}
    (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ) :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (ρⁱ 🡒 σ ⋎ τ) 🡒
      𝗛𝗔.standardProvability
        (ρⁱ 🡒 (σ ⋏ 𝗛𝗔.standardProvability σ) ⋎ (τ ⋏ 𝗛𝗔.standardProvability τ)) := by
  have h : 𝗛𝗔 ⊢ ρⁱ 🡒 𝗛𝗔.slashTranslation ρⁱ := 𝗛𝗔.provable_imp_slashTranslation (n := 0) hρ
  exact C_trans (provable_standardProvability_slashTranslation (ρⁱ 🡒 σ ⋎ τ)) <|
    Provabilityᵢ.mono <| C_trans and₁ <|
      C_trans (CCC_of_C_left h) (CCC_of_C_right provable_slashTranslation_or_imp)

/-- `𝗛𝗔` proves that, if `∃¹ φ` is provable, then it is provable that `φ` is true of a number at
whose numeral it is provable. -/
@[simp, grind .]
theorem provable_standardProvability_exs (φ : Semisentenceᵢ ℒₒᵣ 1) :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (∃¹ φ) 🡒
      𝗛𝗔.standardProvability (∃¹ (φ ⋏ 𝗛𝗔.standardProvabilityAt φ)) := by
  apply C_trans (provable_standardProvability_slashTranslation (∃¹ φ))
  apply Provabilityᵢ.mono
  apply provable_allClosure_imp_iff_kripke (n := 0).mpr
  intro K hK x bv hbv ⟨a, ha, h⟩
  exact ⟨a, ha, provable_allClosure_imp_iff_kripke.mp (𝗛𝗔.provable_slashTranslation_imp φ) K hK x
    (a :> bv) (Fin.cases ha hbv) h⟩

/-- `𝗛𝗔 ⊢ □ (σ ⋎ ∼□ τ) 🡒 □ σ` for the provability predicate `□` of `𝗛𝗔`. -/
@[simp, grind .]
theorem provable_standardProvability_or_neg_standardProvability :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (σ ⋎ ∼𝗛𝗔.standardProvability τ) 🡒 𝗛𝗔.standardProvability σ := by
  have h : 𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (∼𝗛𝗔.standardProvability τ) 🡒 𝗛𝗔.standardProvability τ :=
    C_trans (Provabilityᵢ.mono <| CCC_of_C_right efq) Provabilityᵢ.formalized_löb_theorem
  exact C_trans provable_standardProvability_or_and <| Provabilityᵢ.mono <| CA_of_C_of_C and₁ <|
    C_trans (CK_of_C_of_C (C_trans and₂ h) and₁) <| C_trans inner_mdp efq

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
