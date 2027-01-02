module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.iPeanoMinus.Basic
public import AlphaCentauri.FirstOrder.LJ.GödelGentzen
public import AlphaCentauri.FirstOrder.Tarski.Intuitionistic.Eq

@[expose] public section
/-! # Negative translation of `𝗣𝗔⁻` -/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ

@[grind .]
lemma IntuitionisticPeanoMinus.isCoherentImplication :
    ∀ π ∈ 𝗶𝗣𝗔⁻, π.IsCoherentImplication := by
  intro π hπ
  cases hπ with
  | equal π hπ => exact Theoryᵢ.equality_isCoherentImplication π hπ
  | _ => simp [Semiformulaᵢ.neg_def]

@[grind .]
lemma IntuitionisticPeanoMinus.hasCoherentAntecedents :
    ∀ π ∈ 𝗶𝗣𝗔⁻, π.HasCoherentAntecedents :=
  fun π hπ ↦ (isCoherentImplication π hπ).hasCoherentAntecedents

namespace PeanoMinus

variable {M : Type*} [Nonempty M] [Tarski.Structure ℒₒᵣ M]

@[grind =]
lemma models_iff_toClassical :
    M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ ↔ M↓[ℒₒᵣ] ⊧* 𝗶𝗣𝗔⁻.toClassical := by
  rw [Theoryᵢ.models_toClassical_iff]
  constructor
  · intro h π hπ
    cases hπ with
    | equal π hπ =>
      exact Theoryᵢ.models_toClassical_iff.mp (Theoryᵢ.models_toClassical_equality_iff.mpr <|
        models_theory_iff.mpr fun σ hσ ↦ models_theory_iff.mp h σ (.equal σ hσ)) π hπ
    | addZero => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.addZero
    | addAssoc => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.addAssoc
    | addComm => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.addComm
    | addEqOfLt =>
      simpa [Semiformula.bexsLTSucc, Semiformula.bexsLT]
        using models_theory_iff.mp h _ IsPeanoMinusAxiom.addEqOfLt
    | zeroLe =>
      simpa [Semiformula.Operator.LE.def_of_Eq_of_LT]
        using models_theory_iff.mp h _ IsPeanoMinusAxiom.zeroLe
    | zeroLtOne => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.zeroLtOne
    | oneLeOfZeroLt =>
      simpa [Semiformula.Operator.LE.def_of_Eq_of_LT]
        using models_theory_iff.mp h _ IsPeanoMinusAxiom.oneLeOfZeroLt
    | addLtAdd => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.addLtAdd
    | mulZero => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.mulZero
    | mulOne => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.mulOne
    | mulAssoc => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.mulAssoc
    | mulComm => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.mulComm
    | mulLtMul => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.mulLtMul
    | distr => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.distr
    | ltIrrefl => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.ltIrrefl
    | ltTrans => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.ltTrans
    | ltTri => simpa using models_theory_iff.mp h _ IsPeanoMinusAxiom.ltTri
  · intro h
    apply models_theory_iff.mpr
    intro σ hσ
    cases hσ with
    | equal σ hσ =>
      exact models_theory_iff.mp
        (Theoryᵢ.models_toClassical_equality_iff.mp <|
          Theoryᵢ.models_toClassical_iff.mpr fun π hπ ↦ h π (.equal π hπ)) σ hσ
    | addZero => simpa using h _ IsIntuitionisticPeanoMinusAxiom.addZero
    | addAssoc => simpa using h _ IsIntuitionisticPeanoMinusAxiom.addAssoc
    | addComm => simpa using h _ IsIntuitionisticPeanoMinusAxiom.addComm
    | addEqOfLt =>
      simpa [Semiformula.bexsLTSucc, Semiformula.bexsLT]
        using h _ IsIntuitionisticPeanoMinusAxiom.addEqOfLt
    | zeroLe =>
      simpa [Semiformula.Operator.LE.def_of_Eq_of_LT]
        using h _ IsIntuitionisticPeanoMinusAxiom.zeroLe
    | zeroLtOne => simpa using h _ IsIntuitionisticPeanoMinusAxiom.zeroLtOne
    | oneLeOfZeroLt =>
      simpa [Semiformula.Operator.LE.def_of_Eq_of_LT]
        using h _ IsIntuitionisticPeanoMinusAxiom.oneLeOfZeroLt
    | addLtAdd => simpa using h _ IsIntuitionisticPeanoMinusAxiom.addLtAdd
    | mulZero => simpa using h _ IsIntuitionisticPeanoMinusAxiom.mulZero
    | mulOne => simpa using h _ IsIntuitionisticPeanoMinusAxiom.mulOne
    | mulAssoc => simpa using h _ IsIntuitionisticPeanoMinusAxiom.mulAssoc
    | mulComm => simpa using h _ IsIntuitionisticPeanoMinusAxiom.mulComm
    | mulLtMul => simpa using h _ IsIntuitionisticPeanoMinusAxiom.mulLtMul
    | distr => simpa using h _ IsIntuitionisticPeanoMinusAxiom.distr
    | ltIrrefl => simpa using h _ IsIntuitionisticPeanoMinusAxiom.ltIrrefl
    | ltTrans => simpa using h _ IsIntuitionisticPeanoMinusAxiom.ltTrans
    | ltTri => simpa using h _ IsIntuitionisticPeanoMinusAxiom.ltTri

variable {σ : Sentence ℒₒᵣ}

@[grind =]
theorem provable_iff_doubleNegation : 𝗣𝗔⁻ ⊢ σ ↔ 𝗶𝗣𝗔⁻ ⊢ σᴺ :=
  provable_iff_doubleNegation_of_hasCoherentAntecedents
    IntuitionisticPeanoMinus.hasCoherentAntecedents fun _ _ _ ↦ models_iff_toClassical

@[grind .]
theorem unprovable_falsum_iff : 𝗣𝗔⁻ ⊬ ⊥ ↔ 𝗶𝗣𝗔⁻ ⊬ ⊥ :=
  unprovable_falsum_iff_of_hasCoherentAntecedents
    IntuitionisticPeanoMinus.hasCoherentAntecedents fun _ _ _ ↦ models_iff_toClassical

end PeanoMinus

end FFL.FirstOrder.Arithmetic
