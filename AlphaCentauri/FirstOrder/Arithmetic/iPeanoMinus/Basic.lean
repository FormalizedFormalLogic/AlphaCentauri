module

public import AlphaCentauri.FirstOrder.Arithmetic.Basic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Eq
public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

@[expose] public section
/-!
# Intuitionistic `𝗣𝗔⁻`

The axioms of `𝗣𝗔⁻` read over intuitionistic logic LJ.
-/

namespace FFL.FirstOrder.Arithmetic

namespace IntuitionisticPeanoMinus.Axiom

abbrev addZero : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x, x + 0 = x”
abbrev addAssoc : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x y z, (x + y) + z = x + (y + z)”
abbrev addComm : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x y, x + y = y + x”
abbrev addEqOfLt : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x y, x < y → ∃ z, z < y + 1 ∧ x + z = y”
abbrev zeroLe : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x, 0 ≤ x”
abbrev zeroLtOne : Sentenceᵢ ℒₒᵣ := ᵢ“0 < 1”
abbrev oneLeOfZeroLt : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x, 0 < x → 1 ≤ x”
abbrev addLtAdd : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x y z, x < y → x + z < y + z”
abbrev mulZero : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x, x * 0 = 0”
abbrev mulOne : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x, x * 1 = x”
abbrev mulAssoc : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x y z, (x * y) * z = x * (y * z)”
abbrev mulComm : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x y, x * y = y * x”
abbrev mulLtMul : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x y z, x < y ∧ 0 < z → x * z < y * z”
abbrev distr : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x y z, x * (y + z) = x * y + x * z”
abbrev ltIrrefl : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x, ¬x < x”
abbrev ltTrans : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x y z, x < y ∧ y < z → x < z”
abbrev ltTri : Sentenceᵢ ℒₒᵣ := ᵢ“∀ x y, x < y ∨ x = y ∨ x > y”

end IntuitionisticPeanoMinus.Axiom

inductive IsIntuitionisticPeanoMinusAxiom : Sentenceᵢ ℒₒᵣ → Prop
  | equal : ∀ σ ∈ 𝗘𝗤ᵢ ℒₒᵣ, IsIntuitionisticPeanoMinusAxiom σ
  | addZero : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.addZero
  | addAssoc : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.addAssoc
  | addComm : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.addComm
  | addEqOfLt : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.addEqOfLt
  | zeroLe : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.zeroLe
  | zeroLtOne : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.zeroLtOne
  | oneLeOfZeroLt : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.oneLeOfZeroLt
  | addLtAdd : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.addLtAdd
  | mulZero : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.mulZero
  | mulOne : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.mulOne
  | mulAssoc : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.mulAssoc
  | mulComm : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.mulComm
  | mulLtMul : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.mulLtMul
  | distr : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.distr
  | ltIrrefl : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.ltIrrefl
  | ltTrans : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.ltTrans
  | ltTri : IsIntuitionisticPeanoMinusAxiom IntuitionisticPeanoMinus.Axiom.ltTri

def IntuitionisticPeanoMinus : ArithmeticTheoryᵢ := {σ | IsIntuitionisticPeanoMinusAxiom σ}

notation "𝗶𝗣𝗔⁻" => IntuitionisticPeanoMinus

end FFL.FirstOrder.Arithmetic
