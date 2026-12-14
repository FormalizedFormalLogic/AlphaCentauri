module

public meta import AlphaCentauri.Zoo.Attribute
public import Foundation.FirstOrder.Arithmetic.Examples
public import Foundation.FirstOrder.Arithmetic.IDelta.Basic
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv
public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic
public import Foundation.FirstOrder.Arithmetic.R.Basic
public import Foundation.FirstOrder.Arithmetic.Schema.DeltaInduction
public import Foundation.FirstOrder.Arithmetic.Schemata
public import Foundation.FirstOrder.Incompleteness.Examples

/-! # Facts about Foundation's arithmetic theories drawn in the zoo -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

attribute [zoo]
  IDeltaZero_equiv_ISigmaZero
  R.instStrictlyWeakerThanSentenceORingArithmeticTheoryRobinsonQ
  instEquivSentenceORingArithmeticTheoryBSigmaOfNatNat
  instEquivSentenceORingArithmeticTheoryBSigmaOfNatNatBPi
  instEquivSentenceORingArithmeticTheoryBSigmaOfNatNatBPi_1
  instEquivSentenceORingArithmeticTheoryISigmaOfNatNatIPi
  instEquivSentenceORingArithmeticTheoryISigmaOfNatNatIPi_1
  instEquivSentenceORingArithmeticTheoryLPiOfNatNatISigma
  instEquivSentenceORingArithmeticTheoryLSigmaOfNatNatISigma
  instEquivSentenceORingArithmeticTheoryLSigmaOfNatNatISigma_1
  instStrictlyWeakerThanSentenceORingArithmeticTheoryISigmaOfNatNatMaxCon
  instStrictlyWeakerThanSentenceORingArithmeticTheoryISigmaOfNatNatMaxIncon
  instStrictlyWeakerThanSentenceORingArithmeticTheoryMaxPeanoConFirstOrderTrueArith
  instStrictlyWeakerThanSentenceORingArithmeticTheoryMaxPeanoConIncon
  instStrictlyWeakerThanSentenceORingArithmeticTheoryPeanoMaxCon
  instStrictlyWeakerThanSentenceORingArithmeticTheoryPeanoMaxIncon
  instStrictlyWeakerThanSentenceORingArithmeticTheoryR0R
  instStrictlyWeakerThanSentenceORingArithmeticTheoryRobinsonQPeanoMinus
  instWeakerThanSentenceORingArithmeticTheoryISigmaOfNatNatIDelta_2

@[zoo]
instance : 𝗟𝚺 0 ≊ 𝗜𝚺 0 := LSigma_equiv_ISigma 0

@[zoo]
instance : 𝗟𝚷 0 ≊ 𝗜𝚺 0 := LPi_equiv_ISigma 0

@[zoo]
instance : 𝗟𝚷 2 ≊ 𝗜𝚺 2 := LPi_equiv_ISigma 2

@[zoo]
instance : 𝗜𝚺 0 ≊ 𝗜𝚷 0 := ISigma_equiv_IPi 0

@[zoo]
instance : 𝗜𝚫₁ ⪯ 𝗕𝚺₁ := IDelta_weakerThan_BSigma 0

@[zoo]
instance : 𝗜𝚫 2 ⪯ 𝗕𝚺 2 := IDelta_weakerThan_BSigma 1

end FFL.FirstOrder.Arithmetic
