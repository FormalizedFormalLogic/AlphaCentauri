module

public meta import AlphaCentauri.Zoo.Attribute
public import Foundation.FirstOrder.Arithmetic.Examples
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
  ISigmaZero_equiv_IBroadSigmaZero
  R.instStrictlyWeakerThanSentenceORingArithmeticTheoryRobinsonQ
  instEquivSentenceORingArithmeticTheoryBSigmaOfNatNat
  instEquivSentenceORingArithmeticTheoryBSigmaOfNatNatBPi
  instEquivSentenceORingArithmeticTheoryBSigmaOfNatNatBPi_1
  instEquivSentenceORingArithmeticTheoryISigmaOfNatNatIBroadSigma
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
instance LSigma0_equiv_ISigma0 : 𝗟𝚺 0 ≊ 𝗜𝚺 0 := LSigma_equiv_ISigma 0

@[zoo]
instance LPi0_equiv_ISigma0 : 𝗟𝚷 0 ≊ 𝗜𝚺 0 := LPi_equiv_ISigma 0

@[zoo]
instance LPi2_equiv_ISigma2 : 𝗟𝚷 2 ≊ 𝗜𝚺 2 := LPi_equiv_ISigma 2

@[zoo]
instance ISigma0_equiv_IPi0 : 𝗜𝚺 0 ≊ 𝗜𝚷 0 := ISigma_equiv_IPi 0

@[zoo]
instance ISigma2_equiv_IBroadSigma2 : 𝗜𝚺 2 ≊ 𝗜𝚺⁺ 2 := ISigma_equiv_IBroadSigma 2

@[zoo]
instance IPi0_equiv_IBroadPi0 : 𝗜𝚷 0 ≊ 𝗜𝚷⁺ 0 := IPi_equiv_IBroadPi 0

@[zoo]
instance IPi1_equiv_IBroadPi1 : 𝗜𝚷 1 ≊ 𝗜𝚷⁺ 1 := IPi_equiv_IBroadPi 1

@[zoo]
instance IPi2_equiv_IBroadPi2 : 𝗜𝚷 2 ≊ 𝗜𝚷⁺ 2 := IPi_equiv_IBroadPi 2

@[zoo]
instance LSigma0_equiv_LBroadSigma0 : 𝗟𝚺 0 ≊ 𝗟𝚺⁺ 0 := LSigma_equiv_LBroadSigma 0

@[zoo]
instance LSigma1_equiv_LBroadSigma1 : 𝗟𝚺 1 ≊ 𝗟𝚺⁺ 1 := LSigma_equiv_LBroadSigma 1

@[zoo]
instance LSigma2_equiv_LBroadSigma2 : 𝗟𝚺 2 ≊ 𝗟𝚺⁺ 2 := LSigma_equiv_LBroadSigma 2

@[zoo]
instance LPi0_equiv_LBroadPi0 : 𝗟𝚷 0 ≊ 𝗟𝚷⁺ 0 := LPi_equiv_LBroadPi 0

@[zoo]
instance LPi1_equiv_LBroadPi1 : 𝗟𝚷 1 ≊ 𝗟𝚷⁺ 1 := LPi_equiv_LBroadPi 1

@[zoo]
instance LPi2_equiv_LBroadPi2 : 𝗟𝚷 2 ≊ 𝗟𝚷⁺ 2 := LPi_equiv_LBroadPi 2

end FFL.FirstOrder.Arithmetic
