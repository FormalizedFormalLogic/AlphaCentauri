module

public import AlphaCentauri.FirstOrder.Axiomatizability
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv
public import Foundation.FirstOrder.Arithmetic.Omega1.Basic
public import Foundation.FirstOrder.Arithmetic.Induction.Basic
public import Foundation.FirstOrder.Arithmetic.Schemata
import AlphaCentauri.OpenProblem
/-!
# Finite axiomatizability of the open cases

Open problems on finite axiomatizability of fragments of arithmetic.

- [HP98, Corollary V.4.39]
- [Kay91, Exercise 10.4]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

namespace Arithmetic

/-- Is `𝗕𝚺₁` finitely axiomatizable?
- [Kay91, Exercise 10.4] -/
open_problem BSigma1_finiteAxiomatizable := Entailment.FiniteAxiomatizable (𝗕𝚺₁)

/-- Is `𝗜𝚺₀` finitely axiomatizable?
- [HP98, Corollary V.4.39]
- [Kay91, Exercise 10.4] -/
open_problem ISigma0_finiteAxiomatizable := Entailment.FiniteAxiomatizable 𝗜𝚺₀

/-- Is `𝗜𝚺₀ ∪ 𝝮₁` finitely axiomatizable?
- [HP98, Corollary V.4.39]
- [Kay91, Exercise 10.4] -/
open_problem ISigma0_union_Omega1_finiteAxiomatizable := Entailment.FiniteAxiomatizable (𝗜𝚺₀ ∪ 𝝮₁)

end Arithmetic

end FFL.FirstOrder
