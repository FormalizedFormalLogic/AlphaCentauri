module

public meta import AlphaCentauri.Zoo.Attribute
public import AlphaCentauri.FirstOrder.Arithmetic.NumberTheory.FermatLastTheorem.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.NumberTheory.FermatLastTheorem.IOpenUnprovable
public import AlphaCentauri.FirstOrder.Arithmetic.LeastNumber.RingOfDifferences
public import AlphaCentauri.ToMathlib.NumberTheory.FLT.Three
/-!
# Fermat's Last Theorem for exponent three in `𝗜𝗘₁`

`𝗜𝗘₁` proves Fermat's Last Theorem for exponent `3`.

- [Wil85]
- [Smi93]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open RingOfDifferences OpenPredicate

/-- `𝗜𝗘₁` proves Fermat's Last Theorem for exponent `3`.
- [Wil85]
- [Smi93, Question 5.5] -/
theorem provable_fermatLastTheorem_three_IE1 : 𝗜𝗘₁ ⊢ fermatLastTheorem 3 := by
  apply complete
  intro V _ hV
  have hL := leastNumberPrinciple_of_models_induction (V := V)
  suffices ∀ a b c : V, a ^ 3 + b ^ 3 = c ^ 3 → a = 0 ∨ b = 0 ∨ c = 0 by
    simpa [models_iff, fermatLastTheorem]
  intro a b c h
  have e : of a ^ 3 + of b ^ 3 = of c ^ 3 := by simpa [map_add (of : V →+* _)] using congrArg of h
  simpa [map_eq_zero_iff _ of_injective] using FermatThree.flt3_of_leastNumberPrinciple hL _ _ _ e

@[zoo]
theorem IOpen_strictlyWeakerThan_IE1 : 𝗜𝗢𝗽𝗲𝗻 ⪱ 𝗜𝗘₁ :=
  Entailment.StrictlyWeakerThan.of_unprovable_provable
    (not_provable_fermatLastTheorem_IOpen le_rfl) provable_fermatLastTheorem_three_IE1

end FFL.FirstOrder.Arithmetic
