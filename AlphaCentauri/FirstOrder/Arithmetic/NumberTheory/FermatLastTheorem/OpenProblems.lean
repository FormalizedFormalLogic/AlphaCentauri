module

public import AlphaCentauri.FirstOrder.Arithmetic.NumberTheory.FermatLastTheorem.Basic
import AlphaCentauri.OpenProblem
/-!
# Open problems on Fermat's Last Theorem in weak arithmetic

The provability of Fermat's Last Theorem, its cases, and `x ^ n ± y ^ n = z ^ 2` in
`insert bezout 𝗜𝗢𝗽𝗲𝗻`, `𝗜𝗘₁` and `𝗜𝗘₂`, stated as propositions.

- [Smi92b]
- [Smi93]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open OpenPredicate

/-- Does `𝗜𝗘₂` prove Fermat's Last Theorem for every odd exponent `5 ≤ n`?
- [Smi93, Question 5.6] -/
open_problem provable_fermatLastTheorem_IE2_of_odd :=
  ∀ n : ℕ, Odd n → 5 ≤ n → 𝗜𝗘₂ ⊢ fermatLastTheorem n

/-- Does `insert bezout 𝗜𝗢𝗽𝗲𝗻` prove Case II of Fermat's Last Theorem for some exponent
`3 ≤ n`?
- [Smi92b, Question 5.3] -/
open_problem exists_provable_fermatLastTheoremCaseTwo_IOpen_bezout :=
  ∃ n : ℕ, 3 ≤ n ∧ insert bezout 𝗜𝗢𝗽𝗲𝗻 ⊢ fermatLastTheoremCaseTwo n

/-- Does `𝗜𝗘₁` prove Case I of Fermat's Last Theorem for each standard `3 ≤ n`? Since
`𝗜𝗘₁` proves `insert bezout 𝗜𝗢𝗽𝗲𝗻`, which proves `𝗜𝗢𝗽𝗲𝗻` together with the existence of
greatest common divisors, it is equivalent to asking whether Case I is provable in any of the
three.
- [Smi92b, Question 5.5, Lemma 3.11] -/
open_problem provable_fermatLastTheoremCaseOne_IE1 :=
  ∀ n : ℕ, 3 ≤ n → 𝗜𝗘₁ ⊢ fermatLastTheoremCaseOne n

/-- Does `𝗜𝗘₁` prove Fermat's Last Theorem for each even standard `2 < n`?
- [Smi92b, Question 5.6] -/
open_problem provable_fermatLastTheorem_IE1_of_even :=
  ∀ n : ℕ, Even n → 2 < n → 𝗜𝗘₁ ⊢ fermatLastTheorem n

/-- Does `𝗜𝗘₁` prove that `x ^ n ± y ^ n = z ^ 2` has no nontrivial solutions for each even
standard `4 ≤ n`?
- [Smi92b, Question 5.6] -/
open_problem provable_powerAddPowerNeSquare_IE1 :=
  ∀ n : ℕ, Even n → 4 ≤ n → 𝗜𝗘₁ ⊢ powerAddPowerNeSquare n

end FFL.FirstOrder.Arithmetic
