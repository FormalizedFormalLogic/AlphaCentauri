import BoundedPrimes.PolySum

/-!
Short summation for the paper's actual size regime, with no auxiliary power
hypotheses. The only internal size assumption besides positivity is an
explicit standard lower bound for log X.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def polySpec (φ : ArithmeticSemiformula ℕ 2) (ψ : ArithmeticSemiformula ℕ 3)
    (a c : ℕ) : ArithmeticFormula ℕ :=
  “∀ X, ∀ N, ∀ H, !logDef H X → 0 < X → ↑(cutoff a c) < H + 1 →
    N < (!(powerTerm a) H) + 1 →
    (∀ t < N, ∃ v < (!(powerTerm (c + 1)) X), !φ t v ∧
      ∀ w < (!(powerTerm (c + 1)) X), !φ t w → w = v) →
    ((∀ m <⁺ N, ∃ y, !ψ X m y ∧ ∀ z, !ψ X m z → z = y) ∧
      !ψ X 0 0 ∧
      ∀ m < N, ∀ v < (!(powerTerm (c + 1)) X), !φ m v →
        ∀ y, !ψ X m y → !ψ X (m + 1) (y + v)) ∧
    ∀ m <⁺ N, ∀ y, !ψ X m y → y < m * (!(powerTerm (c + 1)) X) + 1”

def polySentence (φ : ArithmeticSemiformula ℕ 2) (a c : ℕ) : ArithmeticSentence :=
  .univCl (polySpec φ (polyFormula φ a c) a c)

def PolyStatement (φ : ArithmeticSemiformula ℕ 2) (a c : ℕ) (M : Type*)
    [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ (e : ℕ → M) (X N : M), 0 < X → (cutoff a c : M) ≤ log X → N ≤ (log X) ^ a →
    Entries (fun t v => φ.Eval ![t,v] e) N (X ^ (c + 1)) →
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (PolySum (fun t v => φ.Eval ![t,v] e) a c X) N (X ^ (c + 1))

theorem models_polySentence_iff (φ : ArithmeticSemiformula ℕ 2) (a c : ℕ) :
    V↓[ℒₒᵣ] ⊧ polySentence φ a c ↔ PolyStatement φ a c V := by
  simp [models_iff, Semiformula.eval_univCl, polySentence, polySpec, PolyStatement,
    Semiterm.val_substs, val_powerTerm, numeral_eq_natCast, eval_polyFormula,
    Entries, CorrectSum, prefix_iff, ExistsUnique, and_assoc, le_iff_lt_succ]

theorem poly_provable {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    𝗜𝚺₀ ⊢ polySentence φ a c := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (models_polySentence_iff φ a c).mpr
  intro e X N pos big hn rows
  exact poly_correct hφ e pos big hn rows

/-- Each fixed bounded formula yields a derivation of the short-sum laws.
The boundedness of the constructed graph itself is poly_bounded. -/
theorem poly_sum_idelta0 {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    𝗜𝚫₀ ⊢ polySentence φ a c :=
  (idelta0_iff_isigma0 _).mpr (poly_provable hφ a c)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
