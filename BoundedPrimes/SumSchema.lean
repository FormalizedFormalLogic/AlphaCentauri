import BoundedPrimes.SumFormula

/-!
The first-order short-sum schema. No sum symbol or exponentiation function
is added to the language. All computational parameters are quantified.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def CorrectSum (F A : V → V → Prop) (N B : V) : Prop :=
  PrefixSum F N B A ∧ ∀ m ≤ N, ∀ y, A m y → y ≤ m * B

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma prefix_iff (F A : V → V → Prop) (N B : V) :
    PrefixSum F N B A ↔
      (∀ m ≤ N, ∃! y, A m y) ∧ A 0 0 ∧
      ∀ m < N, ∀ x < B, F m x → ∀ y, A m y → A (m + 1) (y + x) :=
  ⟨fun p => ⟨p.total, p.zero, p.next⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- All input and output lengths are elements of the model, with the single
external parameter d fixing the number of rounds of block composition. -/
def sumSpec (φ : ArithmeticSemiformula ℕ 2) (ψ : ArithmeticSemiformula ℕ 8)
    (d : ℕ) : ArithmeticFormula ℕ :=
  “∀ k, ∀ S, ∀ K, ∀ h, ∀ B, ∀ b, ∀ N,
    0 < h → !exponentialDef k S → !exponentialDef (k * h) K → !exponentialDef b B →
    N < S → N < (!(powerTerm (d + 1)) h) + 1 → b < (!(powerTerm (d + 1)) h) + 1 →
    (∀ t < N, ∃ v < B, !φ t v ∧ ∀ w < B, !φ t w → w = v) →
    ((∀ m <⁺ N, ∃ y, !ψ k S K h B b m y ∧
      ∀ z, !ψ k S K h B b m z → z = y) ∧
      !ψ k S K h B b 0 0 ∧
      ∀ m < N, ∀ x < B, !φ m x → ∀ y, !ψ k S K h B b m y →
        !ψ k S K h B b (m + 1) (y + x)) ∧
    ∀ m <⁺ N, ∀ y, !ψ k S K h B b m y → y < m * B + 1”

def sumSentence (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) : ArithmeticSentence :=
  .univCl (sumSpec φ (sumFormula φ d) d)

def SumStatement (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) (M : Type*)
    [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ (e : ℕ → M) (k S K h B b N : M),
    0 < h → Exponential k S → Exponential (k * h) K → Exponential b B →
    N < S → N ≤ h ^ (d + 1) → b ≤ h ^ (d + 1) →
    Entries (fun t v => φ.Eval ![t,v] e) N B →
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (SumGraph (fun t v => φ.Eval ![t,v] e) k S K h d b B) N B

theorem models_sumSentence_iff (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) :
    V↓[ℒₒᵣ] ⊧ sumSentence φ d ↔ SumStatement φ d V := by
  simp [models_iff, Semiformula.eval_univCl, sumSentence, sumSpec, SumStatement,
    Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'', eval_sumFormula,
    Entries, CorrectSum, prefix_iff, ExistsUnique, and_assoc, le_iff_lt_succ]

theorem sum_statement {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) : SumStatement φ d V := by
  intro e k S K h B b N hh hs hK hB hN hn hb rows
  have hf : 𝚺ᴬ₀.DefinableRel (fun t v => φ.Eval ![t,v] e) :=
    Bounding.definableRel_of_hierarchy hφ e
  have hc := column_uniform hφ d k S K h B e
  have ha := sum_uniform d k S K h B b e hφ
  have s : Short k S K h d N := ⟨hh, hs, hK, hn, hN⟩
  have w : Width k S K h d b B := ⟨hh, hs, hK, hb, hB⟩
  have p := short_sum s w rows
  exact ⟨p, fun _ hm _ hy => p.bound rows hm hy⟩

theorem sum_provable {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚺₀ ⊢ sumSentence φ d := by
  apply Arithmetic.complete.{0}
  intro V _ _
  exact (models_sumSentence_iff φ d).mpr (sum_statement hφ d)

theorem sum_idelta0 {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚫₀ ⊢ sumSentence φ d :=
  (idelta0_iff_isigma0 _).mpr (sum_provable hφ d)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
