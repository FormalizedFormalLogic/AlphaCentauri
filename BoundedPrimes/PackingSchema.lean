import BoundedPrimes.Packing
import BoundedPrimes.IterationSchema

/-!
Bounded comprehension for the bit positions of one available word.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def codesBits (φ : ArithmeticSemiformula ℕ 1) : ArithmeticSemiformula ℕ 2 :=
  “c n. ∀ i < n, !digitDef 1 i c ↔ !φ i”

def comprehensionFormula (φ : ArithmeticSemiformula ℕ 1) : ArithmeticFormula ℕ :=
  “∀ n, ∀ K, !exponentialDef n K →
    ∃ c < K, !(codesBits φ) c n ∧ ∀ d < K, !(codesBits φ) d n → d = c”

def comprehensionSentence (φ : ArithmeticSemiformula ℕ 1) : ArithmeticSentence :=
  .univCl (comprehensionFormula φ)

def WordExists (P : V → Prop) (n K : V) : Prop :=
  ∃! c, c < K ∧ ∀ i < n, (digit i c = 1 ↔ P i)

theorem models_comprehensionSentence_iff (φ : ArithmeticSemiformula ℕ 1) :
    V↓[ℒₒᵣ] ⊧ comprehensionSentence φ ↔ ∀ (e : ℕ → V) (n K : V),
      Exponential n K → WordExists (fun i => φ.Eval ![i] e) n K := by
  simp [models_iff, Semiformula.eval_univCl, comprehensionSentence, comprehensionFormula,
    WordExists, codesBits, Semiformula.eval_substs, bounded_unique_iff, eq_comm (a := (1 : V))]

lemma word_exists_of_bounded {φ : ArithmeticSemiformula ℕ 1}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (e : ℕ → V) (n K : V) (hK : Exponential n K) :
    WordExists (fun i => φ.Eval ![i] e) n K := by
  have hp : 𝚺ᴬ₀.DefinablePred (fun i => φ.Eval ![i] e) :=
    Bounding.definablePred_of_hierarchy hφ e
  exact @bit_comprehension V _ _ n K (fun i => φ.Eval ![i] e) hp hK

private theorem complete_spec (σ : ArithmeticSentence)
    (P : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], Prop)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], M↓[ℒₒᵣ] ⊧ σ ↔ P M)
    (p : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], P M) : 𝗜𝚺₀ ⊢ σ :=
  Arithmetic.complete.{0} 𝗜𝚺₀ σ fun M _ _ => (h M).mpr (p M)

theorem comprehension_provable {φ : ArithmeticSemiformula ℕ 1}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚺₀ ⊢ comprehensionSentence φ :=
  complete_spec (comprehensionSentence φ)
    (fun M _ _ => ∀ (e : ℕ → M) (n K : M),
      Exponential n K → WordExists (fun i => φ.Eval ![i] e) n K)
    (fun M inst hM => @models_comprehensionSentence_iff M inst hM φ)
    (fun M inst hM => @word_exists_of_bounded M inst hM φ hφ)

theorem comprehension_idelta0 {φ : ArithmeticSemiformula ℕ 1}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚫₀ ⊢ comprehensionSentence φ :=
  (idelta0_iff_isigma0 _).mpr (comprehension_provable hφ)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
