module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import AlphaCentauri.FirstOrder.Arithmetic.R0.Representation

/-!
# Independent formulas of consistent r.e. theories

- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

/-- The members of an r.e. family of consistent extensions of `𝗥₀` have a common independent `𝚷ᴬ₁`
sentence.
- [Lin97] -/
theorem exists_independent_of_family {ι : Type*} [Primcodable ι] {T : ι → ArithmeticTheory}
    (hT : REPred fun x : ι × ArithmeticSentence ↦ x.2 ∈ T x.1) [∀ i, 𝗥₀ ⪯ T i]
    [∀ i, Consistent (T i)] :
    ∃ π : ArithmeticSentence, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1 π ∧ ∀ i, Independent (T i) π := by
  have h {f : ArithmeticSemisentence 1 × ℕ → ArithmeticSentence} (hf : Computable f) :
      REPred fun x ↦ ∃ i, T i ⊢ f x :=
    ((Theory.rePred_provable hT).comp <| Computable.snd.pair <| hf.comp .fst).projection
  have hs := Sentence.computable₂_subst_numeral
  obtain ⟨ξ, hξ, H⟩ := R0.exists_sigma1_of_rePred (P := fun ξ k ↦ ∃ i, T i ⊢ ∼ξ/[k])
    (Q := fun ξ k ↦ ∃ i, T i ⊢ ξ/[k]) (h <| Sentence.computable_neg.comp hs) (h hs)
  have h₁ (i : ι) : ¬(T i ⊢ ξ/[(0 : ℕ)] ∧ T i ⊢ ∼ξ/[(0 : ℕ)]) := by
    rintro ⟨h₂, h₃⟩
    exact Consistent.not_bot (𝓢 := T i) <| by cl_prover [h₂, h₃]
  have h₂ : ¬((∃ i, T i ⊢ ∼ξ/[(0 : ℕ)]) ∨ ∃ i, T i ⊢ ξ/[(0 : ℕ)]) := by
    intro h
    rcases H 0 h with ⟨⟨i, hi⟩, h⟩ | ⟨⟨i, hi⟩, h⟩
    · exact h₁ i ⟨WeakerThan.pbl h, hi⟩
    · exact h₁ i ⟨hi, WeakerThan.pbl h⟩
  push Not at h₂
  exact ⟨∼ξ/[(0 : ℕ)], by simpa using hξ, fun i ↦ ⟨h₂.1 i, by simpa using h₂.2 i⟩⟩

end FFL.FirstOrder.Arithmetic
