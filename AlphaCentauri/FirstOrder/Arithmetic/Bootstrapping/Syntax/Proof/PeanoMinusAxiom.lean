module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.InductionAxiom
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.ReadableSoundness
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Provable
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions
public import Foundation.FirstOrder.Arithmetic.EA.Basic
public import Foundation.FirstOrder.Incompleteness.Consistency
public import Foundation.FirstOrder.Incompleteness.Definability

/-!
# The axioms of `𝗣𝗔⁻` as false blocks

The axioms of `𝗣𝗔⁻` as blocks of existential quantifiers with false instances.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping

section PeanoMinusAxiom

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma mem_peanoMinus_Δ₁Class_iff (p : V) :
    p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class ↔ ∃ σ ∈ 𝗣𝗔⁻, p = (⌜σ⌝ : V) := by
  change V ⊧/![p] (Theory.Δ₁.ofList PeanoMinus.finite.toFinset.toList).ch.val ↔ _
  rw [satisfies_ofList_ch]
  simp

lemma neg_quote_allClosure {m : ℕ} (θ : ArithmeticSemisentence m) :
    neg ℒₒᵣ (⌜∀¹* θ⌝ : V) = qqExss (⌜∼θ⌝ : V) (m : V) := by
  rw [quote_allClosure_sentence, neg_qqAlls (Sentence.quote_isUFormula θ), quote_neg_sentence]

/-- The negation of the code of a universal closure of a `𝚫ᴬ₀` formula that is true in `V`
is a block of existential quantifiers whose instances are all false. -/
private lemma isFalseBlock_neg_quote_allClosure {k D m : ℕ} {θ : ArithmeticSemisentence m}
    (hθ : ℬ[<, ℒₒᵣ].Closure θ) (hn : ∀ ψ, θ ≠ ∀¹ ψ)
    (hσ : V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence)) :
    IsFalseBlock k D (neg ℒₒᵣ (⌜∀¹* θ⌝ : V)) := by
  have hb : IsBounded (⌜∼θ⌝ : V) := (isBounded_quote_iff _).mpr hθ.neg
  refine ⟨m, ⌜∼θ⌝, ?_, ?_, quote_neg_ne_exs hn, ?_, ?_⟩
  · exact neg_quote_allClosure θ
  · exact .quote _
  · exact .of_isPrenexAtom (IsPrenexAtMost.of_isBounded hb).isPrenexAtom
  · intro w hw
    have := ReadableTruth.subst_quote_iff (V := V) (k := k) (D := D) (Γ := 𝚺) (s := 0)
      (.of_le (Nat.zero_le k)) ⟨⟨∼θ, hθ.neg⟩⟩ hw
    have e : ((⟨⟨∼θ, hθ.neg⟩⟩ : ℬ[<, ℒₒᵣ].Prenex 𝚺 0 Empty m) : ArithmeticSemisentence m) = ∼θ :=
      rfl
    rw [e] at this
    rw [this]
    rw [models_iff, Semiformula.eval_allClosure] at hσ
    simpa using hσ _

/-- Every axiom of `𝗣𝗔⁻` is the universal closure of a `𝚫ᴬ₀` formula that is not universal. -/
lemma exists_allClosure_closure_of_peanoMinus {σ : ArithmeticSentence} (h : σ ∈ 𝗣𝗔⁻) :
    ∃ m, ∃ θ : ArithmeticSemisentence m, σ = ∀¹* θ ∧ ℬ[<, ℒₒᵣ].Closure θ ∧ ∀ ψ, θ ≠ ∀¹ ψ := by
  rcases h with ⟨φ, hφ⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · rcases hφ with _ | _ | _ | @⟨k, f⟩ | @⟨k, r⟩
    all_goals
      first
      | refine ⟨k + k, _, rfl, ?_, ?_⟩
      | refine ⟨3, _, rfl, ?_, ?_⟩
      | refine ⟨2, _, rfl, ?_, ?_⟩
      | refine ⟨1, _, rfl, ?_, ?_⟩
    all_goals first
      | (rw [← Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)]
         simp [Semiformula.Operator.operator, Semiformula.Operator.Eq.eq])
      | (intro ψ h; cases h)
  all_goals
    first
    | refine ⟨3, _, rfl, ?_, ?_⟩
    | refine ⟨2, _, rfl, ?_, ?_⟩
    | refine ⟨1, _, rfl, ?_, ?_⟩
    | refine ⟨0, _, rfl, ?_, ?_⟩
  all_goals first
    | (rw [← Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)]
       simp [Semiformula.Operator.operator, Semiformula.Operator.Eq.eq,
         Semiformula.Operator.LT.lt, Semiformula.Operator.LE.sentence_eq])
    | (intro ψ h; cases h)

/-- The axioms of `𝗣𝗔⁻` are universal closures of `𝚫ᴬ₀` formulas with boundedly many variables. -/
lemma exists_bound_allClosure_closure_of_peanoMinus :
    ∃ N : ℕ, ∀ σ ∈ 𝗣𝗔⁻, ∃ m ≤ N, ∃ θ : ArithmeticSemisentence m,
      σ = ∀¹* θ ∧ ℬ[<, ℒₒᵣ].Closure θ := by
  classical
  let f : ArithmeticSentence → ℕ := fun σ ↦
    if h : σ ∈ 𝗣𝗔⁻ then (exists_allClosure_closure_of_peanoMinus h).choose else 0
  obtain ⟨N, hN⟩ := (PeanoMinus.finite.image f).bddAbove
  use N
  intro σ hσ
  have hf : f σ = (exists_allClosure_closure_of_peanoMinus hσ).choose :=
    dite_eq_left hσ
  obtain ⟨θ, e, hθ, -⟩ := (exists_allClosure_closure_of_peanoMinus hσ).choose_spec
  exact ⟨_, hf ▸ hN (Set.mem_image_of_mem f hσ), θ, e, hθ⟩

private lemma isFalseBlock_neg_quote_of_mem_peanoMinus {σ : ArithmeticSentence}
    (h : σ ∈ 𝗣𝗔⁻) (k D : ℕ) : IsFalseBlock k D (neg ℒₒᵣ (⌜σ⌝ : V)) := by
  obtain ⟨m, θ, rfl, hθ, hn⟩ := exists_allClosure_closure_of_peanoMinus h
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (s := 1)
  exact isFalseBlock_neg_quote_allClosure hθ hn (Semantics.ModelsSet.models _ h)

lemma isFalseBlock_neg_of_mem_peanoMinus_Δ₁Class {p : V}
    (hp : p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class) (k D : ℕ) : IsFalseBlock k D (neg ℒₒᵣ p) := by
  obtain ⟨σ, hσ, rfl⟩ := (mem_peanoMinus_Δ₁Class_iff p).mp hp
  exact isFalseBlock_neg_quote_of_mem_peanoMinus hσ k D

lemma derivable_of_mem_peanoMinus_Δ₁Class {p : V} (hp : p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class) :
    Derivable (∅ : Theory ℒₒᵣ) (insert (neg ℒₒᵣ p) ({p} : V)) := by
  obtain ⟨σ, -, rfl⟩ := (mem_peanoMinus_Δ₁Class_iff p).mp hp
  have hf : IsFormula ℒₒᵣ (⌜σ⌝ : V) := Sentence.quote_isSemiformula₀ σ
  exact Derivable.em (by simp [hf]) (⌜σ⌝ : V) (by simp) (by simp)

end PeanoMinusAxiom

end Bootstrapping
end FFL.FirstOrder.Arithmetic
