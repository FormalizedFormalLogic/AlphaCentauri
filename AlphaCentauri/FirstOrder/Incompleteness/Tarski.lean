module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Diagonal
public import AlphaCentauri.FirstOrder.Arithmetic.R0.FixedPoint
public import AlphaCentauri.FirstOrder.Incompleteness.Binumeration
public import Foundation.FirstOrder.Incompleteness.Halting

/-!
# Undefinability of truth

Tarski's theorem for the consistent extensions of `𝗥₀` and for the models of `𝗥₀`, and the
undefinability of the classes of the arithmetical hierarchy up to equivalence in `ℕ`.

- [Lin97]
- [HP98]
- [Kay91]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.Entailment

namespace FFL.FirstOrder.Arithmetic

private lemma exists_liar (𝕋 : ArithmeticSemisentence 1) :
    ∃ σ : ArithmeticSentence, 𝗥₀ ⊢ σ 🡘 ∼𝕋/[⌜σ⌝] :=
  ⟨_, by simpa using R0.diagonal (∼𝕋) 𝚺⟩

section theory

variable (T : ArithmeticTheory) [𝗥₀ ⪯ T] [Consistent T]

/-- A consistent extension of `𝗥₀`, not necessarily r.e., has no truth definition.
- [Lin97]
- [HP98]
-/
theorem exists_unprovable_tSchema (𝕋 : ArithmeticSemisentence 1) :
    ∃ σ : ArithmeticSentence, T ⊬ σ 🡘 𝕋/[⌜σ⌝] := by
  obtain ⟨σ, hσ⟩ := exists_liar 𝕋
  use σ
  intro h
  replace hσ : T ⊢ σ 🡘 ∼𝕋/[⌜σ⌝] := WeakerThan.pbl hσ
  exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h, hσ]

/-- Tarski's theorem on the undefinability of truth. -/
alias tarski_undefinability := exists_unprovable_tSchema

/-- No formula binumerates in `T` the set of the theorems of `T`.
- [Lin97]
-/
theorem isEmpty_binumeration_theory : IsEmpty (T.Binumeration T.theory) := by
  constructor
  intro b
  obtain ⟨σ, hσ⟩ := exists_liar b.formula
  replace hσ : T ⊢ σ 🡘 ∼b.formula/[⌜σ⌝] := WeakerThan.pbl hσ
  have h₁ : T ⊬ σ := by
    intro h
    have h₂ := b.provable σ h
    exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h, hσ, h₂]
  have h₂ := b.provable_neg σ h₁
  exact h₁ <| by cl_prover [hσ, h₂]

end theory

/-- No formula without parameters defines in a model of `𝗥₀` the set of the sentences true in it.
- [Lin97]
-/
theorem exists_not_models_tSchema (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗥₀]
    (𝕋 : ArithmeticSemisentence 1) :
    ∃ σ : ArithmeticSentence, ¬(M↓[ℒₒᵣ] ⊧ σ ↔ M↓[ℒₒᵣ] ⊧ (𝕋/[⌜σ⌝] : ArithmeticSentence)) := by
  obtain ⟨σ, hσ⟩ := exists_liar 𝕋
  have h : M↓[ℒₒᵣ] ⊧ σ ↔ ¬M↓[ℒₒᵣ] ⊧ (𝕋/[⌜σ⌝] : ArithmeticSentence) := by
    simpa using models_of_provable (M := M) inferInstance hσ
  exact ⟨σ, by tauto⟩

section hierarchy

open Bootstrapping

variable (Γ : Polarity) (n : ℕ)

/-- No formula defines in `ℕ` the set of the formulas which are equivalent in `ℕ` to a `Γᴬ_[n]`
formula.
- [Kay91] -/
theorem exists_not_models_iff_equivalent_hierarchy (θ : ArithmeticSemisentence 1) :
    ∃ φ : ArithmeticSemisentence 1, ¬(ℕ ⊧/![⌜φ⌝] θ ↔
      ∃ ψ : Γᴬ_[n].Semisentence 1, ∀ x : ℕ, ℕ ⊧/![x] φ ↔ ℕ ⊧/![x] ψ.val) := by
  obtain ⟨χ, hχ⟩ := exists_sigma_not_pi_definable (M := ℕ) n
  obtain ⟨𝕋, h𝕋⟩ : ∃ 𝕋 : ArithmeticSemisentence 1,
      ∀ x : ℕ, ℕ ⊧/![x] 𝕋 ↔ ℕ ⊧/![x ^⋎ ⌜χ.val⌝] θ :=
    ⟨“x. ∃ y, !qqOrDef y x ⌜χ.val⌝ ∧ !θ y”, by simp⟩
  obtain ⟨σ, hσ⟩ := exists_not_models_tSchema ℕ 𝕋
  let σ' : ArithmeticSemisentence 1 := Rew.castLE (Nat.zero_le 1) ▹ σ
  have h₁ : (⌜σ'⌝ : ℕ) = ⌜σ⌝ := by
    rw [Sentence.quote_def, Sentence.quote_def, ← Semiformula.quote_castLE _ (Nat.zero_le 1)]
    congr 1
    simp only [σ', Rewriting.emb, ← TransitiveRewriting.comp_app]
    apply Rewriting.smul_ext'
    ext x
    · exact x.elim0
    · exact x.elim
  have h₂ (x : ℕ) : ℕ ⊧/![x] (σ' ⋎ χ.val) ↔ ℕ↓[ℒₒᵣ] ⊧ σ ∨ ℕ ⊧/![x] χ.val := by
    simp [σ', models_iff, Matrix.empty_eq]
  have h₃ : (∃ ψ : Γᴬ_[n].Semisentence 1, ∀ x : ℕ, ℕ ⊧/![x] (σ' ⋎ χ.val) ↔ ℕ ⊧/![x] ψ.val) ↔
      ℕ↓[ℒₒᵣ] ⊧ σ := by
    constructor
    · rintro ⟨ψ, hψ⟩
      by_contra hσ
      apply hχ
      apply Bounding.HierarchySymbol.Definable.mkPolarity (Γ := .pi) (Rewriting.emb ψ.val)
      · simpa using ψ.hierarchy_of_lt (Nat.lt_succ_self n)
      · intro v
        obtain ⟨x, rfl⟩ : ∃ x, v = ![x] := ⟨v 0, Matrix.fun_eq_vec_one v⟩
        simpa [h₂, hσ] using hψ x
    · intro hσ
      exact ⟨.mkPolarity ⊤ Γ (by simp), fun x ↦ by simp [h₂, hσ]⟩
  use σ' ⋎ χ.val
  intro h
  apply hσ
  rw [← h₃, ← h]
  simp [models_iff, h𝕋, h₁]

/-- The set of the formulas which are equivalent in `ℕ` to a `Γᴬ_[n]` formula is not r.e.
- [Kay91] -/
theorem not_rePred_equivalent_hierarchy :
    ¬REPred fun φ : ArithmeticSemisentence 1 ↦
      ∃ ψ : Γᴬ_[n].Semisentence 1, ∀ x : ℕ, ℕ ⊧/![x] φ ↔ ℕ ⊧/![x] ψ.val := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_not_models_iff_equivalent_hierarchy Γ n (codeOfREPred _)
  apply hφ
  simpa [Sentence.quote_eq_encode_nat] using
    codeOfREPred_spec (REPred.iff_decoded_pred.mp h) (x := ⌜φ⌝)

end hierarchy

end FFL.FirstOrder.Arithmetic
