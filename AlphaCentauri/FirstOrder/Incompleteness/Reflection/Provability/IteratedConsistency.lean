module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import Foundation.FirstOrder.Incompleteness.Reflection.Local
public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.Height

/-!
# Iterated consistency

Iterated consistency extensions of an arithmetic theory.

- [Lin97, §4]
- [AB05, §4.1]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment ProvabilityAbstraction

/-- The pair of the iterated-consistency theory `T₀ = T`, `Tₙ₊₁ = Tₙ ∪ Tₙ.Con` and its
`𝚺ᴬ₁` presentation.
- [Lin97, §4, p. 55, the `Con(n, S)` tower]
- [AB05, §4.1, the `Tₙ` tower] -/
noncomputable def _root_.FFL.FirstOrder.Theory.iterConSigma (T : ArithmeticTheory)
    [T.Presentation 𝚺 1] :
    ℕ → Σ' S : ArithmeticTheory, S.Presentation 𝚺 1
  | 0 => ⟨T, ‹_›⟩
  | n + 1 =>
    match T.iterConSigma n with
    | ⟨S, hS⟩ => letI := hS; ⟨S ∪ S.Con, inferInstance⟩

/-- The `n`-times iterated-consistency extension of `T`: `T₀ = T`, `Tₙ₊₁ = Tₙ ∪ Tₙ.Con`.
- [Lin97, §4, p. 55]
- [AB05, §4.1] -/
noncomputable def _root_.FFL.FirstOrder.Theory.iterCon (T : ArithmeticTheory) [T.Presentation 𝚺 1]
    (n : ℕ) : ArithmeticTheory := (T.iterConSigma n).1

noncomputable instance (T : ArithmeticTheory) [T.Presentation 𝚺 1] (n : ℕ) :
    (T.iterCon n).Presentation 𝚺 1 :=
  (T.iterConSigma n).2

section

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1]

lemma weakerThan_iterCon (n : ℕ) : T ⪯ T.iterCon n := by
  induction n with
  | zero => exact WeakerThan.ofSubset le_rfl
  | succ n ih => exact ih.trans (WeakerThan.ofSubset Set.subset_union_left)

lemma provable_iterCon_consistent_iff_of_standardProvability_bot_iff {n : ℕ}
    (h : 𝗜𝚺₁ ⊢ (T.iterCon n).standardProvability ⊥ 🡘
      T.standardProvability (∼(T.standardProvability^[n] ⊥) 🡒 ⊥)) :
    𝗜𝚺₁ ⊢ (T.iterCon n).consistent.val 🡘 ∼(T.standardProvability^[n + 1] ⊥) := by
  have h₁ : 𝗜𝚺₁ ⊢ T.standardProvability (∼(T.standardProvability^[n] ⊥) 🡒 ⊥) 🡘
      T.standardProvability (T.standardProvability^[n] ⊥) :=
    T.standardProvability.ext (by cl_prover)
  rw [Function.iterate_succ_apply']
  exact ENN_of_E (E_trans h h₁)

variable [𝗜𝚺₁ ⪯ T]

/-- Provability in the `n`-times iterated-consistency extension of `T` is provability in `T`
under the hypothesis `¬□ⁿ⊥`. -/
lemma provable_standardProvability_iterCon_iff (n : ℕ) (ψ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ (T.iterCon n).standardProvability ψ 🡘
      T.standardProvability (∼(T.standardProvability^[n] ⊥) 🡒 ψ) := by
  induction n generalizing ψ with
  | zero => exact T.standardProvability.ext (by rw [Function.iterate_zero_apply]; cl_prover)
  | succ n ih =>
    have h₁ : T ⊢ (T.iterCon n).consistent.val 🡘 ∼(T.standardProvability^[n + 1] ⊥) :=
      WeakerThan.pbl (provable_iterCon_consistent_iff_of_standardProvability_bot_iff (ih ⊥))
    have h₂ : T ⊢ T.standardProvability^[n] ⊥ 🡒 T.standardProvability^[n + 1] ⊥ :=
      boxBot_monotone n.le_succ
    exact E_trans (provable_standardProvability_union_singleton_iff (T := T.iterCon n) _ ψ)
      (E_trans (ih _) (T.standardProvability.ext (by cl_prover [h₁, h₂])))

/-- Iterated consistency reduces to iterated provability of `⊥`: over `𝗜𝚺₁`, the formalized
consistency statement of the `n`-times iterated-consistency extension of `T` is equivalent to
`T`'s own provability predicate not proving `⊥` after `n + 1` applications.
- [Lin97, Lemma 4.2]
- [AB05, Lemma 21] -/
theorem provable_iterCon_iff_not_iterate_standardProvability_bot (n : ℕ) :
    𝗜𝚺₁ ⊢ (T.iterCon n).consistent.val 🡘 ∼(T.standardProvability^[n + 1] ⊥) :=
  provable_iterCon_consistent_iff_of_standardProvability_bot_iff
    (provable_standardProvability_iterCon_iff n ⊥)

lemma inconsistent_iterCon_of_provable_iterate_standardProvability_bot {n : ℕ}
    (h : T ⊢ T.standardProvability^[n] ⊥) : Inconsistent (T.iterCon n) := by
  apply inconsistent_of_provable
  rcases n with _ | n
  · exact h
  · have h₁ : T.iterCon (n + 1) ⊢ (T.iterCon n).consistent.val :=
      by_axm <| Set.mem_union_right _ rfl
    have h₂ : T ⊢ (T.iterCon n).consistent.val 🡘 ∼(T.standardProvability^[n + 1] ⊥) :=
      WeakerThan.pbl (provable_iterCon_iff_not_iterate_standardProvability_bot n)
    cl_prover [h₁, (weakerThan_iterCon (n + 1)).pbl h, (weakerThan_iterCon (n + 1)).pbl h₂]

end

end FFL.FirstOrder.Arithmetic
