module

public import AlphaCentauri.FirstOrder.Arithmetic.R0.Representation
public import Foundation.Meta.ClProver

/-!
# Monoconsistent sets of sentences

Sets of sentences each of which is consistent with a theory by itself.

- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open FFL.Entailment

namespace Theory

variable {L : Language} {T U : Theory L} {X : Set (Sentence L)}

/-- Every member of `X` is consistent with `T`; the members together need not be.
- [Lin97] -/
def Monoconsistent (T : Theory L) (X : Set (Sentence L)) : Prop :=
  ∀ σ ∈ X, Consistent (insert σ T)

lemma monoconsistent_iff_unprovable_neg : T.Monoconsistent X ↔ ∀ σ ∈ X, T ⊬ ∼σ := by
  apply forall₂_congr
  intro σ _
  have h := unprovable_iff_consistent_adjoin (𝓢 := T) (φ := ∼σ)
  rw [TildeInvolutive.tilde_involutive] at h
  exact h.symm

@[simp]
lemma monoconsistent_iUnion {ι : Sort*} {X : ι → Set (Sentence L)} :
    T.Monoconsistent (⋃ i, X i) ↔ ∀ i, T.Monoconsistent (X i) := by
  simp [Monoconsistent, forall_comm (β := ι)]

lemma Monoconsistent.of_le (h : T.Monoconsistent X) (hU : U ⪯ T) : U.Monoconsistent X :=
  monoconsistent_iff_unprovable_neg.mpr fun σ hσ hσU ↦
    monoconsistent_iff_unprovable_neg.mp h σ hσ <| hU.pbl hσU

@[simp]
lemma monoconsistent_theory_iff : T.Monoconsistent T.theory ↔ Consistent T := by
  apply monoconsistent_iff_unprovable_neg.trans
  constructor
  · intro h
    apply consistent_iff_unprovable_bot.mpr
    intro hb
    exact h ⊤ (by simp [theory]) <| by cl_prover [hb]
  · intro _ σ (hσ : T ⊢ σ) h
    exact Consistent.not_bot (𝓢 := T) <| by cl_prover [hσ, h]

end Theory

namespace Arithmetic

/-- For an r.e. set `X` of sentences monoconsistent with `𝗥₀` there is a `𝚷ᴬ₁` sentence such that
neither it nor its negation belongs to `X`.
- [Lin97] -/
theorem exists_pi1_notMem_of_monoconsistent {X : Set ArithmeticSentence} [Theory.RE X]
    (hX : Theory.Monoconsistent 𝗥₀ X) :
    ∃ π : ArithmeticSentence, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1 π ∧ π ∉ X ∧ ∼π ∉ X := by
  have hs := Sentence.computable₂_subst_numeral
  obtain ⟨ξ, hξ, H⟩ := R0.exists_sigma1_of_rePred (P := fun ξ k ↦ ∼ξ/[k] ∈ X)
    (Q := fun ξ k ↦ ξ/[k] ∈ X) (Theory.RE.re.comp <| Sentence.computable_neg.comp hs)
    (Theory.RE.re.comp hs)
  have h₁ := Theory.monoconsistent_iff_unprovable_neg.mp hX
  have h₂ : ¬(∼ξ/[(0 : ℕ)] ∈ X ∨ ξ/[(0 : ℕ)] ∈ X) := by
    intro h
    rcases H 0 h with ⟨h, h₃⟩ | ⟨h, h₃⟩
    · exact h₁ _ h <| by simpa using h₃
    · exact h₁ _ h h₃
  push Not at h₂
  exact ⟨∼ξ/[(0 : ℕ)], by simpa using hξ, h₂.1, by simpa using h₂.2⟩

end Arithmetic

end FFL.FirstOrder
