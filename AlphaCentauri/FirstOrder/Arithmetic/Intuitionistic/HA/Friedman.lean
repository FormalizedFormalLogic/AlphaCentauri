module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.iPeanoMinus.NegativeTranslation
public import AlphaCentauri.FirstOrder.LJ.Friedman

@[expose] public section
/-!
# Friedman's translation for `𝗛𝗔`
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting Theoryᵢ

namespace HeytingArithmetic

private lemma friedmanTranslation_succIndᵢ (φ : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ) :
    (succIndᵢ φ)^[A] = succIndᵢ (φ^[Rew.bShift ▹ A]) := by
  have e : (Rew.subst ![(‘#0 + 1’ : SyntacticSemiterm ℒₒᵣ 1)]).comp Rew.bShift =
      (Rew.bShift : Rew ℒₒᵣ ℕ 0 ℕ 1) := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  simp [succIndᵢ_eq, Semiformulaᵢ.subst_friedmanTranslation]
  simp [Rewriting.subst, Semiformulaᵢ.rew_friedmanTranslation,
    ← TransitiveRewriting.comp_app, e]

private lemma derivable_friedmanTranslation_of_mem (A : Propositionᵢ ℒₒᵣ) {σ : Sentenceᵢ ℒₒᵣ}
    (hσ : σ ∈ 𝗛𝗔) : 0 ⊢ᴵ[𝗛𝗔] some ((σ : Propositionᵢ ℒₒᵣ)^[A]) := by
  rcases hσ with hσ | ⟨φ, _, rfl⟩
  · exact (Derivable.axm (T := 𝗛𝗔) (.inl hσ)).trans_lj <|
      LJ.Derivation.friedmanTranslationOfHasCoherentAntecedents A _
        (by simpa using IntuitionisticPeanoMinus.hasCoherentAntecedents σ hσ)
  · rw [emb_univCl]
    apply Derivable.friedmanTranslation_allClosure
    intro w f A
    rw [← TransitiveRewriting.comp_app, rew_succIndᵢ, friedmanTranslation_succIndᵢ]
    exact derivable_succInd (D := fun _ ↦ True) Set.subset_union_right trivial

/-- The Friedman translation by `A` of a sequent derivable in Heyting arithmetic is derivable, where
an empty succedent becomes `A`. -/
@[grind .]
lemma derivable_friedmanTranslation {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ} (h : Γ ⊢ᴵ[𝗛𝗔] Ξ)
    (A : Propositionᵢ ℒₒᵣ) : Γ.map (·^[A]) ⊢ᴵ[𝗛𝗔] some (Ξ.elim A (·^[A])) :=
  h.friedmanTranslation (fun A _ hσ ↦ derivable_friedmanTranslation_of_mem A hσ) A

/-- If `𝗛𝗔` proves `σ`, then it proves the Friedman translation of `σ` by `A`.

- [Fri78]
- [TvD88] -/
theorem provable_friedmanTranslation (A : Sentenceᵢ ℒₒᵣ) {σ : Sentenceᵢ ℒₒᵣ}
    (h : 𝗛𝗔 ⊢ σ) : 𝗛𝗔 ⊢ σ^[A] := by
  apply derivable_zero_iff.mp
  rw [Rewriting.emb, Semiformulaᵢ.rew_friedmanTranslation]
  simpa using derivable_friedmanTranslation (derivable_zero_iff.mpr h) (A : Propositionᵢ ℒₒᵣ)

variable {n : ℕ}

/-- If `𝗛𝗔` proves the universal closure of `φ`, then it proves that of the Friedman translation of
`φ` by `A`. -/
@[grind <=]
theorem provable_allClosure_friedmanTranslation {φ : Semisentenceᵢ ℒₒᵣ n} (h : 𝗛𝗔 ⊢ ∀¹* φ)
    (A : Semisentenceᵢ ℒₒᵣ n) : 𝗛𝗔 ⊢ ∀¹* φ^[A] := by
  rw [provable_allClosure_iff] at h ⊢
  simp only [Rewriting.emb, Rewriting.subst, Semiformulaᵢ.rew_friedmanTranslation]
  simpa using derivable_friedmanTranslation h _

@[simp, grind .]
lemma provable_allClosure_imp_friedmanTranslation (A φ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (A 🡒 φ^[A]) := by
  rw [provable_allClosure_iff]
  simp only [Rewriting.emb, Rewriting.subst, LogicalConnective.HomClass.map_imply,
    Semiformulaᵢ.rew_friedmanTranslation]
  exact .imply_intro <| (Derivable.assumption _ _).trans_lj <|
    LJ.Derivation.friedmanTranslationIntro _ _

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
