module

public import AlphaCentauri.FirstOrder.LJ.Theory
public import Foundation.Propositional.Entailment.Int

@[expose] public section
/-!
# Intuitionistic entailment of theories

The sentences provable in a theory over `LJ` form an intuitionistic entailment relation, closed
under instantiation of quantifiers by closed terms.
-/

namespace FFL

open Entailment

namespace FirstOrder

open LJ.Derivation

namespace Theoryᵢ

variable {L : Language} {T : Theoryᵢ L}

instance : Entailment.ModusPonens T where
  mdp h₁ h₂ := by
    rw [provable_iff_derivable] at h₁ h₂ ⊢
    rw [LogicalConnective.HomClass.map_imply] at h₁
    exact h₁.mp h₂

private lemma provable_of_lj {σ : Sentenceᵢ L} (d : 0 ⊢ᴸᴶ¹ some (σ : Propositionᵢ L)) : T ⊢ σ :=
  ⟨⟨0, by simp, d⟩⟩

instance : Entailment.Int T where
  neg_equiv {σ} := provable_of_lj <| by
    simp only [Axioms.NegEquiv, LogicalConnective.iff, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_bot,
      Semiformulaᵢ.neg_def]
    generalize (σ : Propositionᵢ L) = a
    have h : 0 ⊢ᴸᴶ¹ some ((a 🡒 ⊥) 🡒 (a 🡒 ⊥)) :=
      positiveImply ((eta (a 🡒 ⊥)).cast (by simp) rfl)
    exact positiveAnd h h
  verum := provable_of_lj <| LJ.Derivation.verum.cast rfl (by simp)
  implyK {σ τ} := provable_of_lj <| by
    simp only [Axioms.ImplyK, LogicalConnective.HomClass.map_imply]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h : 0 + ⦃a⦄ + ⦃b⦄ ⊢ᴸᴶ¹ some a :=
      ((eta a).weakening (φ := b)).cast (by simp)
    exact positiveImply (positiveImply h)
  implyS {σ τ χ} := provable_of_lj <| by
    classical
    simp only [Axioms.ImplyS, LogicalConnective.HomClass.map_imply]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b,
      (χ : Propositionᵢ L) = c
    let Γ : LJ.Sequent L := 0 + ⦃a 🡒 b 🡒 c⦄ + ⦃a 🡒 b⦄ + ⦃a⦄
    have h₁ : Γ ⊢ᴸᴶ¹ some (a 🡒 b 🡒 c) :=
      (((eta (a 🡒 b 🡒 c)).weakening (φ := a 🡒 b)).weakening (φ := a)).cast (by simp [Γ]) rfl
    have h₂ : Γ ⊢ᴸᴶ¹ some (a 🡒 b) :=
      (((eta (a 🡒 b)).weakening (φ := a 🡒 b 🡒 c)).weakening (φ := a)).cast
        (by simp only [Γ, zero_add]; abel) rfl
    have h₃ : Γ ⊢ᴸᴶ¹ some a :=
      (((eta a).weakening (φ := a 🡒 b 🡒 c)).weakening (φ := a 🡒 b)).cast
        (by simp only [Γ, zero_add]; abel) rfl
    exact positiveImply <| positiveImply <| positiveImply <|
      modusPonens (modusPonens h₁ h₃) (modusPonens h₂ h₃)
  and₁ {σ τ} := provable_of_lj <| by
    simp only [Axioms.AndElim₁, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h : 0 + ⦃a ⋏ b⦄ ⊢ᴸᴶ¹ some (a ⋏ b) := (eta (a ⋏ b)).cast (by simp) rfl
    exact positiveImply (andLeft h)
  and₂ {σ τ} := provable_of_lj <| by
    simp only [Axioms.AndElim₂, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h : 0 + ⦃a ⋏ b⦄ ⊢ᴸᴶ¹ some (a ⋏ b) := (eta (a ⋏ b)).cast (by simp) rfl
    exact positiveImply (andRight h)
  and₃ {σ τ} := provable_of_lj <| by
    simp only [Axioms.AndInst, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h₁ : 0 + ⦃a⦄ + ⦃b⦄ ⊢ᴸᴶ¹ some a := ((eta a).weakening (φ := b)).cast (by simp) rfl
    have h₂ : 0 + ⦃a⦄ + ⦃b⦄ ⊢ᴸᴶ¹ some b :=
      ((eta b).weakening (φ := a)).cast (by simp [add_comm]) rfl
    exact positiveImply (positiveImply (positiveAnd h₁ h₂))
  or₁ {σ τ} := provable_of_lj <| by
    simp only [Axioms.OrInst₁, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_or]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h : 0 + ⦃a⦄ ⊢ᴸᴶ¹ some a := (eta a).cast (by simp) rfl
    exact positiveImply (positiveOrLeft h)
  or₂ {σ τ} := provable_of_lj <| by
    simp only [Axioms.OrInst₂, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_or]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h : 0 + ⦃b⦄ ⊢ᴸᴶ¹ some b := (eta b).cast (by simp) rfl
    exact positiveImply (positiveOrRight h)
  or₃ {σ τ χ} := provable_of_lj <| by
    classical
    simp only [Axioms.OrElim, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_or]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b,
      (χ : Propositionᵢ L) = c
    let Γ : LJ.Sequent L := 0 + ⦃a 🡒 c⦄ + ⦃b 🡒 c⦄
    have h₁ : Γ + ⦃a⦄ ⊢ᴸᴶ¹ some c := by
      have i : Γ + ⦃a⦄ ⊢ᴸᴶ¹ some (a 🡒 c) :=
        (((eta (a 🡒 c)).weakening (φ := b 🡒 c)).weakening (φ := a)).cast (by simp [Γ]) rfl
      have j : Γ + ⦃a⦄ ⊢ᴸᴶ¹ some a :=
        (((eta a).weakening (φ := a 🡒 c)).weakening (φ := b 🡒 c)).cast
          (by simp only [Γ, zero_add]; abel) rfl
      exact modusPonens i j
    have h₂ : Γ + ⦃b⦄ ⊢ᴸᴶ¹ some c := by
      have i : Γ + ⦃b⦄ ⊢ᴸᴶ¹ some (b 🡒 c) :=
        (((eta (b 🡒 c)).weakening (φ := a 🡒 c)).weakening (φ := b)).cast
          (by simp only [Γ, zero_add]; abel) rfl
      have j : Γ + ⦃b⦄ ⊢ᴸᴶ¹ some b :=
        (((eta b).weakening (φ := a 🡒 c)).weakening (φ := b 🡒 c)).cast
          (by simp only [Γ, zero_add]; abel) rfl
      exact modusPonens i j
    exact positiveImply <| positiveImply <| positiveImply <| negativeOr h₁ h₂
  efq {σ} := provable_of_lj <| by
    simp only [Axioms.EFQ, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_bot]
    generalize (σ : Propositionᵢ L) = a
    have h : 0 + ⦃⊥⦄ ⊢ᴸᴶ¹ some a := LJ.Derivation.falsum.weakeningRight.cast (by simp) rfl
    exact positiveImply h

/-! ## Implications -/

@[grind →]
lemma provable_imply_of_derivable {σ τ : Sentenceᵢ L}
    (h : ⦃(σ : Propositionᵢ L)⦄ ⊢ᴵ[T] some (τ : Propositionᵢ L)) : T ⊢ σ 🡒 τ := by
  rw [← derivable_zero_iff, LogicalConnective.HomClass.map_imply]
  apply Derivable.imply_intro
  rwa [zero_add]

/-! ## Quantifiers -/

/-- A universal sentence implies each of its instances at closed terms. -/
@[simp, grind .]
lemma provable_all_imply (φ : Semisentenceᵢ L 1) (t : ClosedSemiterm L 0) :
    T ⊢ (∀¹ φ) 🡒 φ/[t] := by
  apply provable_imply_of_derivable
  simp only [Rewriting.app_all, Rew.q_emb, Rewriting.emb_subst_eq_subst_coe₁]
  exact .all_elim (.of_mem (by simp)) (Rew.emb t)

/-- Each instance of a formula at a closed term implies its existential closure. -/
@[simp, grind .]
lemma provable_imply_exs (φ : Semisentenceᵢ L 1) (t : ClosedSemiterm L 0) :
    T ⊢ φ/[t] 🡒 ∃¹ φ := by
  apply provable_imply_of_derivable
  simp only [Rewriting.app_exs, Rew.q_emb, Rewriting.emb_subst_eq_subst_coe₁]
  exact .exs_intro (Rew.emb t) (.of_mem (by simp))

@[grind .]
lemma provable_subst_of_provable_all {φ : Semisentenceᵢ L 1} (h : T ⊢ ∀¹ φ)
    (t : ClosedSemiterm L 0) : T ⊢ φ/[t] := provable_all_imply φ t ⨀ h

@[grind .]
lemma provable_exs_of_provable_subst {φ : Semisentenceᵢ L 1} (t : ClosedSemiterm L 0)
    (h : T ⊢ φ/[t]) : T ⊢ ∃¹ φ := provable_imply_exs φ t ⨀ h

@[grind <=]
lemma provable_all_imply_all {φ ψ : Semisentenceᵢ L 1} (h : T ⊢ ∀¹ (φ 🡒 ψ)) :
    T ⊢ ∀¹ φ 🡒 ∀¹ ψ := by
  apply provable_imply_of_derivable
  rw [← derivable_zero_iff] at h
  simp only [Rewriting.app_all, LogicalConnective.HomClass.map_imply] at h ⊢
  apply Derivable.all_intro
  replace h := h.all_free.of_empty ⦃∀¹ (Rew.emb.q ▹ φ : Semipropositionᵢ L 1)⦄⁺
  rw [LogicalConnective.HomClass.map_imply] at h
  exact h.mp (Derivable.of_mem (by simp)).all_free

@[simp, grind .]
lemma provable_all_and_all_imply_all (φ ψ : Semisentenceᵢ L 1) :
    T ⊢ (∀¹ φ) ⋏ (∀¹ ψ) 🡒 ∀¹ (φ ⋏ ψ) := by
  apply provable_imply_of_derivable
  simp only [Rewriting.app_all, LogicalConnective.HomClass.map_and]
  apply Derivable.all_intro
  rw [LogicalConnective.HomClass.map_and]
  have h := Derivable.assumption (T := T) 0
    ((∀¹ (Rew.emb.q ▹ φ) : Propositionᵢ L) ⋏ (∀¹ (Rew.emb.q ▹ ψ)))
  rw [zero_add] at h
  exact h.and_left.all_free.and_intro h.and_right.all_free

/-- The instances of a universal closure at closed terms are provable. -/
@[grind .]
lemma provable_subst_of_provable_allClosure {k : ℕ} {φ : Semisentenceᵢ L k} (h : T ⊢ ∀¹* φ)
    (w : Fin k → ClosedSemiterm L 0) : T ⊢ φ ⇜ w := by
  rw [← derivable_zero_iff, Rewriting.emb_allClosure] at h
  rw [← derivable_zero_iff, Rewriting.emb_subst_eq_subst_emb]
  exact h.subst_of_allClosure _

end Theoryᵢ

end FirstOrder

end FFL
