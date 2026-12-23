module

public import AlphaCentauri.FirstOrder.LJ.Derivable
public import Foundation.Propositional.Entailment.Int

@[expose] public section
/-!
# Intuitionistic entailment of theories

The sentences provable in a theory over `LJ` form an intuitionistic entailment relation.
-/

namespace FFL

open FirstOrder LJ.Derivation

/-- An entailment relation on sentences that is closed under modus ponens and proves every
sentence derivable in `LJ` from the empty antecedent is intuitionistic. -/
lemma Entailment.Int.ofLJ {L : Language} {S : Type*} [Entailment S (Sentenceᵢ L)] (𝓢 : S)
    [Entailment.ModusPonens 𝓢]
    (of_lj : ∀ {σ : Sentenceᵢ L}, (0 ⊢ᴸᴶ¹ some (σ : Propositionᵢ L)) → 𝓢 ⊢ σ) :
    Entailment.Int 𝓢 where
  neg_equiv {σ} := of_lj <| by
    simp only [Axioms.NegEquiv, LogicalConnective.iff, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_bot,
      Semiformulaᵢ.neg_def]
    generalize (σ : Propositionᵢ L) = a
    have h : 0 ⊢ᴸᴶ¹ some ((a 🡒 ⊥) 🡒 (a 🡒 ⊥)) :=
      positiveImply ((eta (a 🡒 ⊥)).cast (by simp) rfl)
    exact positiveAnd h h
  verum := of_lj <| LJ.Derivation.verum.cast rfl (by simp)
  implyK {σ τ} := of_lj <| by
    simp only [Axioms.ImplyK, LogicalConnective.HomClass.map_imply]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h : 0 + ⦃a⦄ + ⦃b⦄ ⊢ᴸᴶ¹ some a :=
      ((eta a).weakening (φ := b)).cast (by simp)
    exact positiveImply (positiveImply h)
  implyS {σ τ χ} := of_lj <| by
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
  and₁ {σ τ} := of_lj <| by
    simp only [Axioms.AndElim₁, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h : 0 + ⦃a ⋏ b⦄ ⊢ᴸᴶ¹ some (a ⋏ b) := (eta (a ⋏ b)).cast (by simp) rfl
    exact positiveImply (andLeft h)
  and₂ {σ τ} := of_lj <| by
    simp only [Axioms.AndElim₂, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h : 0 + ⦃a ⋏ b⦄ ⊢ᴸᴶ¹ some (a ⋏ b) := (eta (a ⋏ b)).cast (by simp) rfl
    exact positiveImply (andRight h)
  and₃ {σ τ} := of_lj <| by
    simp only [Axioms.AndInst, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h₁ : 0 + ⦃a⦄ + ⦃b⦄ ⊢ᴸᴶ¹ some a := ((eta a).weakening (φ := b)).cast (by simp) rfl
    have h₂ : 0 + ⦃a⦄ + ⦃b⦄ ⊢ᴸᴶ¹ some b :=
      ((eta b).weakening (φ := a)).cast (by simp [add_comm]) rfl
    exact positiveImply (positiveImply (positiveAnd h₁ h₂))
  or₁ {σ τ} := of_lj <| by
    simp only [Axioms.OrInst₁, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_or]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h : 0 + ⦃a⦄ ⊢ᴸᴶ¹ some a := (eta a).cast (by simp) rfl
    exact positiveImply (positiveOrLeft h)
  or₂ {σ τ} := of_lj <| by
    simp only [Axioms.OrInst₂, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_or]
    generalize (σ : Propositionᵢ L) = a, (τ : Propositionᵢ L) = b
    have h : 0 + ⦃b⦄ ⊢ᴸᴶ¹ some b := (eta b).cast (by simp) rfl
    exact positiveImply (positiveOrRight h)
  or₃ {σ τ χ} := of_lj <| by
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
  efq {σ} := of_lj <| by
    simp only [Axioms.EFQ, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_bot]
    generalize (σ : Propositionᵢ L) = a
    have h : 0 + ⦃⊥⦄ ⊢ᴸᴶ¹ some a := LJ.Derivation.falsum.weakeningRight.cast (by simp) rfl
    exact positiveImply h

namespace FirstOrder.Theoryᵢ

variable {L : Language} {T : Theoryᵢ L}

instance : Entailment.ModusPonens T where
  mdp h₁ h₂ := by
    rw [provable_iff_derivable] at h₁ h₂ ⊢
    rw [LogicalConnective.HomClass.map_imply] at h₁
    exact h₁.mp h₂

instance : Entailment.Int T := .ofLJ T fun d ↦ ⟨⟨0, by simp, d⟩⟩

end FirstOrder.Theoryᵢ

end FFL
