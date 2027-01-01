module

public import AlphaCentauri.FirstOrder.LJ.Theory
public import AlphaCentauri.FirstOrder.LJ.ToClassical
public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Friedman
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Friedman's translation of `LJ` derivations
-/

namespace FFL.FirstOrder

variable {L : Language}

namespace LJ.Derivation

open Rewriting LawfulSyntacticRewriting Semiformulaᵢ

/-- `A` derives the Friedman translation `φ^A` of every proposition `φ`. -/
def friedmanTranslationIntro (A : Propositionᵢ L) : (φ : Propositionᵢ L) → ⦃A⦄ ⊢ᴸᴶ¹ φ^[A]
  | .rel R v => positiveOrRight (eta A)
  | ⊥ => eta A
  | φ ⋏ ψ => positiveAnd (friedmanTranslationIntro A φ) (friedmanTranslationIntro A ψ)
  | φ ⋎ ψ => positiveOrLeft (friedmanTranslationIntro A φ)
  | φ 🡒 ψ => positiveImply (friedmanTranslationIntro A ψ).weakening
  | ∀¹ φ => positiveForall <|
      (friedmanTranslationIntro (shift A) (free φ)).cast (by simp [Rewriting.shifts])
        (by simp [Semiformulaᵢ.free_friedmanTranslation])
  | ∃¹ φ => positiveExists (t := &0) <|
      (friedmanTranslationIntro A (φ/[&0])).cast (by simp)
        (by simp [Semiformulaᵢ.subst_friedmanTranslation])
  termination_by φ => φ.complexity


/-- `(φ ⋎ A) ⋏ (ψ ⋎ A)` derives `(φ ⋏ ψ) ⋎ A`. -/
def andOrDistrib (φ ψ A : Propositionᵢ L) : ⦃(φ ⋎ A) ⋏ (ψ ⋎ A)⦄ ⊢ᴸᴶ¹ (φ ⋏ ψ) ⋎ A :=
  have e₁ : ⦃φ⦄ + ⦃ψ⦄ ⊢ᴸᴶ¹ (φ ⋏ ψ) ⋎ A :=
    positiveOrLeft (positiveAnd ((eta φ).weakening (φ := ψ)).cast
      ((eta ψ).weakening (φ := φ)).cast)
  have e₂ : ⦃φ⦄ + ⦃A⦄ ⊢ᴸᴶ¹ (φ ⋏ ψ) ⋎ A := positiveOrRight ((eta A).weakening (φ := φ)).cast
  have d₁ : ⦃φ⦄ + ⦃ψ ⋎ A⦄ ⊢ᴸᴶ¹ (φ ⋏ ψ) ⋎ A := negativeOr (Γ := ⦃φ⦄) e₁ e₂
  have d₂ : ⦃ψ ⋎ A⦄ + ⦃A⦄ ⊢ᴸᴶ¹ (φ ⋏ ψ) ⋎ A :=
    positiveOrRight ((eta A).weakening (φ := ψ ⋎ A)).cast
  (negativeAnd (Γ := 0) (φ := φ ⋎ A) (ψ := ψ ⋎ A)
    ((negativeOr (Γ := ⦃ψ ⋎ A⦄) (φ := φ) (ψ := A) (d₁.cast (by abel) rfl)
      (d₂.cast (by abel) rfl)).cast (by simp; abel) rfl)).cast (by simp) rfl

/-- `(φ ⋎ A) ⋎ (ψ ⋎ A)` derives `(φ ⋎ ψ) ⋎ A`. -/
def orOrCollapse (φ ψ A : Propositionᵢ L) : ⦃(φ ⋎ A) ⋎ (ψ ⋎ A)⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A :=
  have a₁ : ⦃φ⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A := positiveOrLeft (positiveOrLeft (eta φ))
  have a₂ : ⦃ψ⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A := positiveOrLeft (positiveOrRight (eta ψ))
  have a₃ : ⦃A⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A := positiveOrRight (eta A)
  have d₁ : ⦃φ ⋎ A⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A :=
    (negativeOr (Γ := 0) (φ := φ) (ψ := A) (a₁.cast (by simp)) (a₃.cast (by simp))).cast
      (by simp) rfl
  have d₂ : ⦃ψ ⋎ A⦄ ⊢ᴸᴶ¹ (φ ⋎ ψ) ⋎ A :=
    (negativeOr (Γ := 0) (φ := ψ) (ψ := A) (a₂.cast (by simp)) (a₃.cast (by simp))).cast
      (by simp) rfl
  (negativeOr (Γ := 0) (φ := φ ⋎ A) (ψ := ψ ⋎ A) (d₁.cast (by simp)) (d₂.cast (by simp))).cast
    (by simp) rfl

/-- `∃ y, (φ y ⋎ A)` derives `(∃ y, φ y) ⋎ A`. -/
def exsOr (φ : Semipropositionᵢ L 1) (A : Propositionᵢ L) :
    ⦃∃¹ (φ ⋎ Rew.bShift ▹ A)⦄ ⊢ᴸᴶ¹ (∃¹ φ) ⋎ A :=
  have e₁ : ⦃free φ⦄ ⊢ᴸᴶ¹ (∃¹ shift φ) ⋎ shift A :=
    positiveOrLeft (positiveExists (t := &0) (φ := shift φ) ((eta (free φ)).cast (by simp)))
  have e₂ : ⦃shift A⦄ ⊢ᴸᴶ¹ (∃¹ shift φ) ⋎ shift A := positiveOrRight (eta (shift A))
  have e : ⦃free (φ ⋎ Rew.bShift ▹ A)⦄ ⊢ᴸᴶ¹ (∃¹ shift φ) ⋎ shift A :=
    (negativeOr (Γ := 0) (φ := free φ) (ψ := shift A) (e₁.cast (by simp)) (e₂.cast (by simp))).cast
      (by simp [Rewriting.free]) rfl
  (negativeExists (Γ := 0) (Ξ := some ((∃¹ φ) ⋎ A)) (φ := φ ⋎ Rew.bShift ▹ A)
    (e.cast (by simp) (by simp [LJ.Head.shift]))).cast (by simp) rfl

/-- The Friedman translation of a coherent proposition derives its disjunction with `A`. -/
def friedmanTranslationOfCoherent (A : Propositionᵢ L) : (φ : Propositionᵢ L) → φ.IsCoherent →
    ⦃φ^[A]⦄ ⊢ᴸᴶ¹ φ ⋎ A
  | ⊥, _ => positiveOrRight (eta A)
  | .rel R v, _ => eta _
  | φ 🡒 ψ, h => by
    obtain ⟨rfl, rfl⟩ := IsCoherent.eq_verum_of_imp h
    exact positiveOrLeft ((verum.weakening (φ := A 🡒 A)).cast (by simp) rfl)
  | φ ⋏ ψ, h =>
    cutOne (andMap (friedmanTranslationOfCoherent A φ (by simp_all))
      (friedmanTranslationOfCoherent A ψ (by simp_all)))
      (andOrDistrib φ ψ A)
  | φ ⋎ ψ, h =>
    cutOne (orMap (friedmanTranslationOfCoherent A φ (by simp_all))
      (friedmanTranslationOfCoherent A ψ (by simp_all)))
      (orOrCollapse φ ψ A)
  | ∃¹ φ, h =>
    cutOne (exsMap (φ := φ^[Rew.bShift ▹ A]) (ψ := φ ⋎ Rew.bShift ▹ A)
      ((friedmanTranslationOfCoherent (shift A) (free φ) (by simp_all)).cast
        (by simp [Semiformulaᵢ.free_friedmanTranslation]) (by simp)))
      (exsOr φ A)
  | ∀¹ _, h => False.elim (IsCoherent.not_all h)
  termination_by φ => φ.complexity

/-- A proposition whose implications have coherent antecedents derives its Friedman
translation. -/
def friedmanTranslationOfHasCoherentAntecedents (A : Propositionᵢ L) : (φ : Propositionᵢ L) →
    φ.HasCoherentAntecedents → ⦃φ⦄ ⊢ᴸᴶ¹ φ^[A]
  | ⊥, _ => falsum.weakeningRight
  | .rel R v, _ => positiveOrLeft (eta _)
  | φ ⋏ ψ, h =>
    andMap (friedmanTranslationOfHasCoherentAntecedents A φ (by simp_all))
      (friedmanTranslationOfHasCoherentAntecedents A ψ (by simp_all))
  | φ ⋎ ψ, h =>
    orMap (friedmanTranslationOfHasCoherentAntecedents A φ (by simp_all))
      (friedmanTranslationOfHasCoherentAntecedents A ψ (by simp_all))
  | φ 🡒 ψ, h =>
    have hφ : φ.IsCoherent := by simp_all
    have hψ : ψ.HasCoherentAntecedents := by simp_all
    have d₁ : ⦃φ 🡒 ψ⦄ + ⦃φ⦄ ⊢ᴸᴶ¹ ψ^[A] :=
      (negativeImply (Γ := ⦃φ⦄) (Δ := 0) (Ξ := some (ψ^[A])) (φ := φ) (ψ := ψ) (eta φ)
        ((friedmanTranslationOfHasCoherentAntecedents A ψ hψ).cast (by simp))).cast
    have d₂ : ⦃φ 🡒 ψ⦄ + ⦃A⦄ ⊢ᴸᴶ¹ ψ^[A] :=
      ((friedmanTranslationIntro A ψ).weakening (φ := φ 🡒 ψ)).cast
    positiveImply <|
      (cut (Γ := ⦃φ^[A]⦄) (Δ := ⦃φ 🡒 ψ⦄) (φ := φ ⋎ A) (Ξ := some (ψ^[A]))
        (friedmanTranslationOfCoherent A φ hφ)
        (negativeOr (Γ := ⦃φ 🡒 ψ⦄) (φ := φ) (ψ := A) d₁ d₂)).cast
  | ∀¹ φ, h =>
    allMap (φ := φ) (ψ := φ^[Rew.bShift ▹ A])
      ((friedmanTranslationOfHasCoherentAntecedents (shift A) (free φ) (by simp_all)).cast
        (by simp) (by simp [Semiformulaᵢ.free_friedmanTranslation]))
  | ∃¹ φ, h =>
    exsMap (φ := φ) (ψ := φ^[Rew.bShift ▹ A])
      ((friedmanTranslationOfHasCoherentAntecedents (shift A) (free φ) (by simp_all)).cast
        (by simp) (by simp [Semiformulaᵢ.free_friedmanTranslation]))
  termination_by φ => φ.complexity

/-- `φ ⋎ ψ` derives `((φ 🡒 A) ⋏ (ψ 🡒 A)) 🡒 A`. -/
def orImp (φ ψ A : Propositionᵢ L) : ⦃φ ⋎ ψ⦄ ⊢ᴸᴶ¹ ((φ 🡒 A) ⋏ (ψ 🡒 A)) 🡒 A :=
  have d₁ : ⦃φ 🡒 A, ψ 🡒 A⦄ + ⦃φ⦄ ⊢ᴸᴶ¹ A :=
    ((negativeImply (Γ := ⦃φ⦄) (Δ := 0) (Ξ := some A) (φ := φ) (ψ := A) (eta φ)
      ((eta A).cast (by simp))).weakening (φ := ψ 🡒 A)).cast
      (by simp; abel)
  have d₂ : ⦃φ 🡒 A, ψ 🡒 A⦄ + ⦃ψ⦄ ⊢ᴸᴶ¹ A :=
    ((negativeImply (Γ := ⦃ψ⦄) (Δ := 0) (Ξ := some A) (φ := ψ) (ψ := A) (eta ψ)
      ((eta A).cast (by simp))).weakening (φ := φ 🡒 A)).cast
      (by simp; abel)
  positiveImply <|
    (negativeAnd (Γ := ⦃φ ⋎ ψ⦄) (Ξ := some A) (φ := φ 🡒 A) (ψ := ψ 🡒 A)
      ((negativeOr (Γ := ⦃φ 🡒 A, ψ 🡒 A⦄) d₁ d₂).cast (by abel))).cast

/-- `∃ x, φ x` derives `(∀ x, φ x 🡒 A) 🡒 A`. -/
def exsImp (φ : Semipropositionᵢ L 1) (A : Propositionᵢ L) :
    ⦃∃¹ φ⦄ ⊢ᴸᴶ¹ (∀¹ (φ 🡒 Rew.bShift ▹ A)) 🡒 A :=
  have d : ⦃free φ 🡒 shift A⦄ + ⦃free φ⦄ ⊢ᴸᴶ¹ shift A :=
    (negativeImply (Γ := ⦃free φ⦄) (Δ := 0) (Ξ := some (shift A)) (φ := free φ) (ψ := shift A)
      (eta (free φ)) ((eta (shift A)).cast (by simp))).cast
  have e : ⦃∀¹ shift (φ 🡒 Rew.bShift ▹ A)⦄ + ⦃free φ⦄ ⊢ᴸᴶ¹ shift A :=
    cut (Γ := ⦃∀¹ shift (φ 🡒 Rew.bShift ▹ A)⦄) (Δ := ⦃free φ⦄) (φ := free φ 🡒 shift A)
      (Ξ := some (shift A))
      ((specialize (eta (∀¹ shift (φ 🡒 Rew.bShift ▹ A))) &0).cast rfl
        (by simp [Semiformulaᵢ.free_bShift]))
      (d.cast (by abel))
  positiveImply <|
    (negativeExists (Γ := ⦃∀¹ (φ 🡒 Rew.bShift ▹ A)⦄) (Ξ := some A) (φ := φ)
      (e.cast (by simp [Rewriting.shifts]) (by simp))).cast (by abel)

/-- The intuitionistic reading of a classical proposition derives the Friedman translation of its
negative translation. -/
def friedmanOfToIntuitionistic : (φ : Proposition L) → (A : Propositionᵢ L) → ⦃φⁱ⦄ ⊢ᴸᴶ¹ φᴺ^[A]
  | ⊤, A =>
    (positiveImply (Γ := ⦃⊤⦄) (φ := A) (ψ := A) ((eta A).weakening (φ := ⊤)).cast).cast rfl rfl
  | ⊥, A => falsum.weakeningRight
  | .rel r v, A =>
    positiveImply <|
      (negativeImply (Γ := ⦃.rel r v⦄) (Δ := 0) (Ξ := some A) (φ := .rel r v ⋎ A) (ψ := A)
        (positiveOrLeft (eta _)) ((eta A).cast (by simp))).cast (by simp [Semiformulaᵢ.neg_def])
  | .nrel r v, A =>
    have d₁ : ⦃∼(.rel r v : Propositionᵢ L)⦄ + ⦃.rel r v⦄ ⊢ᴸᴶ¹ A :=
      (negativeImply (Γ := ⦃.rel r v⦄) (Δ := 0) (Ξ := some A) (φ := .rel r v) (ψ := ⊥)
        (eta _) ((falsum.weakeningRight (φ := A)).cast (by simp))).cast
        (by simp [Semiformulaᵢ.neg_def, add_comm])
    have d₂ : ⦃∼(.rel r v : Propositionᵢ L)⦄ + ⦃A⦄ ⊢ᴸᴶ¹ A :=
      ((eta A).weakening (φ := ∼(.rel r v))).cast
    (positiveImply (Γ := ⦃∼(.rel r v)⦄) (negativeOr (Γ := ⦃∼(.rel r v)⦄) d₁ d₂)).cast
      (by simp) (by simp [Semiformulaᵢ.neg_def])
  | φ ⋏ ψ, A => andMap (friedmanOfToIntuitionistic φ A) (friedmanOfToIntuitionistic ψ A)
  | φ ⋎ ψ, A =>
    cutOne (orMap (friedmanOfToIntuitionistic φ A) (friedmanOfToIntuitionistic ψ A))
      (orImp (φᴺ^[A]) (ψᴺ^[A]) A)
  | ∀¹ φ, A =>
    allMap (φ := φⁱ) (ψ := φᴺ^[Rew.bShift ▹ A])
      ((friedmanOfToIntuitionistic (free φ) (shift A)).cast
        (by simp) (by simp [Semiformulaᵢ.free_friedmanTranslation]))
  | ∃¹ φ, A =>
    cutOne
      (exsMap (φ := φⁱ) (ψ := φᴺ^[Rew.bShift ▹ A])
        ((friedmanOfToIntuitionistic (free φ) (shift A)).cast
          (by simp) (by simp [Semiformulaᵢ.free_friedmanTranslation])))
      (exsImp (φᴺ^[Rew.bShift ▹ A]) A)
  termination_by φ _ => φ.complexity

/-- The Friedman translation of a derivation, where an empty succedent becomes `A`.

- [Fri78]
- [TvD88] -/
def friedmanTranslation {Γ : LJ.Sequent L} {Ξ : LJ.Head L} :
    Γ ⊢ᴸᴶ¹ Ξ → ∀ A : Propositionᵢ L, Γ.map (·^[A]) ⊢ᴸᴶ¹ some (Ξ.elim A (·^[A]))
  | identity R v, A => (eta (.rel R v ⋎ A)).cast (by simp)
  | cut (φ := φ) (Γ := Γ) (Δ := Δ) (Ξ := Ξ) dφ d, A =>
    (cut (φ := φ^[A]) (Γ := Γ.map (·^[A])) (Δ := Δ.map (·^[A]))
      (Ξ := some (Ξ.elim A (·^[A]))) (dφ.friedmanTranslation A)
      ((d.friedmanTranslation A).cast (by simp))).cast
      (by simp)
  | contraction (Γ := Γ) (φ := φ) d, A =>
    (contraction (Γ := Γ.map (·^[A])) (φ := φ^[A])
      ((d.friedmanTranslation A).cast (by simp) rfl)).cast (by simp) rfl
  | weakening (Γ := Γ) (φ := φ) d, A =>
    (weakening (Γ := Γ.map (·^[A])) (φ := φ^[A]) (d.friedmanTranslation A)).cast (by simp) rfl
  | weakeningRight (φ := φ) d, A =>
    cutOne (φ := A) (Ξ := some (φ^[A])) (d.friedmanTranslation A) (friedmanTranslationIntro A φ)
  | verum, A =>
    (positiveImply (Γ := 0) (φ := A) (ψ := A) ((eta A).cast (by simp))).cast (by simp) rfl
  | falsum, A => (eta A).cast (by simp)
  | positiveImply (Γ := Γ) (φ := φ) (ψ := ψ) d, A =>
    (positiveImply (Γ := Γ.map (·^[A])) (φ := φ^[A]) (ψ := ψ^[A])
      ((d.friedmanTranslation A).cast (by simp))).cast (by simp)
  | negativeImply (Γ := Γ) (Δ := Δ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ, A =>
    (negativeImply (Γ := Γ.map (·^[A])) (Δ := Δ.map (·^[A]))
      (Ξ := some (Ξ.elim A (·^[A]))) (φ := φ^[A]) (ψ := ψ^[A])
      (dφ.friedmanTranslation A) ((dψ.friedmanTranslation A).cast (by simp))).cast (by simp)
  | positiveAnd dφ dψ, A => positiveAnd (dφ.friedmanTranslation A) (dψ.friedmanTranslation A)
  | negativeAnd (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) d, A =>
    (negativeAnd (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[A]) (ψ := ψ^[A]) ((d.friedmanTranslation A).cast (by simp))).cast (by simp)
  | positiveOrLeft d, A => positiveOrLeft (d.friedmanTranslation A)
  | positiveOrRight d, A => positiveOrRight (d.friedmanTranslation A)
  | negativeOr (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ, A =>
    (negativeOr (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[A]) (ψ := ψ^[A])
      ((dφ.friedmanTranslation A).cast (by simp))
      ((dψ.friedmanTranslation A).cast (by simp))).cast (by simp)
  | positiveForall (Γ := Γ) (φ := φ) d, A =>
    (positiveForall (Γ := Γ.map (·^[A])) (φ := φ^[Rew.bShift ▹ A])
      ((d.friedmanTranslation (shift A)).cast
        (by simp [Rewriting.shifts, Multiset.map_map,
          Semiformulaᵢ.shift_friedmanTranslation])
        (by simp [Semiformulaᵢ.free_friedmanTranslation]))).cast
  | negativeForall (Γ := Γ) (Ξ := Ξ) (φ := φ) (t := t) d, A =>
    (negativeForall (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[Rew.bShift ▹ A]) (t := t)
      ((d.friedmanTranslation A).cast
        (by simp [Semiformulaᵢ.subst_friedmanTranslation]))).cast (by simp)
  | positiveExists (Γ := Γ) (φ := φ) (t := t) d, A =>
    (positiveExists (Γ := Γ.map (·^[A])) (φ := φ^[Rew.bShift ▹ A]) (t := t)
      ((d.friedmanTranslation A).cast (by simp)
        (by simp [Semiformulaᵢ.subst_friedmanTranslation]))).cast
      (by simp)
  | negativeExists (Γ := Γ) (Ξ := Ξ) (φ := φ) d, A =>
    (negativeExists (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[Rew.bShift ▹ A])
      ((d.friedmanTranslation (shift A)).cast
        (by simp [Rewriting.shifts, Multiset.map_map,
          Semiformulaᵢ.shift_friedmanTranslation, Semiformulaᵢ.free_friedmanTranslation])
        (by cases Ξ <;> simp [Head.shift, Semiformulaᵢ.shift_friedmanTranslation]))).cast (by simp)

end LJ.Derivation

namespace Theoryᵢ.Derivable

open Rewriting LawfulSyntacticRewriting Semiformulaᵢ

variable {T : Theoryᵢ L} {Γ : LJ.Sequent L} {Ξ : LJ.Head L}

/-- If the Friedman translation of every axiom of `T` is derivable from `T`, then the Friedman
translation of a derivable sequent is derivable, where an empty succedent becomes `A`. -/
lemma friedmanTranslation
    (hT : ∀ (A : Propositionᵢ L), ∀ σ ∈ T, 0 ⊢ᴵ[T] some ((σ : Propositionᵢ L)^[A]))
    (h : Γ ⊢ᴵ[T] Ξ) (A : Propositionᵢ L) : Γ.map (·^[A]) ⊢ᴵ[T] some (Ξ.elim A (·^[A])) := by
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := h
  apply cut_derivable (Δ := (Δ.map Rewriting.emb).map (·^[A]))
  · intro ψ hψ
    rw [Multiset.map_map] at hψ
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.mp hψ
    exact hT A σ (hΔ σ hσ)
  · exact of_lj <| (d.friedmanTranslation A).cast (by rw [Multiset.map_add])

/-- The Friedman translation of a universal closure is derivable if the Friedman translations of all
its instances are. -/
lemma friedmanTranslation_allClosure {k : ℕ} {χ : Semipropositionᵢ L k}
    (h : ∀ (w : Fin k → SyntacticTerm L) (f : ℕ → SyntacticTerm L) (A : Propositionᵢ L),
      0 ⊢ᴵ[T] some ((Rew.bind w f ▹ χ)^[A])) (A : Propositionᵢ L) :
    0 ⊢ᴵ[T] some ((∀¹* χ)^[A]) := by
  induction k with
  | zero =>
    have e : Rew.bind ![] (&·) = (Rew.id : Rew L ℕ 0 ℕ 0) := by
      ext x
      · exact x.elim0
      · simp
    simpa [e] using h ![] (&·) A
  | succ k ih =>
    apply ih (χ := ∀¹ χ)
    intro w f A
    rw [Rewriting.app_all, friedmanTranslation_all]
    apply all_intro
    have e : (Rew.free.comp (Rew.bind w f).q : Rew L ℕ (k + 1) ℕ 0) =
        Rew.bind (&0 :> fun i ↦ Rew.shift (w i)) fun x ↦ Rew.shift (f x) := by
      ext x
      · cases x using Fin.cases <;> simp [Rew.comp_app]
      · simp [Rew.comp_app]
    rw [free_friedmanTranslation, ← TransitiveRewriting.comp_app, e]
    exact h _ _ _

end Theoryᵢ.Derivable

end FFL.FirstOrder
