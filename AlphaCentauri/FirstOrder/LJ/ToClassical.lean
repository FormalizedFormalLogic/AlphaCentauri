module

public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.ToClassical
public import Foundation.FirstOrder.LJ.GoedelGentzen

@[expose] public section
/-!
# Negative translation of the classical reading

A formula `φ` whose implications have coherent antecedents derives in LJ the negative
translation of its classical reading.
-/

namespace FFL.FirstOrder

namespace LJ.Derivation

variable {L : Language} [L.DecidableEq]

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting

def andMap {φ₁ φ₂ ψ₁ ψ₂ : Propositionᵢ L} (d₁ : ⦃φ₁⦄ ⊢ᴸᴶ¹ ψ₁) (d₂ : ⦃φ₂⦄ ⊢ᴸᴶ¹ ψ₂) :
    ⦃φ₁ ⋏ φ₂⦄ ⊢ᴸᴶ¹ ψ₁ ⋏ ψ₂ :=
  positiveAnd (cutOne (andLeft (eta _)) d₁) (cutOne (andRight (eta _)) d₂)

def orMap {φ₁ φ₂ ψ₁ ψ₂ : Propositionᵢ L} (d₁ : ⦃φ₁⦄ ⊢ᴸᴶ¹ ψ₁) (d₂ : ⦃φ₂⦄ ⊢ᴸᴶ¹ ψ₂) :
    ⦃φ₁ ⋎ φ₂⦄ ⊢ᴸᴶ¹ ψ₁ ⋎ ψ₂ :=
  cast (negativeOr (Γ := 0) (φ := φ₁) (ψ := φ₂) (Ξ := ψ₁ ⋎ ψ₂)
    (cast (positiveOrLeft (ψ := ψ₂) d₁)) (cast (positiveOrRight (φ := ψ₁) d₂))) (by simp)

def allMap {φ ψ : Semipropositionᵢ L 1} (d : ⦃free φ⦄ ⊢ᴸᴶ¹ free ψ) : ⦃∀¹ φ⦄ ⊢ᴸᴶ¹ ∀¹ ψ :=
  positiveForall (Γ := ⦃∀¹ φ⦄) <|
    cast (negativeForall (Γ := 0) (Ξ := free ψ) (φ := shift φ) (t := &0) <|
      cast d (by simp) (by simp)) (by simp)

def exsMap {φ ψ : Semipropositionᵢ L 1} (d : ⦃free φ⦄ ⊢ᴸᴶ¹ free ψ) : ⦃∃¹ φ⦄ ⊢ᴸᴶ¹ ∃¹ ψ :=
  cast (negativeExists (Γ := 0) (Ξ := ∃¹ ψ) (φ := φ) <|
    cast (positiveExists (Γ := ⦃free φ⦄) (φ := shift ψ) (t := &0) <|
      cast d (by simp) (by simp))) (by simp)

/-- Contraposition inside a context. -/
def contraposeCtx {Γ : Sequent L} {φ ψ : Propositionᵢ L} (d : Γ + ⦃φ⦄ ⊢ᴸᴶ¹ ψ) :
    Γ + ⦃(∼ψ : Propositionᵢ L)⦄ ⊢ᴸᴶ¹ (∼φ : Propositionᵢ L) :=
  positiveNeg <| (d.negativeNeg.weakeningRight (φ := ⊥)).cast (by abel) rfl

def orToNeg {φ ψ : Propositionᵢ L} :
    ⦃φ ⋎ ψ⦄ ⊢ᴸᴶ¹ (∼(∼φ ⋏ ∼ψ) : Propositionᵢ L) :=
  cast (negativeOr (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := (∼(∼φ ⋏ ∼ψ) : Propositionᵢ L))
    (cast (cutOne (dni (eta φ)) (contrapose (andLeft (eta (∼φ ⋏ ∼ψ))))) (by simp) rfl)
    (cast (cutOne (dni (eta ψ)) (contrapose (andRight (eta (∼φ ⋏ ∼ψ))))) (by simp) rfl))
    (by simp) rfl

def exsToNeg {φ : Semipropositionᵢ L 1} :
    ⦃∃¹ φ⦄ ⊢ᴸᴶ¹ (∼(∀¹ ∼φ) : Propositionᵢ L) :=
  let d : ⦃free φ⦄ ⊢ᴸᴶ¹ (∼(∀¹ ∼shift φ) : Propositionᵢ L) :=
    cutOne (dni (eta (free φ))) <| contrapose <|
      cast (specialize (eta (∀¹ ∼shift φ)) &0) rfl (by simp [neg_def])
  cast (negativeExists (Γ := 0) (Ξ := (∼(∀¹ ∼φ) : Propositionᵢ L)) (φ := φ) <|
    cast d (by simp) (by simp [neg_def])) (by simp) rfl

/-- The intuitionistic reading of a classical proposition derives its negative translation. -/
def doubleNegationOfToIntuitionistic : (φ : Proposition L) → ⦃φⁱ⦄ ⊢ᴸᴶ¹ φᴺ
  | ⊤ => positiveImply ((eta ⊥).weakening (φ := ⊤)).cast
  | ⊥ => eta _
  | .rel r v => dni (eta _)
  | .nrel r v => eta _
  | φ ⋏ ψ => andMap (doubleNegationOfToIntuitionistic φ) (doubleNegationOfToIntuitionistic ψ)
  | φ ⋎ ψ =>
    cutOne (orMap (doubleNegationOfToIntuitionistic φ) (doubleNegationOfToIntuitionistic ψ)) orToNeg
  | ∀¹ φ =>
    allMap (φ := φⁱ) (ψ := φᴺ)
      ((doubleNegationOfToIntuitionistic (free φ)).cast (by simp) (by simp))
  | ∃¹ φ =>
    cutOne (exsMap (φ := φⁱ) (ψ := φᴺ)
      ((doubleNegationOfToIntuitionistic (free φ)).cast (by simp) (by simp))) exsToNeg
  termination_by φ => φ.complexity

def dnAnd {φ ψ : Propositionᵢ L} :
    ⦃∼∼φ ⋏ ∼∼ψ⦄ ⊢ᴸᴶ¹ (∼∼(φ ⋏ ψ) : Propositionᵢ L) :=
  let d₁ : ⦃φ⦄ + ⦃ψ⦄ ⊢ᴸᴶ¹ φ ⋏ ψ :=
    positiveAnd ((eta φ).weakening (φ := ψ)) (((eta ψ).weakening (φ := φ)).cast (by abel) rfl)
  let d₂ : ⦃(∼(φ ⋏ ψ) : Propositionᵢ L)⦄ + ⦃φ⦄ ⊢ᴸᴶ¹ (∼ψ : Propositionᵢ L) :=
    (contraposeCtx (Γ := ⦃φ⦄) (φ := ψ) (ψ := φ ⋏ ψ) d₁).cast (by abel) rfl
  let d₃ : ⦃(∼(φ ⋏ ψ) : Propositionᵢ L)⦄ + ⦃(∼∼ψ : Propositionᵢ L)⦄ ⊢ᴸᴶ¹
      (∼φ : Propositionᵢ L) :=
    contraposeCtx (Γ := ⦃(∼(φ ⋏ ψ) : Propositionᵢ L)⦄) (φ := φ) (ψ := ∼ψ) d₂
  let d₄ : ⦃(∼∼ψ : Propositionᵢ L)⦄ + ⦃(∼∼φ : Propositionᵢ L)⦄ ⊢ᴸᴶ¹
      (∼∼(φ ⋏ ψ) : Propositionᵢ L) :=
    contraposeCtx (Γ := ⦃(∼∼ψ : Propositionᵢ L)⦄) (φ := ∼(φ ⋏ ψ)) (ψ := ∼φ)
      (d₃.cast (by abel) rfl)
  cast (negativeAnd (Γ := 0) (φ := ∼∼φ) (ψ := ∼∼ψ) (d₄.cast (by simp; abel) rfl)) (by simp) rfl

def dnImp {φ ψ : Propositionᵢ L} :
    ⦃∼∼φ ⋏ ∼ψ⦄ ⊢ᴸᴶ¹ (∼(φ 🡒 ψ) : Propositionᵢ L) :=
  let d₁ : ⦃φ 🡒 ψ⦄ + ⦃φ⦄ ⊢ᴸᴶ¹ ψ :=
    (negativeImply (Γ := ⦃φ⦄) (Δ := 0) (Ξ := ψ) (φ := φ) (ψ := ψ) (eta φ)
      ((eta ψ).cast (by simp) rfl)).cast
      (by abel) rfl
  let d₂ : ⦃φ 🡒 ψ⦄ + ⦃(∼ψ : Propositionᵢ L)⦄ ⊢ᴸᴶ¹ (∼φ : Propositionᵢ L) :=
    contraposeCtx (Γ := ⦃φ 🡒 ψ⦄) (φ := φ) (ψ := ψ) d₁
  let d₃ : ⦃(∼ψ : Propositionᵢ L)⦄ + ⦃(∼∼φ : Propositionᵢ L)⦄ ⊢ᴸᴶ¹
      (∼(φ 🡒 ψ) : Propositionᵢ L) :=
    contraposeCtx (Γ := ⦃(∼ψ : Propositionᵢ L)⦄) (φ := φ 🡒 ψ) (ψ := ∼φ)
      (d₂.cast (by abel) rfl)
  cast (negativeAnd (Γ := 0) (φ := ∼∼φ) (ψ := ∼ψ) (d₃.cast (by simp; abel) rfl)) (by simp) rfl

/-- A coherent formula is implied, under double negation, by the negative translation of its
classical reading. -/
def ofCoherent : (φ : Propositionᵢ L) → φ.IsCoherent →
    ⦃(φᶜ)ᴺ⦄ ⊢ᴸᴶ¹ (∼∼φ : Propositionᵢ L)
  | ⊥, _ => falsum.weakeningRight
  | .rel r v, _ => eta _
  | φ 🡒 ψ, h => by
    obtain ⟨rfl, rfl⟩ := IsCoherent.eq_verum_of_imp h
    exact dni <| (verum.weakening (φ := ((⊥ 🡒 ⊥ : Propositionᵢ L)ᶜ)ᴺ)).cast
      (by simp) rfl
  | φ ⋏ ψ, h => cutOne (andMap (ofCoherent φ (by simp_all)) (ofCoherent ψ (by simp_all))) dnAnd
  | φ ⋎ ψ, h =>
    have hφ : φ.IsCoherent := by simp_all
    have hψ : ψ.IsCoherent := by simp_all
    let e : ⦃(∼(φ ⋎ ψ) : Propositionᵢ L)⦄ ⊢ᴸᴶ¹ ∼(φᶜ)ᴺ ⋏ ∼(ψᶜ)ᴺ :=
      positiveAnd
        (cutOne (cutOne (contrapose (positiveOrLeft (ψ := ψ) (eta φ))) (dni (eta _)))
          (contrapose (ofCoherent φ hφ)))
        (cutOne (cutOne (contrapose (positiveOrRight (φ := φ) (eta ψ))) (dni (eta _)))
          (contrapose (ofCoherent ψ hψ)))
    cast (contrapose e) (by simp)
  | ∃¹ φ, h =>
    have hφ : (free φ).IsCoherent := by simp_all
    let e₁ : ⦃(∼(∃¹ shift φ) : Propositionᵢ L)⦄ ⊢ᴸᴶ¹ (∼free φ : Propositionᵢ L) :=
      contrapose <| cast (positiveExists (Γ := ⦃free φ⦄) (φ := shift φ) (t := &0) <|
        cast (eta (free φ)) rfl (by simp)) rfl rfl
    let e₂ : ⦃(∼free φ : Propositionᵢ L)⦄ ⊢ᴸᴶ¹ (∼((free φ)ᶜ)ᴺ : Propositionᵢ L) :=
      cutOne (dni (eta _)) (contrapose (ofCoherent (free φ) hφ))
    let e : ⦃(∼(∃¹ φ) : Propositionᵢ L)⦄ ⊢ᴸᴶ¹ ∀¹ ∼(φᶜ)ᴺ :=
      positiveForall <| cast (cutOne e₁ e₂) (by simp [neg_def]) (by simp [neg_def])
    cast (contrapose e) (by simp [neg_def])
  | ∀¹ _, h => False.elim (IsCoherent.not_all h)
  termination_by φ => φ.complexity

/-- A formula whose implications have coherent antecedents derives the negative translation of its
classical reading. -/
def ofHasCoherentAntecedents : (φ : Propositionᵢ L) → φ.HasCoherentAntecedents →
    ⦃φ⦄ ⊢ᴸᴶ¹ (φᶜ)ᴺ
  | ⊥, _ => cast (eta ⊥) rfl (by simp)
  | .rel r v, _ => cast (dni (eta _)) rfl (by simp)
  | φ ⋏ ψ, h =>
    cast (andMap (ofHasCoherentAntecedents φ (by simp_all))
      (ofHasCoherentAntecedents ψ (by simp_all))) rfl (by simp)
  | φ ⋎ ψ, h =>
    cast (cutOne (orMap (ofHasCoherentAntecedents φ (by simp_all))
      (ofHasCoherentAntecedents ψ (by simp_all))) orToNeg) rfl (by simp)
  | φ 🡒 ψ, h =>
    have hφ : φ.IsCoherent := by simp_all
    have hψ : ψ.HasCoherentAntecedents := by simp_all
    let χ : Propositionᵢ L := ∼(∼φᶜ)ᴺ ⋏ ∼(ψᶜ)ᴺ
    let k₁ : ⦃χ⦄ ⊢ᴸᴶ¹ (∼∼φ : Propositionᵢ L) :=
      cutOne (cutOne (andLeft (eta χ)) (negDoubleNegation' φᶜ).1) (ofCoherent φ hφ)
    let k₂ : ⦃χ⦄ ⊢ᴸᴶ¹ (∼ψ : Propositionᵢ L) :=
      cutOne (andRight (eta χ)) (contrapose (ofHasCoherentAntecedents ψ hψ))
    let k : ⦃χ⦄ ⊢ᴸᴶ¹ (∼(φ 🡒 ψ) : Propositionᵢ L) := cutOne (positiveAnd k₁ k₂) dnImp
    cast (cutOne (dni (eta (φ 🡒 ψ))) (contrapose k)) rfl
      (by simp [χ, Semiformula.doubleNegation_imply])
  | ∀¹ φ, h =>
    cast (allMap (ψ := (φᶜ)ᴺ)
      (cast (ofHasCoherentAntecedents (free φ) (by simp_all)) rfl (by simp))) rfl (by simp)
  | ∃¹ φ, h =>
    cast (cutOne (exsMap (ψ := (φᶜ)ᴺ)
      (cast (ofHasCoherentAntecedents (free φ) (by simp_all)) rfl (by simp)))
      (exsToNeg (φ := (φᶜ)ᴺ))) rfl (by simp)
  termination_by φ => φ.complexity

end LJ.Derivation

end FFL.FirstOrder
