module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Logic
public import Foundation.Propositional.Logic.Basic

/-!
# Propositional formulas as intuitionistic modal formulas
-/

@[expose] public section

namespace FFL.Propositional.Formula

variable {α : Type*} {A B : Formula α}

/-- A propositional formula as a modal formula without `□`. -/
def toModal : Formula α → IntuitionisticProvabilityLogic.Formula α
  | #a    => #a
  | ⊥     => ⊥
  | A ⋏ B => A.toModal ⋏ B.toModal
  | A ⋎ B => A.toModal ⋎ B.toModal
  | A 🡒 B => A.toModal 🡒 B.toModal

@[simp, grind =]
lemma toModal_atom {a : α} :
    (#a : Formula α).toModal = (#a : IntuitionisticProvabilityLogic.Formula α) := rfl

@[simp, grind =] lemma toModal_bot : (⊥ : Formula α).toModal = ⊥ := rfl

@[simp, grind =] lemma toModal_top : (⊤ : Formula α).toModal = ⊤ := rfl

@[simp, grind =] lemma toModal_and : (A ⋏ B).toModal = A.toModal ⋏ B.toModal := rfl

@[simp, grind =] lemma toModal_or : (A ⋎ B).toModal = A.toModal ⋎ B.toModal := rfl

@[simp, grind =] lemma toModal_imp : (A 🡒 B).toModal = A.toModal 🡒 B.toModal := rfl

@[simp, grind =] lemma toModal_neg : (∼A).toModal = ∼A.toModal := rfl

@[simp, grind =]
lemma toModal_conj₂ : ∀ Γ : List (Formula α), (⋀Γ).toModal = ⋀(Γ.map toModal)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A.toModal ⋏ ·) <| toModal_conj₂ (B :: Γ)

@[simp, grind =]
lemma toModal_disj₂ : ∀ Γ : List (Formula α), (⋁Γ).toModal = ⋁(Γ.map toModal)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A.toModal ⋎ ·) <| toModal_disj₂ (B :: Γ)

end FFL.Propositional.Formula

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

/-- Every substitution of modal formulas into a theorem of `𝐈𝐧𝐭` is a theorem of every normal
logic. -/
@[grind ←]
lemma Logic.normalOf.provable_toModal_subst {α β : Type*} {𝔸 : Set (Formula β)}
    {A : Propositional.Formula α} (h : (𝐈𝐧𝐭 : Propositional.Logic α) ⊢ A) (s : Substitution α β) :
    normalOf 𝔸 ⊢ A.toModal⟦s⟧ := by
  induction (h : Propositional.Logic.MinimalOf _ A) with
  | axm h =>
    obtain ⟨B, rfl⟩ := h
    exact efq
  | mdp _ _ ih₁ ih₂ => exact mdp ih₁ ih₂
  | verum => exact verum
  | implyK => exact implyK
  | implyS => exact implyS
  | andElimL => exact andElimL
  | andElimR => exact andElimR
  | andIntro => exact andIntro
  | orIntroL => exact orIntroL
  | orIntroR => exact orIntroR
  | orElim => exact orElim

end FFL.IntuitionisticProvabilityLogic

end
