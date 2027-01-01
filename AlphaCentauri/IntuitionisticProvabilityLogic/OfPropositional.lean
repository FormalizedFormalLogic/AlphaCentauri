module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Formula
public import Foundation.Propositional.Formula.Basic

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

end FFL.Propositional.Formula

end
