module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Formula
public import Foundation.ProvabilityLogic.Formula

/-!
# Classical reading of intuitionistic modal formulas

`Aᶜ` reads an intuitionistic modal formula `A` as a classical one.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

namespace Formula

variable {α : Type*} {A B : Formula α}

/-- The classical reading `Aᶜ` of an intuitionistic modal formula `A`, with each connective read
classically. -/
def toClassical : Formula α → ProvabilityLogic.Formula α
  | #a       => #a
  | ⊥        => ⊥
  | .and A B => A.toClassical ⋏ B.toClassical
  | .or A B  => A.toClassical ⋎ B.toClassical
  | .imp A B => A.toClassical 🡒 B.toClassical
  | .box A   => □A.toClassical

@[inherit_doc]
scoped[FFL.IntuitionisticProvabilityLogic] postfix:max "ᶜ" => Formula.toClassical

@[simp, grind =]
lemma toClassical_atom {a : α} : (#a)ᶜ = (#a : ProvabilityLogic.Formula α) := rfl

@[simp, grind =]
lemma toClassical_bot : (⊥ : Formula α)ᶜ = ⊥ := rfl

@[simp, grind =]
lemma toClassical_top : (⊤ : Formula α)ᶜ = ⊤ := rfl

@[simp, grind =]
lemma toClassical_and : (A ⋏ B)ᶜ = Aᶜ ⋏ Bᶜ := rfl

@[simp, grind =]
lemma toClassical_or : (A ⋎ B)ᶜ = Aᶜ ⋎ Bᶜ := rfl

@[simp, grind =]
lemma toClassical_imp : (A 🡒 B)ᶜ = Aᶜ 🡒 Bᶜ := rfl

@[simp, grind =]
lemma toClassical_neg : (∼A)ᶜ = ∼Aᶜ := rfl

@[simp, grind =]
lemma toClassical_box : (□A)ᶜ = □Aᶜ := rfl

end Formula

end FFL.IntuitionisticProvabilityLogic

end
