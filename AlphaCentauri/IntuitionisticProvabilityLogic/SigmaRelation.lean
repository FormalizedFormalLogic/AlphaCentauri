module

public import AlphaCentauri.IntuitionisticProvabilityLogic.ToPropositional
public import AlphaCentauri.IntuitionisticProvabilityLogic.iK4.Basic
public import AlphaCentauri.Propositional.SigmaRelation

/-!
# The least σ-relation on modal formulas

The bracket operation and the relation `▶` on intuitionistic modal formulas.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

namespace Formula

variable {α : Type*} {A B E E₁ E₂ : Formula α} {a : α}
  {C D : Propositional.Formula (α ⊕ Formula α)}

/-- `B.bracket E`, written `[B]E` in the literature, replaces each implication `C` of `E` which is
inside neither a box nor another implication by `B 🡒 C`.

- [AM18]
-/
def bracket (B : Formula α) : Formula α → Formula α
  | #a         => #a
  | ⊥          => ⊥
  | .and E₁ E₂ => B.bracket E₁ ⋏ B.bracket E₂
  | .or E₁ E₂  => B.bracket E₁ ⋎ B.bracket E₂
  | .imp E₁ E₂ => B 🡒 (E₁ 🡒 E₂)
  | .box E     => □E

@[simp, grind =] lemma bracket_atom : B.bracket (atom a) = atom a := rfl
@[simp, grind =] lemma bracket_bot : B.bracket ⊥ = ⊥ := rfl
@[simp, grind =] lemma bracket_and : B.bracket (E₁ ⋏ E₂) = B.bracket E₁ ⋏ B.bracket E₂ := rfl
@[simp, grind =] lemma bracket_or : B.bracket (E₁ ⋎ E₂) = B.bracket E₁ ⋎ B.bracket E₂ := rfl
@[simp, grind =] lemma bracket_imp : B.bracket (E₁ 🡒 E₂) = B 🡒 (E₁ 🡒 E₂) := rfl
@[simp, grind =] lemma bracket_box : B.bracket (□E) = □E := rfl

@[simp, grind =]
lemma toPropositional_bracket :
    (B.bracket E).toPropositional = B.toPropositional.bracket E.toPropositional := by
  induction E <;> simp_all

@[simp, grind =]
lemma ofPropositional_bracket :
    ofPropositional (C.bracket D) = (ofPropositional C).bracket (ofPropositional D) := by
  induction D with
  | atom a => cases a <;> rfl
  | falsum | imp => rfl
  | and D₁ D₂ ih₁ ih₂ | or D₁ D₂ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp, grind =]
lemma bracket_of_impModalized (h : E.ImpModalized) : B.bracket E = E := by
  induction E <;> simp_all

@[simp, grind =]
lemma bracket_disj₂ : ∀ Γ : List (Formula α), B.bracket (⋁Γ) = ⋁(Γ.map B.bracket)
  | [] => rfl
  | [_] => rfl
  | A :: C :: Γ => congrArg (B.bracket A ⋎ ·) <| bracket_disj₂ (C :: Γ)

/-- The least σ-relation `▶` on modal formulas: the least relation containing provable implication
in `𝐢𝐊𝟒` and closed under the rules below. In `disjBracket`, each pair `(E, F)` of `X` stands for
the implication `E 🡒 F`.

- [AM18]
-/
inductive SigmaRel : Formula α → Formula α → Prop
  | ofProvable {A B : Formula α} : 𝐢𝐊𝟒 ⊢ A 🡒 B → SigmaRel A B
  | trans {A B C : Formula α} : SigmaRel A B → SigmaRel B C → SigmaRel A C
  | andIntro {A B C : Formula α} : SigmaRel C A → SigmaRel C B → SigmaRel C (A ⋏ B)
  | box {A B : Formula α} : SigmaRel A B → SigmaRel (□A) (□B)
  | orElim {A B C : Formula α} : SigmaRel A C → SigmaRel B C → SigmaRel (A ⋎ B) C
  | disjBracket (X : List (Formula α × Formula α)) (C : Formula α) :
    SigmaRel ((⋀(X.map fun p ↦ p.1 🡒 p.2)) 🡒 C)
      (⋁((X.map Prod.fst ++ [C]).map (bracket (⋀(X.map fun p ↦ p.1 🡒 p.2)))))
  | atomImp (a : α) {A B : Formula α} : SigmaRel A B → SigmaRel (atom a 🡒 A) (atom a 🡒 B)
  | boxImp (C : Formula α) {A B : Formula α} : SigmaRel A B → SigmaRel (□C 🡒 A) (□C 🡒 B)

scoped infix:45 " ▶ " => SigmaRel

namespace SigmaRel

@[refl, simp, grind .]
protected lemma refl (A : Formula α) : A ▶ A := ofProvable C_id

instance : Trans (SigmaRel (α := α)) SigmaRel SigmaRel := ⟨trans⟩

lemma ofPropositional (h : Propositional.Formula.SigmaRel C D) :
    ofPropositional C ▶ ofPropositional D := by
  induction h with
  | ofProvable h => exact ofProvable <| Logic.normalOf.provable_toModal_subst h _
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | andIntro _ _ ih₁ ih₂ => exact andIntro ih₁ ih₂
  | orElim _ _ ih₁ ih₂ => exact orElim ih₁ ih₂
  | disjBracket X C =>
    simpa [Function.comp_def] using
      disjBracket (X.map fun p ↦ (Formula.ofPropositional p.1, Formula.ofPropositional p.2))
        (Formula.ofPropositional C)
  | atomImp a _ ih =>
    cases a with
    | inl a => exact atomImp a ih
    | inr A => exact boxImp A ih

/-- The relation `▶` holds between modal formulas if it holds between their outer readings. -/
lemma of_toPropositional
    (h : Propositional.Formula.SigmaRel A.toPropositional B.toPropositional) : A ▶ B := by
  simpa using ofPropositional h

end SigmaRel

end Formula

@[simp, grind .]
lemma Logic.normalOf.provable_bracket_imp {α : Type*} {𝔸 : Set (Formula α)} {A B : Formula α} :
    normalOf 𝔸 ⊢ B.bracket A 🡒 B 🡒 A := by
  apply of_toPropositional
  simpa using Propositional.Formula.provable_bracket_imp

end FFL.IntuitionisticProvabilityLogic

end
