module

public import AlphaCentauri.IntuitionisticProvabilityLogic.ToPropositional
public import AlphaCentauri.IntuitionisticProvabilityLogic.iK4.Basic
public import AlphaCentauri.Propositional.SigmaRelation

/-!
# The least σ-relation on modal formulas

The bracket operation and the relations `▶` and `▶*` on intuitionistic modal formulas.

- [AM18]
- [AM19]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FiniteContext

namespace Formula

variable {α : Type*} {A A' B B' E E₁ E₂ : Formula α} {a : α}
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

@[simp, grind .]
lemma provable_bracket_congr {𝔸 : Set (Formula α)} :
    Logic.normalOf 𝔸 ⊢ (B 🡘 B') 🡒 (B.bracket E 🡘 B'.bracket E) := by
  induction E with
  | atom | falsum | box => exact C_of_conseq E_id
  | and E₁ E₂ ih₁ ih₂ => exact deduct' <| EKK_of_E_of_E (deductInv' ih₁) (deductInv' ih₂)
  | or E₁ E₂ ih₁ ih₂ => exact deduct' <| EAA_of_E_of_E (deductInv' ih₁) (deductInv' ih₂)
  | imp E₁ E₂ => exact deduct' <| ECC_of_E_of_E id E_id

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

/-- The relation `▶*` on modal formulas: the least relation containing provable implication in `𝐢𝐊𝟒`
and closed under the rules of `▶`, where in `disjBracket` the left side has in addition the box of
the conjunction of the implications given by `X`.

- [AM19]
-/
inductive SigmaRelStar : Formula α → Formula α → Prop
  | ofProvable {A B : Formula α} : 𝐢𝐊𝟒 ⊢ A 🡒 B → SigmaRelStar A B
  | trans {A B C : Formula α} : SigmaRelStar A B → SigmaRelStar B C → SigmaRelStar A C
  | andIntro {A B C : Formula α} : SigmaRelStar C A → SigmaRelStar C B → SigmaRelStar C (A ⋏ B)
  | box {A B : Formula α} : SigmaRelStar A B → SigmaRelStar (□A) (□B)
  | orElim {A B C : Formula α} : SigmaRelStar A C → SigmaRelStar B C → SigmaRelStar (A ⋎ B) C
  | disjBracket (X : List (Formula α × Formula α)) (C : Formula α) :
    SigmaRelStar (((⋀(X.map fun p ↦ p.1 🡒 p.2)) 🡒 C) ⋏ □(⋀(X.map fun p ↦ p.1 🡒 p.2)))
      (⋁((X.map Prod.fst ++ [C]).map (bracket (⋀(X.map fun p ↦ p.1 🡒 p.2)))))
  | atomImp (a : α) {A B : Formula α} : SigmaRelStar A B → SigmaRelStar (atom a 🡒 A) (atom a 🡒 B)
  | boxImp (C : Formula α) {A B : Formula α} : SigmaRelStar A B → SigmaRelStar (□C 🡒 A) (□C 🡒 B)

scoped infix:45 " ▶* " => SigmaRelStar

namespace SigmaRelStar

variable {C : Formula α}

@[refl, simp, grind .]
protected lemma refl (A : Formula α) : A ▶* A := ofProvable C_id

instance : Trans (SigmaRelStar (α := α)) SigmaRelStar SigmaRelStar := ⟨trans⟩

@[grind →]
lemma sigmaRel (h : A ▶* B) : A ▶ B := by
  induction h with
  | ofProvable h => exact .ofProvable h
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | box _ ih => exact .box ih
  | orElim _ _ ih₁ ih₂ => exact .orElim ih₁ ih₂
  | disjBracket X C => exact .trans (.ofProvable and₁) <| .disjBracket X C
  | atomImp a _ ih => exact .atomImp a ih
  | boxImp C _ ih => exact .boxImp C ih

lemma and_and (h₁ : A ▶* A') (h₂ : B ▶* B') : A ⋏ B ▶* A' ⋏ B' :=
  andIntro (trans (ofProvable and₁) h₁) (trans (ofProvable and₂) h₂)

lemma or_or (h₁ : A ▶* A') (h₂ : B ▶* B') : A ⋎ B ▶* A' ⋎ B' :=
  orElim (trans h₁ (ofProvable or₁)) (trans h₂ (ofProvable or₂))

lemma atomImp_of_and (h : A ⋏ atom a ▶* B) : atom a 🡒 A ▶* atom a 🡒 B :=
  trans (ofProvable <| CK_iff_CC.mp <| CK_of_C_of_C (CK_iff_CC.mpr C_id) and₂) <| atomImp a h

lemma boxImp_of_and (h : A ⋏ □C ▶* B) : □C 🡒 A ▶* □C 🡒 B :=
  trans (ofProvable <| CK_iff_CC.mp <| CK_of_C_of_C (CK_iff_CC.mpr C_id) and₂) <| boxImp C h

private lemma imp_and (h : C ▶* A) : (A 🡒 B) ⋏ C ▶* B :=
  trans (and_and (.refl _) h) <| ofProvable <| CK_iff_CC.mpr C_id

lemma imp_of_atom (h : atom a ▶* A) : A 🡒 B ▶* atom a 🡒 B :=
  trans (ofProvable implyK) <| atomImp_of_and <| imp_and h

lemma imp_of_box (h : □C ▶* A) : A 🡒 B ▶* □C 🡒 B :=
  trans (ofProvable implyK) <| boxImp_of_and <| imp_and h

lemma atom_and_box_imp (a : α) (h : A ▶* B) :
    ⊡(atom a) 🡒 A ▶* ⊡(atom a) 🡒 B :=
  trans (ofProvable <| K_left ECKCC) <|
    trans (atomImp a <| boxImp (atom a) h) <| ofProvable <| K_right ECKCC

end SigmaRelStar

end Formula

@[simp, grind .]
lemma Logic.normalOf.provable_bracket_imp {α : Type*} {𝔸 : Set (Formula α)} {A B : Formula α} :
    normalOf 𝔸 ⊢ B.bracket A 🡒 B 🡒 A := by
  apply of_toPropositional
  simpa using Propositional.Formula.provable_bracket_imp

end FFL.IntuitionisticProvabilityLogic

end
