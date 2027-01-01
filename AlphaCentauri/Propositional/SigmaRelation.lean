module

public import AlphaCentauri.Propositional.Formula.NNIL
public import AlphaCentauri.Propositional.Kripke.Completeness

/-!
# The least σ-relation on propositional formulas

The bracket operation and the relation `▶` of intuitionistic propositional logic.

- [AM18]
- [Vis02]
-/

@[expose] public section

namespace FFL.Propositional

open FFL.Entailment
open Kripke Kripke.Model Kripke.Model.World

namespace Formula

variable {α : Type*} {A A' B B' C E E₁ E₂ : Formula α} {a : α}

/-- `B.bracket E`, written `[B]E` in the literature, replaces each implication `C` of `E` which is
not inside another implication by `B 🡒 C`.

- [Vis02]
-/
def bracket (B : Formula α) : Formula α → Formula α
  | #a => #a
  | ⊥ => ⊥
  | E₁ ⋏ E₂ => B.bracket E₁ ⋏ B.bracket E₂
  | E₁ ⋎ E₂ => B.bracket E₁ ⋎ B.bracket E₂
  | E₁ 🡒 E₂ => B 🡒 (E₁ 🡒 E₂)

@[simp, grind =] lemma bracket_atom : B.bracket #a = #a := rfl
@[simp, grind =] lemma bracket_bot : B.bracket ⊥ = ⊥ := rfl
@[simp, grind =] lemma bracket_and : B.bracket (E₁ ⋏ E₂) = B.bracket E₁ ⋏ B.bracket E₂ := rfl
@[simp, grind =] lemma bracket_or : B.bracket (E₁ ⋎ E₂) = B.bracket E₁ ⋎ B.bracket E₂ := rfl
@[simp, grind =] lemma bracket_imp : B.bracket (E₁ 🡒 E₂) = B 🡒 (E₁ 🡒 E₂) := rfl

@[simp, grind =]
lemma bracket_of_impFree (h : E.ImpFree) : B.bracket E = E := by
  induction E with
  | atom => rfl
  | falsum => rfl
  | and => simp_all
  | or => simp_all
  | imp => simp at h

lemma forces_bracket_iff {κ : Type*} {M : Kripke.Model κ α} {x : M.World}
    (h : x ⊩ B) : x ⊩ B.bracket E ↔ x ⊩ E := by
  induction E with
  | atom => rfl
  | falsum => rfl
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | imp =>
    constructor
    · intro hE y Rxy hy
      exact hE y Rxy (h.mono Rxy) y (refl y) hy
    · intro hE y Rxy _
      exact hE.mono Rxy

lemma forces_bracket_congr {κ : Type*} {M : Kripke.Model κ α} {x : M.World}
    (h : ∀ {y : M.World}, y ⊩ B ↔ y ⊩ B') :
    x ⊩ B.bracket E ↔ x ⊩ B'.bracket E := by
  induction E with
  | atom => rfl
  | falsum => rfl
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | imp => simp only [bracket_imp, forces_imp (A := B), forces_imp (A := B'), h]

lemma provable_imp_bracket_iff : (𝐈𝐧𝐭 : Logic α) ⊢ B 🡒 (B.bracket E 🡘 E) := by
  classical
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n M _ _ x y _ hB
  and_intros
  · intro z Ryz
    exact (forces_bracket_iff (hB.mono Ryz)).mp
  · intro z Ryz
    exact (forces_bracket_iff (hB.mono Ryz)).mpr

lemma provable_bracket_imp : (𝐈𝐧𝐭 : Logic α) ⊢ B.bracket E 🡒 (B 🡒 E) := by
  classical
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, 0}.mpr
  intro n M _ _ x y _ h z Ryz hB
  exact (forces_bracket_iff hB).mp (h.mono Ryz)

/-- The least σ-relation `▶`: the least relation containing provable implication in `𝐈𝐧𝐭` and closed
under the rules below. In `disjBracket`, each pair `(E, F)` of `X` stands for the implication
`E 🡒 F`.

- [AM18]
- [Vis02]
-/
inductive SigmaRel : Formula α → Formula α → Prop
  | ofProvable {A B : Formula α} : (𝐈𝐧𝐭 : Logic α) ⊢ A 🡒 B → SigmaRel A B
  | trans {A B C : Formula α} : SigmaRel A B → SigmaRel B C → SigmaRel A C
  | andIntro {A B C : Formula α} : SigmaRel C A → SigmaRel C B → SigmaRel C (A ⋏ B)
  | orElim {A B C : Formula α} : SigmaRel A C → SigmaRel B C → SigmaRel (A ⋎ B) C
  | disjBracket (X : List (Formula α × Formula α)) (C : Formula α) :
    SigmaRel ((⋀(X.map fun p ↦ p.1 🡒 p.2)) 🡒 C)
      (⋁((X.map Prod.fst ++ [C]).map (bracket (⋀(X.map fun p ↦ p.1 🡒 p.2)))))
  | atomImp (a : α) {A B : Formula α} : SigmaRel A B → SigmaRel (#a 🡒 A) (#a 🡒 B)

scoped infix:45 " ▶ " => SigmaRel

namespace SigmaRel

@[refl, simp, grind .]
protected lemma refl (A : Formula α) : A ▶ A := ofProvable C_id

instance : Trans (SigmaRel (α := α)) SigmaRel SigmaRel := ⟨trans⟩

lemma and_and (h₁ : A ▶ A') (h₂ : B ▶ B') : A ⋏ B ▶ A' ⋏ B' :=
  andIntro (trans (ofProvable and₁) h₁) (trans (ofProvable and₂) h₂)

lemma or_or (h₁ : A ▶ A') (h₂ : B ▶ B') : A ⋎ B ▶ A' ⋎ B' :=
  orElim (trans h₁ (ofProvable or₁)) (trans h₂ (ofProvable or₂))

lemma conj₂Intro {l : List (Formula α)} (h : ∀ B ∈ l, A ▶ B) : A ▶ ⋀l := by
  induction l using List.induction_with_singleton with
  | hnil => exact ofProvable (C_of_conseq Entailment.verum)
  | hsingle => simpa using h
  | hcons B l hl ih =>
    rw [List.conj₂_cons_nonempty hl]
    exact andIntro (h B List.mem_cons_self) (ih fun C hC ↦ h C (List.mem_cons_of_mem _ hC))

/-- The rule `atomImp` holds for `⊥` as well, even without its premise. -/
lemma bot_imp : ⊥ 🡒 A ▶ ⊥ 🡒 B := ofProvable (C_of_conseq efq)

end SigmaRel

end Formula

end FFL.Propositional

end
