module

public import Foundation.Propositional.Heyting.Semantics

/-!
# Negative translations of propositional logic

Glivenko's theorem, and the Gödel–Gentzen translation of propositional formulas, which interprets
classical in intuitionistic propositional logic.

- [Gli29]
- [TvD88]
-/

@[expose] public section

namespace FFL.Propositional

open FFL.Entailment

variable {α : Type*} {A B : Formula α}

namespace Logic.Cl

/-- A formula is classically provable iff its double negation is intuitionistically provable.

- [Gli29]
- [TvD88]
-/
theorem iff_int_neg_neg : 𝐂𝐥 ⊢ A ↔ 𝐈𝐧𝐭 ⊢ ∼∼A := by
  constructor
  · intro h
    induction (h : Logic.MinimalOf _ A) with
    | axm h =>
      rcases h with (⟨B, rfl⟩ | ⟨B, rfl⟩)
      · exact dni' efq
      · apply N_of_CO
        apply FiniteContext.deduct'
        have h₁ : [∼(B ⋎ ∼B)] ⊢[𝐈𝐧𝐭] ∼B ⋏ ∼∼B := KNN_of_NA FiniteContext.by_axm₀
        exact CO_of_N (K_right h₁) ⨀ K_left h₁
    | mdp _ _ ih₁ ih₂ => exact CNNNN_of_NNC ih₁ ⨀ ih₂
    | _ => exact dni' (by simp)
  · intro h
    exact of_NN <| WeakerThan.pbl h

/-- Glivenko's theorem. -/
alias glivenko := iff_int_neg_neg

/-- A negated formula is classically provable iff it is intuitionistically provable. -/
theorem neg_iff_int_neg : 𝐂𝐥 ⊢ ∼A ↔ 𝐈𝐧𝐭 ⊢ ∼A :=
  iff_int_neg_neg.trans ⟨tne', dni'⟩

end Logic.Cl

namespace Formula

/-- The Gödel–Gentzen negative translation. -/
def gödelGentzen : Formula α → Formula α
  | .atom a => ∼∼(.atom a)
  | ⊥ => ⊥
  | A ⋏ B => A.gödelGentzen ⋏ B.gödelGentzen
  | A ⋎ B => ∼(∼A.gödelGentzen ⋏ ∼B.gödelGentzen)
  | A 🡒 B => A.gödelGentzen 🡒 B.gödelGentzen

@[simp, grind =]
lemma gödelGentzen_atom (a : α) : (atom a).gödelGentzen = ∼∼(atom a) := rfl

@[simp, grind =]
lemma gödelGentzen_falsum : (⊥ : Formula α).gödelGentzen = ⊥ := rfl

@[simp, grind =]
lemma gödelGentzen_and : (A ⋏ B).gödelGentzen = A.gödelGentzen ⋏ B.gödelGentzen := rfl

@[simp, grind =]
lemma gödelGentzen_or : (A ⋎ B).gödelGentzen = ∼(∼A.gödelGentzen ⋏ ∼B.gödelGentzen) := rfl

@[simp, grind =]
lemma gödelGentzen_imp : (A 🡒 B).gödelGentzen = A.gödelGentzen 🡒 B.gödelGentzen := rfl

@[simp, grind =]
lemma hVal_gödelGentzen {H : Type*} [HeytingAlgebra H] (v : α → H) :
    ∀ A : Formula α, A.gödelGentzen.hVal v = (A.hVal v)ᶜᶜ
  | .atom a => by simp
  | ⊥ => by simp
  | A ⋏ B => by simp [hVal_gödelGentzen v A, hVal_gödelGentzen v B, compl_compl_inf_distrib]
  | A ⋎ B => by simp [hVal_gödelGentzen v A, hVal_gödelGentzen v B]
  | A 🡒 B => by simp [hVal_gödelGentzen v A, hVal_gödelGentzen v B, compl_compl_himp_distrib]

end Formula

/-- The Gödel–Gentzen translation of a formula is intuitionistically equivalent to its double
negation.

- [TvD88]
-/
theorem Logic.Int.gödelGentzen_iff_neg_neg : 𝐈𝐧𝐭 ⊢ A.gödelGentzen 🡘 ∼∼A := by
  apply Heyting.Model.complete
  apply Heyting.Model.mod_models_iff.mpr
  intro H _
  apply (Heyting.Model.val_iff H).mpr
  simp [Heyting.Model.hVal, Formula.hVal_gödelGentzen]

/-- A formula is classically provable iff its Gödel–Gentzen translation is intuitionistically
provable.

- [TvD88]
-/
theorem Logic.Cl.iff_int_gödelGentzen : 𝐂𝐥 ⊢ A ↔ 𝐈𝐧𝐭 ⊢ A.gödelGentzen :=
  iff_int_neg_neg.trans (iff_of_E Logic.Int.gödelGentzen_iff_neg_neg).symm

end FFL.Propositional

end
