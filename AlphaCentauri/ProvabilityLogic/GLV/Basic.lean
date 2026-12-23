module

public import Foundation.ProvabilityLogic.GL.Basic

/-! # The logic `𝐆𝐋𝐕` -/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Kripke Kripke.Model Kripke.Model.World

/-- - [Boo93, Chapter 9, p. 135] -/
abbrev Logic.GLV {α : Type*} : Logic α :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {#a 🡒 □#a | a})

notation "𝐆𝐋𝐕" => Logic.GLV

noncomputable def Formula.persistenceAxiom {α : Type*} [DecidableEq α] (A : Formula α) :
    Formula α :=
  (A.atoms.image fun a ↦ Formula.atom a 🡒 □Formula.atom a).conj

namespace Logic.GLV

variable {α : Type*} {A : Formula α}

lemma of_GL (h : 𝐆𝐋 ⊢ A) : 𝐆𝐋𝐕 ⊢ A := by
  induction (h : NormalOf _ A) with
  | axm hA => exact normalOf.axm (Or.inl hA)
  | mdp _ _ ihAB ihA => exact normalOf.mdp ihAB ihA
  | nec _ ih => exact normalOf.nec ih
  | axiomK => exact normalOf.axiomK
  | _ => simp

lemma axiomPersistence (a : α) : 𝐆𝐋𝐕 ⊢ #a 🡒 □#a := normalOf.axm (Or.inr ⟨a, rfl⟩)

lemma of_GL_boxdot_persistenceAxiom [DecidableEq α] (h : 𝐆𝐋 ⊢ ⊡A.persistenceAxiom 🡒 A) :
    𝐆𝐋𝐕 ⊢ A := by
  have hC : 𝐆𝐋𝐕 ⊢ A.persistenceAxiom := by
    apply right_Fconj_intro ⊤ _ _ ⨀ verum
    intro B hB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hB
    exact C_of_conseq (axiomPersistence a)
  exact of_GL h ⨀ K_intro hC (normalOf.nec hC)

lemma persistent_of_forces_boxdot_persistenceAxiom [DecidableEq α] {κ : Type*} [Nonempty κ]
    {M : RootedModel κ α} (h : M.root ⊩ ⊡A.persistenceAxiom) {a : α} (ha : a ∈ A.atoms)
    {x y : M.World} (hxy : x ≺ y) (hx : x ⊩ #a) : y ⊩ #a := by
  have hCx : x ⊩ A.persistenceAxiom := by
    rcases eq_or_ne x M.root with rfl | hx
    · exact (forces_boxdot.mp h).1
    · exact (forces_boxdot.mp h).2 x (M.root_rel x hx)
  exact forces_conj.mp hCx _ (Finset.mem_image_of_mem _ ha) hx y hxy

end Logic.GLV

end FFL.ProvabilityLogic

end
