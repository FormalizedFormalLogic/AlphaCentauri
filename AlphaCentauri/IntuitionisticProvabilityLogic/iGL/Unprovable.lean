module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Basic

/-!
# Formulas unprovable in `iGL`

Finite Kripke countermodels to the excluded middle, double negation elimination for `□⊥`, their
boxed forms, `∼□A 🡒 ∼□∼∼A`, and Leivant's principle.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Kripke Kripke.Model Kripke.Model.World

namespace Logic.iGL

variable {α : Type*}

section lemModel

/-- Two worlds `0 ≼ 1` without modal successors; atoms hold at `1`. -/
private abbrev lemModel : Model (Fin 2) α where
  IRel' x y := x ≤ y
  MRel' _ _ := False
  Val' x _ := x = 1
  iRel_refl _ := le_refl _
  iRel_trans := le_trans
  val_persistent _ _ := by omega
  mRel_of_iRel_mRel _ h := h

private instance : (lemModel (α := α)).IsFiniteGL where
  trans := by tauto
  irrefl := by tauto

/-- The excluded middle. -/
theorem unprovable_lem (a : α) : 𝐢𝐆𝐋 ⊬ #a ⋎ ∼#a := fun h ↦ by
  rcases sound lemModel h 0 with h | h
  · exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
  · exact h 1 (show (0 : Fin 2) ≤ 1 by decide) rfl

end lemModel

section boxBotModel

/-- Worlds with `0 ≼ 1` and `0 ⊏ 2`; no atom holds. -/
private abbrev boxBotModel : Model (Fin 3) α where
  IRel' x y := x = y ∨ x = 0 ∧ y = 1
  MRel' x y := x = 0 ∧ y = 2
  Val' _ _ := False
  iRel_refl _ := .inl rfl
  iRel_trans _ _ := by omega
  val_persistent _ h := h
  mRel_of_iRel_mRel _ _ := by omega

private instance : (boxBotModel (α := α)).IsFiniteGL where
  trans _ _ _ h h' := ⟨h.1, h'.2⟩
  irrefl _ h := absurd (h.1.symm.trans h.2) (by decide)

private lemma forces_boxBotModel_box_bot_one : (1 : (boxBotModel (α := α)).World) ⊩ □⊥ :=
  fun y (R : (1 : Fin 3) = 0 ∧ y = 2) ↦ absurd R.1 (by decide)

/-- The excluded middle for `□⊥`. -/
theorem unprovable_lem_box_bot : 𝐢𝐆𝐋 ⊬ (□⊥ ⋎ ∼□⊥ : Formula α) := fun h ↦ by
  rcases sound boxBotModel h 0 with h | h
  · exact h 2 ⟨rfl, rfl⟩
  · exact h 1 (.inr ⟨rfl, rfl⟩) forces_boxBotModel_box_bot_one

/-- Double negation elimination for `□⊥`. -/
theorem unprovable_dne_box_bot : 𝐢𝐆𝐋 ⊬ (∼∼□⊥ 🡒 □⊥ : Formula α) := fun h ↦ by
  have h₀ : (0 : (boxBotModel (α := α)).World) ⊩ ∼∼□⊥ := by
    intro x h0x hx
    replace h0x : (0 : Fin 3) = x ∨ (0 : Fin 3) = 0 ∧ x = 1 := h0x
    rcases h0x with rfl | ⟨-, rfl⟩
    · exact hx 1 (.inr ⟨rfl, rfl⟩) forces_boxBotModel_box_bot_one
    · exact hx 1 (.inl rfl) forces_boxBotModel_box_bot_one
  exact sound boxBotModel h 0 0 (.inl rfl) h₀ 2 ⟨rfl, rfl⟩

end boxBotModel

section boxLemModel

/-- Worlds with `0 ⊏ 1`, `0 ⊏ 2` and `1 ≼ 2`; atoms hold at `2`. -/
private abbrev boxLemModel : Model (Fin 3) α where
  IRel' x y := x = y ∨ x = 1 ∧ y = 2
  MRel' x y := x = 0 ∧ (y = 1 ∨ y = 2)
  Val' x _ := x = 2
  iRel_refl _ := .inl rfl
  iRel_trans _ _ := by omega
  val_persistent _ _ := by omega
  mRel_of_iRel_mRel _ _ := by omega

private instance : (boxLemModel (α := α)).IsFiniteGL where
  trans _ _ _ h h' := ⟨h.1, h'.2⟩
  irrefl _ h := by
    rcases h with ⟨rfl, h | h⟩ <;> exact absurd h (by decide)

variable {a : α}

private lemma forces_boxLemModel_atom_two : (2 : (boxLemModel (α := α)).World) ⊩ #a := rfl

private lemma not_forces_boxLemModel_atom_one : (1 : (boxLemModel (α := α)).World) ⊮ #a :=
  fun h ↦ absurd (show (1 : Fin 3) = 2 from h) (by decide)

private lemma not_forces_boxLemModel_neg_atom_one : (1 : (boxLemModel (α := α)).World) ⊮ ∼#a :=
  fun h ↦ h 2 (.inr ⟨rfl, rfl⟩) forces_boxLemModel_atom_two

private lemma forces_boxLemModel_neg_neg_atom {x : (boxLemModel (α := α)).World}
    (hx : x = (1 : Fin 3) ∨ x = (2 : Fin 3)) : x ⊩ ∼∼#a := by
  intro y hxy hy
  have h2 : y ≼ (2 : Fin 3) := by
    rcases hxy with rfl | ⟨-, rfl⟩
    · rcases hx with rfl | rfl
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  exact hy 2 h2 forces_boxLemModel_atom_two

/-- The boxed excluded middle. -/
theorem unprovable_box_lem (a : α) : 𝐢𝐆𝐋 ⊬ □(#a ⋎ ∼#a) := fun h ↦ by
  rcases sound boxLemModel h 0 1 ⟨rfl, .inl rfl⟩ with h | h
  · exact not_forces_boxLemModel_atom_one h
  · exact not_forces_boxLemModel_neg_atom_one h

/-- Boxed double negation elimination. -/
theorem unprovable_box_dne (a : α) : 𝐢𝐆𝐋 ⊬ □(∼∼#a 🡒 #a) := fun h ↦
  not_forces_boxLemModel_atom_one <| sound boxLemModel h 0 1 ⟨rfl, .inl rfl⟩ 1 (.inl rfl) <|
    forces_boxLemModel_neg_neg_atom (.inl rfl)

theorem unprovable_neg_box_imp_neg_box_neg_neg (a : α) :
    𝐢𝐆𝐋 ⊬ ∼□#a 🡒 ∼□(∼∼#a) := fun h ↦ by
  have h₁ : (0 : (boxLemModel (α := α)).World) ⊩ ∼□#a := by
    intro x h0x hx
    replace h0x : (0 : Fin 3) = x ∨ (0 : Fin 3) = 1 ∧ x = 2 := h0x
    rcases h0x with rfl | ⟨h01, -⟩
    · exact not_forces_boxLemModel_atom_one <| hx 1 ⟨rfl, .inl rfl⟩
    · exact absurd h01 (by decide)
  have h₂ : (0 : (boxLemModel (α := α)).World) ⊩ □(∼∼#a) :=
    fun y R ↦ forces_boxLemModel_neg_neg_atom R.2
  exact sound boxLemModel h 0 0 (.inl rfl) h₁ 0 (.inl rfl) h₂

end boxLemModel

/-- Leivant's principle. -/
theorem unprovable_leivant {a b : α} (hab : a ≠ b) :
    𝐢𝐆𝐋 ⊬ □(#a ⋎ #b) 🡒 □(□#a ⋎ #b) := fun h ↦ by
  let M : Model (Fin 3) α := {
    IRel' x y := x = y
    MRel' x y := x < y
    Val' x c := x = 1 ∧ c = a ∨ x = 2 ∧ c = b
    iRel_refl _ := rfl
    iRel_trans := Eq.trans
    val_persistent h := by subst h; exact id
    mRel_of_iRel_mRel h := by subst h; exact id }
  have : M.IsFiniteGL := { trans _ _ _ := lt_trans, irrefl := lt_irrefl }
  have h₁ : (0 : M.World) ⊩ □(#a ⋎ #b) := by
    intro y (R : (0 : Fin 3) < y)
    change Fin 3 at y
    obtain rfl | rfl : y = 1 ∨ y = 2 := by omega
    · exact .inl <| .inl ⟨rfl, rfl⟩
    · exact .inr <| .inr ⟨rfl, rfl⟩
  rcases sound M h 0 0 rfl h₁ 1 (show (0 : Fin 3) < 1 by decide) with h | h
  · rcases h 2 (show (1 : Fin 3) < 2 by decide) with ⟨h21, -⟩ | ⟨-, hab'⟩
    · exact absurd (show (2 : Fin 3) = 1 from h21) (by decide)
    · exact hab hab'
  · rcases h with ⟨-, hba⟩ | ⟨h12, -⟩
    · exact hab hba.symm
    · exact absurd (show (1 : Fin 3) = 2 from h12) (by decide)

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic

end
