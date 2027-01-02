module

public import AlphaCentauri.ModalLogic.S4.Basic
public import AlphaCentauri.ProvabilityLogic.ProvabilityModel.GL

/-!
# Provability models of `𝐊`, `𝐊𝟒` and `𝐒𝟒`

- [MBS25]
-/

@[expose] public section

namespace FFL

open Entailment ProvabilityLogic Formula Kripke Kripke.Model ModalLogic FFL.ProvabilityModel

/-! ### Soundness -/

namespace ProvabilityLogic.ProvabilityModel

variable {κ α : Type*} [Nonempty κ] {P : ProvabilityModel κ α} {x : P.World} {A : Formula α}

section

variable [P.IsFull {A | A.Modalized}] [P.IsClassical]

/-- - [MBS25] -/
theorem stronglySound_K : P.StronglySound 𝐊 := stronglySound_normalOf (by simp)

/-- - [MBS25] -/
theorem stronglySound_K4 [P.ClosedUnderNec] : P.StronglySound 𝐊𝟒 := by
  apply stronglySound_normalOf
  rintro _ ⟨A, rfl⟩
  have h : P ⊧ □A 🡒 □□A := fun _ ↦ forces_axiomFour
  exact ⟨h, fun x ↦ provable_of_modalized (.imp .box .box) h⟩

end

variable [P.IsFull Set.univ] [P.IsLocallySound]

/-- The set of a world of a reflexive model that is locally sound, full for all formulas and closed
under necessitation consists of the formulas strongly forced there. -/
lemma provable_iff_stronglyForces [P.ClosedUnderNec] [Std.Refl P.Rel'] :
    P.theory x ⊢ A ↔ x ⊩*[P] A := by
  have hx (x : P.World) : IsAccessible x := ⟨x, refl x⟩
  constructor
  · intro hA y Rxy
    apply IsLocallySound.forces_of_provable (hx y)
    induction Rxy with
    | refl => exact hA
    | tail _ Ryz ih =>
      exact IsLocallySound.forces_of_provable (hx _) (ClosedUnderNec.nec (hx _) ih) _ Ryz
  · exact fun hA ↦ IsFull.provable_of_plusForces (Set.mem_univ _)
      ⟨x, refl x, fun z Rxz ↦ hA z Rxz.to_reflTransGen⟩

instance [P.ClosedUnderNec] [Std.Refl P.Rel'] : P.IsClassical where
  cl {x} _ := .of_forall_iff (v := fun (y : {y : P.World // x ≺^* y}) A ↦ y.val ⊩[P] A)
    (fun _ ↦ ⟨id, Iff.rfl⟩) fun _ ↦ provable_iff_stronglyForces.trans <| by simp [StronglyForces]

/-- - [MBS25] -/
theorem stronglySound_S4 [P.ClosedUnderNec] [Std.Refl P.Rel'] : P.StronglySound 𝐒𝟒 := by
  apply stronglySound_normalOf
  rintro _ (⟨A, rfl⟩ | ⟨A, rfl⟩)
  · have h : P ⊧ □A 🡒 □□A := fun _ ↦ forces_axiomFour
    exact ⟨h, fun x ↦ provable_of_modalized (.imp .box .box) h⟩
  · have h : P ⊧ □A 🡒 A := fun x hA ↦ forces_of_forces_box hA <| refl x
    exact ⟨h, fun x hx ↦
      IsFull.provable_of_plusForces (Set.mem_univ _) <| plusForces_of_models hx h⟩

/-- A transitive provability model that is locally sound and full for all formulas forces the same
formulas as its Kripke model.

- [MBS25]
-/
theorem forces_iff_forces_toModel [IsTrans _ P.Rel'] :
    x ⊩[P] A ↔ World.Forces P.toModel x A := by
  induction A generalizing x with
  | atom | falsum => rfl
  | imp A B ihA ihB => exact imp_congr ihA ihB
  | box A ih =>
    constructor
    · exact fun h y Rxy ↦ ih.mp <| forces_of_forces_box h Rxy
    · intro h y Rxy
      apply IsFull.provable_of_plusForces (Set.mem_univ _)
      use x, Rxy
      exact fun z Rxz ↦ ih.mpr <| h z <| transRel_iff.mp Rxz

end ProvabilityLogic.ProvabilityModel

/-! ### Completeness -/

namespace ModalLogic.Logic

open FFL.ProvabilityModel FFL.ProvabilityLogic.ProvabilityModel

universe u

variable {α : Type u} {A : Formula α}

/-- - [MBS25] -/
theorem K.iff_valid_finite_provabilityModel : 𝐊 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (P : ProvabilityLogic.ProvabilityModel κ α)
      [P.IsClassical] [P.IsFull Set.univ], P ⊧ A := by
  constructor
  · exact fun h κ _ _ P _ _ ↦ (stronglySound_K A h).1
  · intro h
    apply K.iff_valid_finite.mpr
    intro κ _ _ M x
    exact ofKripke.forces_iff.mp <| h (ofKripke M) x

/-- - [MBS25] -/
theorem K4.iff_valid_finite_provabilityModel : 𝐊𝟒 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (P : ProvabilityLogic.ProvabilityModel κ α)
      [IsTrans _ P.Rel'] [P.IsClassical] [P.IsFull Set.univ] [P.ClosedUnderNec], P ⊧ A := by
  constructor
  · exact fun h κ _ _ P _ _ _ _ ↦ (stronglySound_K4 A h).1
  · intro h
    apply K4.iff_valid_finite.mpr
    intro κ _ _ M _ x
    have : IsTrans _ (ofKripkeBoxdot M).Rel' := inferInstanceAs (IsTrans _ M.Rel)
    exact ofKripkeBoxdot.forces_iff.mp <| h (ofKripkeBoxdot M) x

/-- - [MBS25] -/
theorem S4.iff_valid_finite_provabilityModel : 𝐒𝟒 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] [Finite κ] (P : ProvabilityLogic.ProvabilityModel κ α)
      [Std.Refl P.Rel'] [IsTrans _ P.Rel'] [P.IsFull Set.univ] [P.IsLocallySound]
      [P.ClosedUnderNec], P ⊧ A := by
  constructor
  · exact fun h κ _ _ P _ _ _ _ _ ↦ (stronglySound_S4 A h).1
  · intro h
    apply S4.iff_valid_finite.mpr
    intro κ _ _ M _ _ x
    have : Std.Refl (ofKripkeBoxdot M).Rel' := inferInstanceAs (Std.Refl M.Rel)
    have : IsTrans _ (ofKripkeBoxdot M).Rel' := inferInstanceAs (IsTrans _ M.Rel)
    exact ofKripkeBoxdot.forces_iff.mp <| h (ofKripkeBoxdot M) x

end ModalLogic.Logic

end FFL

end
