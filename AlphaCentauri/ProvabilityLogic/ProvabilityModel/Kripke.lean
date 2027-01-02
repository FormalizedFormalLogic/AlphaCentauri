module

public import AlphaCentauri.Logic.Valuation
public import AlphaCentauri.ProvabilityLogic.ProvabilityModel.Basic
public import Foundation.ProvabilityLogic.GL.Basic

/-!
# Kripke models as provability models

- [MBS25]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

lemma Kripke.Model.World.isClassicalValuation {κ α : Type*} [Nonempty κ] {M : Model κ α}
    {x : M.World} : IsClassicalValuation (Forces M x) :=
  ⟨id, Iff.rfl⟩

namespace ProvabilityModel

open Entailment Formula Kripke Kripke.Model Kripke.Model.World FFL.ProvabilityModel

variable {κ α : Type*} [Nonempty κ]

/-- The provability model on `M` in which the set of `x` consists of the formulas forced at `x`.

- [MBS25]
-/
def ofKripke (M : Model κ α) : ProvabilityModel κ α where
  toModel := M
  theory x := {A | x ⊩[M] A}

/-- The provability model on `M` in which the set of `x` consists of the formulas `A` with `⊡A`
forced at `x`.

- [MBS25]
-/
def ofKripkeBoxdot (M : Model κ α) : ProvabilityModel κ α where
  toModel := M
  theory x := {A | x ⊩[M] ⊡A}

variable {M : Model κ α} {x : M.World} {A : Formula α}

namespace ofKripke

@[grind =]
lemma provable_iff : (ofKripke M).theory x ⊢ A ↔ x ⊩[M] A := Iff.rfl

lemma forces_iff : x ⊩[ofKripke M] A ↔ x ⊩[M] A := by
  induction A generalizing x with
  | imp A B ihA ihB => exact imp_congr ihA ihB
  | _ => rfl

instance : (ofKripke M).IsClassical where
  cl {x} _ := .of_forall_iff (v := fun _ A ↦ World.Forces M x A)
    (fun _ ↦ isClassicalValuation) fun _ ↦ (forall_const Unit).symm

instance : (ofKripke M).IsFull Set.univ where
  provable_of_plusForces _ h := forces_iff.mp h.stronglyForces.forces

instance : (ofKripke M).IsLocallySound where
  forces_of_provable _ := forces_iff.mpr

end ofKripke

namespace ofKripkeBoxdot

@[grind =]
lemma provable_iff : (ofKripkeBoxdot M).theory x ⊢ A ↔ x ⊩[M] ⊡A := Iff.rfl

variable [IsTrans _ M.Rel]

lemma forces_iff : x ⊩[ofKripkeBoxdot M] A ↔ x ⊩[M] A := by
  induction A generalizing x with
  | imp A B ihA ihB => exact imp_congr ihA ihB
  | box A =>
    constructor
    · intro h y Rxy
      exact (forces_boxdot.mp <| h y Rxy).1
    · intro h y Rxy
      exact forces_boxdot.mpr ⟨h y Rxy, fun z Ryz ↦ h z <| _root_.trans Rxy Ryz⟩
  | _ => rfl

omit [IsTrans _ M.Rel] in
instance : (ofKripkeBoxdot M).IsClassical where
  cl {x : M.World} _ := .of_forall_iff (v := fun (y : {y // y = x ∨ x ≺ y}) A ↦ y.val ⊩[M] A)
    (fun _ ↦ isClassicalValuation) fun _ ↦ forces_boxdot.trans <| by simp

instance : (ofKripkeBoxdot M).IsFull Set.univ where
  provable_of_plusForces _ h := forces_boxdot.mpr
    ⟨forces_iff.mp h.stronglyForces.forces,
      fun y Rxy ↦ forces_iff.mp <| h.stronglyForces y <| .single Rxy⟩

instance : (ofKripkeBoxdot M).IsLocallySound where
  forces_of_provable _ h := forces_iff.mpr (forces_boxdot.mp h).1

instance : (ofKripkeBoxdot M).ClosedUnderNec where
  nec _ h := by
    replace h := (forces_boxdot.mp h).2
    exact forces_boxdot.mpr ⟨h, fun y Rxy z Ryz ↦ h z <| _root_.trans Rxy Ryz⟩

instance [IsConverseWellFounded _ M.Rel] : (ofKripkeBoxdot M).ClosedUnderLöb where
  löb {x A} _ h := by
    have : M.IsGL := {}
    obtain ⟨h₁, h₂⟩ := forces_boxdot.mp h
    have h₃ : x ⊩[M] □A := Logic.GL.forces_axiomL h₂
    exact forces_boxdot.mpr ⟨h₁ h₃, h₃⟩

end ofKripkeBoxdot

end ProvabilityModel

end FFL.ProvabilityLogic

end
