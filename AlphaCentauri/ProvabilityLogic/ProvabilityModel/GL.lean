module

public import AlphaCentauri.ProvabilityLogic.Formula
public import AlphaCentauri.ProvabilityLogic.ProvabilityModel.Kripke

/-!
# Provability models of `𝐆𝐋`

- [MBS25]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

namespace ProvabilityModel

open Entailment Formula Kripke.Model

variable {κ α : Type*} [Nonempty κ] {P : ProvabilityModel κ α} {x : P.World} {A B : Formula α}

/-! ### Soundness -/

lemma provable_of_modalized [P.IsFull {A | A.Modalized}] (hA : A.Modalized) (h : P ⊧ A)
    (hx : IsAccessible x) : P.theory x ⊢ A :=
  IsFull.provable_of_plusForces (X := {A | A.Modalized}) hA <| plusForces_of_models hx h

section

variable [P.IsFull {A | A.Modalized}] [P.IsClassical]

/-- A normal logic is strongly sound if its axioms are forced at every world and belong to the set
of every accessible world. -/
lemma stronglySound_normalOf {𝔸 : Set (Formula α)}
    (h𝔸 : ∀ A ∈ 𝔸, P ⊧ A ∧ ∀ x : P.World, IsAccessible x → P.theory x ⊢ A) :
    P.StronglySound (Logic.normalOf 𝔸) := by
  intro A hA
  induction hA with
  | axm hA => exact h𝔸 _ hA
  | mdp _ _ ih₁ ih₂ =>
    and_intros
    · exact fun x ↦ ih₁.1 x (ih₂.1 x)
    · intro x hx
      have := IsClassical.cl hx
      exact ih₁.2 x hx ⨀ ih₂.2 x hx
  | nec _ ih =>
    have h : P ⊧ □_ := fun x y Rxy ↦ ih.2 y ⟨x, Rxy⟩
    exact ⟨h, fun x ↦ provable_of_modalized .box h⟩
  | @axiomK A B =>
    have h : P ⊧ □(A 🡒 B) 🡒 □A 🡒 □B := fun _ ↦ forces_axiomK
    exact ⟨h, fun x ↦ provable_of_modalized (.imp .box <| .imp .box .box) h⟩
  | _ =>
    and_intros
    · intro x
      grind
    · intro x hx
      have := IsClassical.cl hx
      cl_prover

instance [P.ClosedUnderLöb] : P.ClosedUnderNec where
  nec {x A} hx h := by
    have := IsClassical.cl hx
    have h₁ : P.theory x ⊢ □(A ⋏ □A) 🡒 □A := by
      apply provable_of_modalized (.imp .box .box) _ hx
      intro y hy z Ryz
      have := IsClassical.cl (P := P) ⟨y, Ryz⟩
      exact K_left <| hy z Ryz
    have h₂ : P.theory x ⊢ A ⋏ □A := ClosedUnderLöb.löb hx <| by cl_prover [h, h₁]
    exact K_right h₂

instance [P.ClosedUnderNec] [IsConverseWellFounded _ P.Rel'] : P.ClosedUnderLöb where
  löb {x A} hx h := by
    have h₁ : P ⊧ □(□A 🡒 A) 🡒 □A := by
      intro x
      induction x using (IsConverseWellFounded.cwf (rel := P.Rel')).transGen.induction with
      | _ x ih =>
        intro h y Rxy
        have := IsClassical.cl (P := P) ⟨x, Rxy⟩
        have e₁ : P.theory y ⊢ □A 🡒 A := h y Rxy
        have e₂ : P.theory y ⊢ □(□A 🡒 A) 🡒 □A :=
          IsFull.provable_of_plusForces (X := {A | A.Modalized}) (.imp .box .box)
            ⟨x, Rxy, fun z Rxz ↦ ih z <| Relation.transGen_swap.mpr Rxz⟩
        exact e₁ ⨀ (e₂ ⨀ ClosedUnderNec.nec ⟨x, Rxy⟩ e₁)
    have := IsClassical.cl hx
    exact h ⨀ (provable_of_modalized (.imp .box .box) h₁ hx ⨀ ClosedUnderNec.nec hx h)

/-- - [MBS25] -/
theorem stronglySound_GL [P.ClosedUnderLöb] : P.StronglySound 𝐆𝐋 := by
  apply stronglySound_normalOf
  rintro _ (⟨A, rfl⟩ | ⟨A, rfl⟩)
  · have h : P ⊧ □A 🡒 □□A := fun _ ↦ forces_axiomFour
    exact ⟨h, fun x ↦ provable_of_modalized (.imp .box .box) h⟩
  · have h : P ⊧ □(□A 🡒 A) 🡒 □A := fun _ ↦ forces_axiomL
    exact ⟨h, fun x ↦ provable_of_modalized (.imp .box .box) h⟩

end

end ProvabilityModel

/-! ### Completeness -/

namespace Logic.GL

open Kripke Kripke.Model ProvabilityModel

universe u

variable {α : Type u} {A : Formula α}

/-- - [MBS25] -/
theorem iff_root_forces_provabilityModel : 𝐆𝐋 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (P : ProvabilityModel κ α), [P.toModel.IsFiniteGL] →
      [P.toModel.IsTree] → [P.IsClassical] → [P.IsFull Set.univ] → [P.IsLocallySound] →
      [P.ClosedUnderLöb] → ∀ r : P.World, (∀ x : P.World, x ≠ r → r ≺ x) → r ⊩[P] A := by
  constructor
  · exact fun h κ _ P _ _ _ _ _ _ r _ ↦ (stronglySound_GL A h).1 r
  · intro h
    apply iff_tree_root_forces.mpr
    intro κ _ M _ _
    have : (ofKripkeBoxdot M.toModel).toModel.IsFiniteGL := ‹_›
    have : (ofKripkeBoxdot M.toModel).toModel.IsTree := ‹_›
    exact ofKripkeBoxdot.forces_iff.mp <| h (ofKripkeBoxdot M.toModel) M.root M.root_rel

/-- - [MBS25] -/
theorem iff_valid_provabilityModel : 𝐆𝐋 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (P : ProvabilityModel κ α) [P.IsClassical]
      [P.IsFull {A | A.Modalized}] [P.ClosedUnderLöb], P ⊧ A := by
  constructor
  · exact fun h κ _ P _ _ _ ↦ (stronglySound_GL A h).1
  · intro h
    apply iff_root_forces_provabilityModel.mpr
    intro κ _ P _ _ _ _ _ _ r _
    exact h P r

end Logic.GL

end FFL.ProvabilityLogic

end
