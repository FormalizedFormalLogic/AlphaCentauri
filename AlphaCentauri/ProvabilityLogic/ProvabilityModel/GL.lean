module

public import AlphaCentauri.ProvabilityLogic.Formula
public import AlphaCentauri.ProvabilityLogic.MaximalConsistentTheory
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

/-! ### Strong completeness -/

open MaximalConsistentTheory

namespace ProvabilityModel

variable {α : Type*} {A : Formula α}

variable (α) in
/-- The worlds are the pairs `(Γ, Δ)` of maximal consistent sets, of which `Δ` decides the atoms.
Such a pair sees the pairs `(Δ, Θ)` with `Θ` a successor of `Δ`, and the set of `(Γ, Δ)` consists of
the formulas that belong to all successors of `Γ`. -/
def canonicalModel : ProvabilityModel
    (MaximalConsistentTheory (𝐆𝐋 : Logic α) × MaximalConsistentTheory (𝐆𝐋 : Logic α)) α where
  Rel' x y := x.snd = y.fst ∧ Successor x.snd y.snd
  Val' x a := #a ∈ x.snd
  theory x := {A | ∀ Γ, Successor x.fst Γ → A ∈ Γ}

namespace canonicalModel

lemma provable_iff {x : (canonicalModel α).World} :
    (canonicalModel α).theory x ⊢ A ↔ □A ∈ x.fst :=
  box_mem_iff.symm

lemma forces_iff {x : (canonicalModel α).World} : x ⊩[canonicalModel α] A ↔ A ∈ x.snd := by
  induction A with
  | atom a => rfl
  | falsum => exact iff_of_false id bot_not_mem
  | imp A B ihA ihB => exact (imp_congr ihA ihB).trans imp_mem_iff.symm
  | box A =>
    constructor
    · intro h
      exact box_mem_iff.mpr fun Γ hΓ ↦ h (x.snd, Γ) ⟨rfl, hΓ⟩ Γ hΓ
    · rintro h y ⟨hxy, _⟩
      exact provable_iff.mpr <| hxy ▸ h

instance : (canonicalModel α).IsClassical where
  cl {x} _ := .of_forall_iff (v := fun (Γ : {Γ // Successor x.fst Γ}) A ↦ A ∈ Γ.val)
    (fun _ ↦ isClassicalValuation) fun _ ↦ ⟨fun h Γ ↦ h Γ.val Γ.property, fun h Γ hΓ ↦ h ⟨Γ, hΓ⟩⟩

instance : (canonicalModel α).IsFull Set.univ where
  provable_of_plusForces {x A} _ h Γ hΓ := by
    obtain ⟨y, ⟨hyx, _⟩, h⟩ := h
    exact forces_iff.mp <| h (x.fst, Γ) <| .single ⟨hyx, hyx ▸ hΓ⟩

instance : (canonicalModel α).ClosedUnderLöb where
  löb _ h := provable_iff.mpr <| mem_of_imp Logic.GL.axiomL <| provable_iff.mp h

end canonicalModel

end ProvabilityModel

open ProvabilityModel

universe u

variable {α : Type u} {X : Set (Formula α)} {A : Formula α}

/-- - [MBS25] -/
theorem Logic.GL.provable_context_iff_provabilityModel : X *⊢[𝐆𝐋] A ↔
    ∀ {κ : Type u} [Nonempty κ] (P : ProvabilityModel κ α) [P.IsClassical]
      [P.IsFull {A | A.Modalized}] [P.ClosedUnderLöb],
      ∀ x : P.World, (∀ B ∈ X, x ⊩[P] B) → x ⊩[P] A := by
  constructor
  · exact fun h κ _ P _ _ _ x hX ↦
      forces_of_context (fun B hB ↦ (stronglySound_GL B hB).1 x) hX h
  · contrapose!
    intro h
    obtain ⟨Γ, hΓ, hA⟩ := exists_not_mem_of_unprovable h
    use MaximalConsistentTheory (𝐆𝐋 : Logic α) × MaximalConsistentTheory (𝐆𝐋 : Logic α),
      inferInstance, canonicalModel α, inferInstance, inferInstance, inferInstance, (Γ, Γ)
    exact ⟨fun B hB ↦ canonicalModel.forces_iff.mpr <| hΓ hB,
      fun h ↦ hA <| canonicalModel.forces_iff.mp h⟩

end FFL.ProvabilityLogic

end
