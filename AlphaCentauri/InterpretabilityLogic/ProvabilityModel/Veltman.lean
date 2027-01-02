module

public import AlphaCentauri.InterpretabilityLogic.ProvabilityModel.ILM
public import AlphaCentauri.Logic.ProvabilityModel.Generated

/-!
# Veltman models as provability models

The unravelling of a Veltman model, in which the relations `≺[w]` are turned into sets of formulas.

- [MBS25]
-/

@[expose] public section

namespace FFL.InterpretabilityLogic

open Entailment Formula Veltman Veltman.Model Veltman.Model.World

variable {κ α : Type*} [Nonempty κ]

namespace Veltman.Model

lemma World.isClassicalValuation {M : Model κ α} {x : M.World} :
    IsClassicalValuation (Forces M x) :=
  ⟨id, Iff.rfl⟩

/-- The nonempty finite `≺`-chains, listed from the last world back to the first. -/
abbrev Chain (M : Model κ α) : Type _ := {l : List M.World // l ≠ [] ∧ l.Pairwise (flip M.Rel)}

namespace Chain

variable {M : Model κ α}

instance : Nonempty M.Chain := ⟨⟨[Classical.arbitrary κ], by simp⟩⟩

/-- The last world of a chain. -/
def tip (σ : M.Chain) : M.World := σ.val.head σ.property.1

/-- The chain `σ` extended by a world that its last one sees. -/
def extend [IsTrans _ M.Rel] (σ : M.Chain) (x : M.World) (h : σ.tip ≺ x) : M.Chain :=
  ⟨x :: σ.val, by simp, List.pairwise_cons.mpr ⟨by
    obtain ⟨_ | ⟨y, l⟩, hne, hl⟩ := σ
    · exact absurd rfl hne
    · exact List.forall_mem_cons.mpr
        ⟨h, fun z hz ↦ _root_.trans (r := M.Rel) (List.rel_of_pairwise_cons hl hz) h⟩,
    σ.property.2⟩⟩

instance [Finite κ] [IsTrans _ M.Rel] [IsConverseWellFounded _ M.Rel] : Finite M.Chain := by
  have h₁ : Std.Irrefl M.Rel := ConverseWellFounded.irrefl
  have : Std.Irrefl (flip M.Rel) := ⟨h₁.irrefl⟩
  have : Std.Antisymm (flip M.Rel) :=
    ⟨fun _ _ h h' ↦ absurd (_root_.trans (r := M.Rel) h h') (h₁.irrefl _)⟩
  exact Finite.of_injective (fun σ : M.Chain ↦ {x | x ∈ σ.val}) fun σ τ h ↦
    Subtype.ext <| σ.property.2.eq_of_mem_iff τ.property.2 <| Set.ext_iff.mp h

end Chain

end Veltman.Model

namespace ProvabilityModel

/-- The unravelling of a Veltman model `M` as a provability model. A chain sees the chains that
extend it by one world, and the set of a chain ending in `x`, `y` consists of the formulas forced at
every `z` with `y ≺[x] z`.

- [MBS25]
-/
def ofVeltman (M : Model κ α) : ProvabilityModel M.Chain α where
  Rel' σ τ := ∃ x, τ.val = x :: σ.val
  Val' σ a := M σ.tip a
  theory τ := {A | ∀ x y l, τ.val = y :: x :: l → ∀ z, y ≺[x] z → z ⊩[M] A}

namespace ofVeltman

open ProvabilityLogic.Kripke.Model (Rel)
open FFL.ProvabilityModel

variable {M : Model κ α} {σ τ : (ofVeltman M).World} {A : Formula α}

lemma provable_iff (h : (ofVeltman M).Rel' σ τ) :
    (ofVeltman M).theory τ ⊢ A ↔ ∀ x : M.World, Chain.tip τ ≺[Chain.tip σ] x → x ⊩[M] A := by
  obtain ⟨_ | ⟨x, l⟩, hne, hl⟩ := σ
  · exact absurd rfl hne
  · obtain ⟨_, hne', hl'⟩ := τ
    obtain ⟨y, rfl⟩ := h
    constructor
    · exact fun h ↦ h x y l rfl
    · rintro h _ _ _ ⟨⟩
      exact h

lemma rel_tip (h : (ofVeltman M).Rel' σ τ) : Chain.tip σ ≺ Chain.tip τ := by
  obtain ⟨_, hne', hl'⟩ := τ
  obtain ⟨y, rfl⟩ := h
  exact List.rel_of_pairwise_cons hl' <| List.head_mem _

instance [IsConverseWellFounded _ M.Rel] : IsConverseWellFounded _ (ofVeltman M).Rel' where
  cwf := Subrelation.wf (fun h ↦ rel_tip h) <|
    InvImage.wf Chain.tip <| IsConverseWellFounded.cwf (rel := M.Rel)

instance : IsTreeRel (ofVeltman M).Rel' where
  tree := by
    rintro _ σ τ ⟨x, h⟩ ⟨y, h'⟩
    exact .inl <| Subtype.ext <| (List.cons.inj <| h.symm.trans h').2

instance : (ofVeltman M).IsClassical where
  cl {τ} := by
    rintro ⟨σ, h⟩
    apply Entailment.Cl.of_forall_iff
      (v := fun (x : {x : M.World // Chain.tip τ ≺[Chain.tip σ] x}) A ↦ x.val ⊩[M] A)
      fun _ ↦ isClassicalValuation
    intro A
    rw [provable_iff h]
    exact ⟨fun h x ↦ h x.val x.property, fun h x hx ↦ h ⟨x, hx⟩⟩

lemma forces_iff [M.IsILM] : σ ⊩[ofVeltman M] A ↔ Chain.tip σ ⊩[M] A := by
  induction A generalizing σ with
  | atom | falsum => rfl
  | imp A B ihA ihB => exact imp_congr ihA ihB
  | box A =>
    constructor
    · intro h x Rx
      exact (provable_iff ⟨x, rfl⟩).mp (h (Chain.extend σ x Rx) ⟨x, rfl⟩) x <| s_refl Rx
    · intro h τ Rστ
      exact (provable_iff Rστ).mpr fun x hx ↦ h x <| rel_of_s_right hx
  | rhd A B =>
    constructor
    · intro h x Rx hA
      by_contra! hB
      have h₁ := (provable_iff ⟨x, rfl⟩).mp <| h (Chain.extend σ x Rx) ⟨x, rfl⟩ ⊥ <|
        (provable_iff ⟨x, rfl⟩).mpr fun y hy hyB ↦ absurd hyB <| hB y hy
      obtain ⟨y, _, hy⟩ := forces_dia.mp <| h₁ x (s_refl Rx) hA
      exact hy
    · intro h τ Rστ E hE
      apply (provable_iff Rστ).mpr
      intro x hx hA
      by_contra hxE
      have h₁ : Chain.tip σ ⊩[M] (A ⋏ □(∼E)) ▷ (B ⋏ □(∼E)) := forces_axiomM h
      obtain ⟨y, hxy, hy⟩ := h₁ x (rel_of_s_right hx) <|
        World.forces_and.mpr ⟨hA, not_not.mp hxE⟩
      obtain ⟨hyB, hyE⟩ := World.forces_and.mp hy
      exact (provable_iff Rστ).mp hE y (s_trans hx hxy) hyB hyE

instance [M.IsILM] : (ofVeltman M).IsFull Set.univ where
  provable_of_plusForces := by
    rintro τ A _ ⟨σ, Rστ, h⟩
    apply (provable_iff Rστ).mpr
    intro x hx
    exact forces_iff.mp <| h (Chain.extend σ x <| rel_of_s_right hx) <| .single ⟨x, rfl⟩

instance [M.IsILM] : (ofVeltman M).IsLocallySound where
  forces_of_provable := by
    rintro τ A ⟨σ, Rστ⟩ h
    exact forces_iff.mpr <| (provable_iff Rστ).mp h _ <| s_refl <| rel_tip Rστ

instance [M.IsJ2] [M.IsJ5] : (ofVeltman M).ClosedUnderNec where
  nec := by
    rintro τ A ⟨σ, Rστ⟩ hA
    apply (provable_iff Rστ).mpr
    intro x hx y Rxy
    exact (provable_iff Rστ).mp hA y <|
      IsJ2.s_trans hx <| IsJ5.s_of_rel (IsJ4.rel_of_s_right hx) Rxy

end ofVeltman

end ProvabilityModel

namespace Logic.ILM

open FFL.ProvabilityModel ProvabilityModel

variable {α : Type} {A : Formula α}

/-- - [MBS25] -/
theorem iff_valid_finite_provabilityModel : 𝐈𝐋𝐌 ⊢ A ↔
    ∀ {κ : Type} [Nonempty κ] [Finite κ] (P : ProvabilityModel κ α)
      [IsConverseWellFounded _ P.Rel'] [IsTreeRel P.Rel'] [P.IsClassical] [P.IsFull Set.univ]
      [P.IsLocallySound] [P.ClosedUnderNec], P ⊧ A := by
  constructor
  · exact fun h κ _ _ P _ _ _ _ _ _ ↦ (stronglySound_ILM A h).1
  · intro h
    apply iff_valid_finite.mpr
    intro κ _ _ M _ x
    exact ofVeltman.forces_iff.mp <| h (ofVeltman M) ⟨[x], by simp⟩

/-- - [MBS25] -/
theorem iff_valid_provabilityModel : 𝐈𝐋𝐌 ⊢ A ↔
    ∀ {κ : Type} [Nonempty κ] (P : ProvabilityModel κ α) [P.IsClassical]
      [P.IsFull {A | A.Modalized}] [P.ClosedUnderLöb], P ⊧ A := by
  constructor
  · exact fun h κ _ P _ _ _ ↦ (stronglySound_ILM A h).1
  · intro h
    apply iff_valid_finite_provabilityModel.mpr
    exact fun P ↦ h P

end Logic.ILM

end FFL.InterpretabilityLogic

end
