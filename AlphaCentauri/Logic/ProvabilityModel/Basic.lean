module

public import AlphaCentauri.Logic.Valuation
public import AlphaCentauri.ProvabilityLogic.Kripke.Basic

/-!
# Provability models

Kripke models in which every world carries a set of formulas, and `□φ` is forced at a world if `φ`
belongs to the sets of all worlds that it sees. The formulas are those of an arbitrary language with
`□`.

- [MBS25]
-/

@[expose] public section

namespace FFL

open Entailment ProvabilityLogic.Kripke.Model

/-- A Kripke model with a set `theory x` of formulas for every world `x`. Only the sets of
accessible worlds matter.

- [MBS25]
-/
structure ProvabilityModel (κ : Type*) [Nonempty κ] (α F : Type*) extends
    ProvabilityLogic.Kripke.Model κ α where
  theory : toModel.World → Set F

/-- A forcing relation between the worlds of provability models and the formulas `F` with atoms in
`α`: the connectives are classical, `□φ` is forced at `x` if `φ` belongs to the sets of all worlds
that `x` sees, and only the sets of these worlds matter.

- [MBS25]
-/
class ProvabilityForcing.{w, u, v} (α : outParam (Type u)) (F : Type v) [LogicalConnective F]
    [LogicalNeutral F] [Box F] [Entailment (Set F) F] where
  Forces {κ : Type w} [Nonempty κ] (P : ProvabilityModel κ α F) (x : P.World) : F → Prop
  provable_iff_mem {L : Set F} {φ : F} : L ⊢ φ ↔ φ ∈ L
  isClassicalValuation {κ : Type w} [Nonempty κ] {P : ProvabilityModel κ α F} {x : P.World} :
    IsClassicalValuation (Forces P x)
  forces_box_iff {κ : Type w} [Nonempty κ] {P : ProvabilityModel κ α F} {x : P.World} {φ : F} :
    Forces P x (□φ) ↔ ∀ y : P.World, x ≺ y → P.theory y ⊢ φ
  congr {κ : Type w} [Nonempty κ] {M : ProvabilityLogic.Kripke.Model κ α}
    {T T' : M.World → Set F} {x : M.World} :
    (∀ y, x ≺ y → T y = T' y) → Forces ⟨M, T⟩ x = Forces ⟨M, T'⟩ x

/-- `Φ` contains all boxed formulas and is closed under `🡒`, as the set of the formulas without
atoms outside the boxes. -/
class IsModalizedSet {F : Type*} [LogicalConnective F] [Box F] (Φ : Set F) : Prop where
  box_mem (φ : F) : □φ ∈ Φ
  imp_mem {φ ψ : F} : φ ∈ Φ → ψ ∈ Φ → φ 🡒 ψ ∈ Φ

namespace ProvabilityModel

section

variable {κ α F : Type*} [Nonempty κ] {P : ProvabilityModel κ α F} {x y : P.World}

/-- Some world sees `x`. -/
def IsAccessible (x : P.World) : Prop := ∃ y : P.World, y ≺ x

@[grind →]
lemma isAccessible_of_rel (h : x ≺ y) : IsAccessible y := ⟨x, h⟩

end

universe w u v

variable {κ : Type w} {α : Type u} {F : Type v} [Nonempty κ] [LogicalConnective F]
  [LogicalNeutral F] [Box F] [Entailment (Set F) F] [ProvabilityForcing.{w} α F]
  {P : ProvabilityModel κ α F} {x y : P.World} {φ ψ : F} {Φ Ψ : Set F}

/-! ### Forcing -/

scoped notation:55 x:56 " ⊩[" P "] " φ:56 => ProvabilityForcing.Forces P x φ

scoped notation:55 x:56 " ⊮[" P "] " φ:56 => ¬ProvabilityForcing.Forces P x φ

lemma isClassicalValuation : IsClassicalValuation (x ⊩[P] ·) :=
  ProvabilityForcing.isClassicalValuation

@[simp, grind .]
lemma not_forces_bot : x ⊮[P] ⊥ := isClassicalValuation.bot

@[grind =]
lemma forces_imp : x ⊩[P] φ 🡒 ψ ↔ x ⊮[P] φ ∨ x ⊩[P] ψ :=
  isClassicalValuation.imp_iff.trans imp_iff_not_or

@[grind =]
lemma forces_box : x ⊩[P] □φ ↔ ∀ y : P.World, x ≺ y → P.theory y ⊢ φ :=
  ProvabilityForcing.forces_box_iff

@[grind =]
lemma not_forces_box : x ⊮[P] □φ ↔ ∃ y : P.World, x ≺ y ∧ P.theory y ⊬ φ := by
  simp [forces_box, Unprovable]

section

variable [ŁukasiewiczAbbrev F]

@[simp, grind .]
lemma forces_top : x ⊩[P] ⊤ := isClassicalValuation.top

@[grind =]
lemma forces_neg : x ⊩[P] ∼φ ↔ x ⊮[P] φ := isClassicalValuation.neg_iff

@[grind =]
lemma forces_and : x ⊩[P] φ ⋏ ψ ↔ x ⊩[P] φ ∧ x ⊩[P] ψ := isClassicalValuation.and_iff

@[grind =]
lemma forces_or : x ⊩[P] φ ⋎ ψ ↔ x ⊩[P] φ ∨ x ⊩[P] ψ := isClassicalValuation.or_iff

lemma forces_of_context {S : Type*} [Entailment S F] {𝓢 : S} (h𝓢 : ∀ ψ, 𝓢 ⊢ ψ → x ⊩[P] ψ)
    (hΦ : ∀ ψ ∈ Φ, x ⊩[P] ψ) (h : Φ *⊢[𝓢] φ) : x ⊩[P] φ := by
  obtain ⟨Γ, hΓ, h⟩ := Context.provable_iff.mp h
  exact isClassicalValuation.imp_iff.mp (h𝓢 _ h) <|
    isClassicalValuation.conj₂_iff.mpr fun ψ hψ ↦ hΦ ψ <| hΓ ψ hψ

end

instance : Semantics (ProvabilityModel κ α F) F := ⟨fun P φ ↦ ∀ x : P.World, x ⊩[P] φ⟩

@[grind =]
lemma models_iff : P ⊧ φ ↔ ∀ x : P.World, x ⊩[P] φ := Iff.rfl

/-! ### Strong forcing -/

/-- `φ` is forced at every `y` with `x ≺^* y`. -/
def StronglyForces (P : ProvabilityModel κ α F) (x : P.World) (φ : F) : Prop :=
  ∀ y : P.World, x ≺^* y → y ⊩[P] φ

/-- For some `y ≺ x`, `φ` is forced at every `z` with `y ≺^+ z`.

- [MBS25]
-/
def PlusForces (P : ProvabilityModel κ α F) (x : P.World) (φ : F) : Prop :=
  ∃ y : P.World, y ≺ x ∧ ∀ z : P.World, y ≺^+ z → z ⊩[P] φ

scoped notation:55 x:56 " ⊩*[" P "] " φ:56 => StronglyForces P x φ

scoped notation:55 x:56 " ⊩⁺[" P "] " φ:56 => PlusForces P x φ

@[grind →]
lemma StronglyForces.forces (h : x ⊩*[P] φ) : x ⊩[P] φ := h x .refl

lemma StronglyForces.of_rel (h : x ⊩*[P] φ) (Rxy : x ≺ y) : y ⊩*[P] φ :=
  fun z Ryz ↦ h z <| .head Rxy Ryz

@[grind →]
lemma PlusForces.isAccessible (h : x ⊩⁺[P] φ) : IsAccessible x :=
  let ⟨y, Ryx, _⟩ := h
  ⟨y, Ryx⟩

@[grind →]
lemma PlusForces.stronglyForces (h : x ⊩⁺[P] φ) : x ⊩*[P] φ := by
  obtain ⟨y, Ryx, h⟩ := h
  intro z Rxz
  exact h z <| .head' Ryx Rxz

lemma plusForces_of_models (hx : IsAccessible x) (h : P ⊧ φ) : x ⊩⁺[P] φ :=
  let ⟨y, Ryx⟩ := hx
  ⟨y, Ryx, fun z _ ↦ h z⟩

/-! ### Properties of the sets of formulas -/

/-- Every `φ` in `Φ` with `x ⊩⁺[P] φ` belongs to `P.theory x`. For the set of the formulas without
atoms outside the boxes, the source calls this modal completeness.

- [MBS25]
-/
class IsFull (P : ProvabilityModel κ α F) (Φ : Set F) : Prop where
  provable_of_plusForces {x : P.World} {φ : F} : φ ∈ Φ → x ⊩⁺[P] φ → P.theory x ⊢ φ

lemma IsFull.of_subset [P.IsFull Ψ] (h : Φ ⊆ Ψ) : P.IsFull Φ :=
  ⟨fun hφ ↦ provable_of_plusForces (h hφ)⟩

instance [P.IsFull Set.univ] : P.IsFull Φ := .of_subset <| Set.subset_univ Φ

/-- The set of an accessible world contains only formulas forced there. -/
class IsLocallySound (P : ProvabilityModel κ α F) : Prop where
  forces_of_provable {x : P.World} {φ : F} : IsAccessible x → P.theory x ⊢ φ → x ⊩[P] φ

/-- The set of every accessible world contains the classical tautologies and is closed under modus
ponens. -/
class IsClassical (P : ProvabilityModel κ α F) : Prop where
  cl {x : P.World} : IsAccessible x → Entailment.Cl (P.theory x)

/-- The set of every accessible world is closed under necessitation. -/
class ClosedUnderNec (P : ProvabilityModel κ α F) : Prop where
  nec {x : P.World} {φ : F} : IsAccessible x → P.theory x ⊢ φ → P.theory x ⊢ □φ

/-- The set of every accessible world is closed under Löb's rule. -/
class ClosedUnderLöb (P : ProvabilityModel κ α F) : Prop where
  löb {x : P.World} {φ : F} : IsAccessible x → P.theory x ⊢ □φ 🡒 φ → P.theory x ⊢ φ

lemma forces_of_forces_box [P.IsLocallySound] (h : x ⊩[P] □φ) (Rxy : x ≺ y) : y ⊩[P] φ :=
  IsLocallySound.forces_of_provable (isAccessible_of_rel Rxy) (forces_box.mp h y Rxy)

lemma forces_axiomK [P.IsClassical] : x ⊩[P] □(φ 🡒 ψ) 🡒 □φ 🡒 □ψ := by
  simp only [isClassicalValuation.imp_iff, forces_box]
  intro h₁ h₂ y Rxy
  have := IsClassical.cl (isAccessible_of_rel Rxy)
  exact h₁ y Rxy ⨀ h₂ y Rxy

lemma forces_axiomFour [P.ClosedUnderNec] : x ⊩[P] □φ 🡒 □□φ := by
  simp only [isClassicalValuation.imp_iff, forces_box]
  exact fun h y Rxy ↦ ClosedUnderNec.nec (isAccessible_of_rel Rxy) (h y Rxy)

lemma forces_axiomL [P.ClosedUnderLöb] : x ⊩[P] □(□φ 🡒 φ) 🡒 □φ := by
  simp only [isClassicalValuation.imp_iff, forces_box]
  exact fun h y Rxy ↦ ClosedUnderLöb.löb (isAccessible_of_rel Rxy) (h y Rxy)

/-! ### Soundness -/

lemma IsFull.provable_of_models [P.IsFull Φ] (hφ : φ ∈ Φ) (h : P ⊧ φ) (hx : IsAccessible x) :
    P.theory x ⊢ φ :=
  provable_of_plusForces hφ <| plusForces_of_models hx h

section

variable [IsModalizedSet Φ] [P.IsClassical]

/-- Löb's rule gives necessitation in a model that is full for a set such as that of the formulas
without atoms outside the boxes. -/
lemma ClosedUnderNec.of_closedUnderLöb (hF : P.IsFull Φ) [P.ClosedUnderLöb] :
    P.ClosedUnderNec where
  nec {x φ} hx h := by
    have := IsClassical.cl hx
    have h₁ : P.theory x ⊢ □(φ ⋏ □φ) 🡒 □φ := by
      apply hF.provable_of_models
        (IsModalizedSet.imp_mem (IsModalizedSet.box_mem _) <| IsModalizedSet.box_mem _) _ hx
      intro y
      simp only [isClassicalValuation.imp_iff, forces_box]
      intro hy z Ryz
      have := IsClassical.cl (P := P) ⟨y, Ryz⟩
      exact K_left <| hy z Ryz
    have h₂ : P.theory x ⊢ φ ⋏ □φ := ClosedUnderLöb.löb hx <| by cl_prover [h, h₁]
    exact K_right h₂

/-- Necessitation gives Löb's rule in a conversely well-founded model that is full for a set such as
that of the formulas without atoms outside the boxes. -/
lemma ClosedUnderLöb.of_closedUnderNec (hF : P.IsFull Φ) [P.ClosedUnderNec]
    [IsConverseWellFounded _ P.Rel'] : P.ClosedUnderLöb where
  löb {x φ} hx h := by
    have hΦ : □(□φ 🡒 φ) 🡒 □φ ∈ Φ :=
      IsModalizedSet.imp_mem (IsModalizedSet.box_mem _) <| IsModalizedSet.box_mem _
    have h₁ : P ⊧ □(□φ 🡒 φ) 🡒 □φ := by
      intro x
      induction x using (IsConverseWellFounded.cwf (rel := P.Rel')).transGen.induction with
      | _ x ih =>
        simp only [isClassicalValuation.imp_iff, forces_box]
        intro h y Rxy
        have := IsClassical.cl (P := P) ⟨x, Rxy⟩
        have e₁ : P.theory y ⊢ □φ 🡒 φ := h y Rxy
        have e₂ : P.theory y ⊢ □(□φ 🡒 φ) 🡒 □φ := hF.provable_of_plusForces hΦ
          ⟨x, Rxy, fun z Rxz ↦ ih z <| Relation.transGen_swap.mpr Rxz⟩
        exact e₁ ⨀ (e₂ ⨀ ClosedUnderNec.nec ⟨x, Rxy⟩ e₁)
    have := IsClassical.cl hx
    exact h ⨀ (hF.provable_of_models hΦ h₁ hx ⨀ ClosedUnderNec.nec hx h)

end

/-- Every theorem of `L` is forced at every world and belongs to the set of every accessible
world. -/
def StronglySound (P : ProvabilityModel κ α F) (L : Set F) : Prop :=
  ∀ φ, L ⊢ φ → P ⊧ φ ∧ ∀ x : P.World, IsAccessible x → P.theory x ⊢ φ

lemma StronglySound.sound {L : Set F} (h : P.StronglySound L) : Sound L P :=
  ⟨fun hφ ↦ (h _ hφ).1⟩

end ProvabilityModel

end FFL

end
