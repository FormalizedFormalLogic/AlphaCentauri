module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Basic

/-!
# Provability models for intuitionistic modal logic

Kripke models in which every world carries a set of formulas, and `□A` is forced at a world if `A`
belongs to the sets of all accessible worlds.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Kripke.Model

/-- A provability model: a Kripke model with a set `theory x` of formulas for every world `x`.

- [Moj22]
-/
structure ProvabilityModel (κ α : Type*) extends Kripke.Model κ α where
  theory : κ → Logic α

namespace ProvabilityModel

variable {κ α : Type*} {P : ProvabilityModel κ α} {x y : P.World} {a : α} {A B : Formula α}
  {𝔸 Γ Δ : Set (Formula α)}

/-! ### Forcing -/

/-- Forcing in a provability model: as in the Kripke model, except that `□A` is forced at `x` if
`A` belongs to `P.theory y` for every `y` with `x ⊏ y`. -/
@[grind]
def Forces (P : ProvabilityModel κ α) (x : P.World) : Formula α → Prop
  | #a       => P.Val' x a
  | ⊥        => False
  | .and A B => Forces P x A ∧ Forces P x B
  | .or A B  => Forces P x A ∨ Forces P x B
  | .imp A B => ∀ y : P.World, x ≼ y → Forces P y A → Forces P y B
  | .box A   => ∀ y : P.World, x ⊏ y → P.theory y ⊢ A

scoped notation:55 x:56 " ⊩[" P "] " A:56 => Forces P x A

scoped notation:55 x:56 " ⊮[" P "] " A:56 => ¬Forces P x A

@[simp, grind =] lemma forces_atom : x ⊩[P] #a ↔ P.Val' x a := Iff.rfl

@[simp, grind .] lemma not_forces_bot : x ⊮[P] ⊥ := id

@[simp, grind .] lemma forces_top : x ⊩[P] ⊤ := fun _ _ ↦ id

@[grind =] lemma forces_and : x ⊩[P] A ⋏ B ↔ x ⊩[P] A ∧ x ⊩[P] B := Iff.rfl

@[grind =] lemma forces_or : x ⊩[P] A ⋎ B ↔ x ⊩[P] A ∨ x ⊩[P] B := Iff.rfl

@[grind =]
lemma forces_imp : x ⊩[P] A 🡒 B ↔ ∀ y : P.World, x ≼ y → y ⊩[P] A → y ⊩[P] B := Iff.rfl

@[grind =] lemma forces_neg : x ⊩[P] ∼A ↔ ∀ y : P.World, x ≼ y → y ⊮[P] A := Iff.rfl

@[grind =] lemma forces_box : x ⊩[P] □A ↔ ∀ y : P.World, x ⊏ y → P.theory y ⊢ A := Iff.rfl

@[grind =]
lemma not_forces_box : x ⊮[P] □A ↔ ∃ y : P.World, x ⊏ y ∧ P.theory y ⊬ A := by
  simp [forces_box, Unprovable]

@[grind →]
lemma Forces.mono (Rxy : x ≼ y) (h : x ⊩[P] A) : y ⊩[P] A := by
  induction A generalizing x y with
  | atom a => exact P.val_persistent Rxy h
  | falsum => exact h
  | and A B ihA ihB => exact ⟨ihA Rxy h.1, ihB Rxy h.2⟩
  | or A B ihA ihB => exact h.imp (ihA Rxy) (ihB Rxy)
  | imp A B => exact fun z Ryz ↦ h z (P.iRel_trans Rxy Ryz)
  | box A => exact fun z Ryz ↦ h z (P.mRel_of_iRel_mRel Rxy Ryz)

/-- Only the sets of the worlds that `x` sees matter for forcing at `x`. -/
lemma forces_congr {K : Kripke.Model κ α} {T T' : κ → Logic α} {x : κ}
    (h : ∀ y, K.MRel' x y → T y = T' y) : x ⊩[⟨K, T⟩] A ↔ x ⊩[⟨K, T'⟩] A := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr (ihA h) (ihB h)
  | or A B ihA ihB => exact or_congr (ihA h) (ihB h)
  | imp A B ihA ihB =>
    apply forall₂_congr
    intro y Rxy
    have h₁ : ∀ z, K.MRel' y z → T z = T' z := fun z Ryz ↦ h z <| K.mRel_of_iRel_mRel Rxy Ryz
    exact imp_congr (ihA h₁) (ihB h₁)
  | box A => exact forall₂_congr fun y Rxy ↦ iff_of_eq <| congrArg (· ⊢ A) <| h y Rxy

lemma int_setOf_forces (P : ProvabilityModel κ α) (X : Set P.World) :
    Entailment.Int ({A | ∀ x ∈ X, x ⊩[P] A} : Logic α) :=
  Logic.int_setOf_forces (F := Forces P) P.iRel_refl P.iRel_trans Forces.mono not_forces_bot
    forces_and forces_or forces_imp X

instance : Semantics (ProvabilityModel κ α) (Formula α) :=
  ⟨fun P A ↦ ∀ x : P.World, x ⊩[P] A⟩

@[grind =] lemma models_iff : P ⊧ A ↔ ∀ x : P.World, x ⊩[P] A := Iff.rfl

/-! ### Strong forcing -/

/-- `A` is forced at every world reachable from `x` by `⊏`, `x` included. -/
def StronglyForces (P : ProvabilityModel κ α) (x : P.World) (A : Formula α) : Prop :=
  ∀ y : P.World, Relation.ReflTransGen P.MRel' x y → y ⊩[P] A

/-- For some `u ⊏ x`, `A` is forced at every world reachable from `u` by `⊏` in at least one
step. -/
def PlusForces (P : ProvabilityModel κ α) (x : P.World) (A : Formula α) : Prop :=
  ∃ u : P.World, u ⊏ x ∧ ∀ v : P.World, Relation.TransGen P.MRel' u v → v ⊩[P] A

scoped notation:55 x:56 " ⊩*[" P "] " A:56 => StronglyForces P x A

scoped notation:55 x:56 " ⊩⁺[" P "] " A:56 => PlusForces P x A

@[grind →]
lemma PlusForces.isAccessible (h : x ⊩⁺[P] A) : IsAccessible x :=
  let ⟨u, Rux, _⟩ := h
  ⟨u, Rux⟩

@[grind →]
lemma StronglyForces.forces (h : x ⊩*[P] A) : x ⊩[P] A := h x .refl

@[grind →]
lemma PlusForces.stronglyForces (h : x ⊩⁺[P] A) : x ⊩*[P] A := by
  obtain ⟨u, Rux, h⟩ := h
  intro y Rxy
  exact h y <| .head' Rux Rxy

@[grind →]
lemma StronglyForces.mono (Rxy : x ≼ y) (h : x ⊩*[P] A) : y ⊩*[P] A := by
  intro z Ryz
  rcases Relation.ReflTransGen.cases_head Ryz with rfl | ⟨w, Ryw, Rwz⟩
  · exact h.forces.mono Rxy
  · exact h z <| .head (P.mRel_of_iRel_mRel Rxy Ryw) Rwz

lemma StronglyForces.of_reflTransGen (Rxy : Relation.ReflTransGen P.MRel' x y) (h : x ⊩*[P] A) :
    y ⊩*[P] A := fun z Ryz ↦ h z <| Rxy.trans Ryz

lemma stronglyForces_congr {K : Kripke.Model κ α} {T T' : κ → Logic α} {x : κ}
    (h : ∀ y, Relation.TransGen K.MRel' x y → T y = T' y) :
    x ⊩*[⟨K, T⟩] A ↔ x ⊩*[⟨K, T'⟩] A :=
  forall₂_congr fun _ Rxy ↦ forces_congr fun z Ryz ↦ h z <| .tail' Rxy Ryz

/-- In a transitive model, if `u` is an immediate predecessor of `x`, then `x ⊩⁺[P] A` means that
`A` is forced at every world seen by `u`. -/
lemma plusForces_iff_of_isImmediatePredecessor [IsTrans κ P.MRel'] {u : P.World}
    (h : IsImmediatePredecessor u x) :
    x ⊩⁺[P] A ↔ ∀ v : P.World, u ⊏ v → v ⊩[P] A := by
  constructor
  · rintro ⟨w, Rwx, hw⟩ v Ruv
    exact hw v <| .single <| mRel_of_reaches_mRel (h.reaches Rwx) Ruv
  · intro hu
    use u, h.mRel
    intro v Ruv
    rw [Relation.transGen_eq_self] at Ruv
    exact hu v Ruv

/-! ### Fullness -/

/-- Every `A` in `Γ` with `x ⊩⁺[P] A` belongs to `P.theory x`. -/
def IsFull (P : ProvabilityModel κ α) (Γ : Set (Formula α)) : Prop :=
  ∀ A ∈ Γ, ∀ x : P.World, x ⊩⁺[P] A → P.theory x ⊢ A

/-- Every `A` in `Γ` with `x ⊩*[P] A` belongs to `P.theory x`, for accessible `x`. -/
def IsStronglyFull (P : ProvabilityModel κ α) (Γ : Set (Formula α)) : Prop :=
  ∀ A ∈ Γ, ∀ x : P.World, IsAccessible x → x ⊩*[P] A → P.theory x ⊢ A

lemma IsFull.of_subset (h : Γ ⊆ Δ) (hΔ : P.IsFull Δ) : P.IsFull Γ :=
  fun A hA ↦ hΔ A (h hA)

lemma IsStronglyFull.of_subset (h : Γ ⊆ Δ) (hΔ : P.IsStronglyFull Δ) : P.IsStronglyFull Γ :=
  fun A hA ↦ hΔ A (h hA)

@[grind →]
lemma IsStronglyFull.isFull (hΓ : P.IsStronglyFull Γ) : P.IsFull Γ :=
  fun A hA x h ↦ hΓ A hA x h.isAccessible h.stronglyForces

/-! ### Properties of the sets of formulas -/

/-- The set of an accessible world contains only formulas forced there. -/
def IsLocallySound (P : ProvabilityModel κ α) : Prop :=
  ∀ x : P.World, IsAccessible x → ∀ A, P.theory x ⊢ A → x ⊩[P] A

/-- The set of every accessible world contains the theorems of intuitionistic logic and is closed
under modus ponens. -/
def IsIntuitionistic (P : ProvabilityModel κ α) : Prop :=
  ∀ x : P.World, IsAccessible x → Entailment.Int (P.theory x)

def ClosedUnderNec (P : ProvabilityModel κ α) : Prop :=
  ∀ x : P.World, IsAccessible x → ∀ A, P.theory x ⊢ A → P.theory x ⊢ □A

/-- - [Moj22] -/
theorem IsLocallySound.forces_iff_stronglyForces (hP : P.IsLocallySound) (h : P ⊧ A 🡒 □A) :
    x ⊩[P] A ↔ x ⊩*[P] A := by
  constructor
  · intro hA y Rxy
    induction Rxy with
    | refl => exact hA
    | tail _ Ryz ih => exact hP _ ⟨_, Ryz⟩ A <| h _ _ (P.iRel_refl _) ih _ Ryz
  · exact StronglyForces.forces

/-- - [Moj22] -/
theorem IsLocallySound.provable_iff_forces (hP : P.IsLocallySound) (hΔ : P.IsStronglyFull Δ)
    (hA : A ∈ Δ) (h : P ⊧ A 🡒 □A) (hx : IsAccessible x) : P.theory x ⊢ A ↔ x ⊩[P] A :=
  ⟨hP x hx A, fun h₁ ↦ hΔ A hA x hx <| (hP.forces_iff_stronglyForces h).mp h₁⟩

/-! ### Soundness -/

/-- Every theorem of `L` is forced at every world and belongs to the set of every accessible
world. -/
def StronglySound (P : ProvabilityModel κ α) (L : Logic α) : Prop :=
  ∀ A, L ⊢ A → P ⊧ A ∧ ∀ x : P.World, IsAccessible x → P.theory x ⊢ A

lemma StronglySound.sound {L : Logic α} (h : P.StronglySound L) : Sound L P :=
  ⟨fun hA ↦ (h _ hA).1⟩

lemma forces_of_normalOf (hP : P.IsIntuitionistic) (h𝔸 : ∀ A ∈ 𝔸, x ⊩[P] A)
    (hT : ∀ y : P.World, x ⊏ y → ∀ A, Logic.normalOf 𝔸 ⊢ A → P.theory y ⊢ A)
    (h : Logic.normalOf 𝔸 ⊢ A) : x ⊩[P] A := by
  have := P.int_setOf_forces {x}
  have h₁ : ({A | ∀ y ∈ ({x} : Set κ), y ⊩[P] A} : Logic α) ⊢ A := by
    apply Logic.normalOf.minimal _ _ _ h
    · rintro B hB _ rfl
      exact h𝔸 B hB
    · intro B C _ _ y _ h₁ z Ryz h₂ w Rzw
      have := hP w ⟨z, Rzw⟩
      exact h₁ w (P.mRel_of_iRel_mRel Ryz Rzw) ⨀ h₂ w Rzw
    · rintro B hB _ _ rfl y Rxy
      exact hT y Rxy B hB
  exact h₁ x rfl

/-- `Logic.normalOf 𝔸` is strongly sound if the formulas in `𝔸` are forced at every world `x` for
which the sets of all worlds `y` with `x ⊏ y` contain `Logic.normalOf 𝔸`. -/
theorem stronglySound_normalOf [IsConverseWellFounded κ P.MRel'] (hP : P.IsIntuitionistic)
    (hN : P.ClosedUnderNec) (hΔ : (Logic.normalOf 𝔸).IsAxiomatizing Δ) (hF : P.IsFull Δ)
    (h𝔸 : ∀ x : P.World, (∀ y : P.World, x ⊏ y → ∀ A, Logic.normalOf 𝔸 ⊢ A → P.theory y ⊢ A) →
      ∀ A ∈ 𝔸, x ⊩[P] A) :
    P.StronglySound (Logic.normalOf 𝔸) := by
  have h₁ (x y : P.World) (Rxy : x ⊏ y) (A) (hA : Logic.normalOf 𝔸 ⊢ A) : P.theory y ⊢ A := by
    induction x using (IsConverseWellFounded.cwf (rel := P.MRel')).transGen.induction
      generalizing y A with
    | _ x ih =>
      have := hP y ⟨x, Rxy⟩
      apply hΔ.provable_of _ (hN y ⟨x, Rxy⟩) hA
      intro B hB hLB
      apply hF B hB y
      use x, Rxy
      intro z Rxz
      replace ih := ih z (Relation.transGen_swap.mpr Rxz)
      exact forces_of_normalOf hP (h𝔸 z ih) ih hLB
  exact fun A hA ↦ ⟨fun x ↦ forces_of_normalOf hP (h𝔸 x (h₁ x)) (h₁ x) hA,
    fun y ⟨x, Rxy⟩ ↦ h₁ x y Rxy A hA⟩

end ProvabilityModel

end FFL.IntuitionisticProvabilityLogic

end
