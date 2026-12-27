module

public import Foundation.Logic.Disjunctive
public import Foundation.Propositional.Hilbert.Basic

/-!
# Sequent calculus of intuitionistic propositional logic

A cut-free single-succedent calculus of the `G3` family, whose left rules keep their principal
formula in the premises. Weakening, contraction and cut are admissible.

- [TS00]
-/

@[expose] public section

namespace FFL.Propositional

variable {α : Type*}

inductive LJ (α : Type*)
  | symbol

notation "𝐋𝐉⁰" => LJ.symbol

namespace LJ

abbrev Sequent (α : Type*) := Multiset (Formula α)

inductive Derivation : Sequent α → Formula α → Type _
/-- Identity rule -/
| identity {Γ : Sequent α} {a : α} : #a ∈ Γ → Derivation Γ #a
/-- Negative introduction of falsum -/
| falsum {Γ : Sequent α} {C : Formula α} : ⊥ ∈ Γ → Derivation Γ C
/-- Positive introduction of implication -/
| positiveImply {Γ : Sequent α} {A B : Formula α} :
  Derivation (Γ + ⦃A⦄) B → Derivation Γ (A 🡒 B)
/-- Negative introduction of implication -/
| negativeImply {Γ : Sequent α} {A B C : Formula α} :
  A 🡒 B ∈ Γ → Derivation Γ A → Derivation (Γ + ⦃B⦄) C → Derivation Γ C
/-- Positive introduction of conjunction -/
| positiveAnd {Γ : Sequent α} {A B : Formula α} :
  Derivation Γ A → Derivation Γ B → Derivation Γ (A ⋏ B)
/-- Negative introduction of conjunction -/
| negativeAnd {Γ : Sequent α} {A B C : Formula α} :
  A ⋏ B ∈ Γ → Derivation (Γ + ⦃A, B⦄) C → Derivation Γ C
/-- Positive introduction of disjunction (left) -/
| positiveOrLeft {Γ : Sequent α} {A B : Formula α} : Derivation Γ A → Derivation Γ (A ⋎ B)
/-- Positive introduction of disjunction (right) -/
| positiveOrRight {Γ : Sequent α} {A B : Formula α} : Derivation Γ B → Derivation Γ (A ⋎ B)
/-- Negative introduction of disjunction -/
| negativeOr {Γ : Sequent α} {A B C : Formula α} :
  A ⋎ B ∈ Γ → Derivation (Γ + ⦃A⦄) C → Derivation (Γ + ⦃B⦄) C → Derivation Γ C

infix:45 " ⊢ᴸᴶ⁰! " => Derivation

abbrev Derivable (Γ : Sequent α) (A : Formula α) : Prop := Nonempty (Γ ⊢ᴸᴶ⁰! A)

infix:45 " ⊢ᴸᴶ⁰ " => Derivable

notation:45 Γ:46 " ⊬ᴸᴶ⁰ " A:46 => ¬Derivable Γ A

attribute [local grind =] Multiset.subset_iff Multiset.mem_add Multiset.mem_atom_iff

variable {Γ Δ : Sequent α} {A B C : Formula α}

namespace Derivation

/-- Weakening and contraction of the antecedent at once. -/
def weakening {Γ Δ : Sequent α} {C : Formula α} (d : Γ ⊢ᴸᴶ⁰! C) (h : Γ ⊆ Δ := by grind) :
    Δ ⊢ᴸᴶ⁰! C :=
  match d with
  | identity ha => identity (h ha)
  | falsum hb => falsum (h hb)
  | positiveImply d => positiveImply d.weakening
  | negativeImply hi d₁ d₂ => negativeImply (h hi) d₁.weakening d₂.weakening
  | positiveAnd d₁ d₂ => positiveAnd d₁.weakening d₂.weakening
  | negativeAnd ha d => negativeAnd (h ha) d.weakening
  | positiveOrLeft d => positiveOrLeft d.weakening
  | positiveOrRight d => positiveOrRight d.weakening
  | negativeOr ho d₁ d₂ => negativeOr (h ho) d₁.weakening d₂.weakening

/-- The identity rule for an arbitrary formula. -/
def eta {Γ : Sequent α} : (A : Formula α) → (h : A ∈ Γ := by grind) → Γ ⊢ᴸᴶ⁰! A
  | #_, h => identity h
  | ⊥, h => falsum h
  | A ⋏ B, h => positiveAnd (negativeAnd h (eta A)) (negativeAnd h (eta B))
  | A ⋎ B, h => negativeOr h (positiveOrLeft (eta A)) (positiveOrRight (eta B))
  | A 🡒 B, h => positiveImply <| negativeImply (A := A) (B := B) (by grind) (eta A) (eta B)

/-! ### Elimination rules -/

def falsumElim {Γ : Sequent α} : Γ ⊢ᴸᴶ⁰! ⊥ → Γ ⊢ᴸᴶ⁰! C
  | falsum h => falsum h
  | negativeImply h d₁ d₂ => negativeImply h d₁ d₂.falsumElim
  | negativeAnd h d => negativeAnd h d.falsumElim
  | negativeOr h d₁ d₂ => negativeOr h d₁.falsumElim d₂.falsumElim

def implyInversion {Γ : Sequent α} : Γ ⊢ᴸᴶ⁰! A 🡒 B → Γ + ⦃A⦄ ⊢ᴸᴶ⁰! B
  | falsum h => falsum (by grind)
  | positiveImply d => d
  | negativeImply h d₁ d₂ =>
    negativeImply (Multiset.mem_add.mpr <| .inl h) d₁.weakening d₂.implyInversion.weakening
  | negativeAnd h d =>
    negativeAnd (Multiset.mem_add.mpr <| .inl h) d.implyInversion.weakening
  | negativeOr h d₁ d₂ =>
    negativeOr (Multiset.mem_add.mpr <| .inl h) d₁.implyInversion.weakening
      d₂.implyInversion.weakening

def andLeft {Γ : Sequent α} : Γ ⊢ᴸᴶ⁰! A ⋏ B → Γ ⊢ᴸᴶ⁰! A
  | falsum h => falsum h
  | positiveAnd d _ => d
  | negativeImply h d₁ d₂ => negativeImply h d₁ d₂.andLeft
  | negativeAnd h d => negativeAnd h d.andLeft
  | negativeOr h d₁ d₂ => negativeOr h d₁.andLeft d₂.andLeft

def andRight {Γ : Sequent α} : Γ ⊢ᴸᴶ⁰! A ⋏ B → Γ ⊢ᴸᴶ⁰! B
  | falsum h => falsum h
  | positiveAnd _ d => d
  | negativeImply h d₁ d₂ => negativeImply h d₁ d₂.andRight
  | negativeAnd h d => negativeAnd h d.andRight
  | negativeOr h d₁ d₂ => negativeOr h d₁.andRight d₂.andRight

/-- Elimination of a disjunction, given what to do with a derivation of either disjunct. -/
def orElim {Γ : Sequent α} (d : Γ ⊢ᴸᴶ⁰! A ⋎ B)
    (f : ∀ {Δ : Sequent α}, Γ ⊆ Δ → Δ ⊢ᴸᴶ⁰! A → Δ ⊢ᴸᴶ⁰! C)
    (g : ∀ {Δ : Sequent α}, Γ ⊆ Δ → Δ ⊢ᴸᴶ⁰! B → Δ ⊢ᴸᴶ⁰! C) : Γ ⊢ᴸᴶ⁰! C :=
  match d with
  | falsum h => falsum h
  | positiveOrLeft d => f (by grind) d
  | positiveOrRight d => g (by grind) d
  | negativeImply h d₁ d₂ =>
    negativeImply h d₁ <| d₂.orElim (fun h ↦ f (by grind)) (fun h ↦ g (by grind))
  | negativeAnd h d => negativeAnd h <| d.orElim (fun h ↦ f (by grind)) (fun h ↦ g (by grind))
  | negativeOr h d₁ d₂ =>
    negativeOr h (d₁.orElim (fun h ↦ f (by grind)) (fun h ↦ g (by grind)))
      (d₂.orElim (fun h ↦ f (by grind)) (fun h ↦ g (by grind)))

/-! ### Admissibility of cut -/

/-- A formula derivable from `Γ` can be cut from any antecedent contained in `Γ + ⦃A⦄`. -/
def cut [DecidableEq α] {Γ Δ : Sequent α} {A C : Formula α} (d : Γ ⊢ᴸᴶ⁰! A) (e : Δ ⊢ᴸᴶ⁰! C)
    (h : Δ ⊆ Γ + ⦃A⦄ := by grind) : Γ ⊢ᴸᴶ⁰! C :=
  match e with
  | identity (a := a) ha =>
    if h₁ : #a ∈ Γ then identity h₁ else
      have : A = #a := by grind
      this ▸ d
  | falsum hb =>
    if h₁ : ⊥ ∈ Γ then falsum h₁ else
      have : A = ⊥ := by grind
      (this ▸ d).falsumElim
  | positiveImply e => positiveImply <| d.weakening.cut e
  | positiveAnd e₁ e₂ => positiveAnd (d.cut e₁) (d.cut e₂)
  | positiveOrLeft e => positiveOrLeft (d.cut e)
  | positiveOrRight e => positiveOrRight (d.cut e)
  | negativeImply (A := A₁) (B := A₂) hi e₁ e₂ =>
    have e₁' : Γ ⊢ᴸᴶ⁰! A₁ := d.cut e₁
    have e₂' : Γ + ⦃A₂⦄ ⊢ᴸᴶ⁰! C := d.weakening.cut e₂
    if h₁ : A₁ 🡒 A₂ ∈ Γ then negativeImply h₁ e₁' e₂' else
      have : A = A₁ 🡒 A₂ := by grind
      have d' : Γ ⊢ᴸᴶ⁰! A₁ 🡒 A₂ := this ▸ d
      (e₁'.cut d'.implyInversion).cut e₂'
  | negativeAnd (A := A₁) (B := A₂) ha e =>
    have e' : Γ + ⦃A₁, A₂⦄ ⊢ᴸᴶ⁰! C := d.weakening.cut e
    if h₁ : A₁ ⋏ A₂ ∈ Γ then negativeAnd h₁ e' else
      have : A = A₁ ⋏ A₂ := by grind
      have d' : Γ ⊢ᴸᴶ⁰! A₁ ⋏ A₂ := this ▸ d
      have e'' : Γ + ⦃A₁⦄ ⊢ᴸᴶ⁰! C := d'.andRight.weakening.cut e'
      d'.andLeft.cut e''
  | negativeOr (A := A₁) (B := A₂) ho e₁ e₂ =>
    have e₁' : Γ + ⦃A₁⦄ ⊢ᴸᴶ⁰! C := d.weakening.cut e₁
    have e₂' : Γ + ⦃A₂⦄ ⊢ᴸᴶ⁰! C := d.weakening.cut e₂
    if h₁ : A₁ ⋎ A₂ ∈ Γ then negativeOr h₁ e₁' e₂' else
      have : A = A₁ ⋎ A₂ := by grind
      have d' : Γ ⊢ᴸᴶ⁰! A₁ ⋎ A₂ := this ▸ d
      d'.orElim (fun h d ↦ d.cut e₁') (fun h d ↦ d.cut e₂')
  termination_by (A.complexity, sizeOf e)

def modusPonens [DecidableEq α] (d₁ : Γ ⊢ᴸᴶ⁰! A 🡒 B) (d₂ : Γ ⊢ᴸᴶ⁰! A) : Γ ⊢ᴸᴶ⁰! B :=
  d₂.cut d₁.implyInversion

end Derivation

namespace Derivable

lemma weakening (h : Γ ⊢ᴸᴶ⁰ A) (hs : Γ ⊆ Δ) : Δ ⊢ᴸᴶ⁰ A := h.map (·.weakening hs)

lemma eta (h : A ∈ Γ) : Γ ⊢ᴸᴶ⁰ A := ⟨.eta A h⟩

lemma cut (h₁ : Γ ⊢ᴸᴶ⁰ A) (h₂ : Γ + ⦃A⦄ ⊢ᴸᴶ⁰ C) : Γ ⊢ᴸᴶ⁰ C := by
  classical
  exact h₁.map2 (·.cut ·) h₂

lemma modusPonens (h₁ : Γ ⊢ᴸᴶ⁰ A 🡒 B) (h₂ : Γ ⊢ᴸᴶ⁰ A) : Γ ⊢ᴸᴶ⁰ B :=
  h₂.cut <| h₁.map (·.implyInversion)

end Derivable

open Entailment

instance : Entailment (LJ α) (Formula α) where
  Entails _ A := 0 ⊢ᴸᴶ⁰ A

open Derivation in
instance : Entailment.Int (𝐋𝐉⁰ : LJ α) where
  mdp := Derivable.modusPonens
  neg_equiv := ⟨positiveAnd (positiveImply <| eta _) (positiveImply <| eta _)⟩
  verum := ⟨positiveImply (A := ⊥) (eta ⊥)⟩
  implyK := ⟨positiveImply <| positiveImply <| eta _⟩
  implyS {A B C} := by
    classical
    exact ⟨positiveImply <| positiveImply <| positiveImply <|
      ((eta (A 🡒 B 🡒 C)).modusPonens (eta A)).modusPonens <| (eta (A 🡒 B)).modusPonens (eta A)⟩
  and₁ {A B} := ⟨positiveImply (eta (A ⋏ B)).andLeft⟩
  and₂ {A B} := ⟨positiveImply (eta (A ⋏ B)).andRight⟩
  and₃ := ⟨positiveImply <| positiveImply <| positiveAnd (eta _) (eta _)⟩
  or₁ := ⟨positiveImply <| positiveOrLeft (eta _)⟩
  or₂ := ⟨positiveImply <| positiveOrRight (eta _)⟩
  or₃ {A B C} := by
    classical
    exact ⟨positiveImply <| positiveImply <| positiveImply <|
      negativeOr (A := A) (B := B) (by grind) ((eta (A 🡒 C)).modusPonens (eta A))
        ((eta (B 🡒 C)).modusPonens (eta B))⟩
  efq := ⟨positiveImply (eta ⊥).falsumElim⟩

/-- A sequent is derivable if and only if its succedent is provable in the Hilbert system from its
antecedent. -/
theorem derivable_iff : Γ ⊢ᴸᴶ⁰ A ↔ {B | B ∈ Γ} *⊢[(Hilbert.Int : Hilbert α)] A := by
  constructor
  · rintro ⟨d⟩
    induction d with
    | identity h => exact Context.by_axm h
    | falsum h => exact of_O <| Context.by_axm h
    | positiveImply _ ih => exact Context.deduct <| Context.weakening (by grind) ih
    | negativeImply h _ _ ih₁ ih₂ =>
      exact Context.deduct (Context.weakening (by grind) ih₂) ⨀ (Context.by_axm h ⨀ ih₁)
    | positiveAnd _ _ ih₁ ih₂ => exact K_intro ih₁ ih₂
    | negativeAnd h _ ih =>
      exact Context.deduct (Context.deduct <| Context.weakening (by grind) ih) ⨀
        K_left (Context.by_axm h) ⨀ K_right (Context.by_axm h)
    | positiveOrLeft _ ih => exact A_intro_left ih
    | positiveOrRight _ ih => exact A_intro_right ih
    | negativeOr h _ _ ih₁ ih₂ =>
      exact of_C_of_C_of_A (Context.deduct <| Context.weakening (by grind) ih₁)
        (Context.deduct <| Context.weakening (by grind) ih₂) (Context.by_axm h)
  · rintro ⟨Δ, hΔ, h⟩
    induction Δ generalizing A with
    | nil =>
      obtain ⟨p⟩ := FiniteContext.emptyPrf h
      suffices (𝐋𝐉⁰ : LJ α) ⊢ A from Derivable.weakening this (by simp)
      clear h
      induction p with
      | axm h =>
        obtain ⟨B, rfl⟩ := h
        exact efq
      | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
      | _ => simp
    | cons B Δ ih =>
      exact (ih (by grind) (FiniteContext.deduct h)).modusPonens <| .eta <| hΔ B <| by simp

/-- The sequent calculus proves exactly the theorems of intuitionistic propositional logic. -/
theorem provable_iff_provable_int : (𝐋𝐉⁰ : LJ α) ⊢ A ↔ (Hilbert.Int : Hilbert α) ⊢ A := by
  have h : {B : Formula α | B ∈ (0 : Sequent α)} = ∅ := by simp
  rw [Context.provable_iff_provable (𝓢 := (Hilbert.Int : Hilbert α)), ← h]
  exact derivable_iff

instance : (𝐋𝐉⁰ : LJ α) ≊ (Hilbert.Int : Hilbert α) :=
  Equiv.iff.mpr fun _ ↦ provable_iff_provable_int

instance : Disjunctive (𝐋𝐉⁰ : LJ α) where
  disjunctive := by
    rintro A B ⟨d⟩
    cases d with
    | positiveOrLeft d => exact .inl ⟨d⟩
    | positiveOrRight d => exact .inr ⟨d⟩
    | _ => simp_all

end LJ

/-- The disjunction property of intuitionistic propositional logic. -/
instance : Entailment.Disjunctive (Hilbert.Int : Hilbert α) where
  disjunctive h :=
    (Entailment.disjunctive <| LJ.provable_iff_provable_int.mpr h).imp
      LJ.provable_iff_provable_int.mp LJ.provable_iff_provable_int.mp

end FFL.Propositional

end
