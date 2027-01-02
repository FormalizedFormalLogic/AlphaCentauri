module

public import Foundation.Logic.Semantics
public import Foundation.Propositional.Logic.Basic
public import Mathlib.Order.Preorder.Finite

/-!
# Kripke semantics for intuitionistic propositional logic

Kripke models on a preorder `≼`, where `x ≼ y` says that `y` is accessible from `x`, forcing, and
substitution in models.
-/

@[expose] public section

namespace FFL.Propositional

namespace Kripke

/-- A Kripke model: a preorder `Rel'` and a valuation persistent along it. -/
structure Model (κ : Type*) (α : Type*) where
  Rel' : κ → κ → Prop
  Val' : κ → α → Prop
  rel_refl : ∀ x, Rel' x x
  rel_trans : ∀ {x y z}, Rel' x y → Rel' y z → Rel' x z
  val_persistent : ∀ {x y a}, Rel' x y → Val' x a → Val' y a

namespace Model

variable {κ α : Type*} {M : Model κ α}

attribute [grind .] rel_refl
attribute [grind →] rel_trans val_persistent

abbrev World (_ : Model κ α) := κ

abbrev Rel {M : Model κ α} : M.World → M.World → Prop := M.Rel'
scoped infix:60 " ≼ " => Rel

abbrev Val {M : Model κ α} : M.World → α → Prop := M.Val'

instance : CoeFun (Model κ α) (fun M ↦ M.World → α → Prop) := ⟨fun M ↦ M.Val⟩

instance : Std.Refl M.Rel := ⟨M.rel_refl⟩

instance : IsTrans _ M.Rel := ⟨fun _ _ _ ↦ M.rel_trans⟩

end Model

namespace Model.World

open Model

variable {κ α : Type*} {M : Model κ α} {x y : M.World} {a : α} {A B : Formula α}

/-- Every world accessible from `x` accesses `x`. -/
def IsMaximal (x : M.World) : Prop := ∀ y, x ≼ y → y ≼ x

lemma exists_rel_isMaximal [Finite M.World] (x : M.World) : ∃ y, x ≼ y ∧ y.IsMaximal := by
  let _ : Preorder M.World :=
    { le := M.Rel, le_refl := M.rel_refl, le_trans := fun _ _ _ ↦ M.rel_trans }
  obtain ⟨y, hxy, hy⟩ := Set.finite_univ.exists_le_maximal (Set.mem_univ x)
  exact ⟨y, hxy, fun _ hyz ↦ hy.le_of_ge trivial hyz⟩

def Forces (M : Model κ α) (x : M.World) : Formula α → Prop
  | #a => M x a
  | ⊥ => False
  | A ⋏ B => Forces M x A ∧ Forces M x B
  | A ⋎ B => Forces M x A ∨ Forces M x B
  | A 🡒 B => ∀ y, x ≼ y → Forces M y A → Forces M y B

scoped notation:55 x:56 " ⊩[" M "] " A:56 => Forces M x A

scoped notation:55 x:56 " ⊮[" M "] " A:56 => ¬Forces M x A

scoped notation:55 x:56 " ⊩ " A:56 => Forces _ x A

scoped notation:55 x:56 " ⊮ " A:56 => ¬Forces _ x A

@[simp, grind =] lemma forces_atom : x ⊩ #a ↔ M x a := Iff.rfl

@[simp, grind .] lemma not_forces_bot : x ⊮ ⊥ := id

@[simp, grind .] lemma forces_top : x ⊩ ⊤ := fun _ _ ↦ id

@[simp, grind =] lemma forces_and : x ⊩ A ⋏ B ↔ x ⊩ A ∧ x ⊩ B := Iff.rfl

@[simp, grind =] lemma forces_or : x ⊩ A ⋎ B ↔ x ⊩ A ∨ x ⊩ B := Iff.rfl

@[simp, grind =]
lemma forces_imp : x ⊩ A 🡒 B ↔ ∀ y, x ≼ y → y ⊩ A → y ⊩ B := Iff.rfl

@[simp, grind =] lemma forces_neg : x ⊩ ∼A ↔ ∀ y, x ≼ y → y ⊮ A := Iff.rfl

@[grind →]
lemma Forces.mono (Rxy : x ≼ y) (h : x ⊩ A) : y ⊩ A := by
  induction A generalizing x y with
  | atom a => exact M.val_persistent Rxy h
  | falsum => exact h
  | and A B ihA ihB => exact ⟨ihA Rxy h.left, ihB Rxy h.right⟩
  | or A B ihA ihB => exact h.imp (ihA Rxy) (ihB Rxy)
  | imp A B => exact fun z Ryz ↦ h z (M.rel_trans Rxy Ryz)

@[simp, grind =]
lemma forces_conj₂ {l : List (Formula α)} : x ⊩ ⋀l ↔ ∀ A ∈ l, x ⊩ A := by
  induction l using List.induction_with_singleton <;> simp_all

@[simp, grind =]
lemma forces_disj₂ {l : List (Formula α)} : x ⊩ ⋁l ↔ ∃ A ∈ l, x ⊩ A := by
  induction l using List.induction_with_singleton <;> simp_all

@[simp, grind =]
lemma forces_finset_conj {Γ : Finset (Formula α)} : x ⊩ Γ.conj ↔ ∀ A ∈ Γ, x ⊩ A := by
  simp [Finset.conj]

@[simp, grind =]
lemma forces_finset_disj {Γ : Finset (Formula α)} : x ⊩ Γ.disj ↔ ∃ A ∈ Γ, x ⊩ A := by
  simp [Finset.disj]

/-- At a maximal world, implication is read at that world alone. -/
@[grind =]
lemma forces_imp_of_isMaximal (hx : x.IsMaximal) :
    x ⊩ A 🡒 B ↔ (x ⊩ A → x ⊩ B) := by
  constructor
  · intro h
    exact h x (M.rel_refl x)
  · intro h y Rxy hA
    exact (h (hA.mono (hx y Rxy))).mono Rxy

end Model.World

namespace Model

open World

variable {κ α : Type*}

instance : Semantics (Model κ α) (Formula α) := ⟨fun M A ↦ ∀ x : M.World, x ⊩ A⟩

@[grind =]
lemma models_iff {M : Model κ α} {A : Formula α} : M ⊧ A ↔ ∀ x : M.World, x ⊩ A := Iff.rfl

end Model

/-! ### Substitution -/

namespace Model

open Formula World

variable {κ α β : Type*}

/-- The model on the frame of `M` in which an atom `a` holds where `s a` is forced in `M`. -/
def subst (M : Model κ α) (s : Substitution β α) : Model κ β where
  Rel' := M.Rel'
  Val' x a := x ⊩ s a
  rel_refl := M.rel_refl
  rel_trans := M.rel_trans
  val_persistent h ha := Forces.mono (M := M) h ha

variable {M : Model κ α} {s t : Substitution β α} {x : M.World} {A : Formula β}

@[simp, grind =]
lemma forces_subst : x ⊩[M.subst s] A ↔ x ⊩ A⟦s⟧ := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB => exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr ihA ihB

lemma forces_subst_congr (h : ∀ b, x ⊩ s b 🡘 t b) : x ⊩ A⟦s⟧ ↔ x ⊩ A⟦t⟧ := by
  induction A generalizing x with
  | atom b => exact ⟨(h b).left x (M.rel_refl x), (h b).right x (M.rel_refl x)⟩
  | falsum => rfl
  | and A B ihA ihB => exact and_congr (ihA h) (ihB h)
  | or A B ihA ihB => exact or_congr (ihA h) (ihB h)
  | imp A B ihA ihB =>
    exact forall_congr' fun y ↦ imp_congr_right fun Rxy ↦
      imp_congr (ihA fun b ↦ (h b).mono Rxy) (ihB fun b ↦ (h b).mono Rxy)

end Model

end Kripke

open Kripke Kripke.Model Kripke.Model.World

variable {κ α : Type*} {A : Formula α}

theorem Logic.Int.kripke_sound (M : Kripke.Model κ α) (h : 𝐈𝐧𝐭 ⊢ A) : M ⊧ A := by
  intro x
  induction (h : Logic.MinimalOf _ A) generalizing x with
  | axm hA =>
    obtain ⟨B, rfl⟩ := hA
    exact fun _ _ h ↦ h.elim
  | mdp _ _ ih₁ ih₂ => exact ih₁ x x (M.rel_refl x) (ih₂ x)
  | verum => exact forces_top
  | implyS =>
    exact fun y _ h₁ z Ryz h₂ w Rzw hA ↦
      h₁ w (M.rel_trans Ryz Rzw) hA w (M.rel_refl w) (h₂ w Rzw hA)
  | implyK => exact fun y _ hA z Ryz _ ↦ hA.mono Ryz
  | andElimL => exact fun y _ h ↦ h.left
  | andElimR => exact fun y _ h ↦ h.right
  | andIntro => exact fun y _ hA z Ryz hB ↦ ⟨hA.mono Ryz, hB⟩
  | orIntroL => exact fun y _ h ↦ .inl h
  | orIntroR => exact fun y _ h ↦ .inr h
  | orElim =>
    exact fun y _ h₁ z Ryz h₂ w Rzw h ↦ h.elim (h₁ w (M.rel_trans Ryz Rzw)) (h₂ w Rzw)

end FFL.Propositional

end
