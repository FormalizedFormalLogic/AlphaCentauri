module

public import AlphaCentauri.Propositional.Kripke.Basic
public import Mathlib.Basic.Finite.Sum

/-!
# Adding leaves to Kripke models
-/

@[expose] public section

namespace FFL.Propositional.Kripke

/-- `P` with a new element `leaf x` for each `x : P`. -/
inductive WithLeaves (P : Type*)
  | world (x : P)
  | leaf (x : P)

namespace WithLeaves

variable {P : Type*}

instance [Nonempty P] : Nonempty (WithLeaves P) := .map world ‹_›

instance [Finite P] : Finite (WithLeaves P) :=
  Finite.of_surjective (Sum.elim world leaf) fun
    | world x => ⟨.inl x, rfl⟩
    | leaf x => ⟨.inr x, rfl⟩

/-- The extension of `R` in which `leaf y` is accessible from `world x` iff `R x y`, and from no
other leaf. -/
def Rel (R : P → P → Prop) : WithLeaves P → WithLeaves P → Prop
  | world x, world y => R x y
  | world x, leaf y => R x y
  | leaf x, leaf y => x = y
  | leaf _, world _ => False

variable {R : P → P → Prop} {x y : P}

@[simp, grind =] lemma rel_world_world : Rel R (world x) (world y) ↔ R x y := Iff.rfl

@[simp, grind =] lemma rel_world_leaf : Rel R (world x) (leaf y) ↔ R x y := Iff.rfl

@[simp, grind =] lemma rel_leaf_leaf : Rel R (leaf x) (leaf y) ↔ x = y := Iff.rfl

@[simp, grind .] lemma not_rel_leaf_world : ¬Rel R (leaf x) (world y) := id

instance [Std.Refl R] : Std.Refl (Rel R) where
  refl
    | world x => Std.Refl.refl (r := R) x
    | leaf _ => rfl

instance [IsTrans P R] : IsTrans (WithLeaves P) (Rel R) where
  trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> grind [IsTrans.trans (r := R)]

instance [Std.Antisymm R] : Std.Antisymm (Rel R) where
  antisymm a b hab hba := by
    cases a <;> cases b <;> grind [Std.Antisymm.antisymm (r := R)]

lemma exists_rel_leaf [Std.Refl R] : ∀ z : WithLeaves P, ∃ x, Rel R z (leaf x)
  | world x => ⟨x, Std.Refl.refl x⟩
  | leaf x => ⟨x, rfl⟩

lemma exists_mem_forall_rel_leaf_iff [Std.Refl R] {S : Set (WithLeaves P)}
    (hS : ∀ {x y}, Rel R x y → x ∈ S → y ∈ S)
    (hS' : ∀ x, (∀ y, R x y → x = y) → leaf x ∈ S → world x ∈ S) {z : WithLeaves P} :
    (∃ x ∈ S, ∀ y, Rel R z (leaf y) → Rel R x (leaf y)) ↔ z ∈ S := by
  constructor
  · rintro ⟨x, hx, hle⟩
    cases z with
    | leaf z => exact hS (hle z rfl) hx
    | world z =>
      cases x with
      | world x => exact hS (rel_world_world.mpr (hle z (Std.Refl.refl z))) hx
      | leaf x =>
        obtain rfl : x = z := hle z (Std.Refl.refl z)
        exact hS' x hle hx
  · intro hz
    exact ⟨z, hz, fun _ h ↦ h⟩

end WithLeaves

namespace Model

open WithLeaves World

variable {κ α : Type*} {M : Model κ α} {m : M.World → M.World} {hm : ∀ x, x ≼ m x} {x : M.World}
  {a : α} {A : Formula α}

/-- `M` with a leaf above every world `x`, carrying the valuation of the later world `m x`. -/
def addLeaves (M : Model κ α) (m : M.World → M.World) (hm : ∀ x, x ≼ m x) :
    Model (WithLeaves M.World) α where
  Rel' := WithLeaves.Rel M.Rel
  Val'
    | world x => M x
    | leaf x => M (m x)
  rel_refl := Std.Refl.refl
  rel_trans := IsTrans.trans _ _ _
  val_persistent {x y a} Rxy h := by
    cases x <;> cases y
    case world.world => exact M.val_persistent Rxy h
    case world.leaf x y => exact M.val_persistent (M.rel_trans Rxy (hm y)) h
    case leaf.world => exact absurd Rxy not_rel_leaf_world
    case leaf.leaf => rwa [← rel_leaf_leaf.mp Rxy]

@[simp, grind =]
lemma addLeaves_val_world : (M.addLeaves m hm) (world x) a ↔ M x a := Iff.rfl

@[simp, grind =]
lemma addLeaves_val_leaf : (M.addLeaves m hm) (leaf x) a ↔ M (m x) a := Iff.rfl

lemma isMaximal_leaf : World.IsMaximal (M := M.addLeaves m hm) (leaf x) := by
  rintro (y | y) h
  · exact False.elim h
  · exact Eq.symm (a := x) h

@[simp, grind =]
lemma forces_addLeaves_leaf (hmax : (m x).IsMaximal) :
    leaf x ⊩[M.addLeaves m hm] A ↔ m x ⊩ A := by
  induction A with
  | atom a => rfl
  | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB =>
    rw [forces_imp_of_isMaximal isMaximal_leaf, forces_imp_of_isMaximal hmax, ihA, ihB]

@[simp, grind =]
lemma forces_addLeaves_world (hmax : ∀ x, (m x).IsMaximal) :
    world x ⊩[M.addLeaves m hm] A ↔ x ⊩ A := by
  induction A generalizing x with
  | atom a => rfl
  | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB =>
    constructor
    · intro h y Rxy hA
      exact ihB.mp <| h (world y) Rxy (ihA.mpr hA)
    · intro h z Rxz hA
      cases z with
      | world y => exact ihB.mpr <| h y Rxz (ihA.mp hA)
      | leaf y =>
        apply (forces_addLeaves_leaf (hmax y)).mpr
        exact h (m y) (M.rel_trans Rxz (hm y)) ((forces_addLeaves_leaf (hmax y)).mp hA)

end Model

end FFL.Propositional.Kripke

end
