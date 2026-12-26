module

public import AlphaCentauri.Propositional.Kripke.Basic
public import Mathlib.Basic.Finite.Sum

/-!
# Adding leaves to Kripke models
-/

@[expose] public section

namespace FFL.Propositional.Kripke

/-- `P` with a new minimal element `leaf x` for each `x : P`, where `leaf x ≤ world y` iff
`x ≤ y`. -/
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

instance [LE P] : LE (WithLeaves P) where
  le
    | world x, world y => x ≤ y
    | leaf x, world y => x ≤ y
    | leaf x, leaf y => x = y
    | world _, leaf _ => False

section LE

variable [LE P] {x y : P}

@[simp, grind =] lemma world_le_world : world x ≤ world y ↔ x ≤ y := Iff.rfl

@[simp, grind =] lemma leaf_le_world : leaf x ≤ world y ↔ x ≤ y := Iff.rfl

@[simp, grind =] lemma leaf_le_leaf : leaf x ≤ leaf y ↔ x = y := Iff.rfl

@[simp, grind .] lemma not_world_le_leaf : ¬world x ≤ leaf y := id

end LE

instance [Preorder P] : Preorder (WithLeaves P) where
  le_refl
    | world x => le_refl x
    | leaf _ => rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> grind [le_trans]

instance [PartialOrder P] : PartialOrder (WithLeaves P) where
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> grind [le_antisymm]

@[simp, grind .]
lemma isMin_leaf [Preorder P] (x : P) : IsMin (leaf x) := by
  intro y hy
  cases y <;> grind

end WithLeaves

namespace Model

open WithLeaves

variable {κ α : Type*} [Preorder κ] {M : Model κ α} {m : κ → κ} {hm : ∀ x, m x ≤ x} {x : κ}
  {a : α} {A : Formula α}

/-- `M` with a leaf below every world `x`, carrying the valuation of the later world `m x`. -/
def addLeaves (M : Model κ α) (m : κ → κ) (hm : ∀ x, m x ≤ x) : Model (WithLeaves κ) α where
  Val
    | world x => M.Val x
    | leaf x => M.Val (m x)
  val_persistent {x y a} hyx h := by
    cases x <;> cases y
    case world.world => exact M.val_persistent hyx h
    case world.leaf x y => exact M.val_persistent ((hm y).trans hyx) h
    case leaf.world => exact absurd hyx not_world_le_leaf
    case leaf.leaf => rwa [leaf_le_leaf.mp hyx]

@[simp, grind =]
lemma addLeaves_val_world : (M.addLeaves m hm).Val (world x) a ↔ M.Val x a := Iff.rfl

@[simp, grind =]
lemma addLeaves_val_leaf : (M.addLeaves m hm).Val (leaf x) a ↔ M.Val (m x) a := Iff.rfl

@[simp, grind =]
lemma forces_addLeaves_leaf (hmin : IsMin (m x)) :
    leaf x ⊩[M.addLeaves m hm] A ↔ m x ⊩[M] A := by
  induction A with
  | hatom a => rfl
  | hfalsum => rfl
  | hand A B ihA ihB => exact and_congr ihA ihB
  | hor A B ihA ihB => exact or_congr ihA ihB
  | himp A B ihA ihB =>
    rw [forces_imp_of_isMin (isMin_leaf x), forces_imp_of_isMin hmin, ihA, ihB]

@[simp, grind =]
lemma forces_addLeaves_world (hmin : ∀ x, IsMin (m x)) :
    world x ⊩[M.addLeaves m hm] A ↔ x ⊩[M] A := by
  induction A generalizing x with
  | hatom a => rfl
  | hfalsum => rfl
  | hand A B ihA ihB => exact and_congr ihA ihB
  | hor A B ihA ihB => exact or_congr ihA ihB
  | himp A B ihA ihB =>
    constructor
    · intro h y hyx hA
      exact ihB.mp <| h (world y) hyx (ihA.mpr hA)
    · intro h z hzx hA
      cases z with
      | world y => exact ihB.mpr <| h y hzx (ihA.mp hA)
      | leaf y =>
        apply (forces_addLeaves_leaf (hmin y)).mpr
        exact h (m y) ((hm y).trans hzx) ((forces_addLeaves_leaf (hmin y)).mp hA)

end Model

end FFL.Propositional.Kripke

end
