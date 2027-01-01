module

public import Foundation.Logic.LogicSymbol
public import Mathlib.Data.Finset.Preimage

/-!
# Intuitionistic modal formulas

Formulas with the connectives `⊥`, `⋏`, `⋎`, `🡒` and `□`, their implication depth and subformulas,
the substitution of formulas for atoms, and the action of `□` on finite sets of formulas.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

inductive Formula (α : Type*) where
  | atom   : α → Formula α
  | falsum : Formula α
  | and    : Formula α → Formula α → Formula α
  | or     : Formula α → Formula α → Formula α
  | imp    : Formula α → Formula α → Formula α
  | box    : Formula α → Formula α
  deriving DecidableEq

abbrev FormulaFinset (α) := Finset (Formula α)

namespace Formula

variable {α : Type*} {A B A₁ A₂ B₁ B₂ : Formula α}

prefix:max "#" => Formula.atom

abbrev neg (A : Formula α) : Formula α := imp A falsum

abbrev verum : Formula α := imp falsum falsum

instance : LogicalConnective (Formula α) where
  tilde := neg
  arrow := imp
  wedge := and
  vee := or

instance : LogicalNeutral (Formula α) where
  top := verum
  bot := falsum

instance : FFL.NegAbbrev (Formula α) := by tauto

instance : Box (Formula α) := ⟨box⟩

@[simp, grind =]
lemma and_inj : A₁ ⋏ A₂ = B₁ ⋏ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := Iff.of_eq <| and.injEq _ _ _ _

@[simp, grind =]
lemma or_inj : A₁ ⋎ A₂ = B₁ ⋎ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := Iff.of_eq <| or.injEq _ _ _ _

@[simp, grind =]
lemma imp_inj : A₁ 🡒 A₂ = B₁ 🡒 B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := Iff.of_eq <| imp.injEq _ _ _ _

@[simp, grind =]
lemma box_inj : □A = □B ↔ A = B := Iff.of_eq <| box.injEq _ _

/-! ### Implication depth -/

/-- The maximal number of nested implications of `A` outside of boxes, including those of negations
and of `⊤`. -/
@[grind]
def impDepth : Formula α → ℕ
  | .atom _  => 0
  | .falsum  => 0
  | .and A B => max A.impDepth B.impDepth
  | .or A B  => max A.impDepth B.impDepth
  | .imp A B => max A.impDepth B.impDepth + 1
  | .box _   => 0

@[simp, grind =] lemma impDepth_atom {a : α} : (#a).impDepth = 0 := rfl
@[simp, grind =] lemma impDepth_bot : (⊥ : Formula α).impDepth = 0 := rfl
@[simp, grind =] lemma impDepth_top : (⊤ : Formula α).impDepth = 1 := rfl
@[simp, grind =] lemma impDepth_and : (A ⋏ B).impDepth = max A.impDepth B.impDepth := rfl
@[simp, grind =] lemma impDepth_or : (A ⋎ B).impDepth = max A.impDepth B.impDepth := rfl
@[simp, grind =] lemma impDepth_imp : (A 🡒 B).impDepth = max A.impDepth B.impDepth + 1 := rfl
@[simp, grind =] lemma impDepth_neg : (∼A).impDepth = A.impDepth + 1 := by simp [impDepth]
@[simp, grind =] lemma impDepth_box : (□A).impDepth = 0 := rfl

@[elab_as_elim, induction_eliminator]
def rec' {C : Formula α → Sort*}
    (atom : ∀ a, C (#a))
    (falsum : C ⊥)
    (and : ∀ A B, C A → C B → C (A ⋏ B))
    (or : ∀ A B, C A → C B → C (A ⋎ B))
    (imp : ∀ A B, C A → C B → C (A 🡒 B))
    (box : ∀ A, C A → C (□A)) :
    (A : Formula α) → C A
  | #a      => atom a
  | .falsum => falsum
  | .and A B =>
    and A B (rec' atom falsum and or imp box A) (rec' atom falsum and or imp box B)
  | .or A B =>
    or A B (rec' atom falsum and or imp box A) (rec' atom falsum and or imp box B)
  | .imp A B =>
    imp A B (rec' atom falsum and or imp box A) (rec' atom falsum and or imp box B)
  | .box A => box A (rec' atom falsum and or imp box A)

@[elab_as_elim, cases_eliminator]
def cases' {C : Formula α → Sort*}
    (atom : ∀ a, C (#a))
    (falsum : C ⊥)
    (and : ∀ A B, C (A ⋏ B))
    (or : ∀ A B, C (A ⋎ B))
    (imp : ∀ A B, C (A 🡒 B))
    (box : ∀ A, C (□A)) :
    (A : Formula α) → C A
  | #a       => atom a
  | .falsum  => falsum
  | .and A B => and A B
  | .or A B  => or A B
  | .imp A B => imp A B
  | .box A   => box A

variable [DecidableEq α]

@[grind]
def subfmls : Formula α → FormulaFinset α
  | #a    => {#a}
  | ⊥     => {⊥}
  | .and A B => insert (A ⋏ B) (A.subfmls ∪ B.subfmls)
  | .or A B  => insert (A ⋎ B) (A.subfmls ∪ B.subfmls)
  | .imp A B => insert (A 🡒 B) (A.subfmls ∪ B.subfmls)
  | .box A   => insert (□A) A.subfmls

@[simp, grind .]
lemma mem_subfmls_self : A ∈ A.subfmls := by cases A <;> simp [subfmls]

@[grind .]
lemma mem_subfmls_and_left : A ∈ (A ⋏ B).subfmls := by
  change A ∈ insert _ (A.subfmls ∪ B.subfmls)
  simp

@[grind .]
lemma mem_subfmls_and_right : B ∈ (A ⋏ B).subfmls := by
  change B ∈ insert _ (A.subfmls ∪ B.subfmls)
  simp

@[grind .]
lemma mem_subfmls_or_left : A ∈ (A ⋎ B).subfmls := by
  change A ∈ insert _ (A.subfmls ∪ B.subfmls)
  simp

@[grind .]
lemma mem_subfmls_or_right : B ∈ (A ⋎ B).subfmls := by
  change B ∈ insert _ (A.subfmls ∪ B.subfmls)
  simp

@[grind .]
lemma mem_subfmls_imp_left : A ∈ (A 🡒 B).subfmls := by
  change A ∈ insert _ (A.subfmls ∪ B.subfmls)
  simp

@[grind .]
lemma mem_subfmls_imp_right : B ∈ (A 🡒 B).subfmls := by
  change B ∈ insert _ (A.subfmls ∪ B.subfmls)
  simp

@[grind .]
lemma mem_subfmls_box : A ∈ (□A).subfmls := by
  change A ∈ insert _ A.subfmls
  simp

@[grind →]
lemma subfmls_trans : A ∈ B.subfmls → A.subfmls ⊆ B.subfmls := by
  induction B with
  | atom | falsum => intro h; simp_all [subfmls]
  | and C D ihC ihD | or C D ihC ihD | imp C D ihC ihD =>
    intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · rfl
    · exact (Finset.mem_union.mp h).elim
        (fun h ↦ (ihC h).trans <| Finset.subset_union_left.trans <| Finset.subset_insert _ _)
        (fun h ↦ (ihD h).trans <| Finset.subset_union_right.trans <| Finset.subset_insert _ _)
  | box C ih =>
    intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · rfl
    · exact (ih h).trans <| Finset.subset_insert _ _

/-! ### Substitution -/

variable {β : Type*}

omit [DecidableEq α]

abbrev Substitution (α β : Type*) := α → Formula β

@[grind]
def subst (s : Substitution α β) : Formula α → Formula β
  | #a       => s a
  | ⊥        => ⊥
  | .and A B => A.subst s ⋏ B.subst s
  | .or A B  => A.subst s ⋎ B.subst s
  | .imp A B => A.subst s 🡒 B.subst s
  | .box A   => □(A.subst s)

scoped notation:80 A "⟦" s "⟧" => Formula.subst s A

variable {s : Substitution α β}

@[simp, grind =] lemma subst_atom {a : α} : (#a)⟦s⟧ = s a := rfl
@[simp, grind =] lemma subst_bot : (⊥ : Formula α)⟦s⟧ = ⊥ := rfl
@[simp, grind =] lemma subst_top : (⊤ : Formula α)⟦s⟧ = ⊤ := rfl
@[simp, grind =] lemma subst_and : (A ⋏ B)⟦s⟧ = A⟦s⟧ ⋏ B⟦s⟧ := rfl
@[simp, grind =] lemma subst_or : (A ⋎ B)⟦s⟧ = A⟦s⟧ ⋎ B⟦s⟧ := rfl
@[simp, grind =] lemma subst_imp : (A 🡒 B)⟦s⟧ = A⟦s⟧ 🡒 B⟦s⟧ := rfl
@[simp, grind =] lemma subst_neg : (∼A)⟦s⟧ = ∼A⟦s⟧ := rfl
@[simp, grind =] lemma subst_box : (□A)⟦s⟧ = □A⟦s⟧ := rfl

end Formula

namespace FormulaFinset

variable {α : Type*} {Γ : FormulaFinset α} {A : Formula α}

/-- `□A` for `A` in `Γ`. -/
abbrev box [DecidableEq α] (Γ : FormulaFinset α) : FormulaFinset α := Γ.image (□·)

/-- The formulas `A` with `□A` in `Γ`. -/
noncomputable def prebox (Γ : FormulaFinset α) : FormulaFinset α :=
  Γ.preimage (□·) (by intro _ _ _ _ h; simpa using h)

@[simp, grind =]
lemma mem_prebox : A ∈ Γ.prebox ↔ □A ∈ Γ := by simp [prebox]

variable [DecidableEq α]

@[simp, grind =]
lemma box_insert : (insert A Γ).box = insert (□A) Γ.box := Finset.image_insert _ _ _

@[grind .]
lemma box_prebox_subset : Γ.prebox.box ⊆ Γ := by
  intro B hB
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
  exact mem_prebox.mp hC

/-- The subformulas of the formulas in `Γ`. -/
def subfmls (Γ : FormulaFinset α) : FormulaFinset α := Γ.biUnion Formula.subfmls

@[grind .]
lemma subset_subfmls : Γ ⊆ Γ.subfmls :=
  fun _ hA ↦ Finset.mem_biUnion.mpr ⟨_, hA, Formula.mem_subfmls_self⟩

@[grind →]
lemma mem_subfmls_subfmls {B C : Formula α} (hB : B ∈ Γ.subfmls) (hC : C ∈ B.subfmls) :
    C ∈ Γ.subfmls := by
  obtain ⟨D, hD, hBD⟩ := Finset.mem_biUnion.mp hB
  exact Finset.mem_biUnion.mpr ⟨D, hD, Formula.subfmls_trans hBD hC⟩

end FormulaFinset

end FFL.IntuitionisticProvabilityLogic

end
