module

public import Foundation.Logic.LogicSymbol
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sum

/-!
# Intuitionistic modal formulas

Formulas with the connectives `⊥`, `⋏`, `⋎`, `🡒` and `□`, their implication depth, the formulas
whose implications are all inside boxes, subformulas and atoms, the substitution of formulas for
atoms, and the action of `□` on finite sets of formulas.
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

abbrev boxdot (A : Formula α) : Formula α := A ⋏ □A

prefix:76 "⊡" => Formula.boxdot

@[simp, grind =]
lemma and_inj : A₁ ⋏ A₂ = B₁ ⋏ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := Iff.of_eq <| and.injEq _ _ _ _

@[simp, grind =]
lemma or_inj : A₁ ⋎ A₂ = B₁ ⋎ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := Iff.of_eq <| or.injEq _ _ _ _

@[simp, grind =]
lemma imp_inj : A₁ 🡒 A₂ = B₁ 🡒 B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := Iff.of_eq <| imp.injEq _ _ _ _

@[simp, grind =]
lemma box_inj : □A = □B ↔ A = B := Iff.of_eq <| box.injEq _ _

instance : Infinite (Formula α) := by
  apply not_finite_iff_infinite.mp
  intro _
  obtain ⟨A, hA⟩ := Finite.surjective_of_injective (f := (□· : Formula α → Formula α))
    (fun _ _ ↦ box_inj.mp) ⊥
  cases hA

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

/-! ### Implications inside boxes -/

/-- Every implication in `A`, including those of negations and of `⊤`, is inside a box. -/
@[grind]
def ImpModalized : Formula α → Prop
  | #_       => True
  | ⊥        => True
  | .and A B => A.ImpModalized ∧ B.ImpModalized
  | .or A B  => A.ImpModalized ∧ B.ImpModalized
  | .imp _ _ => False
  | .box _   => True

@[simp, grind .] lemma impModalized_atom {a : α} : (#a).ImpModalized := trivial
@[simp, grind .] lemma impModalized_bot : (⊥ : Formula α).ImpModalized := trivial
@[simp, grind =]
lemma impModalized_and : (A ⋏ B).ImpModalized ↔ A.ImpModalized ∧ B.ImpModalized := Iff.rfl
@[simp, grind =]
lemma impModalized_or : (A ⋎ B).ImpModalized ↔ A.ImpModalized ∧ B.ImpModalized := Iff.rfl
@[simp, grind .] lemma not_impModalized_imp : ¬(A 🡒 B).ImpModalized := id
@[simp, grind .] lemma not_impModalized_neg : ¬(∼A).ImpModalized := id
@[simp, grind .] lemma not_impModalized_top : ¬(⊤ : Formula α).ImpModalized := id
@[simp, grind .] lemma impModalized_box : (□A).ImpModalized := trivial

lemma impDepth_eq_zero_iff : A.impDepth = 0 ↔ A.ImpModalized := by induction A <;> simp_all

instance : DecidablePred (ImpModalized (α := α)) := fun _ ↦ decidable_of_iff _ impDepth_eq_zero_iff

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

variable {C : Formula α}

@[simp, grind =]
lemma box_mem_subfmls_and : □C ∈ (A ⋏ B).subfmls ↔ □C ∈ A.subfmls ∨ □C ∈ B.subfmls := by
  simp [subfmls]

@[simp, grind =]
lemma box_mem_subfmls_or : □C ∈ (A ⋎ B).subfmls ↔ □C ∈ A.subfmls ∨ □C ∈ B.subfmls := by
  simp [subfmls]

@[simp, grind =]
lemma box_mem_subfmls_imp : □C ∈ (A 🡒 B).subfmls ↔ □C ∈ A.subfmls ∨ □C ∈ B.subfmls := by
  simp [subfmls]

@[simp, grind =]
lemma box_mem_subfmls_box : □C ∈ (□A).subfmls ↔ C = A ∨ □C ∈ A.subfmls := by
  simp [subfmls]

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

/-! ### Atoms -/

/-- The atoms occurring in `A`. -/
@[grind]
def atoms : Formula α → Finset α
  | #a       => {a}
  | ⊥        => ∅
  | .and A B => A.atoms ∪ B.atoms
  | .or A B  => A.atoms ∪ B.atoms
  | .imp A B => A.atoms ∪ B.atoms
  | .box A   => A.atoms

@[simp, grind =] lemma atoms_atom {a : α} : (#a : Formula α).atoms = {a} := rfl
@[simp, grind =] lemma atoms_bot : (⊥ : Formula α).atoms = ∅ := rfl
@[simp, grind =] lemma atoms_top : (⊤ : Formula α).atoms = ∅ := rfl
@[simp, grind =] lemma atoms_and : (A ⋏ B).atoms = A.atoms ∪ B.atoms := rfl
@[simp, grind =] lemma atoms_or : (A ⋎ B).atoms = A.atoms ∪ B.atoms := rfl
@[simp, grind =] lemma atoms_imp : (A 🡒 B).atoms = A.atoms ∪ B.atoms := rfl
@[simp, grind =] lemma atoms_neg : (∼A).atoms = A.atoms := Finset.union_empty _
@[simp, grind =]
lemma atoms_iff : (A 🡘 B).atoms = A.atoms ∪ B.atoms := by grind [LogicalConnective.iff]
@[simp, grind =] lemma atoms_box : (□A).atoms = A.atoms := rfl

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
@[simp, grind =] lemma subst_iff : (A 🡘 B)⟦s⟧ = A⟦s⟧ 🡘 B⟦s⟧ := rfl
@[simp, grind =] lemma subst_box : (□A)⟦s⟧ = □A⟦s⟧ := rfl

@[simp, grind =]
lemma subst_conj₂ : ∀ Γ : List (Formula α), (⋀Γ)⟦s⟧ = ⋀(Γ.map fun A ↦ A⟦s⟧)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A⟦s⟧ ⋏ ·) <| subst_conj₂ (B :: Γ)

@[simp, grind =]
lemma subst_disj₂ : ∀ Γ : List (Formula α), (⋁Γ)⟦s⟧ = ⋁(Γ.map fun A ↦ A⟦s⟧)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A⟦s⟧ ⋎ ·) <| subst_disj₂ (B :: Γ)

/-- The substitution `s` as a homomorphism of the propositional connectives. -/
def substHom (s : Substitution α β) : Formula α →ˡᶜ Formula β where
  toTr A := A⟦s⟧
  map_top' := rfl
  map_bot' := rfl
  map_neg' _ := rfl
  map_imply' _ _ := rfl
  map_and' _ _ := rfl
  map_or' _ _ := rfl

@[simp, grind =] lemma substHom_apply : substHom s A = A⟦s⟧ := rfl

@[grind =]
lemma subst_subst {γ : Type*} {t : Substitution β γ} : A⟦s⟧⟦t⟧ = A⟦fun a ↦ (s a)⟦t⟧⟧ := by
  induction A <;> simp_all

@[simp, grind =]
lemma subst_id : A⟦atom⟧ = A := by induction A <;> simp_all

lemma subst_congr [DecidableEq α] {t : Substitution α β} (h : ∀ a ∈ A.atoms, s a = t a) :
    A⟦s⟧ = A⟦t⟧ := by
  induction A <;> simp_all

@[simp, grind =]
lemma atoms_subst [DecidableEq α] [DecidableEq β] :
    (A⟦s⟧).atoms = A.atoms.biUnion fun a ↦ (s a).atoms := by
  induction A <;> simp_all [Finset.union_biUnion]

section

variable [DecidableEq α] {ι : Type*} {A : Formula (α ⊕ ι)}

@[simp, grind =]
lemma atoms_subst_sumElim_bot [DecidableEq ι] :
    (A⟦Sum.elim atom fun _ ↦ ⊥⟧).atoms = A.atoms.toLeft := by
  ext a
  simp only [atoms_subst, Finset.mem_biUnion, Finset.mem_toLeft]
  constructor
  · rintro ⟨b | i, hb, hab⟩ <;> simp_all
  · exact fun h ↦ ⟨.inl a, h, by simp⟩

end

/-! ### Modalized atoms -/

/-- Every occurrence of the atom `p` in `A` is inside a box. -/
@[grind]
def ModalizedIn (p : α) : Formula α → Prop
  | #a       => a ≠ p
  | ⊥        => True
  | .and A B => A.ModalizedIn p ∧ B.ModalizedIn p
  | .or A B  => A.ModalizedIn p ∧ B.ModalizedIn p
  | .imp A B => A.ModalizedIn p ∧ B.ModalizedIn p
  | .box _   => True

variable {a p : α}

@[simp, grind =] lemma modalizedIn_atom : (#a).ModalizedIn p ↔ a ≠ p := Iff.rfl
@[simp, grind .] lemma modalizedIn_bot : (⊥ : Formula α).ModalizedIn p := trivial
@[simp, grind .] lemma modalizedIn_top : (⊤ : Formula α).ModalizedIn p := ⟨trivial, trivial⟩
@[simp, grind =]
lemma modalizedIn_and : (A ⋏ B).ModalizedIn p ↔ A.ModalizedIn p ∧ B.ModalizedIn p := Iff.rfl
@[simp, grind =]
lemma modalizedIn_or : (A ⋎ B).ModalizedIn p ↔ A.ModalizedIn p ∧ B.ModalizedIn p := Iff.rfl
@[simp, grind =]
lemma modalizedIn_imp : (A 🡒 B).ModalizedIn p ↔ A.ModalizedIn p ∧ B.ModalizedIn p := Iff.rfl
@[simp, grind .] lemma modalizedIn_box : (□A).ModalizedIn p := trivial

@[simp, grind =]
lemma impModalized_subst {s : Substitution α β} :
    A⟦s⟧.ImpModalized ↔ A.ImpModalized ∧ ∀ a, ¬A.ModalizedIn a → (s a).ImpModalized := by
  induction A <;> simp_all [-not_and, not_and_or, or_imp, forall_and, and_and_and_comm]

@[simp, grind =]
lemma modalizedIn_subst {p : β} :
    A⟦s⟧.ModalizedIn p ↔ ∀ a, A.ModalizedIn a ∨ (s a).ModalizedIn p := by
  induction A with
  | atom => grind
  | _ => simp_all [and_or_right, forall_and]

end Formula

namespace FormulaFinset

variable {α : Type*} {Γ Δ : FormulaFinset α} {A : Formula α}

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

/-- The atoms occurring in the formulas in `Γ`. -/
def atoms (Γ : FormulaFinset α) : Finset α := Γ.biUnion Formula.atoms

@[simp, grind =] lemma atoms_empty : (∅ : FormulaFinset α).atoms = ∅ := rfl

@[simp, grind =]
lemma atoms_insert : (insert A Γ).atoms = A.atoms ∪ Γ.atoms := Finset.biUnion_insert

@[simp, grind =]
lemma atoms_singleton : ({A} : FormulaFinset α).atoms = A.atoms := Finset.singleton_biUnion

@[simp, grind =]
lemma atoms_union : (Γ ∪ Δ).atoms = Γ.atoms ∪ Δ.atoms := Finset.union_biUnion

@[simp, grind =] lemma atoms_box : Γ.box.atoms = Γ.atoms := Finset.image_biUnion

lemma atoms_subset_of_mem (h : A ∈ Γ) : A.atoms ⊆ Γ.atoms := Finset.subset_biUnion_of_mem _ h

lemma atoms_prebox : Γ.prebox.atoms ⊆ Γ.atoms := by
  intro a
  simpa [atoms] using fun A hA ha ↦ ⟨□A, hA, ha⟩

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
