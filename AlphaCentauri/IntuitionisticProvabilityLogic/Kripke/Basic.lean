module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Logic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Sequent
public import Foundation.Logic.Semantics
public import Foundation.Vorspiel.Rel.CWF

/-!
# Birelational Kripke semantics

Kripke models with an intuitionistic preorder `≼` and a modal relation `⊏`, forcing, substitution
on models, the Kripke soundness of normal intuitionistic modal logics, and the forcing of
sequents.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

namespace Kripke

/-- A birelational Kripke model: a preorder `IRel'`, a modal relation `MRel'` with
`IRel' x y → MRel' y z → MRel' x z`, and a valuation persistent along `IRel'`.

- [AM18]
- [Sat26]
-/
structure Model (κ : Type*) (α : Type*) where
  IRel' : κ → κ → Prop
  MRel' : κ → κ → Prop
  Val' : κ → α → Prop
  iRel_refl : ∀ x, IRel' x x
  iRel_trans : ∀ {x y z}, IRel' x y → IRel' y z → IRel' x z
  val_persistent : ∀ {x y a}, IRel' x y → Val' x a → Val' y a
  mRel_of_iRel_mRel : ∀ {x y z}, IRel' x y → MRel' y z → MRel' x z

namespace Model

variable {κ α : Type*} {M : Model κ α}

attribute [grind .] iRel_refl
attribute [grind →] iRel_trans val_persistent mRel_of_iRel_mRel

abbrev World (_ : Model κ α) := κ

abbrev IRel {M : Model κ α} : M.World → M.World → Prop := M.IRel'
scoped infix:60 " ≼ " => IRel

abbrev MRel {M : Model κ α} : M.World → M.World → Prop := M.MRel'
scoped infix:60 " ⊏ " => MRel

abbrev Val {M : Model κ α} : M.World → α → Prop := M.Val'

instance : CoeFun (Model κ α) (fun M ↦ M.World → α → Prop) := ⟨fun M ↦ M.Val⟩

instance : Std.Refl M.IRel := ⟨M.iRel_refl⟩

instance : IsTrans _ M.IRel := ⟨fun _ _ _ ↦ M.iRel_trans⟩

class IsGL (M : Model κ α) extends IsTrans _ M.MRel, IsConverseWellFounded _ M.MRel

class IsFiniteGL (M : Model κ α) extends IsTrans _ M.MRel, Std.Irrefl M.MRel where
  [finite : Finite M.World]

instance [M.IsFiniteGL] : Finite M.World := IsFiniteGL.finite

instance [M.IsFiniteGL] : M.IsGL where

lemma IsGL.isFiniteGL [Finite M.World] [M.IsGL] : M.IsFiniteGL where
  irrefl := (ConverseWellFounded.irrefl (r := M.MRel)).irrefl

/-- `x ⊏ y ⊏ z` implies `y ≼ z`. -/
class IsGathering (M : Model κ α) : Prop where
  gathering {x y z : M.World} : x ⊏ y → y ⊏ z → y ≼ z

/-- A model with a single world, related to itself by `≼` and not by `⊏`. -/
abbrev pointModel (v : α → Prop) : Model (Fin 1) α where
  IRel' _ _ := True
  MRel' _ _ := False
  Val' _ := v
  iRel_refl _ := trivial
  iRel_trans _ _ := trivial
  val_persistent _ h := h
  mRel_of_iRel_mRel _ h := h

instance (v : α → Prop) : (pointModel v).IsFiniteGL where
  trans := by tauto
  irrefl := by tauto

/-- A `⊏`-maximal element of a nonempty set of worlds. -/
noncomputable def terminalOf (M : Model κ α) [IsConverseWellFounded _ M.MRel] (X : Set M.World)
    (hX : X.Nonempty) :
    { t // t ∈ X ∧ ∀ x ∈ X, ¬t ⊏ x } :=
  have h := ConverseWellFounded.iff_has_max.mp IsConverseWellFounded.cwf X hX
  ⟨h.choose, h.choose_spec⟩

/-! ### Reachability -/

section Reaches

variable {x y z : M.World}

/-- Some world sees `x`. -/
def IsAccessible (x : M.World) : Prop := ∃ y : M.World, y ⊏ x

@[grind →]
lemma isAccessible_of_mRel (h : x ⊏ y) : IsAccessible y := ⟨x, h⟩

/-- `x ◀ y` if `z ≼ y` for some `z` with `z = x` or `x ⊏ z`. -/
def Reaches : M.World → M.World → Prop := Relation.Comp (Relation.ReflGen M.MRel) M.IRel

@[inherit_doc]
scoped infix:60 " ◀ " => Reaches

@[grind =]
lemma reaches_iff : x ◀ y ↔ x ≼ y ∨ ∃ z : M.World, x ⊏ z ∧ z ≼ y := by
  simp [Reaches, Relation.Comp, Relation.reflGen_iff, or_and_right, exists_or]

@[grind →] lemma reaches_of_iRel (h : x ≼ y) : x ◀ y := reaches_iff.mpr <| .inl h

@[grind →]
lemma reaches_of_mRel (h : x ⊏ y) : x ◀ y := reaches_iff.mpr <| .inr ⟨y, h, M.iRel_refl y⟩

@[simp, grind .] lemma reaches_refl (x : M.World) : x ◀ x := reaches_of_iRel <| M.iRel_refl x

instance : Std.Refl (Reaches (M := M)) := ⟨reaches_refl⟩

@[grind →]
lemma mRel_of_reaches_mRel [IsTrans _ M.MRel] (h₁ : x ◀ y) (h₂ : y ⊏ z) : x ⊏ z := by
  rcases reaches_iff.mp h₁ with h₁ | ⟨w, Rxw, Rwy⟩
  · exact M.mRel_of_iRel_mRel h₁ h₂
  · exact _root_.trans Rxw <| M.mRel_of_iRel_mRel Rwy h₂

instance [IsTrans _ M.MRel] : IsTrans _ (Reaches (M := M)) where
  trans x y z h₁ h₂ := by
    rcases reaches_iff.mp h₂ with h₂ | ⟨w, Ryw, Rwz⟩
    · grind
    · exact reaches_iff.mpr <| .inr ⟨w, mRel_of_reaches_mRel h₁ Ryw, Rwz⟩

/-- `y` sees `x`, and every world that sees `x` reaches `y`. -/
structure IsImmediatePredecessor (y x : M.World) : Prop where
  mRel : y ⊏ x
  reaches {z : M.World} : z ⊏ x → z ◀ y

end Reaches

end Model

namespace Model.World

open Model

variable {κ α : Type*} {M : Model κ α} {x y : M.World} {a : α} {A B : Formula α}

@[grind]
def Forces (M : Model κ α) (x : M.World) : Formula α → Prop
  | #a       => M x a
  | ⊥        => False
  | .and A B => Forces M x A ∧ Forces M x B
  | .or A B  => Forces M x A ∨ Forces M x B
  | .imp A B => ∀ y, x ≼ y → Forces M y A → Forces M y B
  | .box A   => ∀ y, x ⊏ y → Forces M y A

scoped notation:55 x:56 " ⊩[" M "] " A:56 => Forces M x A

scoped notation:55 x:56 " ⊮[" M "] " A:56 => ¬Forces M x A

scoped notation:55 x:56 " ⊩ " A:56 => Forces _ x A

scoped notation:55 x:56 " ⊮ " A:56 => ¬Forces _ x A

@[simp, grind =] lemma forces_atom : x ⊩ #a ↔ M x a := Iff.rfl

@[simp, grind .] lemma not_forces_bot : x ⊮ ⊥ := id

@[simp, grind .] lemma forces_top : x ⊩ ⊤ := fun _ _ ↦ id

@[grind =] lemma forces_and : x ⊩ A ⋏ B ↔ x ⊩ A ∧ x ⊩ B := Iff.rfl

@[grind =] lemma forces_or : x ⊩ A ⋎ B ↔ x ⊩ A ∨ x ⊩ B := Iff.rfl

@[grind =] lemma forces_imp : x ⊩ A 🡒 B ↔ ∀ y, x ≼ y → y ⊩ A → y ⊩ B := Iff.rfl

@[grind =] lemma forces_neg : x ⊩ ∼A ↔ ∀ y, x ≼ y → y ⊮ A := Iff.rfl

@[grind =] lemma forces_box : x ⊩ □A ↔ ∀ y, x ⊏ y → y ⊩ A := Iff.rfl

@[grind =]
lemma forces_iff : x ⊩ A 🡘 B ↔ ∀ y, x ≼ y → (y ⊩ A ↔ y ⊩ B) :=
  ⟨fun h y Rxy ↦ ⟨h.1 y Rxy, h.2 y Rxy⟩,
    fun h ↦ ⟨fun y Rxy ↦ (h y Rxy).mp, fun y Rxy ↦ (h y Rxy).mpr⟩⟩

@[grind =]
lemma not_forces_box : x ⊮ □A ↔ ∃ y, x ⊏ y ∧ y ⊮ A := by simp [forces_box]

@[grind →]
lemma Forces.mono (Rxy : x ≼ y) (h : x ⊩ A) : y ⊩ A := by
  induction A generalizing x y with
  | atom a => exact M.val_persistent Rxy h
  | falsum => exact h
  | and A B ihA ihB => exact ⟨ihA Rxy h.1, ihB Rxy h.2⟩
  | or A B ihA ihB => exact h.imp (ihA Rxy) (ihB Rxy)
  | imp A B => exact fun z Ryz ↦ h z (M.iRel_trans Rxy Ryz)
  | box A => exact fun z Ryz ↦ h z (M.mRel_of_iRel_mRel Rxy Ryz)

lemma forces_conj₂ : {l : List (Formula α)} → (x ⊩ ⋀l ↔ ∀ B ∈ l, x ⊩ B)
  | [] => by simp
  | [B] => by simp
  | B :: C :: l => by simp [forces_and, forces_conj₂ (l := C :: l)]

@[simp, grind =]
lemma forces_conj {Γ : FormulaFinset α} : x ⊩ Γ.conj ↔ ∀ B ∈ Γ, x ⊩ B := by
  simp [Finset.conj, forces_conj₂]

@[simp, grind =]
lemma forces_conj' {ι : Type*} {s : Finset ι} {f : ι → Formula α} :
    (x ⊩ ⩕ i ∈ s, f i) ↔ ∀ i ∈ s, x ⊩ f i := by
  simp [Finset.conj', List.conj', forces_conj₂]

lemma forces_disj₂ : {l : List (Formula α)} → (x ⊩ ⋁l ↔ ∃ B ∈ l, x ⊩ B)
  | [] => by simp
  | [B] => by simp
  | B :: C :: l => by simp [forces_or, forces_disj₂ (l := C :: l)]

@[simp, grind =]
lemma forces_disj {Γ : FormulaFinset α} : x ⊩ Γ.disj ↔ ∃ B ∈ Γ, x ⊩ B := by
  simp [Finset.disj, forces_disj₂]

end Model.World

namespace Model

open World

variable {κ α : Type*}

instance : Semantics (Model κ α) (Formula α) := ⟨fun M A ↦ ∀ x : M.World, World.Forces M x A⟩

@[grind =]
lemma models_iff {M : Model κ α} {A : Formula α} : M ⊧ A ↔ ∀ x : M.World, World.Forces M x A :=
  Iff.rfl

end Model

/-! ### Substitution -/

namespace Model

open Formula World

variable {κ α β : Type*}

/-- The model on the frame of `M` in which an atom `a` holds where `s a` is forced in `M`. -/
def subst (M : Model κ α) (s : Substitution β α) : Model κ β where
  IRel' := M.IRel'
  MRel' := M.MRel'
  Val' x a := x ⊩ s a
  iRel_refl := M.iRel_refl
  iRel_trans := M.iRel_trans
  val_persistent h ha := Forces.mono (M := M) h ha
  mRel_of_iRel_mRel := M.mRel_of_iRel_mRel

variable {M : Model κ α} {s : Substitution β α}

lemma forces_subst {x : M.World} {A : Formula β} : x ⊩[M.subst s] A ↔ x ⊩ A⟦s⟧ := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB => exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr ihA ihB
  | box A ih => exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ ih

lemma forces_subst_congr [IsTrans _ M.MRel] {t : Substitution β α} {A : Formula β} {x : M.World}
    (h₁ : ∀ b, A.ModalizedIn b ∨ x ⊩ s b 🡘 t b) (h₂ : ∀ b, x ⊩ □(s b 🡘 t b)) :
    x ⊩ A⟦s⟧ ↔ x ⊩ A⟦t⟧ := by
  induction A generalizing x with
  | atom b => exact forces_iff.mp ((h₁ b).resolve_left (· rfl)) x (M.iRel_refl x)
  | falsum => rfl
  | and A B ihA ihB => exact and_congr (ihA (by grind) h₂) (ihB (by grind) h₂)
  | or A B ihA ihB => exact or_congr (ihA (by grind) h₂) (ihB (by grind) h₂)
  | imp A B ihA ihB =>
    exact forall_congr' fun y ↦ imp_congr_right fun Rxy ↦ imp_congr
      (ihA (by grind) fun b ↦ (h₂ b).mono Rxy) (ihB (by grind) fun b ↦ (h₂ b).mono Rxy)
  | box A ih =>
    exact forall_congr' fun y ↦ imp_congr_right fun Rxy ↦
      ih (fun b ↦ .inr <| h₂ b y Rxy) fun b z Ryz ↦ h₂ b z (IsTrans.trans _ _ _ Rxy Ryz)

instance [M.IsGL] : (M.subst s).IsGL where
  toIsTrans := inferInstanceAs (IsTrans _ M.MRel)
  toIsConverseWellFounded := inferInstanceAs (IsConverseWellFounded _ M.MRel)

instance [M.IsGathering] : (M.subst s).IsGathering where
  gathering := IsGathering.gathering (M := M)

end Model

/-! ### Pullback -/

namespace Model

open World

variable {κ κ' α : Type*} {M : Model κ α} {f : κ' → κ} {A : Formula α}

/-- The model on `κ'` whose relations and valuation are those of `M` at the images under `f`. -/
def comap (M : Model κ α) (f : κ' → κ) : Model κ' α where
  IRel' x y := M.IRel' (f x) (f y)
  MRel' x y := M.MRel' (f x) (f y)
  Val' x := M.Val' (f x)
  iRel_refl x := M.iRel_refl (f x)
  iRel_trans := M.iRel_trans
  val_persistent := M.val_persistent
  mRel_of_iRel_mRel := M.mRel_of_iRel_mRel

@[grind =] lemma comap_iRel {x y : (M.comap f).World} : x ≼ y ↔ IRel (M := M) (f x) (f y) := Iff.rfl

@[grind =] lemma comap_mRel {x y : (M.comap f).World} : x ⊏ y ↔ MRel (M := M) (f x) (f y) := Iff.rfl

lemma forces_comap (hf : f.Surjective) {x : κ'} : x ⊩[M.comap f] A ↔ f x ⊩[M] A := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB =>
    apply Iff.trans _ hf.forall.symm
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr ihA ihB
  | box A ih =>
    apply Iff.trans _ hf.forall.symm
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ ih

lemma models_comap (hf : f.Surjective) : M.comap f ⊧ A ↔ M ⊧ A := by
  apply Iff.trans _ hf.forall.symm
  exact forall_congr' fun _ ↦ forces_comap hf

end Model

end Kripke

/-! ### Kripke soundness of normal logics -/

/-- For any forcing relation `F` persistent along a preorder `R`, with the clauses of intuitionistic
forcing for `⊥`, `⋏`, `⋎` and `🡒`, the set of the formulas forced at all worlds in `X` contains the
theorems of intuitionistic propositional logic and is closed under modus ponens. -/
lemma Logic.int_setOf_forces {κ α : Type*} {R : κ → κ → Prop} {F : κ → Formula α → Prop}
    (refl : ∀ x, R x x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (mono : ∀ {x y A}, R x y → F x A → F y A) (bot : ∀ {x}, ¬F x ⊥)
    (and : ∀ {x A B}, F x (A ⋏ B) ↔ F x A ∧ F x B) (or : ∀ {x A B}, F x (A ⋎ B) ↔ F x A ∨ F x B)
    (imp : ∀ {x A B}, F x (A 🡒 B) ↔ ∀ y, R x y → F y A → F y B) (X : Set κ) :
    Entailment.Int ({A | ∀ x ∈ X, F x A} : Logic α) where
  mdp h₁ h₂ x hx := imp.mp (h₁ x hx) x (refl x) (h₂ x hx)
  verum x _ := imp.mpr fun _ _ ↦ id
  implyK x _ := by grind
  implyS x _ := by grind
  and₁ x _ := by grind
  and₂ x _ := by grind
  and₃ x _ := by grind
  or₁ x _ := by grind
  or₂ x _ := by grind
  or₃ x _ := by grind
  efq x _ := by grind
  neg_equiv x _ := and.mpr ⟨imp.mpr fun _ _ ↦ id, imp.mpr fun _ _ ↦ id⟩

namespace Logic.normalOf

open Kripke Kripke.Model Kripke.Model.World

variable {κ α : Type*} {M : Model κ α} {𝔸 : Set (Formula α)} {A : Formula α}

theorem sound (h𝔸 : ∀ A ∈ 𝔸, M ⊧ A) (h : normalOf 𝔸 ⊢ A) : M ⊧ A := by
  have := int_setOf_forces (F := Forces M) M.iRel_refl M.iRel_trans Forces.mono not_forces_bot
    forces_and forces_or forces_imp Set.univ
  have h₁ : ({A | ∀ x ∈ Set.univ, x ⊩[M] A} : Logic α) ⊢ A :=
    minimal (fun B hB x _ ↦ h𝔸 B hB x)
      (fun B C _ _ y _ h₁ z Ryz h₂ w Rzw ↦
        h₁ w (M.mRel_of_iRel_mRel Ryz Rzw) w (M.iRel_refl w) (h₂ w Rzw))
      (fun B _ hB x _ y _ ↦ hB y trivial) h
  exact fun x ↦ h₁ x trivial

end Logic.normalOf

/-! ### Forcing of sequents -/

namespace Kripke

open Model.World

variable {κ α : Type*} {M : Model κ α} {Γ Γ' Δ Δ' : FormulaFinset α} {A B : Formula α}

/-- Some formula of the succedent is forced at `x` if all formulas of the antecedent are. -/
def Model.World.ForcesSequent (M : Model κ α) (x : M.World) (S : Sequent α) : Prop :=
  (∀ C ∈ S.ant, x ⊩ C) → ∃ D ∈ S.suc, x ⊩ D

scoped[FFL.IntuitionisticProvabilityLogic.Kripke.Model.World]
  notation:55 x:56 " ⊩[" M "] " S:56 => Model.World.ForcesSequent M x S

scoped[FFL.IntuitionisticProvabilityLogic.Kripke.Model.World]
  notation:55 x:56 " ⊩ " S:56 => Model.World.ForcesSequent _ x S

def Model.ValidateSequent (M : Model κ α) (S : Sequent α) : Prop := ∀ x : M.World, x ⊩ S

scoped[FFL.IntuitionisticProvabilityLogic.Kripke.Model]
  infix:45 " ⊧ " => Model.ValidateSequent

namespace Model.World

variable {x : M.World}

@[grind .] lemma forcesSequent_axm : x ⊩ ({A} ⟹ {A}) := fun hx ↦ ⟨A, by simp, hx A (by simp)⟩

@[grind .] lemma forcesSequent_botL : x ⊩ ({⊥} ⟹ ∅) := fun hx ↦ (hx ⊥ (by simp)).elim

@[grind →]
lemma forcesSequent_wkL (h : x ⊩ (Γ ⟹ Δ)) (hΓ : Γ ⊆ Γ') : x ⊩ (Γ' ⟹ Δ) :=
  fun hx ↦ h fun C hC ↦ hx C (hΓ hC)

@[grind →]
lemma forcesSequent_wkR (h : x ⊩ (Γ ⟹ Δ)) (hΔ : Δ ⊆ Δ') : x ⊩ (Γ ⟹ Δ') :=
  fun hx ↦ (h hx).imp fun _ hD ↦ ⟨hΔ hD.1, hD.2⟩

variable [DecidableEq α]

@[grind →]
lemma forcesSequent_andL (h : x ⊩ (insert A (insert B Γ) ⟹ Δ)) :
    x ⊩ (insert (A ⋏ B) Γ ⟹ Δ) := by
  intro hx
  obtain ⟨⟨hA, hB⟩, hΓ⟩ := (Finset.forall_mem_insert _ _ _).mp hx
  exact h <| (Finset.forall_mem_insert _ _ _).mpr
    ⟨hA, (Finset.forall_mem_insert _ _ _).mpr ⟨hB, hΓ⟩⟩

@[grind →]
lemma forcesSequent_andR (h₁ : x ⊩ (Γ ⟹ insert A Δ)) (h₂ : x ⊩ (Γ ⟹ insert B Δ)) :
    x ⊩ (Γ ⟹ insert (A ⋏ B) Δ) := by
  intro hx
  obtain ⟨C, hC, hxC⟩ := h₁ hx
  obtain ⟨D, hD, hxD⟩ := h₂ hx
  rcases Finset.mem_insert.mp hC with rfl | hC
  · rcases Finset.mem_insert.mp hD with rfl | hD
    · exact ⟨C ⋏ D, Finset.mem_insert_self _ _, hxC, hxD⟩
    · exact ⟨D, Finset.mem_insert_of_mem hD, hxD⟩
  · exact ⟨C, Finset.mem_insert_of_mem hC, hxC⟩

@[grind →]
lemma forcesSequent_orL (h₁ : x ⊩ (insert A Γ ⟹ Δ)) (h₂ : x ⊩ (insert B Γ ⟹ Δ)) :
    x ⊩ (insert (A ⋎ B) Γ ⟹ Δ) := by
  intro hx
  obtain ⟨hAB, hΓ⟩ := (Finset.forall_mem_insert _ _ _).mp hx
  rcases hAB with hA | hB
  · exact h₁ <| (Finset.forall_mem_insert _ _ _).mpr ⟨hA, hΓ⟩
  · exact h₂ <| (Finset.forall_mem_insert _ _ _).mpr ⟨hB, hΓ⟩

@[grind →]
lemma forcesSequent_orR (h : x ⊩ (Γ ⟹ insert A (insert B Δ))) :
    x ⊩ (Γ ⟹ insert (A ⋎ B) Δ) := by
  intro hx
  obtain ⟨C, hC, hxC⟩ := h hx
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact ⟨C ⋎ B, Finset.mem_insert_self _ _, .inl hxC⟩
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact ⟨A ⋎ C, Finset.mem_insert_self _ _, .inr hxC⟩
  · exact ⟨C, Finset.mem_insert_of_mem hC, hxC⟩

@[grind →]
lemma forcesSequent_impL (h₁ : x ⊩ (Γ ⟹ insert A Δ)) (h₂ : x ⊩ (insert B Γ ⟹ Δ)) :
    x ⊩ (insert (A 🡒 B) Γ ⟹ Δ) := by
  intro hx
  obtain ⟨hAB, hΓ⟩ := (Finset.forall_mem_insert _ _ _).mp hx
  obtain ⟨C, hC, hxC⟩ := h₁ hΓ
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact h₂ <| (Finset.forall_mem_insert _ _ _).mpr ⟨hAB x (M.iRel_refl x) hxC, hΓ⟩
  · exact ⟨C, hC, hxC⟩

lemma forcesSequent_boxK (h : ∀ y, x ⊏ y → y ⊩ (Γ ⟹ {A})) : x ⊩ (Γ.box ⟹ {□A}) := by
  intro hx
  use □A, Finset.mem_singleton_self _
  intro y Rxy
  simpa using h y Rxy fun C hC ↦ hx _ (Finset.mem_image_of_mem _ hC) y Rxy

private lemma forces_union_box [IsTrans _ M.MRel] {y : M.World} (hx : ∀ C ∈ Γ.box, x ⊩ C)
    (Rxy : x ⊏ y) : ∀ C ∈ Γ ∪ Γ.box, y ⊩ C := by
  simp only [Finset.mem_union, Finset.mem_image]
  rintro C (hC | ⟨C, hC, rfl⟩)
  · exact hx _ (Finset.mem_image_of_mem _ hC) y Rxy
  · exact fun z Ryz ↦ hx _ (Finset.mem_image_of_mem _ hC) z (IsTrans.trans _ _ _ Rxy Ryz)

lemma forcesSequent_boxK4 [IsTrans _ M.MRel] (h : ∀ y, x ⊏ y → y ⊩ (Γ ∪ Γ.box ⟹ {A})) :
    x ⊩ (Γ.box ⟹ {□A}) := by
  intro hx
  use □A, Finset.mem_singleton_self _
  intro y Rxy
  simpa using h y Rxy <| forces_union_box hx Rxy

lemma forcesSequent_boxGL [M.IsGL] (h : ∀ y, x ⊏ y → y ⊩ (insert (□A) (Γ ∪ Γ.box) ⟹ {A})) :
    x ⊩ (Γ.box ⟹ {□A}) := by
  intro hx
  use □A, Finset.mem_singleton_self _
  by_contra hA
  obtain ⟨y, Rxy, hy⟩ := not_forces_box.mp hA
  obtain ⟨t, ⟨Rxt, ht⟩, tmax⟩ := M.terminalOf {y | x ⊏ y ∧ y ⊮ A} ⟨y, Rxy, hy⟩
  have h₁ : t ⊩ □A := fun z Rtz ↦ by_contra fun hz ↦ tmax z ⟨IsTrans.trans _ _ _ Rxt Rtz, hz⟩ Rtz
  apply ht
  simpa using h t Rxt <| (Finset.forall_mem_insert _ _ _).mpr ⟨h₁, forces_union_box hx Rxt⟩

@[grind →]
lemma forcesSequent_cut {Γ₁ Γ₂ Δ₁ Δ₂ : FormulaFinset α}
    (h₁ : x ⊩ (Γ₁ ⟹ insert A Δ₁)) (h₂ : x ⊩ (insert A Γ₂ ⟹ Δ₂)) :
    x ⊩ (Γ₁ ∪ Γ₂ ⟹ Δ₁ ∪ Δ₂) := by
  intro hx
  obtain ⟨D, hD, hxD⟩ := h₁ fun C hC ↦ hx C (Finset.mem_union_left _ hC)
  rcases Finset.mem_insert.mp hD with rfl | hD
  · obtain ⟨E, hE, hxE⟩ := h₂ <| (Finset.forall_mem_insert _ _ _).mpr
      ⟨hxD, fun C hC ↦ hx C (Finset.mem_union_right _ hC)⟩
    exact ⟨E, Finset.mem_union_right _ hE, hxE⟩
  · exact ⟨D, Finset.mem_union_left _ hD, hxD⟩

end Model.World

namespace Model

lemma validateSequent_singleton_iff :
    M ⊧ (Γ ⟹ {A}) ↔ ∀ x : M.World, (∀ C ∈ Γ, x ⊩ C) → x ⊩ A := by
  simp [ValidateSequent, ForcesSequent]

/-! #### Soundness of the propositional rules -/

@[grind .]
lemma validateSequent_axm : M ⊧ ({A} ⟹ {A}) := fun _ ↦ forcesSequent_axm

@[grind .]
lemma validateSequent_botL : M ⊧ ({⊥} ⟹ ∅) := fun _ ↦ forcesSequent_botL

@[grind →]
lemma validateSequent_wkL (h : M ⊧ (Γ ⟹ Δ)) (hΓ : Γ ⊆ Γ') : M ⊧ (Γ' ⟹ Δ) :=
  fun x ↦ forcesSequent_wkL (h x) hΓ

@[grind →]
lemma validateSequent_wkR (h : M ⊧ (Γ ⟹ Δ)) (hΔ : Δ ⊆ Δ') : M ⊧ (Γ ⟹ Δ') :=
  fun x ↦ forcesSequent_wkR (h x) hΔ

variable [DecidableEq α]

@[grind →]
lemma validateSequent_andL (h : M ⊧ (insert A (insert B Γ) ⟹ Δ)) :
    M ⊧ (insert (A ⋏ B) Γ ⟹ Δ) := fun x ↦ forcesSequent_andL (h x)

@[grind →]
lemma validateSequent_andR (h₁ : M ⊧ (Γ ⟹ insert A Δ)) (h₂ : M ⊧ (Γ ⟹ insert B Δ)) :
    M ⊧ (Γ ⟹ insert (A ⋏ B) Δ) := fun x ↦ forcesSequent_andR (h₁ x) (h₂ x)

@[grind →]
lemma validateSequent_orL (h₁ : M ⊧ (insert A Γ ⟹ Δ)) (h₂ : M ⊧ (insert B Γ ⟹ Δ)) :
    M ⊧ (insert (A ⋎ B) Γ ⟹ Δ) := fun x ↦ forcesSequent_orL (h₁ x) (h₂ x)

@[grind →]
lemma validateSequent_orR (h : M ⊧ (Γ ⟹ insert A (insert B Δ))) :
    M ⊧ (Γ ⟹ insert (A ⋎ B) Δ) := fun x ↦ forcesSequent_orR (h x)

@[grind →]
lemma validateSequent_impL (h₁ : M ⊧ (Γ ⟹ insert A Δ)) (h₂ : M ⊧ (insert B Γ ⟹ Δ)) :
    M ⊧ (insert (A 🡒 B) Γ ⟹ Δ) := fun x ↦ forcesSequent_impL (h₁ x) (h₂ x)

/-- Unlike the other rules, this one is not sound world by world. -/
@[grind →]
lemma validateSequent_impR (h : M ⊧ (insert A Γ ⟹ {B})) : M ⊧ (Γ ⟹ {A 🡒 B}) := by
  apply validateSequent_singleton_iff.mpr
  intro x hx y Rxy hA
  exact validateSequent_singleton_iff.mp h y <|
    (Finset.forall_mem_insert _ _ _).mpr ⟨hA, fun C hC ↦ (hx C hC).mono Rxy⟩

end Model

end Kripke

end FFL.IntuitionisticProvabilityLogic

end
