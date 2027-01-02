module

public import AlphaCentauri.Propositional.Formula.Atoms
public import AlphaCentauri.Propositional.Kripke.Completeness
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Pointed Kripke models

Kripke models with a distinguished world, and extensions of families of them by a world below.
-/

@[expose] public section

namespace FFL.Propositional.Kripke

open Model World
open scoped Formula

universe w

/-- A Kripke model with one of its worlds. -/
structure PointedModel (α : Type*) where
  {World : Type w}
  model : Model World α
  point : World

namespace PointedModel

variable {α β ι : Type*} {A B : Formula α} {P P' : PointedModel α} {Q : ι → PointedModel α}

instance : Semantics (PointedModel α) (Formula α) := ⟨fun P A ↦ P.point ⊩[P.model] A⟩

@[grind =] lemma models_iff : P ⊧ A ↔ P.point ⊩[P.model] A := Iff.rfl

lemma models_of_provable_imp (h : 𝐈𝐧𝐭 ⊢ A 🡒 B) (hA : P ⊧ A) : P ⊧ B :=
  Logic.Int.kripke_sound P.model h _ _ (P.model.rel_refl _) hA

lemma models_congr_of_provable_iff (h : 𝐈𝐧𝐭 ⊢ A 🡘 B) : P ⊧ A ↔ P ⊧ B :=
  ⟨models_of_provable_imp (Entailment.K_left h), models_of_provable_imp (Entailment.K_right h)⟩

/-- The point has finitely many worlds above it. -/
def IsFinite (P : PointedModel α) : Prop := {x : P.model.World | P.point ≼ x}.Finite

@[simp, grind .]
lemma isFinite_of_finite [Finite P.World] : P.IsFinite := Set.toFinite _

lemma provable_imp_iff_forall_isFinite :
    𝐈𝐧𝐭 ⊢ A 🡒 B ↔ ∀ P : PointedModel.{w} α, P.IsFinite → P ⊧ A → P ⊧ B := by
  constructor
  · exact fun h _ _ ↦ models_of_provable_imp h
  · intro h
    apply Logic.Int.provable_iff_forall_finite_kripke.{_, w}.mpr
    exact fun M _ _ _ y _ ↦ h ⟨M, y⟩ (Set.toFinite _)

/-! ### Extensions -/

/-- `P` extends the family `Q`: there are worlds `y i` above the point of `P` which force the same
formulas as the points of `Q i`, and every world above the point of `P` is equivalent to it or lies
above some `y i`. -/
def Extends (P : PointedModel α) (Q : ι → PointedModel α) : Prop :=
  ∃ y : ι → P.model.World, (∀ i, P.point ≼ y i) ∧ (∀ i A, y i ⊩ A ↔ Q i ⊧ A) ∧
    ∀ z, P.point ≼ z → z ≼ P.point ∨ ∃ i, y i ≼ z

namespace Extends

lemma models_of_models (h : P.Extends Q) (hA : P ⊧ A) (i : ι) : Q i ⊧ A := by
  obtain ⟨y, hy, hQ, -⟩ := h
  exact (hQ i A).mp <| Forces.mono (hy i) hA

lemma models_imp_iff (h : P.Extends Q) :
    P ⊧ A 🡒 B ↔ (P ⊧ A → P ⊧ B) ∧ ∀ i, Q i ⊧ A 🡒 B := by
  constructor
  · intro hAB
    exact ⟨hAB _ (P.model.rel_refl _), h.models_of_models hAB⟩
  · rintro ⟨h₁, h₂⟩ z Rz hA
    obtain ⟨y, -, hQ, hz⟩ := h
    rcases hz z Rz with Rz' | ⟨i, Ri⟩
    · exact (h₁ (hA.mono Rz')).mono Rz
    · exact (hQ i _).mpr (h₂ i) z Ri hA

/-- The subformulas of `A` forced by an extension of a family are determined by the atoms it forces
and by the subformulas of `A` forced in the whole family. -/
lemma models_iff_of_mem_subformulas [DecidableEq α] {κ : Type*} {Q' : κ → PointedModel α}
    (h : P.Extends Q) (h' : P'.Extends Q')
    (hQ : ∀ B ∈ A.subformulas, (∀ i, Q i ⊧ B) ↔ ∀ i, Q' i ⊧ B)
    (hA : ∀ a, #a ∈ A.subformulas → (P ⊧ #a ↔ P' ⊧ #a)) (hB : B ∈ A.subformulas) :
    P ⊧ B ↔ P' ⊧ B := by
  induction B with
  | atom a => exact hA a hB
  | falsum => rfl
  | and B C ihB ihC =>
    have h₁ := Formula.subformulas.mem_and hB
    exact and_congr (ihB h₁.left) (ihC h₁.right)
  | or B C ihB ihC =>
    have h₁ := Formula.subformulas.mem_or hB
    exact or_congr (ihB h₁.left) (ihC h₁.right)
  | imp B C ihB ihC =>
    have h₁ := Formula.subformulas.mem_imp hB
    rw [h.models_imp_iff, h'.models_imp_iff, ihB h₁.left, ihC h₁.right, hQ _ hB]

/-- The formulas forced by an extension of a family are determined by the atoms it forces. -/
lemma models_congr (h : P.Extends Q) (h' : P'.Extends Q)
    (hA : ∀ a ∈ A.atoms, P ⊧ #a ↔ P' ⊧ #a) : P ⊧ A ↔ P' ⊧ A := by
  classical
  exact h.models_iff_of_mem_subformulas h' (fun _ _ ↦ Iff.rfl)
    (fun a ha ↦ hA a <| Formula.atom_mem_subformulas.mp ha) Formula.subformulas.mem_self

end Extends

/-! ### Substitution -/

/-- The point of `P` in the model on the same frame in which an atom `a` holds where `s a` is
forced in `P`. -/
def subst (P : PointedModel α) (s : Formula.Substitution β α) : PointedModel β :=
  ⟨P.model.subst s, P.point⟩

variable {s : Formula.Substitution β α}

@[simp, grind =]
lemma models_subst {A : Formula β} : P.subst s ⊧ A ↔ P ⊧ A⟦s⟧ := forces_subst

@[simp, grind =] lemma isFinite_subst : (P.subst s).IsFinite ↔ P.IsFinite := Iff.rfl

lemma Extends.subst {s : Formula.Substitution α α} (h : P.Extends Q)
    (hs : ∀ i a, Q i ⊧ #a 🡘 s a) : (P.subst s).Extends Q := by
  obtain ⟨y, hy, hQ, hz⟩ := h
  use y
  and_intros
  · exact hy
  · intro i A
    calc
      y i ⊩[P.model.subst s] A ↔ y i ⊩[P.model] A⟦s⟧ := forces_subst
      _ ↔ y i ⊩[P.model] A⟦.id⟧ := (forces_subst_congr fun a ↦ (hQ i _).mpr (hs i a)).symm
      _ ↔ Q i ⊧ A := by rw [Formula.subst_id, hQ]
  · exact hz

lemma Extends.subst_subst {Q : ι → PointedModel α} (h : P.Extends Q)
    (s : Formula.Substitution β α) : (P.subst s).Extends fun i ↦ (Q i).subst s := by
  obtain ⟨y, hy, hQ, hz⟩ := h
  exact ⟨y, hy, fun i _ ↦ forces_subst.trans <| (hQ i _).trans models_subst.symm, hz⟩

/-! ### Gluing -/

section glue

variable (Q)

/-- The order on the worlds of the `Q i` with a new root `none`. -/
inductive GlueRel : Option (Σ i, (Q i).World) → Option (Σ i, (Q i).World) → Prop
  | refl (z) : GlueRel z z
  | root {i} {x : (Q i).model.World} : (Q i).point ≼ x → GlueRel none (some ⟨i, x⟩)
  | lift {i} {x y : (Q i).model.World} : x ≼ y → GlueRel (some ⟨i, x⟩) (some ⟨i, y⟩)

variable {Q}

/-- The worlds of the `Q i` with a new root below their points, at which the atoms in `V` hold. -/
def glue (Q : ι → PointedModel α) (V : Set α) (hV : ∀ i, ∀ a ∈ V, Q i ⊧ #a) : PointedModel α where
  World := Option (Σ i, (Q i).World)
  model :=
    { Rel' := GlueRel Q
      Val' := fun
        | none, a => a ∈ V
        | some ⟨i, x⟩, a => (Q i).model x a
      rel_refl := .refl
      rel_trans := by
        intro x y z hxy hyz
        cases hxy <;> cases hyz <;> grind [GlueRel]
      val_persistent := by
        intro x y a hxy ha
        cases hxy with
        | refl => exact ha
        | root h => exact (Q _).model.val_persistent h (hV _ a ha)
        | lift h => exact (Q _).model.val_persistent h ha }
  point := none

variable {V : Set α} {hV : ∀ i, ∀ a ∈ V, Q i ⊧ #a}

@[simp, grind =] lemma models_glue_atom {a : α} : glue Q V hV ⊧ #a ↔ a ∈ V := Iff.rfl

lemma forces_glue_some {i : ι} {x : (Q i).World} :
    some ⟨i, x⟩ ⊩[(glue Q V hV).model] A ↔ x ⊩[(Q i).model] A := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB =>
    constructor
    · intro h y Rxy hA
      exact ihB.mp <| h (some ⟨i, y⟩) (.lift Rxy) (ihA.mpr hA)
    · intro h y Rxy hA
      cases Rxy with
      | refl => exact ihB.mpr <| h x ((Q i).model.rel_refl x) (ihA.mp hA)
      | lift Rxy => exact ihB.mpr <| h _ Rxy (ihA.mp hA)

lemma extends_glue : (glue Q V hV).Extends Q := by
  use fun i ↦ some ⟨i, (Q i).point⟩
  and_intros
  · exact fun i ↦ .root ((Q i).model.rel_refl _)
  · exact fun i A ↦ forces_glue_some
  · rintro _ (_ | h | _)
    · exact .inl (.refl _)
    · exact .inr ⟨_, .lift h⟩

lemma extends_glue_above : (glue Q V hV).Extends
    fun z : Σ i, {x : (Q i).model.World // (Q i).point ≼ x} ↦ ⟨(Q z.1).model, z.2.val⟩ := by
  use fun z ↦ some ⟨z.1, z.2.val⟩
  and_intros
  · exact fun z ↦ .root z.2.prop
  · exact fun z A ↦ forces_glue_some
  · rintro _ (_ | Rx | _)
    · exact .inl (.refl _)
    · exact .inr ⟨⟨_, _, Rx⟩, .refl _⟩

lemma IsFinite.glue [Finite ι] (h : ∀ i, (Q i).IsFinite) : (glue Q V hV).IsFinite := by
  have h₁ := Set.finite_iUnion fun i ↦ Set.Finite.image (fun x ↦ some (Sigma.mk i x)) (h i)
  apply (h₁.insert none).subset
  rintro _ (_ | h | _)
  · exact Set.mem_insert _ _
  · exact .inr <| Set.mem_iUnion.mpr ⟨_, _, h, rfl⟩

end glue

end PointedModel

end FFL.Propositional.Kripke

end
