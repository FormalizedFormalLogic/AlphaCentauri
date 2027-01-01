module

public import AlphaCentauri.Propositional.Kripke.Basic
public import Mathlib.Basic.Countable.Small

/-!
# Kripke completeness of intuitionistic propositional logic

The canonical model of the prime sets of subformulas of a formula, and the finite model property.
-/

@[expose] public section

namespace FFL.Propositional

open FFL.Entailment
open Kripke Kripke.Model Kripke.Model.World

namespace Kripke

variable {α : Type*} [DecidableEq α] {A B C : Formula α}

/-- A set of subformulas of `A` which is consistent, closed under derivability among the
subformulas of `A`, and contains a disjunct of each of its disjunctions. -/
structure PrimeSet (A : Formula α) where
  formulas : Finset (Formula α)
  subset_subformulas : formulas ⊆ A.subformulas
  mem_of_provable : ∀ B ∈ A.subformulas, ↑formulas *⊢[(𝐈𝐧𝐭 : Logic α)] B → B ∈ formulas
  unprovable_bot : ↑formulas *⊬[(𝐈𝐧𝐭 : Logic α)] ⊥
  mem_or_mem : ∀ {B C}, B ⋎ C ∈ formulas → B ∈ formulas ∨ C ∈ formulas

namespace PrimeSet

@[grind inj]
lemma formulas_injective : Function.Injective (formulas : PrimeSet A → Finset (Formula α)) := by
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ rfl
  rfl

instance : Finite (PrimeSet A) :=
  Finite.of_injective
    (β := A.subformulas.powerset)
    (fun x ↦ ⟨x.formulas, Finset.mem_powerset.mpr x.subset_subformulas⟩)
    (fun _ _ h ↦ formulas_injective (congrArg Subtype.val h))

lemma exists_extension {Γ : Finset (Formula α)} (hΓ : Γ ⊆ A.subformulas)
    (h : ↑Γ *⊬[(𝐈𝐧𝐭 : Logic α)] C) :
    ∃ x : PrimeSet A, Γ ⊆ x.formulas ∧ ↑x.formulas *⊬[(𝐈𝐧𝐭 : Logic α)] C := by
  classical
  let s := A.subformulas.powerset.filter
    fun Δ : Finset (Formula α) ↦ ↑Δ *⊬[(𝐈𝐧𝐭 : Logic α)] C
  obtain ⟨Δ, hΓΔ, hΔ⟩ := s.exists_le_maximal <|
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΓ, h⟩
  obtain ⟨hΔsub, hΔC⟩ := Finset.mem_filter.mp hΔ.prop
  rw [Finset.mem_powerset] at hΔsub
  have insert_provable : ∀ D ∈ A.subformulas, D ∉ Δ →
      insert D (Δ : Set (Formula α)) *⊢[(𝐈𝐧𝐭 : Logic α)] C := by
    intro D hD hDΔ
    by_contra hC
    have : insert D Δ ∈ s := by
      apply Finset.mem_filter.mpr
      and_intros
      · exact Finset.mem_powerset.mpr (Finset.insert_subset hD hΔsub)
      · rwa [Finset.coe_insert]
    exact hDΔ <| hΔ.le_of_ge this (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
  have mem_of_provable :
      ∀ D ∈ A.subformulas, ↑Δ *⊢[(𝐈𝐧𝐭 : Logic α)] D → D ∈ Δ := by
    intro D hD hΔD
    by_contra hDΔ
    exact hΔC <| Context.mdp (Context.deduct (insert_provable D hD hDΔ)) hΔD
  have unprovable_bot : ↑Δ *⊬[(𝐈𝐧𝐭 : Logic α)] ⊥ :=
    fun hbot ↦ hΔC <| Context.mdp (Context.of efq) hbot
  have mem_or_mem : ∀ {D E}, D ⋎ E ∈ Δ → D ∈ Δ ∨ E ∈ Δ := by
    intro D E hDE
    have hsub := Formula.subformulas.mem_or (hΔsub hDE)
    by_contra! hc
    exact hΔC <| Context.mdp
      (Context.mdp
        (Context.mdp (Context.of or₃) (Context.deduct (insert_provable D hsub.left hc.left)))
        (Context.deduct (insert_provable E hsub.right hc.right)))
      (Context.by_axm hDE)
  exact ⟨⟨Δ, hΔsub, mem_of_provable, unprovable_bot, mem_or_mem⟩, hΓΔ, hΔC⟩

end PrimeSet

/-- The model of the prime sets of subformulas of `A`, ordered by inclusion. -/
def canonicalModel (A : Formula α) : Model (PrimeSet A) α where
  Rel' x y := x.formulas ⊆ y.formulas
  Val' x a := #a ∈ x.formulas
  rel_refl _ := subset_rfl
  rel_trans := Finset.Subset.trans
  val_persistent h ha := h ha

namespace canonicalModel

instance : Std.Antisymm (canonicalModel A).Rel :=
  ⟨fun _ _ Rxy Ryx ↦ PrimeSet.formulas_injective (Rxy.antisymm Ryx)⟩

@[grind =]
lemma rel_iff {x y : (canonicalModel A).World} : x ≼ y ↔ x.formulas ⊆ y.formulas := Iff.rfl

@[grind =]
lemma truthlemma {x : (canonicalModel A).World} (hB : B ∈ A.subformulas) :
    x ⊩ B ↔ B ∈ x.formulas := by
  induction B generalizing x with
  | atom a => rfl
  | falsum =>
    constructor
    · exact False.elim
    · exact fun h ↦ x.unprovable_bot (Context.by_axm h)
  | and B C ihB ihC =>
    have hsub := Formula.subformulas.mem_and hB
    rw [forces_and, ihB hsub.left, ihC hsub.right]
    constructor
    · intro h
      exact x.mem_of_provable _ hB <|
        Context.mdp (Context.mdp (Context.of and₃) (Context.by_axm h.left))
          (Context.by_axm h.right)
    · intro h
      constructor
      · exact x.mem_of_provable _ hsub.left <|
          Context.mdp (Context.of and₁) (Context.by_axm h)
      · exact x.mem_of_provable _ hsub.right <|
          Context.mdp (Context.of and₂) (Context.by_axm h)
  | or B C ihB ihC =>
    have hsub := Formula.subformulas.mem_or hB
    rw [forces_or, ihB hsub.left, ihC hsub.right]
    constructor
    · rintro (h | h)
      · exact x.mem_of_provable _ hB <| Context.mdp (Context.of or₁) (Context.by_axm h)
      · exact x.mem_of_provable _ hB <| Context.mdp (Context.of or₂) (Context.by_axm h)
    · exact x.mem_or_mem
  | imp B C ihB ihC =>
    have hsub := Formula.subformulas.mem_imp hB
    constructor
    · intro h
      by_contra hBC
      have hC : ↑(insert B x.formulas) *⊬[(𝐈𝐧𝐭 : Logic α)] C := by
        rw [Finset.coe_insert]
        by_contra hC
        exact hBC <| x.mem_of_provable _ hB (Context.deduct hC)
      obtain ⟨y, hy, hyC⟩ := PrimeSet.exists_extension (A := A)
        (Finset.insert_subset hsub.left x.subset_subformulas) hC
      have Rxy : (canonicalModel A).Rel x y := (Finset.subset_insert _ _).trans hy
      have hyB : y ⊩[canonicalModel A] B := (ihB hsub.left).mpr <| hy (Finset.mem_insert_self _ _)
      exact hyC <| Context.by_axm <| (ihC hsub.right).mp <| h y Rxy hyB
    · intro h y Rxy hyB
      apply (ihC hsub.right).mpr
      exact y.mem_of_provable _ hsub.right <|
        Context.mdp (Context.by_axm (Rxy h)) (Context.by_axm ((ihB hsub.left).mp hyB))

end canonicalModel

end Kripke

namespace Logic.Int

open scoped Formula

universe u w

variable {α : Type u} {A : Formula α}

/-- Intuitionistic propositional logic is complete for Kripke models, already for those on finite
partial orders. -/
theorem provability_TFAE : [
    𝐈𝐧𝐭 ⊢ A,
    ∀ {κ : Type u} (M : Kripke.Model κ α), M ⊧ A,
    ∀ {κ : Type u} (M : Kripke.Model κ α), [Finite M.World] → [Std.Antisymm M.Rel] → M ⊧ A
  ].TFAE := by
  tfae_have 1 → 2 := fun h _ M ↦ kripke_sound M h
  tfae_have 2 → 3 := fun h _ M _ _ ↦ h M
  tfae_have 3 → 1 := by
    classical
    intro h
    by_contra hA
    have hempty : ↑(∅ : Finset (Formula α)) *⊬[(𝐈𝐧𝐭 : Logic α)] A := by
      rw [Finset.coe_empty]
      by_contra hA'
      exact hA (Context.emptyPrf hA')
    obtain ⟨x, -, hx⟩ := PrimeSet.exists_extension (A := A) (Finset.empty_subset _) hempty
    exact hx <| Context.by_axm <|
      (canonicalModel.truthlemma Formula.subformulas.mem_self).mp (h (canonicalModel A) x)
  tfae_finish

theorem provable_iff_forall_kripke :
    𝐈𝐧𝐭 ⊢ A ↔ ∀ {κ : Type u} (M : Kripke.Model κ α), M ⊧ A :=
  provability_TFAE.out 1 2

theorem provable_iff_forall_finite_kripke :
    𝐈𝐧𝐭 ⊢ A ↔
      ∀ {κ : Type u} (M : Kripke.Model κ α), [Finite M.World] → [Std.Antisymm M.Rel] → M ⊧ A :=
  provability_TFAE.out 1 3

lemma provable_of_forall_finite_kripke
    (h : ∀ {κ : Type w} (M : Kripke.Model κ α), [Finite M.World] → [Std.Antisymm M.Rel] → M ⊧ A) :
    𝐈𝐧𝐭 ⊢ A := by
  apply provable_iff_forall_finite_kripke.mpr
  intro κ M _ _ x
  let e := equivShrink.{w} κ
  let N : Kripke.Model (Shrink.{w} κ) α :=
    { Rel' := fun y z ↦ M.Rel (e.symm y) (e.symm z)
      Val' := fun y ↦ M (e.symm y)
      rel_refl := fun _ ↦ M.rel_refl _
      rel_trans := M.rel_trans
      val_persistent := M.val_persistent }
  have h₁ : ∀ (B : Formula α) (y : κ), e y ⊩[N] B ↔ y ⊩[M] B := by
    intro B
    induction B with
    | atom a => simp [N, Val]
    | falsum => simp
    | and B C ihB ihC => simp [ihB, ihC]
    | or B C ihB ihC => simp [ihB, ihC]
    | imp B C ihB ihC => simp [e.forall_congr_left, ← ihB, ← ihC, N, Rel]
  have : Finite N.World := .of_equiv κ e
  have : Std.Antisymm N.Rel :=
    ⟨fun y z h₂ h₃ ↦ e.symm.injective (Std.Antisymm.antisymm (r := M.Rel) _ _ h₂ h₃)⟩
  exact (h₁ A x).mp (h N (e x))

lemma provable_subst {β : Type*} {s : Formula.Substitution α β} (h : 𝐈𝐧𝐭 ⊢ A) : 𝐈𝐧𝐭 ⊢ A⟦s⟧ :=
  provable_iff_forall_kripke.mpr fun M x ↦ forces_subst.mp (kripke_sound (M.subst s) h x)

lemma provable_imp_iff_subst {B : Formula α} {s : Formula.Substitution α α}
    (h : ∀ a, 𝐈𝐧𝐭 ⊢ B 🡒 (#a 🡘 s a)) : 𝐈𝐧𝐭 ⊢ B 🡒 (A 🡘 A⟦s⟧) := by
  apply provable_iff_forall_kripke.mpr
  intro κ M x y Rxy hB
  have h₁ : ∀ z, y ≼ z → (z ⊩ A⟦.id⟧ ↔ z ⊩ A⟦s⟧) := fun z Ryz ↦
    forces_subst_congr fun a ↦ kripke_sound M (h a) x z (M.rel_trans Rxy Ryz) (hB.mono Ryz)
  simp only [Formula.subst_id] at h₁
  exact ⟨fun z Ryz ↦ (h₁ z Ryz).mp, fun z Ryz ↦ (h₁ z Ryz).mpr⟩

end Logic.Int

end FFL.Propositional

end
