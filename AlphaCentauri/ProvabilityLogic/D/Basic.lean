module

public import AlphaCentauri.ProvabilityLogic.Kripke.WithRoot
public import AlphaCentauri.ProvabilityLogic.S.Basic
public import Foundation.ProvabilityLogic.D.Basic

/-!
# `𝐃` and finite rooted models
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Formula Kripke Kripke.Model Kripke.Model.World Kripke.RootedModel

universe u

variable {α : Type u} [DecidableEq α] {A : Formula α} {Δ : FormulaFinset α}

namespace Formula

/-- The instances of `□B 🡒 B` for the disjunctions `B` of boxed subformulas of `A` and of elements
of `Δ`. -/
noncomputable def rflDisj (Δ : FormulaFinset α) (A : Formula α) : FormulaFinset α :=
  (A.subfmls.prebox.box ∪ Δ).powerset.image fun Δ' : FormulaFinset α ↦ □Δ'.disj 🡒 Δ'.disj

lemma rflDisj_empty : A.rflDisj ∅ = A.dSubfmls := by
  simp [rflDisj, dSubfmls, FormulaFinset.box, Finset.powerset_image, Finset.image_image,
    Function.comp_def]

lemma forall_mem_rflDisj {P : Formula α → Prop} : (∀ B ∈ A.rflDisj Δ, P B) ↔
    ∀ Δ' ⊆ A.subfmls.prebox.box ∪ Δ, P (□Δ'.disj 🡒 Δ'.disj) := by
  simp [rflDisj]

end Formula

/-- If `x` forces the instances `A.rflDisj Δ`, then some point above it forces the same boxed
subformulas of `A` and no more elements of `Δ`. -/
lemma Kripke.Model.World.exists_rel_of_forces_rflDisj {κ : Type*} [Nonempty κ] {M : Model κ α}
    [IsTrans _ M.Rel] {x : M.World} (h : x ⊩ (A.rflDisj Δ).conj) :
    ∃ y, x ≺ y ∧ (∀ B, □B ∈ A.subfmls → (y ⊩ □B ↔ x ⊩ □B)) ∧ ∀ B ∈ Δ, y ⊩ B → x ⊩ B := by
  classical
  have h₁ := forall_mem_rflDisj.mp (forces_conj.mp h) _ <|
    Finset.filter_subset (x ⊮ ·) (A.subfmls.prebox.box ∪ Δ)
  obtain ⟨y, Rx, hx⟩ : ∃ y, x ≺ y ∧ ∀ B ∈ A.subfmls.prebox.box ∪ Δ, y ⊩ B → x ⊩ B := by grind
  exact ⟨y, Rx, fun B hB ↦ ⟨hx _ (by grind), fun h y Ry ↦ h y <| IsTrans.trans _ _ _ Rx Ry⟩,
    by grind⟩

namespace Logic.D

lemma forces_root (h : 𝐃 ⊢ A) {κ : Type*} [Nonempty κ] (M : RootedModel κ α) [M.IsGL]
    {v : α → Prop} (hv : (M.withRoot v).root.IsReflexiveOf A.subfmls.prebox) : M.root ⊩ A :=
  forces_root_of_forall_toFreeTail (fun _ : Unit ↦ hv) fun V _ _ ↦ sound_freeTail h _ V

/-- `𝐃` consists of the formulas `A` that hold at the root of every finite rooted model whose root
is reflexive for the boxed subformulas of `A` once it carries some valuation. -/
theorem iff_forces_root : 𝐃 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL] (v : α → Prop),
      (M.withRoot v).root.IsReflexiveOf A.subfmls.prebox → M.root ⊩ A := by
  constructor
  · exact fun h _ _ M _ _ ↦ forces_root h M
  · intro h
    apply iff_provable_GL.mpr <| GL.iff_root_forces.mpr _
    intro _ _ M _ h₁
    obtain ⟨x, Rx, hb, -⟩ := exists_rel_of_forces_rflDisj (rflDisj_empty (A := A) ▸ h₁)
    exact h M (M x) <| isReflexiveOf_withRoot_of_rel Rx (by simp) hb

lemma exists_countermodel (h : 𝐃 ⊬ A) :
    ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α) (_ : M.IsFiniteGL) (v : α → Prop),
      (M.withRoot v).root.IsReflexiveOf A.subfmls.prebox ∧ M.root ⊮ A := by
  by_contra! h₁
  exact h <| iff_forces_root.mpr fun M _ ↦ h₁ _ _ M ‹_›

omit [DecidableEq α] in
lemma eq_S [IsEmpty α] : (𝐃 : Logic α) = 𝐒 := by
  classical
  apply weakerThan_antisymm inferInstance
  constructor
  intro A hA
  apply iff_forces_root.mpr
  intro _ _ M _ v hv
  rw [Subsingleton.elim v (M M.root), withRoot_self] at hv
  exact S.iff_forces_root.mp hA M hv

omit [DecidableEq α] in
theorem eq_S_iff : (𝐃 : Logic α) = 𝐒 ↔ IsEmpty α := by
  constructor
  · intro h
    by_contra! h₁
    have : Inhabited α := Classical.inhabited_of_nonempty h₁
    exact (inferInstance : (𝐃 : Logic α) ⪱ 𝐒).notWT ⟨h.ge⟩
  · exact fun _ ↦ eq_S

end Logic.D

end FFL.ProvabilityLogic
