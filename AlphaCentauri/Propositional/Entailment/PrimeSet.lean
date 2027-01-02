module

public import Foundation.Propositional.Entailment.Int
public import Mathlib.Data.Fintype.Powerset

/-!
# Prime sets of formulas

Finite sets of formulas that are consistent, closed under derivability and prime, all relative to a
finite set of formulas. They are the worlds of the finite canonical models.
-/

@[expose] public section

namespace FFL.Entailment

variable {S F : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F]

/-- A set of formulas in `X` which is consistent in `𝓢`, closed under derivability among the
formulas in `X`, and contains a disjunct of each of its disjunctions. -/
structure PrimeSet (𝓢 : S) (X : Finset F) where
  formulas : Finset F
  subset : formulas ⊆ X
  mem_of_provable : ∀ {φ}, φ ∈ X → ↑formulas *⊢[𝓢] φ → φ ∈ formulas
  unprovable_bot : ↑formulas *⊬[𝓢] ⊥
  mem_or_mem : ∀ {φ ψ}, φ ⋎ ψ ∈ formulas → φ ∈ formulas ∨ ψ ∈ formulas

namespace PrimeSet

variable {𝓢 : S} {X Γ : Finset F} {φ ψ : F} {x : PrimeSet 𝓢 X}

@[grind inj]
lemma formulas_injective : Function.Injective (formulas : PrimeSet 𝓢 X → Finset F) := by
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ rfl
  rfl

instance : Finite (PrimeSet 𝓢 X) :=
  Finite.of_injective
    (β := X.powerset)
    (fun x ↦ ⟨x.formulas, Finset.mem_powerset.mpr x.subset⟩)
    (fun _ _ h ↦ formulas_injective (congrArg Subtype.val h))

lemma mem_iff_provable [Entailment.Minimal 𝓢] (hφ : φ ∈ X) :
    φ ∈ x.formulas ↔ ↑x.formulas *⊢[𝓢] φ :=
  ⟨Context.by_axm, x.mem_of_provable hφ⟩

@[simp, grind .]
lemma bot_notMem [Entailment.Minimal 𝓢] : ⊥ ∉ x.formulas :=
  fun h ↦ x.unprovable_bot (Context.by_axm h)

lemma and_mem_iff [Entailment.Minimal 𝓢] (h : φ ⋏ ψ ∈ X) (hφ : φ ∈ X) (hψ : ψ ∈ X) :
    φ ⋏ ψ ∈ x.formulas ↔ φ ∈ x.formulas ∧ ψ ∈ x.formulas := by
  simp only [mem_iff_provable, h, hφ, hψ]
  exact K_intro_iff

lemma or_mem_iff [Entailment.Minimal 𝓢] (h : φ ⋎ ψ ∈ X) (hφ : φ ∈ X) (hψ : ψ ∈ X) :
    φ ⋎ ψ ∈ x.formulas ↔ φ ∈ x.formulas ∨ ψ ∈ x.formulas := by
  constructor
  · exact x.mem_or_mem
  · simp only [mem_iff_provable, h, hφ, hψ]
    exact fun h ↦ h.elim A_intro_left A_intro_right

variable [Entailment.Int 𝓢] [DecidableEq F]

lemma exists_extension (hX : ∀ {φ ψ}, φ ⋎ ψ ∈ X → φ ∈ X ∧ ψ ∈ X) (hΓ : Γ ⊆ X)
    (h : ↑Γ *⊬[𝓢] φ) : ∃ x : PrimeSet 𝓢 X, Γ ⊆ x.formulas ∧ ↑x.formulas *⊬[𝓢] φ := by
  classical
  obtain ⟨Δ, hΓΔ, hΔ⟩ := (X.powerset.filter (fun Δ : Finset F ↦ ↑Δ *⊬[𝓢] φ)).exists_le_maximal <|
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΓ, h⟩
  obtain ⟨hΔX, hΔφ⟩ := Finset.mem_filter.mp hΔ.prop
  rw [Finset.mem_powerset] at hΔX
  have h₁ : ∀ ψ ∈ X, ψ ∉ Δ → ↑Δ *⊢[𝓢] ψ 🡒 φ := by
    intro ψ hψ hψΔ
    by_contra hφ
    have : insert ψ Δ ∈ X.powerset.filter (fun Δ : Finset F ↦ ↑Δ *⊬[𝓢] φ) := by
      apply Finset.mem_filter.mpr
      and_intros
      · exact Finset.mem_powerset.mpr <| Finset.insert_subset hψ hΔX
      · rw [Finset.coe_insert]
        exact fun h ↦ hφ <| Context.deduct h
    exact hψΔ <| hΔ.le_of_ge this (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
  exact ⟨{
    formulas := Δ
    subset := hΔX
    mem_of_provable {ψ} hψ h := by
      by_contra hψΔ
      exact hΔφ <| h₁ ψ hψ hψΔ ⨀ h
    unprovable_bot := fun h ↦ hΔφ <| Context.of efq ⨀ h
    mem_or_mem {ψ χ} h := by
      by_contra! hc
      exact hΔφ <| of_C_of_C_of_A (h₁ ψ (hX (hΔX h)).1 hc.1) (h₁ χ (hX (hΔX h)).2 hc.2) <|
        Context.by_axm h }, hΓΔ, hΔφ⟩

lemma exists_notMem (hX : ∀ {φ ψ}, φ ⋎ ψ ∈ X → φ ∈ X ∧ ψ ∈ X) (h : 𝓢 ⊬ φ) :
    ∃ x : PrimeSet 𝓢 X, φ ∉ x.formulas := by
  have h₁ : ↑(∅ : Finset F) *⊬[𝓢] φ := by
    rw [Finset.coe_empty]
    exact fun h' ↦ h <| Context.emptyPrf h'
  obtain ⟨x, -, hx⟩ := exists_extension hX (Finset.empty_subset X) h₁
  exact ⟨x, fun h' ↦ hx <| Context.by_axm h'⟩

lemma imp_mem_iff (hX : ∀ {φ ψ}, φ ⋎ ψ ∈ X → φ ∈ X ∧ ψ ∈ X) (h : φ 🡒 ψ ∈ X) (hφ : φ ∈ X)
    (hψ : ψ ∈ X) :
    φ 🡒 ψ ∈ x.formulas ↔
      ∀ y : PrimeSet 𝓢 X, x.formulas ⊆ y.formulas → φ ∈ y.formulas → ψ ∈ y.formulas := by
  constructor
  · intro h y hxy hφ
    exact y.mem_of_provable hψ <| Context.by_axm (hxy h) ⨀ Context.by_axm hφ
  · intro hy
    by_contra hx
    have h₁ : ↑(insert φ x.formulas) *⊬[𝓢] ψ := by
      rw [Finset.coe_insert]
      exact fun h' ↦ hx <| x.mem_of_provable h <| Context.deduct h'
    obtain ⟨y, hxy, hyψ⟩ := exists_extension hX (Finset.insert_subset hφ x.subset) h₁
    exact hyψ <| Context.by_axm <|
      hy y ((Finset.subset_insert _ _).trans hxy) (hxy <| Finset.mem_insert_self _ _)

end PrimeSet

end FFL.Entailment

end
