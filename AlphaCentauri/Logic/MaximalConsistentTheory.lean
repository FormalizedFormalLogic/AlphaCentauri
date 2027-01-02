module

public import AlphaCentauri.Logic.Valuation
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Zorn

/-!
# Maximal consistent sets of formulas

Sets of formulas that are maximal among those consistent in an entailment system.
-/

@[expose] public section

namespace FFL

open Entailment

variable {S F : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F]

/-- A set of formulas consistent in `𝓢` that contains `φ` or `∼φ` for every formula `φ`. -/
structure MaximalConsistentTheory (𝓢 : S) where
  set : Set F
  consistent : set *⊬[𝓢] ⊥
  mem_or_neg_mem (φ : F) : φ ∈ set ∨ ∼φ ∈ set

namespace MaximalConsistentTheory

variable {𝓢 : S} {Γ : MaximalConsistentTheory 𝓢} {X : Set F} {φ ψ χ : F}

instance : Membership F (MaximalConsistentTheory 𝓢) := ⟨fun Γ φ ↦ φ ∈ Γ.set⟩

lemma mem_def : φ ∈ Γ ↔ φ ∈ Γ.set := Iff.rfl

section

variable [Entailment.Minimal 𝓢]

lemma mem_of_provable (h : Γ.set *⊢[𝓢] φ) : φ ∈ Γ := by
  rcases Γ.mem_or_neg_mem φ with hA | hA
  · exact hA
  · exfalso
    apply Γ.consistent
    exact neg_mdp (Context.by_axm hA) h

lemma mem_of_theorem (h : 𝓢 ⊢ φ) : φ ∈ Γ := mem_of_provable <| Context.of h

lemma mem_of_imp (h : 𝓢 ⊢ φ 🡒 ψ) (hA : φ ∈ Γ) : ψ ∈ Γ :=
  mem_of_provable <| Context.of h ⨀ Context.by_axm hA

lemma mem_of_imp₂ (h : 𝓢 ⊢ φ 🡒 ψ 🡒 χ) (hA : φ ∈ Γ) (hB : ψ ∈ Γ) : χ ∈ Γ :=
  mem_of_provable <| Context.of h ⨀ Context.by_axm hA ⨀ Context.by_axm hB

lemma not_mem_of_neg_mem (h : ∼φ ∈ Γ) : φ ∉ Γ := fun hA ↦
  Γ.consistent <| Context.bot_of_mem_neg hA h

lemma neg_mem_iff : ∼φ ∈ Γ ↔ φ ∉ Γ :=
  ⟨not_mem_of_neg_mem, fun h ↦ (Γ.mem_or_neg_mem φ).resolve_left h⟩

lemma bot_not_mem : ⊥ ∉ Γ := fun h ↦ Γ.consistent <| Context.by_axm h

omit [Entailment.Minimal 𝓢] in
lemma imp_mem_iff [Entailment.Int 𝓢] : φ 🡒 ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  constructor
  · intro h hA
    exact mem_of_imp₂ C_id h hA
  · intro h
    by_cases hA : φ ∈ Γ
    · exact mem_of_imp implyK (h hA)
    · exact mem_of_imp CNC (neg_mem_iff.mpr hA)

omit [Entailment.Minimal 𝓢] in
lemma isClassicalValuation [Entailment.Int 𝓢] : IsClassicalValuation (· ∈ Γ) :=
  ⟨bot_not_mem, imp_mem_iff⟩

/-! ### Lindenbaum's lemma -/

/-- Every consistent set is contained in a maximal consistent set. -/
lemma exists_superset (h : X *⊬[𝓢] ⊥) : ∃ Γ : MaximalConsistentTheory 𝓢, X ⊆ Γ.set := by
  obtain ⟨M, hXM, hM⟩ := zorn_subset_nonempty {Y | Y *⊬[𝓢] ⊥} (by
    intro c hc hchain hne
    use ⋃₀ c
    and_intros
    · intro hb
      obtain ⟨Δ, hΔ, hb⟩ := Context.provable_iff_finset.mp hb
      obtain ⟨Y, hY, hΔY⟩ := hchain.directedOn.exists_mem_subset_of_finset_subset_biUnion
        (f := id) hne (by simpa [Set.sUnion_eq_biUnion] using hΔ)
      exact hc hY <| Context.weakening hΔY hb
    · intro Y hY
      exact Set.subset_sUnion_of_mem hY) X h
  have hmax {φ} (h : (insert φ M) *⊬[𝓢] ⊥) : φ ∈ M :=
    hM.2 (y := insert φ M) h (Set.subset_insert _ _) (Set.mem_insert _ _)
  use ⟨M, hM.1, ?_⟩
  intro φ
  by_contra hn
  rw [not_or] at hn
  apply hM.1
  have h₁ : M *⊢[𝓢] ∼φ := N_of_CO <| Context.deduct <| by_contra fun h ↦ hn.1 (hmax h)
  have h₂ : M *⊢[𝓢] ∼∼φ := N_of_CO <| Context.deduct <| by_contra fun h ↦ hn.2 (hmax h)
  exact neg_mdp h₂ h₁

end

/-- A formula not derivable from `X` is missing from a maximal consistent set containing `X`. -/
lemma exists_not_mem_of_unprovable [Entailment.Cl 𝓢] (h : X *⊬[𝓢] φ) :
    ∃ Γ : MaximalConsistentTheory 𝓢, X ⊆ Γ.set ∧ φ ∉ Γ := by
  have h₁ : (insert (∼φ) X) *⊬[𝓢] ⊥ := fun h₁ ↦ h <| of_NN <| N_of_CO <| Context.deduct h₁
  obtain ⟨Γ, hΓ⟩ := exists_superset h₁
  exact ⟨Γ, (Set.subset_insert _ _).trans hΓ, not_mem_of_neg_mem <| hΓ <| Set.mem_insert _ _⟩

instance [Entailment.Int 𝓢] [h : Consistent 𝓢] : Nonempty (MaximalConsistentTheory 𝓢) := by
  have h₁ : ∅ *⊬[𝓢] ⊥ := by
    intro h₁
    exact h.not_inconsistent fun _ ↦ efq ⨀ Context.provable_iff_provable.mpr h₁
  obtain ⟨Γ, _⟩ := exists_superset h₁
  exact ⟨Γ⟩

end MaximalConsistentTheory

lemma Entailment.provable_of_tautology [ŁukasiewiczAbbrev F] {𝓢 : S} [Entailment.Cl 𝓢] {φ : F}
    (h : φ ∈ tautologies F) : 𝓢 ⊢ φ := by
  by_contra hφ
  have h₁ : ∅ *⊬[𝓢] φ := mt Context.provable_iff_provable.mpr hφ
  obtain ⟨Γ, -, hΓ⟩ := MaximalConsistentTheory.exists_not_mem_of_unprovable h₁
  exact hΓ <| h _ MaximalConsistentTheory.isClassicalValuation

end FFL

end
