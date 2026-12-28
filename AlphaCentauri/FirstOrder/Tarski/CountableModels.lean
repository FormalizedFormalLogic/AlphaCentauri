module

public import AlphaCentauri.FirstOrder.Tarski.Type
public import Foundation.FirstOrder.Tarski.Skolemization
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# The number of countable models of a complete theory
-/

@[expose] public section

namespace FFL.FirstOrder

open Tarski.Structure
open scoped Cardinal

universe u v

variable {L : Language.{u}} {k : ℕ} {φ : ℕ → Semisentence L k}

/-- The sets of the indices `n` for which `φ n` holds of some fixed tuple of `N`. -/
private def realizedSets (φ : ℕ → Semisentence L k) (N : Type*) [Tarski.Structure L N] :
    Set (Set ℕ) :=
  Set.range fun a : Fin k → N ↦ {n | N ⊧/a (φ n)}

private lemma realizedSets_eq_of_iso {N K : Type*} [Nonempty N] [Tarski.Structure L N]
    [Tarski.Structure L K] (f : N ≃ₛ[L] K) : realizedSets φ N = realizedSets φ K := by
  have h₁ : Function.Surjective fun a : Fin k → N ↦ f ∘ a := f.toFun_bij.2.comp_left
  rw [realizedSets, realizedSets, ← h₁.range_comp]
  congr! 1
  funext a
  ext n
  have h₂ := IsElementary.eval_iff_of_rewriteMap f.toElementarySubstructure.isElementary
    (φ := φ n) (by simp) a Empty.elim
  rw [Empty.eq_elim (_ ∘ _)] at h₂
  exact h₂.symm

variable [L.Eq] [L.Encodable] {M : Type v} [Nonempty M] [Tarski.Structure L M]
  [Tarski.Structure.Eq L M]
  (h : ∀ s t : Finset ℕ, ∃ a : Fin k → M, ∀ n ∈ s, M ⊧/a (φ n) ↔ n ∈ t)

include h

private lemma exists_mem_realizedSets (A : Set ℕ) :
    ∃ N : Tarski.Struc.{max u v} L, Countable N ∧ Tarski.Structure.Eq L N ∧
      (N ≡ₑ[L] M) ∧ A ∈ realizedSets φ N := by
  classical
  let ψ (n : ℕ) : Semisentence L k := if n ∈ A then φ n else ∼φ n
  obtain ⟨N, _, _, e, c, hc⟩ := «Type».FinitelySatisfied.exists_realized (M := M)
    (p := Set.range fun n ↦ (Rew.emb ▹ ψ n : Semiformula L M k)) <| by
      intro s hs
      obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.mp (Set.image_univ ▸ hs)
      obtain ⟨a, ha⟩ := h t {n ∈ t | n ∈ A}
      use a
      intro χ hχ
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hχ
      have h₁ := ha n hn
      by_cases hA : n ∈ A <;> simp_all [ψ]
  have : Nonempty N := ‹Nonempty M›.map e.emb
  refine ⟨(SkolemHull L (Set.range c))↓[L], SkolemHull.countable (Set.countable_range c),
    SkolemHull.eq, SkolemHull.elementaryEquiv.trans (.symm (.of_elementarySubstructure e)),
    fun i ↦ ⟨c i, SkolemHull.subset ⟨i, rfl⟩⟩, ?_⟩
  ext n
  have h₁ : N ⊧/c (ψ n) := by simpa using hc _ ⟨n, rfl⟩
  apply SkolemHull.str_eval.trans
  by_cases hA : n ∈ A <;> simp_all [ψ]

/-- If in `M` the formulas `φ n` can be satisfied and refuted independently of each other, then
continuum many countable models, no two of which are isomorphic, are elementarily equivalent to
`M`. -/
theorem exists_continuum_countable_elementaryEquiv :
    ∃ S : Set ℕ → Tarski.Struc.{max u v} L, (∀ A, Countable (S A)) ∧
      (∀ A, Tarski.Structure.Eq L (S A)) ∧ (∀ A, S A ≡ₑ[L] M) ∧
        ∀ A B, Nonempty (S A ≃ₛ[L] S B) → A = B := by
  choose N hcount heq hN hA using exists_mem_realizedSets h
  let R (A : Set ℕ) : Set (Set ℕ) := realizedSets φ (N A)
  have h₁ : #(Set ℕ) ≤ #(Set.range R) := by
    by_contra! hlt
    have : Uncountable (Set ℕ) :=
      Cardinal.aleph0_lt_mk_iff.mp <| by simp [Cardinal.aleph0_lt_continuum]
    obtain ⟨⟨_, A, rfl⟩, hu⟩ := Cardinal.exists_uncountable_fiber (Set.rangeFactorization R) hlt
    apply not_countable_iff.mpr hu
    apply (Set.countable_range _ : (R A).Countable).mono
    intro B hB
    have h₂ : R B = R A := congrArg Subtype.val hB
    exact h₂.subset (hA B)
  obtain ⟨g⟩ := h₁
  choose j hj using fun A ↦ (g A).property
  refine ⟨N ∘ j, fun A ↦ hcount _, fun A ↦ heq _, fun A ↦ hN _, ?_⟩
  rintro A B ⟨f⟩
  apply g.injective
  apply Subtype.ext
  rw [← hj A, ← hj B]
  exact realizedSets_eq_of_iso f

end FFL.FirstOrder
