module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv

/-! # Pieces and strong collection in `𝗜𝚺 (n + 1)`

Piecewise coding and strong collection in models of `𝗜𝚺 (n + 1)`.

- [HP98, Definition I.2.6, Lemma I.2.13(a), Lemma I.2.27]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)
open _root_.FFL.Entailment


variable {V : Type*} [ORingStructure V] {n : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺(n + 1)]

/-- A `𝚺ᴬ_[n + 1]` predicate has a piece of every length `z`: a sequence of length `z`
whose `i`-th entry is `1` exactly when the predicate holds at `i`.
- [HP98, Definition I.2.6, Lemma I.2.13(a)] -/
theorem exists_piece [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {P : V → Prop} (hP : 𝚺ᴬ_[n + 1].DefinablePred P) (z : V) :
    ∃ q, Seq q ∧ lh q = z ∧ ∀ i < z, (znth q i = 1 ↔ P i) := by
  have : Fact (1 ≤ n + 1) := ⟨by omega⟩
  obtain ⟨s, -, hs⟩ := finset_comprehension hP z
  obtain ⟨q, hq, hlh, hmem⟩ := sigmaOne_skolem_seq
    (R := fun i x ↦ (i ∈ s ∧ x = 1) ∨ (i ∉ s ∧ x = 0)) (by definability) (l := z)
    (by intro i _; by_cases h : i ∈ s <;> simp [h])
  have : ∀ i < z, (znth q i = 1 ↔ P i) := by
    intro i hi
    obtain ⟨x, hx⟩ := hq.exists (hlh ▸ hi)
    rw [hq.znth_eq_of_mem hx, ← hs i hi]
    rcases hmem i x hx with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp [h]
  use q

/-- Strong `𝚺ᴬ_[n + 1]` collection: below every `u`, the witnesses of a `𝚺ᴬ_[n + 1]`
relation are bounded at all arguments that have one.
- [HP98, Lemma I.2.27] -/
theorem strong_collection {R : V → V → Prop} (hR : 𝚺ᴬ_[n + 1].DefinableRel R) (u : V) :
    ∃ v, ∀ x < u, (∃ y, R x y) → ∃ y < v, R x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_InductionOnPrenexHierarchy_of_le (show 1 ≤ n + 1 by omega)
  obtain ⟨q, -, -, hq⟩ := exists_piece (n := n) (P := fun x ↦ ∃ y, R x y) (by definability) u
  obtain ⟨v, hv⟩ := IBroadSigma.collection (R := fun x y ↦ znth q x = 1 → R x y)
    (by definability) u (by intro x hx; by_cases h : znth q x = 1 <;> simp_all)
  use v
  intro x hx h
  obtain ⟨y, hy, hRy⟩ := hv x hx
  use y
  and_intros
  · exact hy
  · exact hRy <| (hq x hx).mpr h

open Bootstrapping in
/-- Strong `𝚺ᴬ_[n + 1]` collection for tuples: the witnesses of a `𝚺ᴬ_[n + 1]` relation are bounded
at all tuples below `u` that have one. -/
lemma strong_collection_tuple {k : ℕ} {R : (Fin k → V) → V → Prop}
    (hR : 𝚺ᴬ_[n + 1].Definable fun v : Fin (k + 1) → V ↦ R (v ·.succ) (v 0)) (u : V) :
    ∃ b, ∀ v, (∀ i, v i < u) → (∃ y, R v y) → ∃ y < b, R v y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_InductionOnPrenexHierarchy_of_le (show 1 ≤ n + 1 by omega)
  have h₁ (k : ℕ) : ∃ c : V, ∀ v : Fin k → V, (∀ i, v i < u) → matrixToVec v < c := by
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      use ⟪u, c⟫ + 1
      intro v hv
      rw [matrixToVec_succ, adjoin_def]
      exact _root_.add_lt_add_left (pair_lt_pair (hv 0) (hc _ fun i ↦ hv i.succ)) 1
  obtain ⟨c, hc⟩ := h₁ k
  have h₂ : 𝚺ᴬ_[n + 1].DefinableRel fun x y ↦ R (fun i ↦ x.[(i : ℕ)]) y := by
    simpa using hR.substitution
      (f := (fun v : Fin 2 → V ↦ v 1) :> fun i v ↦ (v 0).[((i : ℕ) : V)]) <| by
        intro i
        cases i using Fin.cases with
        | zero => simp
        | succ i => simp only [Matrix.cons_val_succ]; definability
  obtain ⟨b, hb⟩ := strong_collection h₂ c
  use b
  intro v hv
  simpa using hb (matrixToVec v) (hc v hv)

end FFL.FirstOrder.Arithmetic
