module

public import AlphaCentauri.FirstOrder.Syntax
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed

/-!
# Definability by a semisentence and a single parameter
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k : ℕ}

/-- The formula `σ` with its last `n` variables replaced by the entries of the vector `p`. -/
lemma definable_eval_nth {n : ℕ} (σ : ArithmeticSemisentence (k + n)) :
    (ℒₒᵣ).Definable fun w : Fin (k + 1) → M ↦
      M ⊧/(Fin.append (fun i ↦ w i.succ) fun i : Fin n ↦ (w 0).[((i : ℕ) : M)]) σ := by
  have hnth : ℒₒᵣ-function₂ (nth : M → M → M) := by
    obtain ⟨φ, hφ⟩ := (nth_definable : 𝚺ᴬ₁-Function₂ (nth : M → M → M))
    exact ⟨φ.val, hφ⟩
  have hσ : (ℒₒᵣ).Definable fun v : Fin (k + n) → M ↦ M ⊧/v σ :=
    ⟨Rewriting.emb σ, fun v ↦ by simp [Semiformula.eval_emb]⟩
  apply hσ.substitution
  intro i
  cases i using Fin.addCases with
  | left i => simpa using Language.DefinableFunction.projection i.succ
  | right i =>
    simp only [Fin.append_right]
    exact Language.DefinableFunction₂.comp (.projection 0) (.const _)

/-- A definable relation is given by a semisentence and a single vector of parameters. -/
lemma exists_eval_nth_iff {P : (Fin k → M) → Prop} (hP : (ℒₒᵣ).Definable P) :
    ∃ (n : ℕ) (σ : ArithmeticSemisentence (k + n)) (p : M),
      ∀ v, P v ↔ M ⊧/(Fin.append v fun i : Fin n ↦ p.[((i : ℕ) : M)]) σ := by
  classical
  have : Inhabited M := Classical.inhabited_of_nonempty'
  obtain ⟨φ, hφ⟩ := hP
  let ρ (x : M) : Fin (φ.fvarList.length + 1) := Fin.ofNat _ (φ.idxOfFVar x)
  use φ.fvarList.length + 1, Rew.bindParams ℒₒᵣ k _ ▹ (Rew.rewriteMap ρ ▹ φ),
    matrixToVec fun i : Fin (φ.fvarList.length + 1) ↦ φ.enumerateFVar i
  intro v
  simp only [matrixToVec_nth, Semiformula.eval_bindParams, Semiformula.eval_rewriteMap]
  rw [← hφ v]
  apply Semiformula.eval_iff_of_funEqOn
  intro x hx
  replace hx := Semiformula.mem_fvarList_iff_fvar?.mpr hx
  have h : φ.idxOfFVar x < φ.fvarList.length + 1 :=
    (List.idxOf_lt_length_iff.mpr hx).trans_le (by simp)
  simp [ρ, Nat.mod_eq_of_lt h, Semiformula.enumerateFVar_idxOfFVar hx]

end FFL.FirstOrder.Arithmetic
