module

public import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Induction for definable predicates in models of `𝗣𝗔`
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Peano

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop}

lemma succ_induction (hP : ℒₒᵣ-predicate P) (zero : P 0) (succ : ∀ x, P x → P (x + 1)) :
    ∀ x, P x := by
  classical
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ fun _ ↦ True :=
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  have : Inhabited V := Classical.inhabited_of_nonempty'
  obtain ⟨φ, hφ⟩ := hP
  have h : ∃ e : ℕ → V, ∃ ψ : ArithmeticSemiformula ℕ 1, True ∧ ∀ x, P x ↔ ψ.Eval ![x] e :=
    ⟨φ.enumerateFVar, Rew.rewriteMap φ.idxOfFVar ▹ φ, trivial, by
      simp [Semiformula.eval_rewriteMap, hφ.iff]⟩
  exact InductionScheme.succ_induction (C := fun _ ↦ True) h zero succ

lemma least_number (hP : ℒₒᵣ-predicate P) (h : ∃ x, P x) : ∃ x, P x ∧ ∀ y < x, ¬P y := by
  by_contra! hn
  have h₁ : ∀ x, ∀ y < x, ¬P y := by
    apply succ_induction (P := fun x ↦ ∀ y < x, ¬P y) (by definability) (by simp)
    intro x ih y hy hPy
    obtain ⟨z, hz, hPz⟩ := hn y hPy
    exact ih z (hz.trans_le <| Arithmetic.lt_succ_iff_le.mp hy) hPz
  obtain ⟨x, hx⟩ := h
  exact h₁ (x + 1) x (lt_add_one x) hx

lemma greatest_number (hP : ℒₒᵣ-predicate P) (h : ∃ x, P x) {b : V} (hb : ∀ x, P x → x ≤ b) :
    ∃ x, P x ∧ ∀ y, P y → y ≤ x := by
  obtain ⟨x, hx, hx'⟩ := least_number (P := fun x ↦ ∀ y, P y → y ≤ x) (by definability) ⟨b, hb⟩
  refine ⟨x, ?_, hx⟩
  by_contra hPx
  have h₁ : ∀ y, P y → y < x := by
    intro y hy
    exact (hx y hy).lt_of_ne fun h ↦ hPx <| h ▸ hy
  rcases zero_or_succ x with rfl | ⟨c, rfl⟩
  · obtain ⟨y, hy⟩ := h
    simpa using h₁ y hy
  · exact hx' c (by simp) fun y hy ↦ le_iff_lt_succ.mpr <| h₁ y hy

end FFL.FirstOrder.Arithmetic.Peano
