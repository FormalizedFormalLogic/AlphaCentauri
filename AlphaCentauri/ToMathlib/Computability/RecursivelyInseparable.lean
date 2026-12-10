module

public import Mathlib.Computability.Halting

/-!
# Recursively inseparable sets

Disjoint recursively enumerable sets of natural numbers which no computable set separates.
-/

@[expose] public section

namespace ComputablePred

open Nat.Partrec Encodable Denumerable

variable {α : Type*} [Primcodable α]

lemma rePred_exists {p : α → ℕ → Prop} (hp : ComputablePred fun x : α × ℕ ↦ p x.1 x.2) :
    REPred fun a ↦ ∃ n, p a n := by
  classical
  apply (Partrec.rfind (p := fun a n ↦ Part.some (decide (p a n))) hp.decide.partrec).dom_re.of_eq
  intro a
  exact Nat.rfind_dom.trans <| by simp

/-- There are disjoint recursively enumerable sets of natural numbers such that no computable set
contains the first and is disjoint from the second.
- [Kay91, §11.3] -/
lemma exists_recursivelyInseparable : ∃ A B : Set ℕ, REPred (· ∈ A) ∧ REPred (· ∈ B) ∧
    Disjoint A B ∧ ∀ C : Set ℕ, A ⊆ C → Disjoint C B → ¬ComputablePred (· ∈ C) := by
  have h (i : ℕ) : REPred fun n ↦ i ∈ (ofNat Code n).eval n := by
    have h₁ : PrimrecPred fun x : ℕ × ℕ ↦ i ∈ Code.evaln x.2 (ofNat Code x.1) x.1 :=
      Primrec.eq.comp (Code.primrec_evaln.comp (.pair (.pair .snd ((Primrec.ofNat Code).comp .fst))
        .fst)) (.const (some i))
    exact (rePred_exists h₁.computablePred).of_eq fun n ↦ Code.evaln_complete.symm
  use {n | 0 ∈ (ofNat Code n).eval n}, {n | 1 ∈ (ofNat Code n).eval n}
  and_intros
  · exact h 0
  · exact h 1
  · apply Set.disjoint_left.mpr
    intro n h₀ h₁
    exact zero_ne_one (Part.mem_unique h₀ h₁)
  · rintro C hA hB ⟨_, hC⟩
    obtain ⟨c, hc⟩ := Code.exists_code.mp <| Partrec.nat_iff.mp <|
      (Computable.cond hC (Computable.const 1) (Computable.const 0)).partrec
    by_cases h₁ : encode c ∈ C
    · apply Set.disjoint_left.mp hB h₁
      simp [hc, h₁]
    · apply h₁ (hA _)
      simp [hc, h₁]

end ComputablePred
