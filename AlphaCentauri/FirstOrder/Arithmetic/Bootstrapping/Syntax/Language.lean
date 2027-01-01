module

public import AlphaCentauri.Syntax.Predicate.Language
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Language

@[expose] public section
/-!
# Arithmetized sums of languages and the language of a single predicate symbol
-/

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open Encodable

lemma mem_range_encode_sum {α β : Type*} [Encodable α] [Encodable β] {c : ℕ} :
    c ∈ Set.range (encode : α ⊕ β → ℕ) ↔
      ∃ d ≤ c, c = 2 * d ∧ d ∈ Set.range (encode : α → ℕ) ∨
        c = 2 * d + 1 ∧ d ∈ Set.range (encode : β → ℕ) := by
  constructor
  · rintro ⟨a | b, rfl⟩
    · exact ⟨encode a, Nat.le_mul_of_pos_left _ two_pos, .inl ⟨rfl, a, rfl⟩⟩
    · exact ⟨encode b, Nat.le_succ_of_le <| Nat.le_mul_of_pos_left _ two_pos, .inr ⟨rfl, b, rfl⟩⟩
  · rintro ⟨d, -, ⟨rfl, a, rfl⟩ | ⟨rfl, b, rfl⟩⟩
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr b, rfl⟩

variable (L S : Language) [L.Encodable] [L.LORDefinable] [S.Encodable] [S.LORDefinable]

instance : (L.add S).LORDefinable where
  func := .mkSigma
    “k c. ∃ d <⁺ c, (c = 2 * d ∧ !L.isFunc.val k d) ∨ (c = 2 * d + 1 ∧ !S.isFunc.val k d)”
  rel := .mkSigma
    “k c. ∃ d <⁺ c, (c = 2 * d ∧ !L.isRel.val k d) ∨ (c = 2 * d + 1 ∧ !S.isRel.val k d)”
  func_iff {k c} := by
    apply (mem_range_encode_sum (α := L.Func k) (β := S.Func k)).trans
    apply Iff.trans _ eval_bexsLTSucc'.symm
    have e₁ (d : ℕ) : d ∈ Set.range (encode : L.Func k → ℕ) ↔ L.IsFunc k d := L.iff_isFunc
    have e₂ (d : ℕ) : d ∈ Set.range (encode : S.Func k → ℕ) ↔ S.IsFunc k d := S.iff_isFunc
    have e (d : ℕ) : d = c ∨ d < c ↔ d ≤ c := (Nat.le_iff_lt_or_eq.trans or_comm).symm
    apply exists_congr
    intro d
    apply and_congr (e d).symm
    simp [e₁, e₂]
    rfl
  rel_iff {k c} := by
    apply (mem_range_encode_sum (α := L.Rel k) (β := S.Rel k)).trans
    apply Iff.trans _ eval_bexsLTSucc'.symm
    have e₁ (d : ℕ) : d ∈ Set.range (encode : L.Rel k → ℕ) ↔ L.IsRel k d := L.iff_isRel
    have e₂ (d : ℕ) : d ∈ Set.range (encode : S.Rel k → ℕ) ↔ S.IsRel k d := S.iff_isRel
    have e (d : ℕ) : d = c ∨ d < c ↔ d ≤ c := (Nat.le_iff_lt_or_eq.trans or_comm).symm
    apply exists_congr
    intro d
    apply and_congr (e d).symm
    simp [e₁, e₂]
    rfl

instance (k : ℕ) : (Language.predicate k).LORDefinable where
  func := .mkSigma “n f. ⊥”
  rel := .mkSigma “n r. n = ↑k ∧ r = 0”
  func_iff {n c} := by
    have h : c ∉ Set.range (encode : (Language.predicate k).Func n → ℕ) :=
      fun ⟨f, _⟩ ↦ f.elim
    simp [h]
  rel_iff {n c} := by
    have h : c ∈ Set.range (encode : (Language.predicate k).Rel n → ℕ) ↔ n = k ∧ c = 0 := by
      constructor
      · rintro ⟨⟨⟩, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨.pred, rfl⟩
    rw [h]
    simp

end FFL.FirstOrder.Arithmetic.Bootstrapping
