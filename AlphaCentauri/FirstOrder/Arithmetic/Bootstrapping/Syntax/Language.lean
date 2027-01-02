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

/-! ### Codes of symbols inside a model -/

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n c : V}

variable {L S}

@[grind =]
lemma isFunc_add_iff :
    (L.add S).IsFunc n c ↔ ∃ d, c = 2 * d ∧ L.IsFunc n d ∨ c = 2 * d + 1 ∧ S.IsFunc n d := by
  have h : (L.add S).IsFunc n c ↔
      ∃ d ≤ c, c = 2 * d ∧ L.IsFunc n d ∨ c = 2 * d + 1 ∧ S.IsFunc n d := by
    simp [Language.IsFunc, Language.isFunc, Language.LORDefinable.func]
  rw [h]
  apply exists_congr
  intro d
  have h₁ : d ≤ 2 * d := by simp
  have h₂ : d ≤ 2 * d + 1 := h₁.trans le_self_add
  grind

@[grind =]
lemma isRel_add_iff :
    (L.add S).IsRel n c ↔ ∃ d, c = 2 * d ∧ L.IsRel n d ∨ c = 2 * d + 1 ∧ S.IsRel n d := by
  have h : (L.add S).IsRel n c ↔
      ∃ d ≤ c, c = 2 * d ∧ L.IsRel n d ∨ c = 2 * d + 1 ∧ S.IsRel n d := by
    simp [Language.IsRel, Language.isRel, Language.LORDefinable.rel]
  rw [h]
  apply exists_congr
  intro d
  have h₁ : d ≤ 2 * d := by simp
  have h₂ : d ≤ 2 * d + 1 := h₁.trans le_self_add
  grind

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
@[simp, grind .]
lemma not_isFunc_predicate (k : ℕ) : ¬(Language.predicate k).IsFunc n c := by
  simp [Language.IsFunc, Language.isFunc, Language.LORDefinable.func]

@[simp, grind =]
lemma isRel_predicate_iff {k : ℕ} : (Language.predicate k).IsRel n c ↔ n = k ∧ c = 0 := by
  simp [Language.IsRel, Language.isRel, Language.LORDefinable.rel]

omit [L.LORDefinable] [S.LORDefinable] in
lemma quote_func_add_inl {k : ℕ} (f : L.Func k) :
    (⌜(Language.Hom.add₁ L S).func f⌝ : V) = 2 * ⌜f⌝ := by
  have h : encode ((Language.Hom.add₁ L S).func f) = 2 * encode f := rfl
  simp [quote_func_def, h]

omit [L.LORDefinable] [S.LORDefinable] in
lemma quote_rel_add_inl {k : ℕ} (R : L.Rel k) :
    (⌜(Language.Hom.add₁ L S).rel R⌝ : V) = 2 * ⌜R⌝ := by
  have h : encode ((Language.Hom.add₁ L S).rel R) = 2 * encode R := rfl
  simp [quote_rel_def, h]

omit [L.LORDefinable] [S.LORDefinable] in
lemma quote_rel_add_inr {k : ℕ} (R : S.Rel k) :
    (⌜(Language.Hom.add₂ L S).rel R⌝ : V) = 2 * ⌜R⌝ + 1 := by
  have h : encode ((Language.Hom.add₂ L S).rel R) = 2 * encode R + 1 := rfl
  simp [quote_rel_def, h]

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
