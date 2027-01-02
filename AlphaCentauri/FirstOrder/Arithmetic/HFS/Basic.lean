module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed
public import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-!
# Hereditarily finite sets in models of arithmetic

Basic operations on coded hereditarily finite sets.
-/

@[expose] public section

/-! ## Elementary facts about coded sets -/

namespace FFL.FirstOrder
namespace Arithmetic

open scoped FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a n p s v x y Γ : V}

attribute [local grind =] mem_bitInsert_iff mem_bitRemove_iff

lemma insert_comm (x y s : V) : insert x (insert y s) = insert y (insert x s) :=
  mem_ext fun _ ↦ by grind

lemma insert_insert_self (x s : V) : insert x (insert x s) = insert x s :=
  mem_ext fun _ ↦ by grind

lemma insert_pair_absorb (x y s : V) :
    insert x (insert y (insert x (insert y s))) = insert x (insert y s) :=
  mem_ext fun _ ↦ by grind

lemma insert_pair_comm (x y a s : V) :
    insert x (insert y (insert a s)) = insert a (insert x (insert y s)) :=
  mem_ext fun _ ↦ by grind

lemma insert_pair_comm₂ (x y a b s : V) :
    insert x (insert y (insert a (insert b s))) = insert a (insert b (insert x (insert y s))) :=
  mem_ext fun _ ↦ by grind

lemma mem_of_mem_insert_of_ne (h : x ∈ insert y s) (hne : x ≠ y) : x ∈ s :=
  (mem_bitInsert_iff.mp h).resolve_left hne

lemma insert_subset_insert_insert (h : Γ ⊆ insert p s) : insert a Γ ⊆ insert p (insert a s) := by
  intro x hx
  rcases mem_bitInsert_iff.mp hx with rfl | hx
  · simp
  · rcases mem_bitInsert_iff.mp (h hx) with rfl | hx
    · simp
    · simp [hx]

/-! ## The number of elements of a coded set -/

namespace CardBelow

def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y s. y = 0”
  succ := .mkSigma “y ih n s. (n ∈ s ∧ y = ih + 1) ∨ (¬n ∈ s ∧ y = ih)”

open Classical in
noncomputable def construction : PR.Construction V blueprint where
  zero _ := 0
  succ s n ih := if n ∈ s 0 then ih + 1 else ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by by_cases h : v 2 ∈ v 3 <;> simp [blueprint, h]

end CardBelow

open CardBelow

/-- The number of elements of the coded set `s` below `n`. -/
noncomputable def cardBelow (s n : V) : V := construction.result ![s] n

@[simp]
lemma cardBelow_zero (s : V) : cardBelow s 0 = 0 := by
  simp [cardBelow, construction]

open Classical in
lemma cardBelow_succ (s n : V) :
    cardBelow s (n + 1) = if n ∈ s then cardBelow s n + 1 else cardBelow s n := by
  simp [cardBelow, construction]

/-- The number of elements of the coded set `s`. -/
noncomputable def card (s : V) : V := cardBelow s s

section

def _root_.FFL.FirstOrder.Arithmetic.cardBelowDef : 𝚺ᴬ₁.Semisentence 3 :=
  blueprint.resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance cardBelow_defined : 𝚺ᴬ₁-Function₂ (cardBelow : V → V → V) via cardBelowDef := .mk
  fun v ↦ by simp [construction.result_defined_iff, cardBelowDef]; rfl

instance cardBelow_definable : 𝚺ᴬ₁-Function₂ (cardBelow : V → V → V) :=
  cardBelow_defined.to_definable

instance cardBelow_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (cardBelow : V → V → V) :=
  cardBelow_definable.of_sigmaOne

def _root_.FFL.FirstOrder.Arithmetic.cardDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y s. !cardBelowDef y s s”

instance card_defined : 𝚺ᴬ₁-Function₁ (card : V → V) via cardDef := .mk
  fun v ↦ by
    simp [cardDef, card]

instance card_definable : 𝚺ᴬ₁-Function₁ (card : V → V) := card_defined.to_definable

instance card_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (card : V → V) :=
  card_definable.of_sigmaOne

end

lemma cardBelow_eq_zero_iff : cardBelow s n = 0 ↔ ∀ i < n, i ∉ s := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    rw [cardBelow_succ]
    split_ifs with h
    · exact iff_of_false (by simp) fun H ↦ H n (by simp) h
    · rw [ih]
      constructor
      · intro H i hi
        rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
        · exact H i hi
        · exact h
      · intro H i hi
        exact H i (lt_trans hi (by simp))

@[simp]
lemma card_eq_zero_iff : card s = 0 ↔ s = ∅ := by
  rw [card, cardBelow_eq_zero_iff]
  constructor
  · intro h
    exact mem_ext fun i ↦ iff_of_false (fun hi ↦ h i (lt_of_mem hi) hi) (by simp)
  · rintro rfl
    simp

@[simp]
lemma card_empty : card (∅ : V) = 0 := card_eq_zero_iff.mpr rfl

/-! ## Removing an element -/

def _root_.FFL.FirstOrder.Arithmetic.bitRemoveDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “y i a. (i ∈ a ∧ ∃ e <⁺ a, !expDef e i ∧ y + e = a) ∨ (i ∉ a ∧ y = a)”

instance bitRemove_defined : 𝚺ᴬ₀-Function₂ (bitRemove : V → V → V) via bitRemoveDef :=
  .mk fun v ↦ by
    by_cases h : v 1 ∈ v 2
    · simp [bitRemoveDef, bitRemove, h, exp_le_of_mem h,
        eq_tsub_iff_add_eq_of_le (exp_le_of_mem h)]
    · simp [bitRemoveDef, bitRemove, h]

instance bitRemove_definable : 𝚺ᴬ₀-Function₂ (bitRemove : V → V → V) :=
  bitRemove_defined.to_definable

/-! ## Concatenation of coded lists -/

namespace VecAppend

def blueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “y r. y = r”
  adjoin := .mkSigma “y x xs ih r. !adjoinDef y x ih”

noncomputable def construction : VecRec.Construction V blueprint where
  nil param := param 0
  adjoin _ x _ ih := x ∷ ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end VecAppend

/-- The concatenation of the lists `v` and `r`, with the entries of `v` first. -/
noncomputable def vecAppend (v r : V) : V := VecAppend.construction.result ![r] v

@[simp]
lemma vecAppend_nil (r : V) : vecAppend 0 r = r := by
  simp [vecAppend, VecAppend.construction]

@[simp]
lemma vecAppend_adjoin (x v r : V) : vecAppend (x ∷ v) r = x ∷ vecAppend v r := by
  simp [vecAppend, VecAppend.construction]

def vecAppendDef : 𝚺ᴬ₁.Semisentence 3 :=
  VecAppend.blueprint.resultDef

instance vecAppend_defined : 𝚺ᴬ₁-Function₂ (vecAppend : V → V → V) via vecAppendDef :=
  VecAppend.construction.result_defined

instance vecAppend_definable : 𝚺ᴬ₁-Function₂ (vecAppend : V → V → V) :=
  vecAppend_defined.to_definable

@[simp]
lemma vecAppend_singleton (x r : V) : vecAppend ?[x] r = x ∷ r := by
  simp

lemma vecAppend_eq_zero_iff {v r : V} : vecAppend v r = 0 ↔ v = 0 ∧ r = 0 := by
  rcases nil_or_adjoin v with (rfl | ⟨x, v, rfl⟩) <;> simp

/-! ## The codes of standard lists -/

section

open Encodable

variable {α : Type*} [Encodable α]

lemma natCast_encode_cons (a : α) (l : List α) :
    (encode (a :: l) : V) = (encode a : V) ∷ (encode l : V) := by
  simp [encode_list_cons, coe_pair_eq_pair_coe, adjoin_def]

@[simp]
lemma len_natCast_encode : ∀ l : List α, len (encode l : V) = l.length
  | [] => by simp
  | a :: l => by
    rw [natCast_encode_cons, len_adjoin, len_natCast_encode l, List.length_cons, Nat.cast_succ]

lemma nth_natCast_encode : ∀ (l : List α) {i : ℕ} (hi : i < l.length),
    (encode l : V).[(i : V)] = encode l[i]
  | a :: l, 0, _ => by
    rw [natCast_encode_cons, Nat.cast_zero, nth_adjoin_zero, List.getElem_cons_zero]
  | a :: l, i + 1, hi => by
    rw [natCast_encode_cons, Nat.cast_succ, nth_adjoin_succ, List.getElem_cons_succ,
      nth_natCast_encode l (Nat.lt_of_succ_lt_succ hi)]

end

lemma two_mul_add_two_le_pair {a : V} (ha : 2 ≤ a) (b : V) : 2 * b + 2 ≤ ⟪a, b⟫ := by
  unfold pair
  split_ifs with h
  · have h3 : 2 + 1 ≤ b := lt_iff_succ_le.mp (lt_of_le_of_lt ha h)
    calc 2 * b + 2 ≤ 2 * b + b := by
          gcongr
          exact le_trans le_self_add h3
      _ = (2 + 1) * b := by grind
      _ ≤ b * b := mul_le_mul_of_nonneg_right h3 (by simp)
      _ ≤ b * b + a := le_self_add
  · have h2 : a + 2 ≤ a * a := calc
      a + 2 ≤ a + a := by gcongr
      _ = 2 * a := by grind
      _ ≤ a * a := mul_le_mul_of_nonneg_right ha (by simp)
    calc 2 * b + 2 = (b + 2) + b := by grind
      _ ≤ a * a + a + b := by
        gcongr
        exact le_trans (not_lt.mp h) (le_trans le_self_add h2)

section adjoin

variable {c : V}

lemma sndIdx_lt (hc : c ≠ 0) : sndIdx c < c := by
  obtain ⟨x, v, rfl⟩ := (nil_or_adjoin c).resolve_left hc
  simp

lemma pi₁_sndIdx_lt (hc : c ≠ 0) : π₁ (sndIdx c) < c :=
  lt_of_le_of_lt (pi₁_le_self _) (sndIdx_lt hc)

lemma pi₂_sndIdx_lt (hc : c ≠ 0) : π₂ (sndIdx c) < c :=
  lt_of_le_of_lt (pi₂_le_self _) (sndIdx_lt hc)

lemma fstIdx_zero : fstIdx (0 : V) = 0 := nonpos_iff_eq_zero.mp (fstIdx_le_self 0)

lemma sndIdx_zero : sndIdx (0 : V) = 0 := nonpos_iff_eq_zero.mp (sndIdx_le_self 0)

end adjoin

end Arithmetic
end FFL.FirstOrder

/-!
## Coded finite sets and lists

The graph of the image of a coded finite set, from which its definability follows also when the
function has parameters, a bound for the length of a coded finite set, the length and the entries
of the concatenation `vecAppend v w` of coded lists, and the definability and the absoluteness of
`matrixToVec`.
-/

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a i m v w : V}

lemma length_le_iff_forall_mem_lt : ‖a‖ ≤ m ↔ ∀ x ∈ a, x < m := by
  constructor
  · exact fun h x hx ↦ (lt_length_of_mem hx).trans_le h
  · intro h
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · replace ha := pos_iff_ne_zero.mpr ha
      rw [length_of_pos ha]
      exact succ_le_iff_lt.mpr <| h _ <| log_mem_of_pos ha

@[simp, grind =]
lemma len_vecAppend (v w : V) : len (vecAppend v w) = len v + len w := by
  induction v using adjoin_ISigma1.sigma1_succ_induction with
  | hP => definability
  | nil => simp
  | adjoin x v ih => simp [ih, add_right_comm]

@[simp, grind =]
lemma nth_vecAppend_len_add (v w i : V) : (vecAppend v w).[len v + i] = w.[i] := by
  induction v using adjoin_ISigma1.sigma1_succ_induction with
  | hP => definability
  | nil => simp
  | adjoin x v ih => simp [add_right_comm, ih]

@[grind =]
lemma nth_vecAppend_of_lt (hi : i < len v) : (vecAppend v w).[i] = v.[i] := by
  revert hi
  induction v using adjoin_ISigma1.pi1_succ_induction generalizing i with
  | hP => definability
  | nil => simp
  | adjoin x v ih =>
    intro hi
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp
    · simpa using ih (by simpa using hi)

lemma eq_hfsImage_iff {f : V → V} [𝚺ᴬ₁-Function₁ f] {s t : V} :
    t = hfsImage f s ↔ (∀ y ∈ t, ∃ x ∈ s, y = f x) ∧ ∀ x ∈ s, f x ∈ t := by
  rw [mem_ext_iff]
  simp only [mem_hfsImage_iff]
  grind

namespace Bootstrapping

@[simp, grind =]
lemma natCast_matrixToVec : ∀ {k : ℕ} (v : Fin k → ℕ),
    ((matrixToVec v : ℕ) : V) = matrixToVec fun i ↦ (v i : V)
  | 0, _ => by simp
  | k + 1, _ => by
    simp [adjoin_absolute, natCast_matrixToVec, Matrix.vecHead, Matrix.vecTail, Function.comp_def]

lemma definable_matrixToVec : ∀ {k : ℕ} {f : Fin k → V → V},
    (∀ i, 𝚺ᴬ₁-Function₁ f i) → 𝚺ᴬ₁-Function₁ fun x ↦ matrixToVec fun i ↦ f i x
  | 0, _, _ => by
    simp only [matrixToVec_nil]
    definability
  | k + 1, f, h => by
    have h₀ := h 0
    have h₁ := definable_matrixToVec fun i ↦ h i.succ
    simp only [matrixToVec_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_def]
    definability

end Bootstrapping

end FFL.FirstOrder.Arithmetic
