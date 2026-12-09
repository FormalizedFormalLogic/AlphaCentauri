module

public import Foundation.FirstOrder.Syntax.Classical.Coding

/-!
# Inverting the codes of terms and formulas
-/

@[expose] public section

namespace FFL.FirstOrder

open Encodable

variable {L : Language} [L.Encodable] {n k f v : ℕ}

attribute [local simp] Semiformula.encode_rel Semiformula.encode_nrel Semiformula.encode_verum
  Semiformula.encode_falsum Semiformula.encode_and Semiformula.encode_or Semiformula.encode_all
  Semiformula.encode_ex Semiterm.encode_eq_toNat Semiterm.toNat Nat.pair_eq_pair

namespace Semiterm

variable {t : ClosedSemiterm L n}

lemma exists_eq_bvar_of_encode_eq {i : ℕ} (h : encode t = Nat.pair 0 i + 1) :
    ∃ x : Fin n, t = #x ∧ x = i := by
  match t with
  | #x =>
    use x
    simpa using h
  | .func _ _ => simp at h

lemma exists_eq_func_of_encode_eq (h : encode t = Nat.pair 2 (Nat.pair k (Nat.pair f v)) + 1) :
    ∃ (F : L.Func k) (u : Fin k → ClosedSemiterm L n), t = .func F u ∧ encode F = f ∧
      Matrix.vecToNat (fun i ↦ encode (u i)) = v := by
  match t with
  | #x => simp at h
  | .func F u =>
    rw [encode_eq_toNat, toNat, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Nat.pair_eq_pair,
      Nat.pair_eq_pair] at h
    obtain ⟨-, rfl, h⟩ := h
    use F, u
    simpa using h

end Semiterm

namespace Semiformula

variable {φ : Semisentence L n} {q r : ℕ}

lemma exists_eq_rel_of_encode_eq (h : encode φ = Nat.pair 0 (Nat.pair k (Nat.pair f v)) + 1) :
    ∃ (R : L.Rel k) (t : Fin k → ClosedSemiterm L n), φ = .rel R t ∧ encode R = f ∧
      Matrix.vecToNat (fun i ↦ encode (t i)) = v := by
  match φ with
  | .nrel _ _ | ⊤ | ⊥ | _ ⋏ _ | _ ⋎ _ | ∀¹ _ | ∃¹ _ => simp at h
  | .rel R t =>
    rw [encode_rel, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Nat.pair_eq_pair,
      Nat.pair_eq_pair] at h
    obtain ⟨-, rfl, h⟩ := h
    use R, t

lemma exists_eq_nrel_of_encode_eq (h : encode φ = Nat.pair 1 (Nat.pair k (Nat.pair f v)) + 1) :
    ∃ (R : L.Rel k) (t : Fin k → ClosedSemiterm L n), φ = .nrel R t ∧ encode R = f ∧
      Matrix.vecToNat (fun i ↦ encode (t i)) = v := by
  match φ with
  | .rel _ _ | ⊤ | ⊥ | _ ⋏ _ | _ ⋎ _ | ∀¹ _ | ∃¹ _ => simp at h
  | .nrel R t =>
    rw [encode_nrel, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Nat.pair_eq_pair,
      Nat.pair_eq_pair] at h
    obtain ⟨-, rfl, h⟩ := h
    use R, t

lemma eq_falsum_of_encode_eq (h : encode φ = Nat.pair 3 0 + 1) : φ = ⊥ := by
  match φ with
  | .rel _ _ | .nrel _ _ | ⊤ | _ ⋏ _ | _ ⋎ _ | ∀¹ _ | ∃¹ _ => simp at h
  | ⊥ => rfl

lemma exists_eq_and_of_encode_eq (h : encode φ = Nat.pair 4 (Nat.pair q r) + 1) :
    ∃ φ₁ φ₂, φ = φ₁ ⋏ φ₂ ∧ encode φ₁ = q ∧ encode φ₂ = r := by
  match φ with
  | .rel _ _ | .nrel _ _ | ⊤ | ⊥ | _ ⋎ _ | ∀¹ _ | ∃¹ _ => simp at h
  | φ₁ ⋏ φ₂ =>
    rw [encode_and, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Nat.pair_eq_pair] at h
    use φ₁, φ₂
    exact ⟨rfl, h.2⟩

lemma exists_eq_or_of_encode_eq (h : encode φ = Nat.pair 5 (Nat.pair q r) + 1) :
    ∃ φ₁ φ₂, φ = φ₁ ⋎ φ₂ ∧ encode φ₁ = q ∧ encode φ₂ = r := by
  match φ with
  | .rel _ _ | .nrel _ _ | ⊤ | ⊥ | _ ⋏ _ | ∀¹ _ | ∃¹ _ => simp at h
  | φ₁ ⋎ φ₂ =>
    rw [encode_or, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Nat.pair_eq_pair] at h
    use φ₁, φ₂
    exact ⟨rfl, h.2⟩

lemma exists_eq_all_of_encode_eq (h : encode φ = Nat.pair 6 q + 1) :
    ∃ φ₁, φ = ∀¹ φ₁ ∧ encode φ₁ = q := by
  match φ with
  | .rel _ _ | .nrel _ _ | ⊤ | ⊥ | _ ⋏ _ | _ ⋎ _ | ∃¹ _ => simp at h
  | ∀¹ φ₁ =>
    rw [encode_all, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    use φ₁
    exact ⟨rfl, h.2⟩

lemma exists_eq_ex_of_encode_eq (h : encode φ = Nat.pair 7 q + 1) :
    ∃ φ₁, φ = ∃¹ φ₁ ∧ encode φ₁ = q := by
  match φ with
  | .rel _ _ | .nrel _ _ | ⊤ | ⊥ | _ ⋏ _ | _ ⋎ _ | ∀¹ _ => simp at h
  | ∃¹ φ₁ =>
    rw [encode_ex, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    use φ₁
    exact ⟨rfl, h.2⟩

end Semiformula

end FFL.FirstOrder
