module

public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing
public import Foundation.Vorspiel.Computability.Primrec
public import Mathlib.Computability.Ackermann

/-!
# Bounded computation of the Ackermann function

The function `ack` is primitive recursive relative to any bound on its value, and
`ONote.fastGrowing ONote.omega` gives such a bound.
-/

@[expose] public section

/-- The first `b` values of `ack m`, correct wherever the value is below `b`. -/
def ackRow (b : ℕ) : ℕ → List ℕ
  | 0 => (List.range b).map Nat.succ
  | m + 1 => (List.range b).map fun n ↦ (fun x ↦ (ackRow b m).getD x 0)^[n + 1] 1

lemma primrec₂_ackRow : Primrec₂ ackRow := by
  apply (Primrec.nat_rec (f := fun b ↦ (List.range b).map Nat.succ)
    (g := fun b (p : ℕ × List ℕ) ↦ (List.range b).map fun n ↦ (fun x ↦ p.2.getD x 0)^[n + 1] 1)
    (by primrec) (by primrec)).of_eq
  intro b m
  induction m with
  | zero => rfl
  | succ m ih => simp_all [ackRow]

lemma ackRow_getD {b m n : ℕ} (h : ack m n < b) : (ackRow b m).getD n 0 = ack m n := by
  have hn : n < b := (lt_ack_right m n).trans h
  induction m generalizing n with
  | zero => simp [ackRow, hn]
  | succ m ih =>
    suffices ∀ j ≤ n, (fun x ↦ (ackRow b m).getD x 0)^[j + 1] 1 = ack (m + 1) j by
      simpa [ackRow, hn] using this n le_rfl
    intro j hj
    induction j with
    | zero =>
      have h₁ : ack m 1 < b := by
        rw [← ack_succ_zero]
        exact (ack_mono_right _ hj).trans_lt h
      simpa using ih h₁ ((lt_ack_right m 1).trans h₁)
    | succ j ihj =>
      have h₁ : ack m (ack (m + 1) j) < b := by
        rw [← ack_succ_succ]
        exact (ack_mono_right _ hj).trans_lt h
      rw [Function.iterate_succ_apply', ihj (by omega), ack_succ_succ]
      exact ih h₁ ((lt_ack_right _ _).trans h₁)

namespace ONote

lemma ack_add_two_le_fastGrowing_ofNat (m n : ℕ) :
    ack m n + 2 ≤ fastGrowing (ofNat m) (n + 2) := by
  induction m generalizing n with
  | zero => simp [ofNat]
  | succ m ih =>
    have h : ∀ j, ack (m + 1) j + 2 ≤ (fastGrowing (ofNat m))^[j + 1] 3 := by
      intro j
      induction j with
      | zero => simpa using ih 1
      | succ j ihj =>
        rw [ack_succ_succ, Function.iterate_succ_apply']
        exact (ih _).trans (fastGrowing_monotone _ ihj)
    rw [fastGrowing_succ _ (fundamentalSequence_ofNat_succ m)]
    apply (h n).trans
    change _ ≤ (fastGrowing (ofNat m))^[n + 1] (fastGrowing (ofNat m) (n + 2))
    apply (fastGrowing_monotone _).iterate
    exact le_trans (Nat.add_le_add_right (ack_pos m n) 2) (ih n)

/-- `ack` is bounded by the level `ω` of the fast-growing hierarchy. -/
lemma ack_lt_fastGrowing_omega (m n : ℕ) : ack m n < fastGrowing omega (m + n + 2) := by
  have h : fastGrowing (ofNat m) (m + n + 2) ≤ fastGrowing omega (m + n + 2) := by
    apply fastGrowing_le_of_le (nf_ofNat m) (by decide) _ (by omega)
    · cases m <;> simp [ofNat, add_assoc]
    · rw [le_def, repr_ofNat]
      simpa [omega] using (Ordinal.natCast_lt_omega0 m).le
  have h₁ := ack_add_two_le_fastGrowing_ofNat m n
  have h₂ : fastGrowing (ofNat m) (n + 2) ≤ fastGrowing (ofNat m) (m + n + 2) :=
    fastGrowing_monotone _ (by omega)
  omega

end ONote
