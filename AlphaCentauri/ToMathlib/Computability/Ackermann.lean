module

public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing
public import Mathlib.Computability.Ackermann
public import Mathlib.Computability.Primrec.List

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
  have hs : Primrec fun p : (ℕ × ℕ × List ℕ) × ℕ ↦
      (fun x ↦ p.1.2.2.getD x 0)^[p.2 + 1] 1 :=
    Primrec.nat_iterate (Primrec.succ.comp .snd) (.const 1)
      ((Primrec.list_getD 0).comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp .fst))) .snd).to₂
  apply (Primrec.nat_rec (Primrec.list_map Primrec.list_range (Primrec.succ.comp .snd).to₂)
    (Primrec.list_map (Primrec.list_range.comp .fst) hs.to₂).to₂).of_eq
  intro b m
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun l : List ℕ ↦
      (List.range b).map fun n ↦ (fun x ↦ l.getD x 0)^[n + 1] 1) ih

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
    exact le_trans (by have := lt_ack_right m n; omega) (ih n)

/-- `ack` is bounded by the level `ω` of the fast-growing hierarchy. -/
lemma ack_lt_fastGrowing_omega (m n : ℕ) : ack m n < fastGrowing omega (m + n + 2) := by
  have h : fastGrowing (ofNat m) (m + n + 2) ≤ fastGrowing omega (m + n + 2) := by
    apply fastGrowing_le_of_le (nf_ofNat m) (by decide) _ (by omega)
    · cases m <;> simp [ofNat]; omega
    · rw [le_def, repr_ofNat]
      simpa [omega] using (Ordinal.natCast_lt_omega0 m).le
  have h₁ := ack_add_two_le_fastGrowing_ofNat m n
  have h₂ : fastGrowing (ofNat m) (n + 2) ≤ fastGrowing (ofNat m) (m + n + 2) :=
    fastGrowing_monotone _ (by omega)
  omega

end ONote
