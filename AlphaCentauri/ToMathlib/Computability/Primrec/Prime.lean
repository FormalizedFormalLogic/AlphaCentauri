module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Primitive recursiveness of the `n`-th prime

- [HP98]
-/

@[expose] public section

namespace Primrec

lemma nat_prime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel fun m p : ℕ ↦ p % m ≠ 0 ∨ m = 1 :=
    (Primrec.eq.comp (nat_mod.comp .snd .fst) (.const 0)).not.or
      (Primrec.eq.comp .fst (.const 1))
  apply ((nat_le.comp (.const 2) .id).and (h.forall_lt.comp .id .id)).of_eq
  intro p
  simp [Nat.prime_def_lt, Nat.dvd_iff_mod_eq_zero, imp_iff_not_or]

theorem nat_factorial : Primrec Nat.factorial := by
  apply (nat_rec₁ 1 (nat_mul.comp (succ.comp .fst) .snd).to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.factorial_succ, ← ih]

/-- The increasing enumeration of a primitive recursive set is primitive recursive if a primitive
recursive function bounds the next element. -/
lemma nat_nth {P : ℕ → Prop} (hP : PrimrecPred P) {f : ℕ → ℕ} (hf : Primrec f)
    (h : ∀ a, ∃ x, a < x ∧ x ≤ f a ∧ P x) : Primrec (Nat.nth P) := by
  classical
  have hP' : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨a, ha⟩
    obtain ⟨x, hx, -, hPx⟩ := h a
    exact (ha hPx).not_gt hx
  have h₁ : PrimrecRel fun x a : ℕ ↦ ¬(a < x ∧ P x) :=
    ((nat_lt.comp .snd .fst).and (hP.comp .fst)).not
  have h₂ : PrimrecRel fun a b : ℕ ↦ ∀ x < b, ¬(a < x ∧ P x) := h₁.forall_lt.comp .snd .fst
  apply (nat_rec₁ (Nat.nth P 0) ((nat_findGreatest hf h₂).comp .snd).to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₃ : Nat.nth P n < Nat.nth P (n + 1) := (Nat.nth_lt_nth hP').mpr n.lt_succ_self
    obtain ⟨x, hx, hxf, hPx⟩ := h (Nat.nth P n)
    simp only [ih]
    apply Nat.findGreatest_eq_iff.mpr
    and_intros
    · exact ((Nat.nth_add_one_le_iff hP' hPx).mpr hx).trans hxf
    · intro _ y hy h
      exact hy.not_ge <| (Nat.nth_add_one_le_iff hP' h.2).mpr h.1
    · intro y hy _ h
      exact h _ hy ⟨h₃, Nat.nth_mem_of_infinite hP' _⟩

/-- The function which sends `n` to the `n`-th prime, starting with `2` for `n = 0`, is primitive
recursive.
- [HP98]
-/
theorem nth_prime : Primrec (Nat.nth Nat.Prime) := by
  apply nat_nth nat_prime (succ.comp nat_factorial)
  intro a
  have h₁ : (a.factorial + 1).minFac.Prime := Nat.minFac_prime (by simp [Nat.factorial_ne_zero])
  use (a.factorial + 1).minFac
  and_intros
  · by_contra! h
    exact h₁.not_dvd_one <|
      (Nat.dvd_add_right (Nat.dvd_factorial h₁.pos h)).mp (Nat.minFac_dvd _)
  · exact Nat.minFac_le (Nat.succ_pos _)
  · exact h₁

end Primrec
