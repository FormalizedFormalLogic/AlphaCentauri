module

public import AlphaCentauri.Bootstrapping.Proof.CutFree
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions

/-!
# Derivations under a block of universal quantifiers
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping

section UniversalClosure

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T : Theory L} [T.Δ₁]

/-- If the free instance of `p` follows from that of `q`, then `^∀ p` follows from `^∀ q`. -/
private lemma Derivable.neg_all_all {p q : V} (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q)
    (h : Derivable T (insert (neg L (free L q)) ({free L p} : V))) :
    Derivable T (insert (neg L (^∀ q)) ({^∀ p} : V)) := by
  have he : substs1 L ^&0 (neg L (Bootstrapping.shift L q)) = neg L (free L q) :=
    substs_neg hq.shift (m := 0) (by simp)
  rw [neg_all hq.isUFormula]
  apply Derivable.all_m (p := p) (by simp)
  apply Derivable.ex_m (p := neg L (Bootstrapping.shift L q)) (t := ^&0) ?_ (by simp)
  · rw [he]
    apply Derivable.wk ?_ ?_ h
    · simp [hp, hq]
    · intro x hx
      grind [mem_bitInsert_iff, mem_singleton_iff]
  · simp [shift_neg hq, shift_exs hq.neg.isUFormula]

private lemma isSemitermVec_of_bvar_fvar {m i v : V} (hvl : len v = m)
    (hv : ∀ x < m, (x < i → v.[x] = ^#x) ∧ (i ≤ x → v.[x] = ^&(x - i))) :
    IsSemitermVec L m i v :=
  IsSemitermVec.iff.mpr ⟨hvl, fun x hx ↦ by
    rcases lt_or_ge x i with h | h
    · simp [(hv x hx).1 h, h]
    · simp [(hv x hx).2 h]⟩

private lemma exists_vec_bvar_fvar (m i : V) :
    ∃ v : V, len v = m ∧ ∀ x < m, (x < i → v.[x] = ^#x) ∧ (i ≤ x → v.[x] = ^&(x - i)) := by
  obtain ⟨v, hvl, hv⟩ := sigmaOne_skolem_vec
    (R := fun x y : V ↦ (x < i → y = ^#x) ∧ (i ≤ x → y = ^&(x - i))) (by definability) (l := m)
    (fun x _ ↦ by
      by_cases hx : x < i
      · exact ⟨^#x, fun _ ↦ rfl, fun h ↦ absurd hx (not_lt.mpr h)⟩
      · exact ⟨^&(x - i), fun h ↦ absurd h hx, fun _ ↦ rfl⟩)
  exact ⟨v, hvl, hv⟩

/-- Opening the outermost quantifier of `qqAlls (subst L v' r) i`, where `v'` keeps the innermost
`i + 1` bound variables of `r` and replaces the others by free variables, with the eigenvariable
`^&0`. -/
private lemma free_qqAlls_subst {m i v v' r : V} (hr : L.IsSemisentence m r) (hvl : len v = m)
    (hv : ∀ x < m, (x < i → v.[x] = ^#x) ∧ (i ≤ x → v.[x] = ^&(x - i))) (hv'l : len v' = m)
    (hv' : ∀ x < m, (x < i + 1 → v'.[x] = ^#x) ∧ (i + 1 ≤ x → v'.[x] = ^&(x - (i + 1)))) :
    free L (qqAlls (subst L v' r) i) = qqAlls (subst L v r) i := by
  have hv's : IsSemitermVec L m (i + 1) v' := isSemitermVec_of_bvar_fvar hv'l hv'
  obtain ⟨u, hul, hu₁, hu₂⟩ := exists_vec_bvar_term i (^&0 : V)
  have hus : IsSemitermVec L (i + 1) i u := IsSemitermVec.iff.mpr ⟨hul, fun x hx ↦ by
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hx) with h | rfl
    · simp [hu₁ x h, h]
    · simp [hu₂]⟩
  rw [free_qqAlls (hr.isSemiformula.subst hv's).isUFormula hul hu₁ hu₂,
    shift_substs hr.isSemiformula hv's, hr.shift_eq,
    substs_substs hr.isSemiformula hus hv's.termShiftVec]
  congr 2
  apply nth_ext' m (by simp [hv's.termShiftVec.isUTerm]) hvl
  intro x hx
  rw [nth_termSubstVec hv's.termShiftVec.isUTerm hx, nth_termShiftVec hv's.isUTerm hx]
  rcases lt_trichotomy x i with hxi | rfl | hxi
  · rw [(hv' x hx).1 (lt_trans hxi (by simp)), termShift_bvar, termSubst_bvar, hu₁ x hxi,
      (hv x hx).1 hxi]
  · rw [(hv' x hx).1 (by simp), termShift_bvar, termSubst_bvar, hu₂, (hv x hx).2 le_rfl,
      tsub_self]
  · obtain ⟨j, rfl⟩ := exists_add_of_le (succ_le_iff_lt.mpr hxi)
    rw [(hv' _ hx).2 (by simp), termShift_fvar, termSubst_fvar, (hv _ hx).2 (by simp)]
    congr 1
    rw [add_tsub_cancel_left, add_assoc, add_tsub_cancel_left, add_comm]

/-- If `p` follows from `q` once their `m` bound variables are replaced by the free variables
`^&0, …, ^&(m - 1)`, then `qqAlls p m` follows from `qqAlls q m`. -/
theorem Derivable.neg_qqAlls_qqAlls {m p q : V} (hp : L.IsSemisentence m p)
    (hq : L.IsSemisentence m q)
    (h : Derivable T (insert (neg L (subst L (fvarVec m) q)) ({subst L (fvarVec m) p} : V))) :
    Derivable T (insert (neg L (qqAlls q m)) ({qqAlls p m} : V)) := by
  suffices ∀ i ≤ m, ∃ v, (len v = m ∧ ∀ x < m, (x < i → v.[x] = ^#x) ∧ (i ≤ x → v.[x] = ^&(x - i)))
      ∧ Derivable T (insert (neg L (qqAlls (subst L v q) i)) ({qqAlls (subst L v p) i} : V)) by
    obtain ⟨v, ⟨hvl, hv⟩, hd⟩ := this m le_rfl
    have hvm : IsSemitermVec L m m v := isSemitermVec_of_bvar_fvar hvl hv
    rwa [subst_eq_self hp.isSemiformula hvm fun x hx ↦ (hv x hx).1 hx,
      subst_eq_self hq.isSemiformula hvm fun x hx ↦ (hv x hx).1 hx] at hd
  intro i
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    exact ⟨fvarVec m, ⟨len_fvarVec m, fun x hx ↦ ⟨by simp, fun _ ↦ by simp [nth_fvarVec m x hx]⟩⟩,
      by simpa using h⟩
  case succ i ih =>
    intro hi
    obtain ⟨v, ⟨hvl, hv⟩, hd⟩ := ih (le_trans (by simp) hi)
    obtain ⟨v', hv'l, hv'⟩ := exists_vec_bvar_fvar m (i + 1)
    have hv's : IsSemitermVec L m (i + 1) v' := isSemitermVec_of_bvar_fvar hv'l hv'
    have hs (r : V) (hr : IsSemiformula L m r) : IsSemiformula L 1 (qqAlls (subst L v' r) i) :=
      IsSemiformula.qqAlls (by simpa [add_comm] using hr.subst hv's)
    refine ⟨v', ⟨hv'l, hv'⟩, ?_⟩
    rw [qqAlls_succ, qqAlls_succ]
    apply Derivable.neg_all_all (hs p hp.isSemiformula) (hs q hq.isSemiformula)
    rwa [free_qqAlls_subst hp hvl hv hv'l hv', free_qqAlls_subst hq hvl hv hv'l hv']

/-- If `p` is provable once its `m` bound variables are replaced by the free variables
`^&0, …, ^&(m - 1)`, then `qqAlls p m` is provable. -/
theorem Provable.qqAlls_of_subst_fvarVec {m p : V} (hp : L.IsSemisentence m p)
    (h : Provable T (subst L (fvarVec m) p)) : Provable T (qqAlls p m) := by
  suffices ∀ i ≤ m, ∃ v, (len v = m ∧ ∀ x < m, (x < i → v.[x] = ^#x) ∧ (i ≤ x → v.[x] = ^&(x - i)))
      ∧ Provable T (qqAlls (subst L v p) i) by
    obtain ⟨v, ⟨hvl, hv⟩, hd⟩ := this m le_rfl
    have hvm : IsSemitermVec L m m v := isSemitermVec_of_bvar_fvar hvl hv
    rwa [subst_eq_self hp.isSemiformula hvm fun x hx ↦ (hv x hx).1 hx] at hd
  intro i
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    exact ⟨fvarVec m, ⟨len_fvarVec m, fun x hx ↦ ⟨by simp, fun _ ↦ by simp [nth_fvarVec m x hx]⟩⟩,
      by simpa using h⟩
  case succ i ih =>
    intro hi
    obtain ⟨v, ⟨hvl, hv⟩, hd⟩ := ih (le_trans (by simp) hi)
    obtain ⟨v', hv'l, hv'⟩ := exists_vec_bvar_fvar m (i + 1)
    have hv's : IsSemitermVec L m (i + 1) v' := isSemitermVec_of_bvar_fvar hv'l hv'
    use v'
    and_intros
    · exact hv'l
    · exact hv'
    rw [qqAlls_succ]
    apply Derivable.toProvable
    apply Derivable.all <| IsSemiformula.qqAlls <| by
      simpa [add_comm] using hp.isSemiformula.subst hv's
    rw [free_qqAlls_subst hp hvl hv hv'l hv']
    simpa using hd.toDerivable

end UniversalClosure


end Bootstrapping
end FFL.FirstOrder.Arithmetic
