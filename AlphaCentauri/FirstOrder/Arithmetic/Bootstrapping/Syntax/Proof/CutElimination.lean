module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Substitution
public import AlphaCentauri.FirstOrder.Arithmetic.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.CourseOfValues
public import AlphaCentauri.FirstOrder.Arithmetic.Induction.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Schemata
public import Foundation.Vorspiel.Tactic.Disj

/-!
# Inversion and cut elimination for the internal calculus
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)
open PeanoMinus ISigma0 ISigma1 InternalMeasures

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

section Inversion

/-- The external-variable shift is injective on term codes. -/
lemma termShift_inj {t u : V} (ht : IsUTerm L t) (hu : IsUTerm L u)
    (h : termShift L t = termShift L u) : t = u := by
  have H : ∀ t : V, IsUTerm L t → ∀ u, IsUTerm L u → termShift L t = termShift L u → t = u := by
    intro t ht
    induction ht using IsUTerm.induction' 𝚷 with
    | definable => definability
    | bvar z =>
      intro u hu h
      rcases hu.case with (⟨z', rfl⟩ | ⟨x', rfl⟩ | ⟨k', f', v', hf', hv', rfl⟩) <;> simp_all
      all_goals simp_all [qqBvar, qqFvar, qqFunc]
    | fvar x =>
      intro u hu h
      rcases hu.case with (⟨z', rfl⟩ | ⟨x', rfl⟩ | ⟨k', f', v', hf', hv', rfl⟩) <;> simp_all
      all_goals simp_all [qqBvar, qqFvar, qqFunc]
    | func k f v hf hv ih =>
      intro u hu h
      rcases hu.case with (⟨z', rfl⟩ | ⟨x', rfl⟩ | ⟨k', f', v', hf', hv', rfl⟩)
      case inr.inr =>
        rw [termShift_func hf hv, termShift_func hf' hv', qqFunc_inj] at h
        obtain ⟨rfl, rfl, hvv⟩ := h
        rw [nth_ext' k hv.lh.symm hv'.lh.symm fun i hi ↦ ih i hi _ (hv'.nth hi) <| by
          rw [← nth_termShiftVec hv hi, ← nth_termShiftVec hv' hi, hvv]]
      all_goals simp_all
      all_goals simp_all [qqBvar, qqFvar, qqFunc]
  exact H t ht u hu h

/-- The external-variable shift is injective on vectors of term codes. -/
lemma termShiftVec_inj {k v v' : V} (hv : IsUTermVec L k v) (hv' : IsUTermVec L k v')
    (h : termShiftVec L k v = termShiftVec L k v') : v = v' := by
  apply nth_ext' k hv.lh.symm hv'.lh.symm
  intro i hi
  apply termShift_inj (hv.nth hi) (hv'.nth hi)
  rw [← nth_termShiftVec hv hi, ← nth_termShiftVec hv' hi, h]

/-- The external-variable shift is injective on formula codes. -/
lemma shift_inj {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q)
    (h : shift L p = shift L q) : p = q := by
  have H : ∀ p : V, IsUFormula L p → ∀ q, IsUFormula L q → shift L p = shift L q → p = q := by
    intro p hp
    induction hp using IsUFormula.ISigma1.pi1_succ_induction' with
    | definable => definability
    | rel k R v hR hv =>
      intro q hq h
      rcases hq.case with (⟨k', R', v', hR', hv', rfl⟩ | ⟨k', R', v', hR', hv', rfl⟩ | rfl | rfl |
        ⟨q₁, q₂, hq₁, hq₂, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, rfl⟩ | ⟨q₁, hq₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩)
      case inl =>
        rw [shift_rel hR hv, shift_rel hR' hv', qqRel_inj] at h
        obtain ⟨rfl, rfl, h⟩ := h
        rw [termShiftVec_inj hv hv' h]
      all_goals simp_all
      all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]
    | nrel k R v hR hv =>
      intro q hq h
      rcases hq.case with (⟨k', R', v', hR', hv', rfl⟩ | ⟨k', R', v', hR', hv', rfl⟩ | rfl | rfl |
        ⟨q₁, q₂, hq₁, hq₂, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, rfl⟩ | ⟨q₁, hq₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩)
      case inr.inl =>
        rw [shift_nrel hR hv, shift_nrel hR' hv', qqNRel_inj] at h
        obtain ⟨rfl, rfl, h⟩ := h
        rw [termShiftVec_inj hv hv' h]
      all_goals simp_all
      all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]
    | verum =>
      intro q hq h
      rcases hq.case with (⟨k', R', v', hR', hv', rfl⟩ | ⟨k', R', v', hR', hv', rfl⟩ | rfl | rfl |
        ⟨q₁, q₂, hq₁, hq₂, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, rfl⟩ | ⟨q₁, hq₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩)
      all_goals simp_all
      all_goals simp_all [qqRel, qqNRel, qqVerum, qqAnd, qqOr, qqAll, qqExs]
    | falsum =>
      intro q hq h
      rcases hq.case with (⟨k', R', v', hR', hv', rfl⟩ | ⟨k', R', v', hR', hv', rfl⟩ | rfl | rfl |
        ⟨q₁, q₂, hq₁, hq₂, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, rfl⟩ | ⟨q₁, hq₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩)
      all_goals simp_all
      all_goals simp_all [qqRel, qqNRel, qqFalsum, qqAnd, qqOr, qqAll, qqExs]
    | and p₁ p₂ hp₁ hp₂ ih₁ ih₂ =>
      intro q hq h
      obtain ⟨q₁, q₂, rfl, h₁, h₂⟩ := exists_eq_and_of_shift_eq hq (by rw [← h, shift_and hp₁ hp₂])
      obtain ⟨hq₁, hq₂⟩ := IsUFormula.and.mp hq
      rw [ih₁ q₁ hq₁ h₁.symm, ih₂ q₂ hq₂ h₂.symm]
    | or p₁ p₂ hp₁ hp₂ ih₁ ih₂ =>
      intro q hq h
      obtain ⟨q₁, q₂, rfl, h₁, h₂⟩ := exists_eq_or_of_shift_eq hq (by rw [← h, shift_or hp₁ hp₂])
      obtain ⟨hq₁, hq₂⟩ := IsUFormula.or.mp hq
      rw [ih₁ q₁ hq₁ h₁.symm, ih₂ q₂ hq₂ h₂.symm]
    | all p₁ hp₁ ih₁ =>
      intro q hq h
      obtain ⟨q₁, rfl, h₁⟩ := exists_eq_all_of_shift_eq hq (by rw [← h, shift_all hp₁])
      rw [ih₁ q₁ (IsUFormula.all.mp hq) h₁.symm]
    | exs p₁ hp₁ ih₁ =>
      intro q hq h
      obtain ⟨q₁, rfl, h₁⟩ := exists_eq_exs_of_shift_eq hq (by rw [← h, shift_exs hp₁])
      rw [ih₁ q₁ (IsUFormula.ex.mp hq) h₁.symm]
  exact H p hp q hq h

/-- Removing a formula from a coded set commutes with the external-variable shift. -/
lemma setShift_bitRemove {p s : V} (hs : IsFormulaSet L s) (hp : IsUFormula L p) :
    setShift L (bitRemove p s) = bitRemove (shift L p) (setShift L s) := by
  apply mem_ext
  intro y
  constructor
  · intro hy
    rcases mem_setShift_iff.mp hy with ⟨x, hx, rfl⟩
    have hx' := mem_bitRemove_iff.mp hx
    exact mem_bitRemove_iff.mpr
      ⟨fun e ↦ hx'.1 (shift_inj (hs x hx'.2).isUFormula hp e), shift_mem_setShift hx'.2⟩
  · intro hy
    have hy' := mem_bitRemove_iff.mp hy
    rcases mem_setShift_iff.mp hy'.2 with ⟨x, hx, rfl⟩
    exact mem_setShift_iff.mpr ⟨x, mem_bitRemove_iff.mpr ⟨fun e ↦ hy'.1 (by rw [e]), hx⟩, rfl⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
/-- No code is an axiom of the empty theory. -/
lemma not_mem_empty_Δ₁Class (p : V) : p ∉ (∅ : Theory L).Δ₁Class := by
  intro h
  have : V ⊧/![p] (⊥ : 𝚫ᴬ₁.Semisentence 1).val := h
  simp at this

/-- The rest of an end-sequent split off by `insert` is bounded by the proof code. -/
lemma le_of_fstIdx_eq_insert {d x s : V} (h : fstIdx d = insert x s) : s ≤ d :=
  le_trans (le_of_subset (by rw [h]; exact susbset_insert x s)) (fstIdx_le_self d)

/-- A code in the end-sequent of a proof code is bounded by the proof code. -/
private lemma le_of_mem_fstIdx {x d : V} (h : x ∈ fstIdx d) : x ≤ d :=
  le_trans (le_of_lt (lt_of_mem h)) (fstIdx_le_self d)

/-- A code in the end-sequent of a proper subderivation is bounded by the derivation. -/
private lemma le_of_mem_fstIdx_of_lt {x d₀ d : V} (hx : x ∈ fstIdx d₀) (hd₀ : d₀ < d) : x ≤ d :=
  (le_of_mem_fstIdx hx).trans hd₀.le

/-- The formulas and the context of a conjunction inversion are bounded by the derivation. -/
private lemma and_bounds {p q c s d : V} (hc : c = p ∨ c = q)
    (h : fstIdx d = insert (p ^⋏ q) s) : p ≤ d ∧ q ≤ d ∧ c ≤ d ∧ s ≤ d := by
  have hb : p ^⋏ q ≤ d := le_of_mem_fstIdx (by rw [h]; simp)
  have hp : p ≤ d := le_trans (le_of_lt (by simp)) hb
  have hq : q ≤ d := le_trans (le_of_lt (by simp)) hb
  exact ⟨hp, hq, by rcases hc with rfl | rfl <;> assumption, le_of_fstIdx_eq_insert h⟩

/-- The formulas and the context of a disjunction inversion are bounded by the derivation. -/
private lemma or_bounds {p q s d : V} (h : fstIdx d = insert (p ^⋎ q) s) :
    p ≤ d ∧ q ≤ d ∧ s ≤ d := by
  have hb : p ^⋎ q ≤ d := le_of_mem_fstIdx (by rw [h]; simp)
  exact ⟨le_trans (le_of_lt (by simp)) hb, le_trans (le_of_lt (by simp)) hb,
    le_of_fstIdx_eq_insert h⟩

/-- Removing a formula from a set contained in `insert x s` leaves a subset of `s`. -/
private lemma bitRemove_subset_of_subset_insert {x s t : V} (h : t ⊆ insert x s) :
    bitRemove x t ⊆ s := by
  intro y hy
  have hy' := mem_bitRemove_iff.mp hy
  exact mem_of_mem_insert_of_ne (h hy'.2) hy'.1

/-- An axiom-pair `x`, `neg L x` in `insert A s` either puts the negation of `A` in `s` or is
already a pair in `s`. -/
private lemma axL_cases {A x s : V} (hx : IsUFormula L x) (hne : neg L A ≠ A)
    (hxs : x ∈ insert A s) (hnx : neg L x ∈ insert A s) :
    neg L A ∈ s ∨ x ∈ s ∧ neg L x ∈ s := by
  by_cases hxA : x = A
  · subst hxA
    exact .inl (mem_of_mem_insert_of_ne hnx hne)
  by_cases hnxA : neg L x = A
  · have : neg L A = x := by rw [← hnxA, hx.neg_neg]
    exact .inl (this ▸ mem_of_mem_insert_of_ne hxs hxA)
  exact .inr ⟨mem_of_mem_insert_of_ne hxs hxA, mem_of_mem_insert_of_ne hnx hnxA⟩

variable {r : V}

/-- Weakening step of an inversion: `Φ` is the monotone context in which the inverted sequent
sits. -/
private lemma wk_invert {x s d₀ : V} {Φ : V → V} (hΦ : ∀ a b : V, a ⊆ b → Φ a ⊆ Φ b)
    (hs : s ⊆ Φ s) (hF : IsFormulaSet L (Φ s)) (hsub : fstIdx d₀ ⊆ insert x s)
    (hd₀ : RankedDerivation (∅ : Theory L) r d₀)
    (ih : x ∈ fstIdx d₀ → RankedDerivable (∅ : Theory L) r (Φ (bitRemove x (fstIdx d₀)))) :
    RankedDerivable (∅ : Theory L) r (Φ s) := by
  by_cases hmem : x ∈ fstIdx d₀
  · exact .wk hF (hΦ _ _ (bitRemove_subset_of_subset_insert hsub)) (ih hmem)
  · exact .wk hF (subset_trans (fun y hy ↦
      mem_of_mem_insert_of_ne (hsub hy) (by rintro rfl; exact hmem hy)) hs) ⟨d₀, rfl, hd₀⟩

namespace RankedDerivable

variable (L) in
/-- `⊥` can be deleted from the end-sequent of every derivation of cut rank at most `r` coded
below `d`. -/
private def DeletesFalsumBelow (r d : V) : Prop :=
  ∀ d₀ < d, ∀ s₀ : V, RankedDerivationOf (∅ : Theory L) r d₀ (insert ^⊥ s₀) →
    RankedDerivable (∅ : Theory L) r s₀

section DeleteFalsum

variable {s : V}

private lemma falsum_axL {x : V} (hfs : IsFormulaSet L (insert ^⊥ s)) (hx : x ∈ insert ^⊥ s)
    (hnx : neg L x ∈ insert ^⊥ s) : RankedDerivable (∅ : Theory L) r s := by
  have hsF : IsFormulaSet L s := fun y hy ↦ hfs y (by simp [hy])
  rcases axL_cases (hfs x hx).isUFormula (by rw [neg_falsum]; simp [qqVerum, qqFalsum]) hx
    hnx with h | ⟨h₁, h₂⟩
  · rw [neg_falsum] at h
    exact .verum hsF h
  · exact .em hsF x h₁ h₂

private lemma falsum_and {a b dp dq : V}
    (ih : DeletesFalsumBelow L r (andIntro (insert ^⊥ s) a b dp dq)) (hab : a ^⋏ b ∈ insert ^⊥ s)
    (hdp : RankedDerivationOf (∅ : Theory L) r dp (insert a (insert ^⊥ s)))
    (hdq : RankedDerivationOf (∅ : Theory L) r dq (insert b (insert ^⊥ s))) :
    RankedDerivable (∅ : Theory L) r s := by
  rw [insert_comm] at hdp hdq
  exact .and_m (mem_of_mem_insert_of_ne hab (by simp [qqAnd, qqFalsum]))
    (ih dp (dp_lt_andIntro _ _ _ _ _) _ hdp) (ih dq (dq_lt_andIntro _ _ _ _ _) _ hdq)

private lemma falsum_or {a b d₀ : V}
    (ih : DeletesFalsumBelow L r (orIntro (insert ^⊥ s) a b d₀)) (hab : a ^⋎ b ∈ insert ^⊥ s)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert a (insert b (insert ^⊥ s)))) :
    RankedDerivable (∅ : Theory L) r s := by
  rw [insert_comm b, insert_comm a] at hd₀
  exact .or_m (mem_of_mem_insert_of_ne hab (by simp [qqOr, qqFalsum]))
    (ih d₀ (d_lt_orIntro _ _ _ _) _ hd₀)

private lemma falsum_all {a d₀ : V} (ih : DeletesFalsumBelow L r (allIntro (insert ^⊥ s) a d₀))
    (ha : ^∀ a ∈ insert ^⊥ s)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert (free L a) (setShift L (insert ^⊥ s)))) :
    RankedDerivable (∅ : Theory L) r s := by
  rw [mem_setShift_insert, shift_falsum, insert_comm] at hd₀
  exact .all_m (mem_of_mem_insert_of_ne ha (by simp [qqAll, qqFalsum]))
    (ih d₀ (s_lt_allIntro _ _ _) _ hd₀)

private lemma falsum_exs {a t d₀ : V}
    (ih : DeletesFalsumBelow L r (exsIntro (insert ^⊥ s) a t d₀)) (ha : ^∃ a ∈ insert ^⊥ s)
    (ht : IsTerm L t)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert (substs1 L t a) (insert ^⊥ s))) :
    RankedDerivable (∅ : Theory L) r s := by
  rw [insert_comm] at hd₀
  exact .ex_m (mem_of_mem_insert_of_ne ha (by simp [qqExs, qqFalsum])) ht
    (ih d₀ (d_lt_exsIntro _ _ _ _) _ hd₀)

private lemma falsum_wk {d₀ : V} (ih : DeletesFalsumBelow L r (wkRule (insert ^⊥ s) d₀))
    (hsF : IsFormulaSet L s) (hsub : fstIdx d₀ ⊆ insert ^⊥ s)
    (hd₀ : RankedDerivation (∅ : Theory L) r d₀) : RankedDerivable (∅ : Theory L) r s := by
  apply wk_invert (Φ := id) (fun _ _ h ↦ h) (subset_refl s) hsF hsub hd₀
  intro hf
  exact ih d₀ (d_lt_wkRule _ _) _ ⟨(insert_remove hf).symm, hd₀⟩

private lemma falsum_shift {d₀ : V} (ih : DeletesFalsumBelow L r (shiftRule (insert ^⊥ s) d₀))
    (hsF : IsFormulaSet L s) (hsh : insert ^⊥ s = setShift L (fstIdx d₀))
    (hd₀ : RankedDerivation (∅ : Theory L) r d₀) : RankedDerivable (∅ : Theory L) r s := by
  have hΔ := hd₀.isFormulaSet
  obtain ⟨x, hx, hxe⟩ :=
    mem_setShift_iff.mp (show (^⊥ : V) ∈ setShift L (fstIdx d₀) by rw [← hsh]; simp)
  obtain rfl : x = ^⊥ := shift_inj (hΔ x hx).isUFormula (by simp) (by rw [← hxe, shift_falsum])
  have h :=
    (ih d₀ (d_lt_shiftRule _ _) (bitRemove ^⊥ (fstIdx d₀)) ⟨(insert_remove hx).symm, hd₀⟩).shift_m
  apply RankedDerivable.wk hsF _ h
  rw [setShift_bitRemove hΔ (by simp), shift_falsum, ← hsh]
  exact bitRemove_subset_of_subset_insert (subset_refl _)

private lemma falsum_cut {e d₁ d₂ : V} (ih : DeletesFalsumBelow L r (cutRule (insert ^⊥ s) e d₁ d₂))
    (he : formulaComplexity L e < r)
    (hd₁ : RankedDerivationOf (∅ : Theory L) r d₁ (insert e (insert ^⊥ s)))
    (hd₂ : RankedDerivationOf (∅ : Theory L) r d₂ (insert (neg L e) (insert ^⊥ s))) :
    RankedDerivable (∅ : Theory L) r s := by
  rw [insert_comm] at hd₁ hd₂
  exact .cut he (ih d₁ (d₁_lt_cutRule _ _ _ _) _ hd₁) (ih d₂ (d₂_lt_cutRule _ _ _ _) _ hd₂)

end DeleteFalsum

/-- Deleting `⊥` from the end-sequent of a derivation code bounding the rest of it. -/
private lemma of_insert_falsum_aux (r : V) :
    ∀ d : V, ∀ s ≤ d, RankedDerivationOf (∅ : Theory L) r d (insert ^⊥ s) →
      RankedDerivable (∅ : Theory L) r s := by
  intro d
  induction d using ISigma1.order_induction' (V := V) 𝚺 with
  | definable => definability
  | ind d ih =>
    have ih' : DeletesFalsumBelow L r d := by
      intro d₀ hd₀ s₀ h
      exact ih d₀ hd₀ s₀ (le_of_fstIdx_eq_insert h.1) h
    rintro s - ⟨hd1, hd2⟩
    have hfs : IsFormulaSet L (insert ^⊥ s) := hd1 ▸ hd2.isFormulaSet
    have hsF : IsFormulaSet L s := fun x hx ↦ hfs x (by simp [hx])
    rcases hd2.case.2 with (⟨Γ, x, rfl, hx, hnx⟩ | ⟨Γ, rfl, hv⟩ |
      ⟨Γ, a, b, dp, dq, rfl, hab, hdp, hdq⟩ | ⟨Γ, a, b, d₀, rfl, hab, hd₀⟩ |
      ⟨Γ, a, d₀, rfl, ha, hd₀⟩ | ⟨Γ, a, t, d₀, rfl, ha, ht, hd₀⟩ |
      ⟨Γ, d₀, rfl, hsub, hd₀⟩ | ⟨Γ, d₀, rfl, hsh, hd₀⟩ |
      ⟨Γ, e, d₁, d₂, rfl, he, hd₁, hd₂⟩ | ⟨Γ, x, rfl, -, hT⟩)
    <;> simp only [fstIdx_axL, fstIdx_verumIntro, fstIdx_andIntro, fstIdx_orIntro,
      fstIdx_allIntro, fstIdx_exsIntro, fstIdx_wkRule, fstIdx_shiftRule, fstIdx_cutRule,
      fstIdx_axm] at hd1 <;> subst hd1
    · exact falsum_axL hfs hx hnx
    · exact .verum hsF (mem_of_mem_insert_of_ne hv (by simp [qqVerum, qqFalsum]))
    · exact falsum_and ih' hab hdp hdq
    · exact falsum_or ih' hab hd₀
    · exact falsum_all ih' ha hd₀
    · exact falsum_exs ih' ha ht hd₀
    · exact falsum_wk ih' hsF hsub hd₀
    · exact falsum_shift ih' hsF hsh hd₀
    · exact falsum_cut ih' he hd₁ hd₂
    · exact absurd hT (not_mem_empty_Δ₁Class x)

/-- Deleting `⊥` from a sequent derivable with cut rank at most `r` over the empty theory leaves
it derivable with cut rank at most `r`. -/
lemma of_insert_falsum {s : V} (h : RankedDerivable (∅ : Theory L) r (insert ^⊥ s)) :
    RankedDerivable (∅ : Theory L) r s := by
  obtain ⟨d, hd⟩ := h
  exact of_insert_falsum_aux r d s (le_of_fstIdx_eq_insert hd.1) hd


/-- The empty theory has no axioms, so in particular none that is not a sentence. -/
private lemma isSentence_of_mem_empty (p : V) (hp : p ∈ (∅ : Theory L).Δ₁Class) :
    L.IsSentence p :=
  absurd hp (not_mem_empty_Δ₁Class p)

/-- From the free instance of `p` beside the shifted sequent, the instance of `p` at a term beside
the sequent itself. -/
lemma substs1_of_free {t p s : V} (ht : IsTerm L t) (hp : IsSemiformula L 1 p)
    (hs : IsFormulaSet L s)
    (h : RankedDerivable (∅ : Theory L) r (insert (free L p) (setShift L s))) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) := by
  obtain ⟨ι, hιl, hι⟩ := sigmaOne_skolem_vec (R := fun x y : V ↦ y = ^&x) (by definability)
    (l := p + s) (fun x _ ↦ ⟨_, rfl⟩)
  have hιc : IsSemitermVec L (len ι) 0 ι := IsSemitermVec.iff.mpr ⟨rfl, fun i hi ↦ by
    rw [hι i (by rwa [hιl] at hi)]
    simp⟩
  have hu : IsSemitermVec L (len (t ∷ ι)) 0 (t ∷ ι) := by simp [hιc, ht]
  have h₀ : termFvSubst L (t ∷ ι) ^&0 = t := by simp
  have h₁ : ∀ x < p + s, x < len ι ∧ ι.[x] = termFvSubst L (t ∷ ι) ^&(x + 1) := by
    intro x hx
    have hx' : x < len ι := by rwa [hιl]
    exact ⟨hx', by simp [hx']⟩
  have h₂ : ∀ x < p + s, x < len ι ∧ ι.[x] = ^&x := fun x hx ↦ ⟨by rwa [hιl], hι x hx⟩
  have := rewrite isSentence_of_mem_empty hu h
  rwa [fvSubstImage_insert, free,
    fvSubst_substs1 hu (by simp : IsSemiterm L 0 (^&0 : V)) hp.shift, h₀,
    fvSubst_shift h₁ hp (by simp), fvSubst_eq_self h₂ hp (by simp),
    fvSubstImage_setShift h₁ hs (by simp), fvSubstImage_eq_self h₂ hs (by simp)] at this

/-- From the instance of `p` at a free variable `^&M` above the codes of `p` and of the sequent,
the instance of the shift of `p` at a term beside the shifted sequent. -/
lemma shift_substs1_of_fvar {M t p s : V} (ht : IsTerm L t) (hp : IsSemiformula L 1 p)
    (hpM : p ≤ M) (hs : IsFormulaSet L s) (hsM : s ≤ M)
    (h : RankedDerivable (∅ : Theory L) r (insert (substs1 L ^&M p) s)) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t (shift L p)) (setShift L s)) := by
  obtain ⟨w, hwl, hw⟩ := sigmaOne_skolem_vec
    (R := fun x y : V ↦ (x < M → y = ^&(x + 1)) ∧ (M ≤ x → y = t)) (by definability)
    (l := M + 1) (fun x _ ↦ by
      by_cases hx : x < M
      · exact ⟨^&(x + 1), fun _ ↦ rfl, fun h ↦ absurd hx (not_lt.mpr h)⟩
      · exact ⟨t, fun h ↦ absurd h hx, fun _ ↦ rfl⟩)
  have hM : M < len w := by simp [hwl]
  have hw₁ : ∀ x < M, w.[x] = ^&(x + 1) := fun x hx ↦ (hw x (lt_trans hx (by simp))).1 hx
  have hwc : IsSemitermVec L (len w) 0 w := IsSemitermVec.iff.mpr ⟨rfl, fun i hi ↦ by
    rcases lt_or_ge i M with hiM | hiM
    · rw [hw₁ i hiM]
      simp
    · rw [(hw i (by rwa [hwl] at hi)).2 hiM]
      exact ht⟩
  have := rewrite isSentence_of_mem_empty hwc h
  rwa [fvSubstImage_insert, fvSubst_substs1 hwc (by simp : IsSemiterm L 0 (^&M : V)) hp,
    termFvSubst_fvar, ite_eq_left hM, (hw M (by simp)).2 le_rfl, fvSubst_eq_shift hM hw₁ hp hpM,
    fvSubstImage_eq_setShift hM hw₁ hs hsM] at this

end RankedDerivable

namespace RankedDerivation

variable (L) in
/-- Conjunction inversion holds for every derivation of cut rank at most `r` coded below `d`. -/
private def InvertsAndBelow (r d : V) : Prop :=
  ∀ d₀ < d, ∀ p q c s : V, (c = p ∨ c = q) →
    RankedDerivationOf (∅ : Theory L) r d₀ (insert (p ^⋏ q) s) →
    RankedDerivable (∅ : Theory L) r (insert c s)

section InvertAnd

variable {p q c s : V}

private lemma inversion_and_axL {x : V} (hc : c = p ∨ c = q) (hpF : IsFormula L p)
    (hqF : IsFormula L q) (hfs : IsFormulaSet L (insert (p ^⋏ q) s))
    (hcsF : IsFormulaSet L (insert c s)) (hx : x ∈ insert (p ^⋏ q) s)
    (hnx : neg L x ∈ insert (p ^⋏ q) s) : RankedDerivable (∅ : Theory L) r (insert c s) := by
  have hneg := neg_and hpF.isUFormula hqF.isUFormula
  rcases axL_cases (hfs x hx).isUFormula (by rw [hneg]; simp [qqAnd, qqOr]) hx hnx with
    h | ⟨h₁, h₂⟩
  · rw [hneg] at h
    exact .or_m (p := neg L p) (q := neg L q) (by simp [h])
      (.em (by simp [hcsF, hpF.neg, hqF.neg]) c (by simp) (by rcases hc with rfl | rfl <;> simp))
  · exact .em hcsF x (by simp [h₁]) (by simp [h₂])

private lemma inversion_and_and {a b dp dq : V} (hc : c = p ∨ c = q)
    (ih : InvertsAndBelow L r (andIntro (insert (p ^⋏ q) s) a b dp dq))
    (hab : a ^⋏ b ∈ insert (p ^⋏ q) s)
    (hdp : RankedDerivationOf (∅ : Theory L) r dp (insert a (insert (p ^⋏ q) s)))
    (hdq : RankedDerivationOf (∅ : Theory L) r dq (insert b (insert (p ^⋏ q) s))) :
    RankedDerivable (∅ : Theory L) r (insert c s) := by
  rw [insert_comm] at hdp hdq
  have hp := ih dp (dp_lt_andIntro _ _ _ _ _) p q c _ hc hdp
  have hq := ih dq (dq_lt_andIntro _ _ _ _ _) p q c _ hc hdq
  by_cases hab' : a ^⋏ b = p ^⋏ q
  · obtain ⟨rfl, rfl⟩ : a = p ∧ b = q := by simpa using hab'
    rcases hc with rfl | rfl
    · simpa [insert_insert_self] using hp
    · simpa [insert_insert_self] using hq
  · rw [insert_comm] at hp hq
    exact .and_m (by simp [mem_of_mem_insert_of_ne hab hab']) hp hq

private lemma inversion_and_or {a b d₀ : V} (hc : c = p ∨ c = q)
    (ih : InvertsAndBelow L r (orIntro (insert (p ^⋏ q) s) a b d₀))
    (hab : a ^⋎ b ∈ insert (p ^⋏ q) s)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert a (insert b (insert (p ^⋏ q) s)))) :
    RankedDerivable (∅ : Theory L) r (insert c s) := by
  rw [insert_comm b, insert_comm a] at hd₀
  have h := ih d₀ (d_lt_orIntro _ _ _ _) p q c _ hc hd₀
  rw [insert_comm c a, insert_comm c b] at h
  exact .or_m (by simp [mem_of_mem_insert_of_ne hab (by simp [qqOr, qqAnd])]) h

private lemma inversion_and_all {a d₀ : V} (hc : c = p ∨ c = q) (hpF : IsFormula L p)
    (hqF : IsFormula L q)
    (ih : InvertsAndBelow L r (allIntro (insert (p ^⋏ q) s) a d₀))
    (ha : ^∀ a ∈ insert (p ^⋏ q) s)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀
      (insert (free L a) (setShift L (insert (p ^⋏ q) s)))) :
    RankedDerivable (∅ : Theory L) r (insert c s) := by
  rw [mem_setShift_insert, shift_and hpF.isUFormula hqF.isUFormula, insert_comm] at hd₀
  have h := ih d₀ (s_lt_allIntro _ _ _) (shift L p) (shift L q) (shift L c) _
    (hc.imp (congrArg _) (congrArg _)) hd₀
  rw [insert_comm] at h
  exact .all_m (p := a) (by simp [mem_of_mem_insert_of_ne ha (by simp [qqAll, qqAnd])])
    (by simpa using h)

private lemma inversion_and_exs {a t d₀ : V} (hc : c = p ∨ c = q)
    (ih : InvertsAndBelow L r (exsIntro (insert (p ^⋏ q) s) a t d₀))
    (ha : ^∃ a ∈ insert (p ^⋏ q) s) (ht : IsTerm L t)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert (substs1 L t a) (insert (p ^⋏ q) s))) :
    RankedDerivable (∅ : Theory L) r (insert c s) := by
  rw [insert_comm] at hd₀
  have h := ih d₀ (d_lt_exsIntro _ _ _ _) p q c _ hc hd₀
  rw [insert_comm] at h
  exact .ex_m (by simp [mem_of_mem_insert_of_ne ha (by simp [qqExs, qqAnd])]) ht h

private lemma inversion_and_wk {d₀ : V} (hc : c = p ∨ c = q)
    (ih : InvertsAndBelow L r (wkRule (insert (p ^⋏ q) s) d₀))
    (hcsF : IsFormulaSet L (insert c s)) (hsub : fstIdx d₀ ⊆ insert (p ^⋏ q) s)
    (hd₀ : RankedDerivation (∅ : Theory L) r d₀) :
    RankedDerivable (∅ : Theory L) r (insert c s) := by
  apply wk_invert (Φ := insert c) (fun _ _ h ↦ insert_subset_insert_of_subset c h)
    (susbset_insert c s) hcsF hsub hd₀
  intro hmem
  exact ih d₀ (d_lt_wkRule _ _) p q c _ hc ⟨(insert_remove hmem).symm, hd₀⟩

private lemma inversion_and_shift {d₀ : V} (hc : c = p ∨ c = q)
    (ih : InvertsAndBelow L r (shiftRule (insert (p ^⋏ q) s) d₀))
    (hcsF : IsFormulaSet L (insert c s)) (hsh : insert (p ^⋏ q) s = setShift L (fstIdx d₀))
    (hd₀ : RankedDerivation (∅ : Theory L) r d₀) :
    RankedDerivable (∅ : Theory L) r (insert c s) := by
  have hΔ := hd₀.isFormulaSet
  obtain ⟨x, hx, hxe⟩ :=
    mem_setShift_iff.mp (show p ^⋏ q ∈ setShift L (fstIdx d₀) by rw [← hsh]; simp)
  have hxF := (hΔ x hx).isUFormula
  obtain ⟨r₁, r₂, rfl, hs₁, hs₂⟩ := exists_eq_and_of_shift_eq hxF hxe.symm
  obtain ⟨c', hc', rfl⟩ : ∃ c', (c' = r₁ ∨ c' = r₂) ∧ shift L c' = c := by
    rcases hc with rfl | rfl
    · exact ⟨r₁, .inl rfl, hs₁⟩
    · exact ⟨r₂, .inr rfl, hs₂⟩
  have h := (ih d₀ (d_lt_shiftRule _ _) r₁ r₂ c' _ hc' ⟨(insert_remove hx).symm, hd₀⟩).shift_m
  rw [mem_setShift_insert, setShift_bitRemove hΔ hxF, ← hxe, ← hsh] at h
  exact .wk hcsF (insert_subset_insert_of_subset (shift L c')
    (bitRemove_subset_of_subset_insert (subset_refl _))) h

private lemma inversion_and_cut {e d₁ d₂ : V} (hc : c = p ∨ c = q)
    (ih : InvertsAndBelow L r (cutRule (insert (p ^⋏ q) s) e d₁ d₂))
    (he : formulaComplexity L e < r)
    (hd₁ : RankedDerivationOf (∅ : Theory L) r d₁ (insert e (insert (p ^⋏ q) s)))
    (hd₂ : RankedDerivationOf (∅ : Theory L) r d₂ (insert (neg L e) (insert (p ^⋏ q) s))) :
    RankedDerivable (∅ : Theory L) r (insert c s) := by
  rw [insert_comm] at hd₁ hd₂
  have h₁ := ih d₁ (d₁_lt_cutRule _ _ _ _) p q c _ hc hd₁
  have h₂ := ih d₂ (d₂_lt_cutRule _ _ _ _) p q c _ hc hd₂
  rw [insert_comm] at h₁ h₂
  exact .cut he h₁ h₂

end InvertAnd

/-- The `𝚺ᴬ₁` form of the conjunction inversion: every piece of data is bounded by the
derivation it is read off. -/
private lemma inversion_and_aux (r : V) :
    ∀ d : V, ∀ p ≤ d, ∀ q ≤ d, ∀ c ≤ d, ∀ s ≤ d, (c = p ∨ c = q) →
      RankedDerivationOf (∅ : Theory L) r d (insert (p ^⋏ q) s) →
      RankedDerivable (∅ : Theory L) r (insert c s) := by
  intro d
  induction d using ISigma1.order_induction' (V := V) 𝚺 with
  | definable => definability
  | ind d ih =>
    have ih' : InvertsAndBelow L r d := by
      intro d₀ hd₀ p q c s hc h
      obtain ⟨b₁, b₂, b₃, b₄⟩ := and_bounds hc h.1
      exact ih d₀ hd₀ p b₁ q b₂ c b₃ s b₄ hc h
    rintro p - q - c - s - hc ⟨hd1, hd2⟩
    have hfs : IsFormulaSet L (insert (p ^⋏ q) s) := hd1 ▸ hd2.isFormulaSet
    have hF : (IsFormula L p ∧ IsFormula L q) ∧ IsFormulaSet L s := by simpa using hfs
    have hcsF : IsFormulaSet L (insert c s) :=
      IsFormulaSet.insert_iff.mpr ⟨by rcases hc with rfl | rfl <;> simp [hF], hF.2⟩
    rcases hd2.case.2 with (⟨Γ, x, rfl, hx, hnx⟩ | ⟨Γ, rfl, hv⟩ |
      ⟨Γ, a, b, dp, dq, rfl, hab, hdp, hdq⟩ | ⟨Γ, a, b, d₀, rfl, hab, hd₀⟩ |
      ⟨Γ, a, d₀, rfl, ha, hd₀⟩ | ⟨Γ, a, t, d₀, rfl, ha, ht, hd₀⟩ |
      ⟨Γ, d₀, rfl, hsub, hd₀⟩ | ⟨Γ, d₀, rfl, hsh, hd₀⟩ |
      ⟨Γ, e, d₁, d₂, rfl, he, hd₁, hd₂⟩ | ⟨Γ, x, rfl, -, hT⟩)
    <;> simp only [fstIdx_axL, fstIdx_verumIntro, fstIdx_andIntro, fstIdx_orIntro,
      fstIdx_allIntro, fstIdx_exsIntro, fstIdx_wkRule, fstIdx_shiftRule, fstIdx_cutRule,
      fstIdx_axm] at hd1 <;> subst hd1
    · exact inversion_and_axL hc hF.1.1 hF.1.2 hfs hcsF hx hnx
    · exact .verum hcsF (by simp [mem_of_mem_insert_of_ne hv (by simp [qqVerum, qqAnd])])
    · exact inversion_and_and hc ih' hab hdp hdq
    · exact inversion_and_or hc ih' hab hd₀
    · exact inversion_and_all hc hF.1.1 hF.1.2 ih' ha hd₀
    · exact inversion_and_exs hc ih' ha ht hd₀
    · exact inversion_and_wk hc ih' hcsF hsub hd₀
    · exact inversion_and_shift hc ih' hcsF hsh hd₀
    · exact inversion_and_cut hc ih' he hd₁ hd₂
    · exact absurd hT (not_mem_empty_Δ₁Class x)

/-- Inversion for the conjunction rule: a derivation of cut rank at most `r` of a sequent
containing `p ^⋏ q` yields, for either conjunct `c`, a derivation of cut rank at most `r` of the
sequent with `c` in place of `p ^⋏ q`.
- [Bus98, Ch. I §2.4] -/
lemma inversion_and {p q c s d : V} (hc : c = p ∨ c = q)
    (hd : RankedDerivationOf (∅ : Theory L) r d (insert (p ^⋏ q) s)) :
    RankedDerivable (∅ : Theory L) r (insert c s) := by
  obtain ⟨b₁, b₂, b₃, b₄⟩ := and_bounds hc hd.1
  exact inversion_and_aux r d _ b₁ _ b₂ _ b₃ _ b₄ hc hd

variable (L) in
/-- Disjunction inversion holds for every derivation of cut rank at most `r` coded below `d`. -/
private def InvertsOrBelow (r d : V) : Prop :=
  ∀ d₀ < d, ∀ p q s : V, RankedDerivationOf (∅ : Theory L) r d₀ (insert (p ^⋎ q) s) →
    RankedDerivable (∅ : Theory L) r (insert p (insert q s))

section InvertOr

variable {p q s : V}

private lemma inversion_or_axL {x : V} (hpF : IsFormula L p) (hqF : IsFormula L q)
    (hfs : IsFormulaSet L (insert (p ^⋎ q) s)) (htF : IsFormulaSet L (insert p (insert q s)))
    (hx : x ∈ insert (p ^⋎ q) s) (hnx : neg L x ∈ insert (p ^⋎ q) s) :
    RankedDerivable (∅ : Theory L) r (insert p (insert q s)) := by
  have hneg := neg_or hpF.isUFormula hqF.isUFormula
  rcases axL_cases (hfs x hx).isUFormula (by rw [hneg]; simp [qqAnd, qqOr]) hx hnx with
    h | ⟨h₁, h₂⟩
  · rw [hneg] at h
    exact .and_m (p := neg L p) (q := neg L q) (by simp [h])
      (.em (by simp [htF, hpF.neg]) p (by simp) (by simp))
      (.em (by simp [htF, hqF.neg]) q (by simp) (by simp))
  · exact .em htF x (by simp [h₁]) (by simp [h₂])

private lemma inversion_or_and {a b dp dq : V}
    (ih : InvertsOrBelow L r (andIntro (insert (p ^⋎ q) s) a b dp dq))
    (hab : a ^⋏ b ∈ insert (p ^⋎ q) s)
    (hdp : RankedDerivationOf (∅ : Theory L) r dp (insert a (insert (p ^⋎ q) s)))
    (hdq : RankedDerivationOf (∅ : Theory L) r dq (insert b (insert (p ^⋎ q) s))) :
    RankedDerivable (∅ : Theory L) r (insert p (insert q s)) := by
  rw [insert_comm] at hdp hdq
  have hp := ih dp (dp_lt_andIntro _ _ _ _ _) p q _ hdp
  have hq := ih dq (dq_lt_andIntro _ _ _ _ _) p q _ hdq
  rw [insert_pair_comm] at hp hq
  exact .and_m (by simp [mem_of_mem_insert_of_ne hab (by simp [qqAnd, qqOr])]) hp hq

private lemma inversion_or_or {a b d₀ : V}
    (ih : InvertsOrBelow L r (orIntro (insert (p ^⋎ q) s) a b d₀))
    (hab : a ^⋎ b ∈ insert (p ^⋎ q) s)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert a (insert b (insert (p ^⋎ q) s)))) :
    RankedDerivable (∅ : Theory L) r (insert p (insert q s)) := by
  rw [insert_comm b, insert_comm a] at hd₀
  have h := ih d₀ (d_lt_orIntro _ _ _ _) p q _ hd₀
  by_cases hab' : a ^⋎ b = p ^⋎ q
  · obtain ⟨rfl, rfl⟩ : a = p ∧ b = q := by simpa using hab'
    simpa [insert_pair_absorb] using h
  · rw [insert_pair_comm₂] at h
    exact .or_m (by simp [mem_of_mem_insert_of_ne hab hab']) h

private lemma inversion_or_all {a d₀ : V} (hpF : IsFormula L p) (hqF : IsFormula L q)
    (ih : InvertsOrBelow L r (allIntro (insert (p ^⋎ q) s) a d₀))
    (ha : ^∀ a ∈ insert (p ^⋎ q) s)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀
      (insert (free L a) (setShift L (insert (p ^⋎ q) s)))) :
    RankedDerivable (∅ : Theory L) r (insert p (insert q s)) := by
  rw [mem_setShift_insert, shift_or hpF.isUFormula hqF.isUFormula, insert_comm] at hd₀
  have h := ih d₀ (s_lt_allIntro _ _ _) (shift L p) (shift L q) _ hd₀
  rw [insert_pair_comm] at h
  exact .all_m (p := a) (by simp [mem_of_mem_insert_of_ne ha (by simp [qqAll, qqOr])])
    (by simpa using h)

private lemma inversion_or_exs {a t d₀ : V}
    (ih : InvertsOrBelow L r (exsIntro (insert (p ^⋎ q) s) a t d₀))
    (ha : ^∃ a ∈ insert (p ^⋎ q) s) (ht : IsTerm L t)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert (substs1 L t a) (insert (p ^⋎ q) s))) :
    RankedDerivable (∅ : Theory L) r (insert p (insert q s)) := by
  rw [insert_comm] at hd₀
  have h := ih d₀ (d_lt_exsIntro _ _ _ _) p q _ hd₀
  rw [insert_pair_comm] at h
  exact .ex_m (by simp [mem_of_mem_insert_of_ne ha (by simp [qqExs, qqOr])]) ht h

private lemma inversion_or_wk {d₀ : V} (ih : InvertsOrBelow L r (wkRule (insert (p ^⋎ q) s) d₀))
    (htF : IsFormulaSet L (insert p (insert q s))) (hsub : fstIdx d₀ ⊆ insert (p ^⋎ q) s)
    (hd₀ : RankedDerivation (∅ : Theory L) r d₀) :
    RankedDerivable (∅ : Theory L) r (insert p (insert q s)) := by
  apply wk_invert (Φ := fun s ↦ insert p (insert q s))
    (fun _ _ h ↦ insert_subset_insert_of_subset p (insert_subset_insert_of_subset q h))
    (subset_trans (susbset_insert q s) (susbset_insert p _)) htF hsub hd₀
  intro hmem
  exact ih d₀ (d_lt_wkRule _ _) p q _ ⟨(insert_remove hmem).symm, hd₀⟩

private lemma inversion_or_shift {d₀ : V}
    (ih : InvertsOrBelow L r (shiftRule (insert (p ^⋎ q) s) d₀))
    (htF : IsFormulaSet L (insert p (insert q s)))
    (hsh : insert (p ^⋎ q) s = setShift L (fstIdx d₀))
    (hd₀ : RankedDerivation (∅ : Theory L) r d₀) :
    RankedDerivable (∅ : Theory L) r (insert p (insert q s)) := by
  have hΔ := hd₀.isFormulaSet
  obtain ⟨x, hx, hxe⟩ :=
    mem_setShift_iff.mp (show p ^⋎ q ∈ setShift L (fstIdx d₀) by rw [← hsh]; simp)
  have hxF := (hΔ x hx).isUFormula
  obtain ⟨r₁, r₂, rfl, hs₁, hs₂⟩ := exists_eq_or_of_shift_eq hxF hxe.symm
  have h := (ih d₀ (d_lt_shiftRule _ _) r₁ r₂ _ ⟨(insert_remove hx).symm, hd₀⟩).shift_m
  rw [mem_setShift_insert, mem_setShift_insert, hs₁, hs₂, setShift_bitRemove hΔ hxF, ← hxe,
    ← hsh] at h
  exact .wk htF (insert_subset_insert_of_subset p (insert_subset_insert_of_subset q
    (bitRemove_subset_of_subset_insert (subset_refl _)))) h

private lemma inversion_or_cut {e d₁ d₂ : V}
    (ih : InvertsOrBelow L r (cutRule (insert (p ^⋎ q) s) e d₁ d₂))
    (he : formulaComplexity L e < r)
    (hd₁ : RankedDerivationOf (∅ : Theory L) r d₁ (insert e (insert (p ^⋎ q) s)))
    (hd₂ : RankedDerivationOf (∅ : Theory L) r d₂ (insert (neg L e) (insert (p ^⋎ q) s))) :
    RankedDerivable (∅ : Theory L) r (insert p (insert q s)) := by
  rw [insert_comm] at hd₁ hd₂
  have h₁ := ih d₁ (d₁_lt_cutRule _ _ _ _) p q _ hd₁
  have h₂ := ih d₂ (d₂_lt_cutRule _ _ _ _) p q _ hd₂
  rw [insert_pair_comm] at h₁ h₂
  exact .cut he h₁ h₂

end InvertOr

/-- The `𝚺ᴬ₁` form of the disjunction inversion: every piece of data is bounded by the
derivation it is read off. -/
private lemma inversion_or_aux (r : V) :
    ∀ d : V, ∀ p ≤ d, ∀ q ≤ d, ∀ s ≤ d,
      RankedDerivationOf (∅ : Theory L) r d (insert (p ^⋎ q) s) →
      RankedDerivable (∅ : Theory L) r (insert p (insert q s)) := by
  intro d
  induction d using ISigma1.order_induction' (V := V) 𝚺 with
  | definable => definability
  | ind d ih =>
    have ih' : InvertsOrBelow L r d := by
      intro d₀ hd₀ p q s h
      obtain ⟨b₁, b₂, b₃⟩ := or_bounds h.1
      exact ih d₀ hd₀ p b₁ q b₂ s b₃ h
    rintro p - q - s - ⟨hd1, hd2⟩
    have hfs : IsFormulaSet L (insert (p ^⋎ q) s) := hd1 ▸ hd2.isFormulaSet
    have hF : (IsFormula L p ∧ IsFormula L q) ∧ IsFormulaSet L s := by simpa using hfs
    have htF : IsFormulaSet L (insert p (insert q s)) := by simp [hF]
    rcases hd2.case.2 with (⟨Γ, x, rfl, hx, hnx⟩ | ⟨Γ, rfl, hv⟩ |
      ⟨Γ, a, b, dp, dq, rfl, hab, hdp, hdq⟩ | ⟨Γ, a, b, d₀, rfl, hab, hd₀⟩ |
      ⟨Γ, a, d₀, rfl, ha, hd₀⟩ | ⟨Γ, a, t, d₀, rfl, ha, ht, hd₀⟩ |
      ⟨Γ, d₀, rfl, hsub, hd₀⟩ | ⟨Γ, d₀, rfl, hsh, hd₀⟩ |
      ⟨Γ, e, d₁, d₂, rfl, he, hd₁, hd₂⟩ | ⟨Γ, x, rfl, -, hT⟩)
    <;> simp only [fstIdx_axL, fstIdx_verumIntro, fstIdx_andIntro, fstIdx_orIntro,
      fstIdx_allIntro, fstIdx_exsIntro, fstIdx_wkRule, fstIdx_shiftRule, fstIdx_cutRule,
      fstIdx_axm] at hd1 <;> subst hd1
    · exact inversion_or_axL hF.1.1 hF.1.2 hfs htF hx hnx
    · exact .verum htF (by simp [mem_of_mem_insert_of_ne hv (by simp [qqVerum, qqOr])])
    · exact inversion_or_and ih' hab hdp hdq
    · exact inversion_or_or ih' hab hd₀
    · exact inversion_or_all hF.1.1 hF.1.2 ih' ha hd₀
    · exact inversion_or_exs ih' ha ht hd₀
    · exact inversion_or_wk ih' htF hsub hd₀
    · exact inversion_or_shift ih' htF hsh hd₀
    · exact inversion_or_cut ih' he hd₁ hd₂
    · exact absurd hT (not_mem_empty_Δ₁Class x)

/-- Inversion for the disjunction rule: a derivation of cut rank at most `r` of a sequent
containing `p ^⋎ q` yields a derivation of cut rank at most `r` of the sequent with both
disjuncts in place of `p ^⋎ q`.
- [Bus98, Ch. I §2.4] -/
lemma inversion_or {p q s d : V}
    (hd : RankedDerivationOf (∅ : Theory L) r d (insert (p ^⋎ q) s)) :
    RankedDerivable (∅ : Theory L) r (insert p (insert q s)) := by
  obtain ⟨b₁, b₂, b₃⟩ := or_bounds hd.1
  exact inversion_or_aux r d _ b₁ _ b₂ _ b₃ hd

/-- The body and the rest of an end-sequent containing a universal formula are bounded by the
proof code. -/
private lemma all_bounds {d p s : V} (h : fstIdx d = insert (^∀ p) s) : p ≤ d ∧ s ≤ d := by
  have hp : ^∀ p ∈ fstIdx d := by rw [h]; simp
  exact ⟨le_of_lt <| lt_of_lt_of_le (lt_trans (by simp) (lt_of_mem hp)) (fstIdx_le_self d),
    le_of_fstIdx_eq_insert h⟩

/-! ### Universal inversion -/

/-- The terms at which the premises of a node coded by `d` are inverted, when its end-sequent is
inverted at `t`. -/
private noncomputable def allInversionBound (d t : V) : V := t + termShift L t + ^&0 + ^&d

private instance : 𝚺ᴬ₁-Function₂ (allInversionBound (L := L) : V → V → V) := by
  unfold allInversionBound
  definability

variable (L) in
/-- Universal inversion at every term below `B` holds for every derivation of cut rank at most `r`
coded below `d`. -/
private def InvertsAllBelow (r d B : V) : Prop :=
  ∀ d₀ < d, ∀ t₀ ≤ B, ∀ p₀ s₀ : V, IsTerm L t₀ →
    RankedDerivationOf (∅ : Theory L) r d₀ (insert (^∀ p₀) s₀) →
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t₀ p₀) s₀)

section InvertAll

variable {d t p s : V}

private lemma inversion_all_axL {e : V} (ht : IsTerm L t) (hpF : IsSemiformula L 1 p)
    (hfs : IsFormulaSet L (insert (^∀ p) s)) (hes : e ∈ insert (^∀ p) s)
    (hnes : neg L e ∈ insert (^∀ p) s) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) := by
  have hsF : IsFormulaSet L s := fun x hx ↦ hfs x (by simp [hx])
  have hT : IsFormulaSet L (insert (substs1 L t p) s) := by simp [hsF, hpF.substs1 ht]
  have hneg := neg_all hpF.isUFormula
  rcases axL_cases (hfs e hes).isUFormula (by rw [hneg]; simp [qqAll, qqExs]) hes hnes with
    h | ⟨h₁, h₂⟩
  · rw [hneg] at h
    have e : substs1 L t (neg L p) = neg L (substs1 L t p) :=
      substs_neg hpF (by simp [ht] : IsSemitermVec L 1 0 (?[t] : V))
    exact .ex_m (p := neg L p) (by simp [h]) ht
      (.em (by simp [hT, hpF.neg.substs1 ht]) (substs1 L t p) (by simp) (by rw [← e]; simp))
  · exact .em hT e (by simp [h₁]) (by simp [h₂])

private lemma inversion_all_verum (ht : IsTerm L t) (hpF : IsSemiformula L 1 p)
    (hsF : IsFormulaSet L s) (hv : ^⊤ ∈ insert (^∀ p) s) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) :=
  .verum (by simp [hsF, hpF.substs1 ht])
    (by simp [mem_of_mem_insert_of_ne hv (by simp [qqVerum, qqAll])])

private lemma inversion_all_and {a b dp dq B : V}
    (ih : InvertsAllBelow L r (andIntro (insert (^∀ p) s) a b dp dq) B) (htB : t ≤ B)
    (ht : IsTerm L t) (hab : a ^⋏ b ∈ insert (^∀ p) s)
    (hdp : RankedDerivationOf (∅ : Theory L) r dp (insert a (insert (^∀ p) s)))
    (hdq : RankedDerivationOf (∅ : Theory L) r dq (insert b (insert (^∀ p) s))) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) := by
  rw [insert_comm] at hdp hdq
  have hep := ih dp (dp_lt_andIntro _ _ _ _ _) t htB p _ ht hdp
  have heq := ih dq (dq_lt_andIntro _ _ _ _ _) t htB p _ ht hdq
  rw [insert_comm] at hep heq
  exact .and_m (by simp [mem_of_mem_insert_of_ne hab (by simp [qqAnd, qqAll])]) hep heq

private lemma inversion_all_or {a b d₀ B : V}
    (ih : InvertsAllBelow L r (orIntro (insert (^∀ p) s) a b d₀) B) (htB : t ≤ B)
    (ht : IsTerm L t) (hab : a ^⋎ b ∈ insert (^∀ p) s)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert a (insert b (insert (^∀ p) s)))) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) := by
  rw [insert_comm b, insert_comm a] at hd₀
  have he := ih d₀ (d_lt_orIntro _ _ _ _) t htB p _ ht hd₀
  rw [insert_comm _ a, insert_comm _ b] at he
  exact .or_m (by simp [mem_of_mem_insert_of_ne hab (by simp [qqOr, qqAll])]) he

private lemma inversion_all_exs {a u d₀ B : V}
    (ih : InvertsAllBelow L r (exsIntro (insert (^∀ p) s) a u d₀) B) (htB : t ≤ B)
    (ht : IsTerm L t) (ha : ^∃ a ∈ insert (^∀ p) s) (hu : IsTerm L u)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert (substs1 L u a) (insert (^∀ p) s))) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) := by
  rw [insert_comm] at hd₀
  have he := ih d₀ (d_lt_exsIntro _ _ _ _) t htB p _ ht hd₀
  rw [insert_comm] at he
  exact .ex_m (by simp [mem_of_mem_insert_of_ne ha (by simp [qqAll, qqExs])]) hu he

private lemma inversion_all_wk {d₀ B : V}
    (ih : InvertsAllBelow L r (wkRule (insert (^∀ p) s) d₀) B) (htB : t ≤ B) (ht : IsTerm L t)
    (hpF : IsSemiformula L 1 p) (hsF : IsFormulaSet L s)
    (hsub : fstIdx d₀ ⊆ insert (^∀ p) s) (hd₀ : RankedDerivation (∅ : Theory L) r d₀) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) := by
  have hT : IsFormulaSet L (insert (substs1 L t p) s) := by simp [hsF, hpF.substs1 ht]
  apply wk_invert (Φ := insert (substs1 L t p)) (fun _ _ h ↦ insert_subset_insert_of_subset _ h)
    (susbset_insert _ s) hT hsub hd₀
  intro hA
  exact ih d₀ (d_lt_wkRule _ _) t htB p _ ht ⟨(insert_remove hA).symm, hd₀⟩

private lemma inversion_all_all {a d₀ : V}
    (ih : InvertsAllBelow L r (allIntro (insert (^∀ p) s) a d₀)
      (allInversionBound (L := L) (allIntro (insert (^∀ p) s) a d₀) t))
    (ht : IsTerm L t) (hpF : IsSemiformula L 1 p) (hsF : IsFormulaSet L s)
    (ha : ^∀ a ∈ insert (^∀ p) s)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀
      (insert (free L a) (setShift L (insert (^∀ p) s)))) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) := by
  rw [mem_setShift_insert, shift_all hpF.isUFormula, insert_comm] at hd₀
  by_cases hap : a = p
  · rw [hap] at hd₀
    have he := ih d₀ (s_lt_allIntro _ _ _) ^&0 (by unfold allInversionBound; simp)
      (shift L p) _ (by simp) hd₀
    rw [← free, insert_insert_self] at he
    exact RankedDerivable.substs1_of_free ht hpF hsF he
  · have e₁ : substs1 L (termShift L t) (shift L p) = shift L (substs1 L t p) := by
      rw [substs1, substs1, shift_substs hpF (by simp [ht] : IsSemitermVec L 1 0 (?[t] : V))]
      simp [ht.isUTerm]
    have he := ih d₀ (s_lt_allIntro _ _ _) (termShift L t)
      (by unfold allInversionBound; exact le_trans le_add_self (le_trans le_self_add le_self_add))
      (shift L p) _ ht.termShift hd₀
    rw [e₁, insert_comm, ← mem_setShift_insert] at he
    exact .all_m (by simp [mem_of_mem_insert_of_ne ha (by simpa using hap)]) he

private lemma inversion_all_shift {d₀ : V}
    (ih : InvertsAllBelow L r (shiftRule (insert (^∀ p) s) d₀)
      (allInversionBound (L := L) (shiftRule (insert (^∀ p) s) d₀) t))
    (ht : IsTerm L t) (hpF : IsSemiformula L 1 p) (hsF : IsFormulaSet L s)
    (hsh : insert (^∀ p) s = setShift L (fstIdx d₀))
    (hd₀ : RankedDerivation (∅ : Theory L) r d₀) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) := by
  set d := shiftRule (insert (^∀ p) s) d₀
  have hT : IsFormulaSet L (insert (substs1 L t p) s) := by simp [hsF, hpF.substs1 ht]
  have hΔ := hd₀.isFormulaSet
  have hd₀d : fstIdx d₀ ≤ d := le_trans (fstIdx_le_self d₀) (le_of_lt (d_lt_shiftRule _ _))
  obtain ⟨e, he, hee⟩ :=
    mem_setShift_iff.mp (show ^∀ p ∈ setShift L (fstIdx d₀) by rw [← hsh]; simp)
  obtain ⟨p₀, rfl, rfl⟩ := exists_eq_all_of_shift_eq (hΔ _ he).isUFormula hee.symm
  have hp₀ : IsSemiformula L 1 p₀ := by simpa using hΔ _ he
  have h := RankedDerivable.shift_substs1_of_fvar (M := d) ht hp₀
    (le_of_lt <| lt_of_lt_of_le (lt_trans (by simp) (lt_of_mem he)) hd₀d)
    (fun x hx ↦ hΔ x (mem_bitRemove_iff.mp hx).2)
    (le_trans (le_of_subset fun x hx ↦ (mem_bitRemove_iff.mp hx).2) hd₀d)
    (ih d₀ (d_lt_shiftRule _ _) ^&d (by unfold allInversionBound; simp) p₀
      (bitRemove (^∀ p₀) (fstIdx d₀)) (by simp) ⟨(insert_remove he).symm, hd₀⟩)
  rw [setShift_bitRemove hΔ (hΔ _ he).isUFormula, shift_all hp₀.isUFormula, ← hsh] at h
  exact .wk hT (insert_subset_insert_of_subset _
    (bitRemove_subset_of_subset_insert (subset_refl _))) h

private lemma inversion_all_cut {e d₁ d₂ B : V}
    (ih : InvertsAllBelow L r (cutRule (insert (^∀ p) s) e d₁ d₂) B) (htB : t ≤ B)
    (ht : IsTerm L t) (he : formulaComplexity L e < r)
    (hd₁ : RankedDerivationOf (∅ : Theory L) r d₁ (insert e (insert (^∀ p) s)))
    (hd₂ : RankedDerivationOf (∅ : Theory L) r d₂ (insert (neg L e) (insert (^∀ p) s))) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) := by
  rw [insert_comm] at hd₁ hd₂
  have h₁ := ih d₁ (d₁_lt_cutRule _ _ _ _) t htB p _ ht hd₁
  have h₂ := ih d₂ (d₂_lt_cutRule _ _ _ _) t htB p _ ht hd₂
  rw [insert_comm] at h₁ h₂
  exact .cut he h₁ h₂

end InvertAll

/-- Universal inversion for an end-sequent whose universal body and rest are bounded by the
derivation code. -/
private lemma inversion_all_aux :
    ∀ d t : V, ∀ p ≤ d, ∀ s ≤ d, IsTerm L t →
      RankedDerivationOf (∅ : Theory L) r d (insert (^∀ p) s) →
      RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) := by
  intro d t
  induction d, t using bounded_all_sigma1_order_induction'' (V := V)
      (f := allInversionBound (L := L)) inferInstance with
  | definable => definability
  | ind d t ih =>
    rintro p - s - ht ⟨hd1, hd2⟩
    have ih' : InvertsAllBelow L r d (allInversionBound (L := L) d t) :=
      fun d₀ hd₀ t₀ ht₀ p₀ s₀ ht₀' h ↦
        ih d₀ hd₀ t₀ ht₀ p₀ (all_bounds h.1).1 s₀ (all_bounds h.1).2 ht₀' h
    have htB : t ≤ allInversionBound (L := L) d t :=
      le_trans le_self_add (le_trans le_self_add le_self_add)
    have hfs : IsFormulaSet L (insert (^∀ p) s) := hd1 ▸ hd2.isFormulaSet
    have hpF : IsSemiformula L 1 p := by simpa using hfs (^∀ p) (by simp)
    have hsF : IsFormulaSet L s := fun x hx ↦ hfs x (by simp [hx])
    rcases hd2.case.2 with (⟨Γ, e, rfl, hes, hnes⟩ | ⟨Γ, rfl, hv⟩ |
      ⟨Γ, a, b, dp, dq, rfl, hab, hdp, hdq⟩ | ⟨Γ, a, b, d₀, rfl, hab, hd₀⟩ |
      ⟨Γ, a, d₀, rfl, ha, hd₀⟩ | ⟨Γ, a, u, d₀, rfl, ha, hu, hd₀⟩ |
      ⟨Γ, d₀, rfl, hsub, hd₀⟩ | ⟨Γ, d₀, rfl, hsh, hd₀⟩ | ⟨Γ, e, d₁, d₂, rfl, he, hd₁, hd₂⟩ |
      ⟨Γ, e, rfl, -, he⟩)
    <;> simp only [fstIdx_axL, fstIdx_verumIntro, fstIdx_andIntro, fstIdx_orIntro,
      fstIdx_allIntro, fstIdx_exsIntro, fstIdx_wkRule, fstIdx_shiftRule, fstIdx_cutRule,
      fstIdx_axm] at hd1 <;> subst hd1
    · exact inversion_all_axL ht hpF hfs hes hnes
    · exact inversion_all_verum ht hpF hsF hv
    · exact inversion_all_and ih' htB ht hab hdp hdq
    · exact inversion_all_or ih' htB ht hab hd₀
    · exact inversion_all_all ih' ht hpF hsF ha hd₀
    · exact inversion_all_exs ih' htB ht ha hu hd₀
    · exact inversion_all_wk ih' htB ht hpF hsF hsub hd₀
    · exact inversion_all_shift ih' ht hpF hsF hsh hd₀
    · exact inversion_all_cut ih' htB ht he hd₁ hd₂
    · exact absurd he (not_mem_empty_Δ₁Class e)

/-- Inversion for the universal rule: a derivation of cut rank at most `r` of a sequent containing
`^∀ p` yields, for every term `t`, one of the sequent with the instance of `p` at `t` in place of
`^∀ p`.
- [Bus98, Ch. I §2.4] -/
lemma inversion_all {p s t d : V} (ht : IsTerm L t)
    (hd : RankedDerivationOf (∅ : Theory L) r d (insert (^∀ p) s)) :
    RankedDerivable (∅ : Theory L) r (insert (substs1 L t p) s) :=
  inversion_all_aux d t p (all_bounds hd.1).1 s (all_bounds hd.1).2 ht hd

end RankedDerivation

end Inversion

section CutEliminationTheorem

variable (L) in
/-- `p` has complexity zero or is existential. -/
private def IsZeroOrExs (p : V) : Prop := formulaComplexity L p = 0 ∨ ∃ a < p, p = ^∃ a

private lemma isZeroOrExs_shift_iff {p : V} (hp : IsUFormula L p) :
    IsZeroOrExs L (shift L p) ↔ IsZeroOrExs L p := by
  unfold IsZeroOrExs
  rw [formulaComplexity_shift hp]
  apply or_congr_right
  constructor
  · rintro ⟨a, -, ha⟩
    obtain ⟨a₀, rfl, -⟩ := exists_eq_exs_of_shift_eq hp ha
    exact ⟨a₀, by simp, rfl⟩
  · rintro ⟨a, -, rfl⟩
    have ha : IsUFormula L a := by simpa using hp
    exact ⟨shift L a, by simp [shift_exs ha], shift_exs ha⟩

/-! ### Bounds on the premises of the cut reduction -/

/-- `s` together with every code up to `d`. -/
private noncomputable def widen (d s : V) : V := s ∪ under (d + 1)

private instance : 𝚺ᴬ₁-Function₂ (widen : V → V → V) := by
  unfold widen
  definability

private lemma subset_widen (d s : V) : s ⊆ widen d s := fun _ hx ↦ mem_cup_iff.mpr (.inl hx)

private lemma insert_subset_widen {a d s : V} (ha : a ≤ d) : insert a s ⊆ widen d s := by
  intro x hx
  rcases mem_bitInsert_iff.mp hx with rfl | hx
  · exact mem_cup_iff.mpr (.inr (mem_under_iff.mpr (lt_succ_iff_le.mpr ha)))
  · exact subset_widen d s hx

private lemma insert_insert_subset_widen {a b d s : V} (ha : a ≤ d) (hb : b ≤ d) :
    insert a (insert b s) ⊆ widen d s := by
  intro x hx
  rcases mem_bitInsert_iff.mp hx with rfl | hx
  · exact mem_cup_iff.mpr (.inr (mem_under_iff.mpr (lt_succ_iff_le.mpr ha)))
  · exact insert_subset_widen hb hx

private lemma wkRule_le_wkRule {S S' e : V} (h : S ⊆ S') : wkRule S e ≤ wkRule S' e := by
  unfold wkRule
  exact add_le_add_left (pair_le_pair (le_of_subset h) le_rfl) 1

variable (L) in
/-- The cut formulas at the premises: the cut formula itself, its shift, and every code up to
`d`. -/
private noncomputable def formulaBound (d p : V) : V := p + shift L p + d

variable (L) in
/-- The contexts at the premises: contexts enlarged by codes up to `d`, their shifts so enlarged,
and the image of the context under the inverse of `freshVec (s + d)`. -/
private noncomputable def contextBound (d s : V) : V :=
  widen d s + widen d (setShift L s) + fvSubstImage (L := L) (freshVecInverse (s + d)) s

variable (L) in
/-- The partner derivations at the premises: weakenings of the partner and of its shift, and the
image `ρ ⟪w, e⟫` of the partner under the inverse `w` of `freshVec (s + d)`. -/
private noncomputable def partnerBound (ρ : V → V) (d p s e : V) : V :=
  wkRule (insert (neg L p) (widen d s)) e +
    wkRule (insert (neg L (shift L p)) (widen d (setShift L s)))
      (shiftRule (setShift L (fstIdx e)) e) +
    ρ ⟪freshVecInverse (s + d), e⟫

private lemma partnerBound_definable {ρ : V → V} (hρ : 𝚺ᴬ₁-Function₁ ρ) :
    𝚺ᴬ₁-Function₄ (partnerBound L ρ) := by
  have h₁ : 𝚺ᴬ₁-Function₄ fun d p s e : V ↦ wkRule (insert (neg L p) (widen d s)) e := by
    definability
  have h₂ : 𝚺ᴬ₁-Function₄ fun d p s e : V ↦ wkRule (insert (neg L (shift L p))
      (widen d (setShift L s))) (shiftRule (setShift L (fstIdx e)) e) := by
    definability
  have h₃ : 𝚺ᴬ₁-Function₄ fun (d _ s e : V) ↦ ρ ⟪freshVecInverse (s + d), e⟫ := by
    definability
  unfold partnerBound
  definability

variable (L) in
/-- `y` codes a derivation of cut rank at most `r` of the image under `π₁ x` of the end-sequent of
`π₂ x`, whenever `π₂ x` codes a derivation of cut rank at most `r` and `π₁ x` a vector of terms. -/
private def IsRewriting (r x y : V) : Prop :=
  RankedDerivation (∅ : Theory L) r (π₂ x) → IsSemitermVec L (len (π₁ x)) 0 (π₁ x) →
    RankedDerivationOf (∅ : Theory L) r y (fvSubstImage (L := L) (π₁ x) (fstIdx (π₂ x)))

private lemma exists_rewriting (r : V) :
    ∃ ρ : V → V, (𝚺ᴬ₁-Function₁ ρ) ∧ ∀ x, IsRewriting L r x (ρ x) := by
  apply ISigma1.exists_sigma1Function_of_forall_exists (by unfold IsRewriting; definability)
  intro x
  by_cases h : RankedDerivation (∅ : Theory L) r (π₂ x) ∧ IsSemitermVec L (len (π₁ x)) 0 (π₁ x)
  · obtain ⟨y, hy⟩ := RankedDerivable.rewrite (fun p hp ↦ absurd hp (not_mem_empty_Δ₁Class p))
      h.2 ⟨π₂ x, rfl, h.1⟩
    exact ⟨y, fun _ _ ↦ hy⟩
  · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩

/-! ### The cut reduction -/

section CutReduction

variable {r : V}

private lemma RankedDerivationOf.weaken {e S s : V} (hS : IsFormulaSet L S) (hsub : s ⊆ S)
    (he : RankedDerivationOf (∅ : Theory L) r e s) :
    RankedDerivationOf (∅ : Theory L) r (wkRule S e) S :=
  ⟨by simp, Derivation.wkRule hS hsub ⟨he.1, he.2.1⟩, by simp [he.2.2]⟩

/-- Weakening the end-sequent `insert x s` of a derivation by `a` beside `x`. -/
private lemma RankedDerivationOf.wk_insert {e x a s : V} (ha : IsFormula L a)
    (he : RankedDerivationOf (∅ : Theory L) r e (insert x s)) :
    RankedDerivationOf (∅ : Theory L) r (wkRule (insert x (insert a s)) e)
      (insert x (insert a s)) := by
  have hs := IsFormulaSet.insert_iff.mp he.isFormulaSet
  exact he.weaken (by simp [hs.1, hs.2, ha])
    (insert_subset_insert_of_subset x (susbset_insert a s))

/-- Weakening the end-sequent `insert x s` of a derivation by `a` and `b` beside `x`. -/
private lemma RankedDerivationOf.wk_insert_insert {e x a b s : V} (ha : IsFormula L a)
    (hb : IsFormula L b) (he : RankedDerivationOf (∅ : Theory L) r e (insert x s)) :
    RankedDerivationOf (∅ : Theory L) r (wkRule (insert x (insert a (insert b s))) e)
      (insert x (insert a (insert b s))) := by
  have hs := IsFormulaSet.insert_iff.mp he.isFormulaSet
  exact he.weaken (by simp [hs.1, hs.2, ha, hb]) (insert_subset_insert_of_subset x
    fun y hy ↦ susbset_insert a _ (susbset_insert b s hy))

variable (L) in
/-- The cut reduction holds for every derivation coded below `d`, with cut formula, context and
partner derivation bounded by `bp`, `bs` and `be`. -/
private def CutBelow (r d bp bs be : V) : Prop :=
  ∀ d₀ < d, ∀ q ≤ bp, ∀ s₀ ≤ bs, ∀ e₀ ≤ be, formulaComplexity L q ≤ r → IsZeroOrExs L q →
    RankedDerivation (∅ : Theory L) r d₀ → fstIdx d₀ ⊆ insert q s₀ →
    RankedDerivationOf (∅ : Theory L) r e₀ (insert (neg L q) s₀) →
    RankedDerivable (∅ : Theory L) r s₀

variable {ρ : V → V} {p s e : V}

private lemma le_formulaBound (d p : V) : p ≤ formulaBound L d p :=
  le_trans le_self_add le_self_add

private lemma le_contextBound_insert {a d : V} (ha : a ≤ d) : insert a s ≤ contextBound L d s :=
  le_trans (le_of_subset (insert_subset_widen ha)) (le_trans le_self_add le_self_add)

private lemma le_contextBound_insert_insert {a b d : V} (ha : a ≤ d) (hb : b ≤ d) :
    insert a (insert b s) ≤ contextBound L d s :=
  le_trans (le_of_subset (insert_insert_subset_widen ha hb)) (le_trans le_self_add le_self_add)

private lemma le_partnerBound_insert {a d : V} (ha : a ≤ d) :
    wkRule (insert (neg L p) (insert a s)) e ≤ partnerBound L ρ d p s e :=
  le_trans (wkRule_le_wkRule (insert_subset_insert_of_subset _ (insert_subset_widen ha)))
    (le_trans le_self_add le_self_add)

private lemma le_contextBound_insert_setShift {a d : V} (ha : a ≤ d) :
    insert a (setShift L s) ≤ contextBound L d s :=
  le_trans (le_of_subset (insert_subset_widen ha)) (le_trans le_add_self le_self_add)

private lemma le_partnerBound_shift {a d : V} (ha : a ≤ d) :
    wkRule (insert (neg L (shift L p)) (insert a (setShift L s)))
      (shiftRule (setShift L (fstIdx e)) e) ≤ partnerBound L ρ d p s e :=
  le_trans (wkRule_le_wkRule (insert_subset_insert_of_subset _ (insert_subset_widen ha)))
    (le_trans le_add_self le_self_add)

private lemma le_partnerBound_insert_insert {a b d : V} (ha : a ≤ d) (hb : b ≤ d) :
    wkRule (insert (neg L p) (insert a (insert b s))) e ≤ partnerBound L ρ d p s e :=
  le_trans (wkRule_le_wkRule
    (insert_subset_insert_of_subset _ (insert_insert_subset_widen ha hb)))
    (le_trans le_self_add le_self_add)

private lemma mem_of_mem_insert_of_isZeroOrExs {x : V} (hpg : IsZeroOrExs L p)
    (hx : x ∈ insert p s) (h₀ : formulaComplexity L x ≠ 0) (h₁ : ∀ a, x ≠ ^∃ a) : x ∈ s := by
  apply mem_of_mem_insert_of_ne hx
  rintro rfl
  rcases hpg with h | ⟨a, -, rfl⟩
  · exact h₀ h
  · exact h₁ a rfl

private lemma cut_aux_axL {Γ q : V} (hΓF : IsFormulaSet L Γ) (hsF : IsFormulaSet L s)
    (hpF : IsFormula L p) (hq : q ∈ Γ) (hnq : neg L q ∈ Γ) (hsub : Γ ⊆ insert p s)
    (he : RankedDerivationOf (∅ : Theory L) r e (insert (neg L p) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  by_cases hn : neg L p ∈ s
  · rw [insert_eq_self_of_mem hn] at he
    exact ⟨e, he⟩
  · have h₁ : q ≠ p := by
      rintro rfl
      exact hn (mem_of_mem_insert_of_ne (hsub hnq) (neg_ne_self hpF.isUFormula))
    have h₂ : neg L q ≠ p := by
      intro h
      have hqp : q = neg L p := by rw [← h, (hΓF q hq).isUFormula.neg_neg]
      exact hn (hqp ▸ mem_of_mem_insert_of_ne (hsub hq) (hqp ▸ neg_ne_self hpF.isUFormula))
    exact .em hsF _ (mem_of_mem_insert_of_ne (hsub hq) h₁) (mem_of_mem_insert_of_ne (hsub hnq) h₂)

private lemma cut_aux_verum {Γ : V} (hsF : IsFormulaSet L s) (hv : ^⊤ ∈ Γ)
    (hsub : Γ ⊆ insert p s) (he : RankedDerivationOf (∅ : Theory L) r e (insert (neg L p) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  by_cases hv' : (^⊤ : V) ∈ s
  · exact .verum hsF hv'
  · obtain rfl : (^⊤ : V) = p := (mem_bitInsert_iff.mp (hsub hv)).resolve_right hv'
    rw [neg_verum] at he
    exact RankedDerivable.of_insert_falsum ⟨e, he⟩

private lemma cut_aux_and {Γ a b da db : V}
    (ih : CutBelow L r (andIntro Γ a b da db) (formulaBound L (andIntro Γ a b da db) p)
      (contextBound L (andIntro Γ a b da db) s) (partnerBound L ρ (andIntro Γ a b da db) p s e))
    (hpc : formulaComplexity L p ≤ r) (hpg : IsZeroOrExs L p) (hΓF : IsFormulaSet L Γ)
    (hab : a ^⋏ b ∈ Γ) (hda : RankedDerivationOf (∅ : Theory L) r da (insert a Γ))
    (hdb : RankedDerivationOf (∅ : Theory L) r db (insert b Γ)) (hsub : Γ ⊆ insert p s)
    (he : RankedDerivationOf (∅ : Theory L) r e (insert (neg L p) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  have habF : IsFormula L a ∧ IsFormula L b := by simpa using hΓF _ hab
  have hab' : a ^⋏ b ∈ s := mem_of_mem_insert_of_isZeroOrExs hpg (hsub hab)
    (by simp [habF.1.isUFormula, habF.2.isUFormula]) (by simp [qqAnd, qqExs])
  have ha : a ≤ andIntro Γ a b da db :=
    le_of_mem_fstIdx_of_lt (by rw [hda.1]; simp) (dp_lt_andIntro _ _ _ _ _)
  have hb : b ≤ andIntro Γ a b da db :=
    le_of_mem_fstIdx_of_lt (by rw [hdb.1]; simp) (dq_lt_andIntro _ _ _ _ _)
  exact .and_m hab'
    (ih da (dp_lt_andIntro _ _ _ _ _) p (le_formulaBound _ p) _ (le_contextBound_insert ha) _
      (le_partnerBound_insert ha) hpc hpg hda.2
      (by rw [hda.1]; exact insert_subset_insert_insert hsub)
      (RankedDerivationOf.wk_insert habF.1 he))
    (ih db (dq_lt_andIntro _ _ _ _ _) p (le_formulaBound _ p) _ (le_contextBound_insert hb) _
      (le_partnerBound_insert hb) hpc hpg hdb.2
      (by rw [hdb.1]; exact insert_subset_insert_insert hsub)
      (RankedDerivationOf.wk_insert habF.2 he))


private lemma cut_aux_or {Γ a b d₀ : V}
    (ih : CutBelow L r (orIntro Γ a b d₀) (formulaBound L (orIntro Γ a b d₀) p)
      (contextBound L (orIntro Γ a b d₀) s) (partnerBound L ρ (orIntro Γ a b d₀) p s e))
    (hpc : formulaComplexity L p ≤ r) (hpg : IsZeroOrExs L p) (hΓF : IsFormulaSet L Γ)
    (hab : a ^⋎ b ∈ Γ) (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert a (insert b Γ)))
    (hsub : Γ ⊆ insert p s) (he : RankedDerivationOf (∅ : Theory L) r e (insert (neg L p) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  have habF : IsFormula L a ∧ IsFormula L b := by simpa using hΓF _ hab
  have hab' : a ^⋎ b ∈ s := mem_of_mem_insert_of_isZeroOrExs hpg (hsub hab)
    (by simp [habF.1.isUFormula, habF.2.isUFormula]) (by simp [qqOr, qqExs])
  have ha : a ≤ orIntro Γ a b d₀ :=
    le_of_mem_fstIdx_of_lt (by rw [hd₀.1]; simp) (d_lt_orIntro _ _ _ _)
  have hb : b ≤ orIntro Γ a b d₀ :=
    le_of_mem_fstIdx_of_lt (by rw [hd₀.1]; simp) (d_lt_orIntro _ _ _ _)
  exact .or_m hab' <| ih d₀ (d_lt_orIntro _ _ _ _) p (le_formulaBound _ p) _
    (le_contextBound_insert_insert ha hb) _ (le_partnerBound_insert_insert ha hb) hpc hpg hd₀.2
    (by rw [hd₀.1]; exact insert_subset_insert_insert (insert_subset_insert_insert hsub))
    (RankedDerivationOf.wk_insert_insert habF.1 habF.2 he)

private lemma cut_aux_all {Γ a d₀ : V}
    (ih : CutBelow L r (allIntro Γ a d₀) (formulaBound L (allIntro Γ a d₀) p)
      (contextBound L (allIntro Γ a d₀) s) (partnerBound L ρ (allIntro Γ a d₀) p s e))
    (hpc : formulaComplexity L p ≤ r) (hpg : IsZeroOrExs L p) (hpF : IsFormula L p)
    (hΓF : IsFormulaSet L Γ) (ha : ^∀ a ∈ Γ)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert (free L a) (setShift L Γ)))
    (hsub : Γ ⊆ insert p s) (he : RankedDerivationOf (∅ : Theory L) r e (insert (neg L p) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  have haF : IsSemiformula L 1 a := by simpa using hΓF _ ha
  have ha' : ^∀ a ∈ s := mem_of_mem_insert_of_isZeroOrExs hpg (hsub ha)
    (by simp [haF.isUFormula]) (by simp [qqAll, qqExs])
  have hfree : IsFormula L (free L a) := (IsFormulaSet.insert_iff.mp hd₀.isFormulaSet).1
  have hfa : free L a ≤ allIntro Γ a d₀ :=
    le_of_mem_fstIdx_of_lt (by rw [hd₀.1]; simp) (s_lt_allIntro _ _ _)
  have hsh : RankedDerivationOf (∅ : Theory L) r (shiftRule (setShift L (fstIdx e)) e)
      (insert (neg L (shift L p)) (setShift L s)) :=
    ⟨by rw [fstIdx_shiftRule, he.1, mem_setShift_insert, shift_neg hpF],
      Derivation.shiftRule ⟨rfl, he.2.1⟩, by simp [he.2.2]⟩
  exact .all_m ha' <| ih d₀ (s_lt_allIntro _ _ _) (shift L p) (le_trans le_add_self le_self_add) _
    (le_contextBound_insert_setShift hfa) _ (le_partnerBound_shift hfa)
    (by rwa [formulaComplexity_shift hpF.isUFormula])
    ((isZeroOrExs_shift_iff hpF.isUFormula).mpr hpg) hd₀.2
    (by
      rw [hd₀.1]
      apply insert_subset_insert_insert
      rw [← mem_setShift_insert]
      exact setShift_subset_setShift hsub)
    (RankedDerivationOf.wk_insert hfree hsh)

private lemma cut_aux_exs {Γ a t d₀ : V}
    (ih : CutBelow L r (exsIntro Γ a t d₀) (formulaBound L (exsIntro Γ a t d₀) p)
      (contextBound L (exsIntro Γ a t d₀) s) (partnerBound L ρ (exsIntro Γ a t d₀) p s e))
    (hpc : formulaComplexity L p ≤ r) (hpg : IsZeroOrExs L p) (hΓF : IsFormulaSet L Γ)
    (ha : ^∃ a ∈ Γ) (ht : IsTerm L t)
    (hd₀ : RankedDerivationOf (∅ : Theory L) r d₀ (insert (substs1 L t a) Γ))
    (hsub : Γ ⊆ insert p s) (he : RankedDerivationOf (∅ : Theory L) r e (insert (neg L p) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  have haF : IsSemiformula L 1 a := by simpa using hΓF _ ha
  have hx : substs1 L t a ≤ exsIntro Γ a t d₀ :=
    le_of_mem_fstIdx_of_lt (by rw [hd₀.1]; simp) (d_lt_exsIntro _ _ _ _)
  have h₁ := ih d₀ (d_lt_exsIntro _ _ _ _) p (le_formulaBound _ p) _ (le_contextBound_insert hx) _
    (le_partnerBound_insert hx) hpc hpg hd₀.2
    (by rw [hd₀.1]; exact insert_subset_insert_insert hsub)
    (RankedDerivationOf.wk_insert (haF.substs1 ht) he)
  by_cases hap : ^∃ a = p
  · subst hap
    rw [neg_ex haF.isUFormula] at he
    rw [formulaComplexity_ex haF.isUFormula] at hpc
    have h₂ := RankedDerivation.inversion_all ht he
    rw [show substs1 L t (neg L a) = neg L (substs1 L t a) from
      substs_neg haF (by simp [ht] : IsSemitermVec L 1 0 (?[t] : V))] at h₂
    exact .cut (by rw [fomulaComplexity_substs1 haF ht]; exact lt_of_lt_of_le (by simp) hpc) h₁ h₂
  · exact .ex_m (mem_of_mem_insert_of_ne (hsub ha) hap) ht h₁

private lemma cut_aux_shift {d₀ : V} (hρ : ∀ x, IsRewriting L r x (ρ x))
    (ih : CutBelow L r (shiftRule (setShift L (fstIdx d₀)) d₀)
      (formulaBound L (shiftRule (setShift L (fstIdx d₀)) d₀) p)
      (contextBound L (shiftRule (setShift L (fstIdx d₀)) d₀) s)
      (partnerBound L ρ (shiftRule (setShift L (fstIdx d₀)) d₀) p s e))
    (hpc : formulaComplexity L p ≤ r) (hpg : IsZeroOrExs L p) (hsF : IsFormulaSet L s)
    (hd₀ : RankedDerivation (∅ : Theory L) r d₀) (hsub : setShift L (fstIdx d₀) ⊆ insert p s)
    (he : RankedDerivationOf (∅ : Theory L) r e (insert (neg L p) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  set d := shiftRule (setShift L (fstIdx d₀)) d₀
  by_cases hp' : p ∈ setShift L (fstIdx d₀)
  · obtain ⟨p₀, hp₀, rfl⟩ := mem_setShift_iff.mp hp'
    have hΔ := hd₀.isFormulaSet
    have hp₀F : IsFormula L p₀ := hΔ p₀ hp₀
    obtain ⟨hw, hvw, hwv⟩ := freshVecInverse_spec (L := L) (s + d)
    have hΔN : fstIdx d₀ ≤ s + d :=
      le_trans (le_trans (fstIdx_le_self d₀) (le_of_lt (d_lt_shiftRule _ _))) le_add_self
    have hback : ∀ q, IsFormula L q → q ≤ s + d →
        fvSubst L (freshVecInverse (s + d)) (shift L q) = q := by
      intro q hq hqN
      rw [← fvSubst_eq_shift (by simp) (fun x hx ↦ nth_freshVec_of_lt hx) hq hqN]
      exact fvSubst_fvSubst_eq_self (isSemitermVec_freshVec (s + d)) hvw hq hqN
    have he' := hρ ⟪freshVecInverse (s + d), e⟫ (by simpa using he.2) (by simpa using hw)
    rw [pi₁_pair, pi₂_pair] at he'
    rw [he.1, fvSubstImage_insert, fvSubst_neg hw hp₀F.shift,
      hback _ hp₀F (le_trans (le_of_lt (lt_of_mem hp₀)) hΔN)] at he'
    have h₂ : fstIdx d₀ ⊆ insert p₀ (fvSubstImage (L := L) (freshVecInverse (s + d)) s) := by
      intro x hx
      have hxN : x ≤ s + d := le_trans (le_of_lt (lt_of_mem hx)) hΔN
      rcases mem_bitInsert_iff.mp (hsub (shift_mem_setShift hx)) with h | h
      · rw [shift_inj (hΔ x hx).isUFormula hp₀F.isUFormula h]
        simp
      · exact mem_bitInsert_iff.mpr <| Or.inr <|
          mem_fvSubstImage_iff.mpr ⟨_, h, (hback x (hΔ x hx) hxN).symm⟩
    have h := ih d₀ (d_lt_shiftRule _ _) p₀
      (le_trans (le_of_mem_fstIdx_of_lt hp₀ (d_lt_shiftRule _ _)) le_add_self) _
      le_add_self _ le_add_self
      (by rwa [formulaComplexity_shift hp₀F.isUFormula] at hpc)
      ((isZeroOrExs_shift_iff hp₀F.isUFormula).mp hpg) hd₀ h₂ he'
    have h₃ := RankedDerivable.rewrite (fun q hq ↦ absurd hq (not_mem_empty_Δ₁Class q))
      (isSemitermVec_freshVec (s + d)) h
    rwa [fvSubstImage_fvSubstImage_eq_self hw hwv hsF le_self_add] at h₃
  · exact .wk hsF (fun x hx ↦ mem_of_mem_insert_of_ne (hsub hx) (by rintro rfl; exact hp' hx))
      (.shift_m ⟨d₀, rfl, hd₀⟩)

private lemma cut_aux_cut {Γ q d₁ d₂ : V}
    (ih : CutBelow L r (cutRule Γ q d₁ d₂) (formulaBound L (cutRule Γ q d₁ d₂) p)
      (contextBound L (cutRule Γ q d₁ d₂) s) (partnerBound L ρ (cutRule Γ q d₁ d₂) p s e))
    (hpc : formulaComplexity L p ≤ r) (hpg : IsZeroOrExs L p) (hq : formulaComplexity L q < r)
    (hd₁ : RankedDerivationOf (∅ : Theory L) r d₁ (insert q Γ))
    (hd₂ : RankedDerivationOf (∅ : Theory L) r d₂ (insert (neg L q) Γ)) (hsub : Γ ⊆ insert p s)
    (he : RankedDerivationOf (∅ : Theory L) r e (insert (neg L p) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  have hqF : IsFormula L q := (IsFormulaSet.insert_iff.mp hd₁.isFormulaSet).1
  have hq₁ : q ≤ cutRule Γ q d₁ d₂ :=
    le_of_mem_fstIdx_of_lt (by rw [hd₁.1]; simp) (d₁_lt_cutRule _ _ _ _)
  have hq₂ : neg L q ≤ cutRule Γ q d₁ d₂ :=
    le_of_mem_fstIdx_of_lt (by rw [hd₂.1]; simp) (d₂_lt_cutRule _ _ _ _)
  exact .cut hq
    (ih d₁ (d₁_lt_cutRule _ _ _ _) p (le_formulaBound _ p) _ (le_contextBound_insert hq₁) _
      (le_partnerBound_insert hq₁) hpc hpg hd₁.2
      (by rw [hd₁.1]; exact insert_subset_insert_insert hsub) (RankedDerivationOf.wk_insert hqF he))
    (ih d₂ (d₂_lt_cutRule _ _ _ _) p (le_formulaBound _ p) _ (le_contextBound_insert hq₂) _
      (le_partnerBound_insert hq₂) hpc hpg hd₂.2
      (by rw [hd₂.1]; exact insert_subset_insert_insert hsub)
      (RankedDerivationOf.wk_insert hqF.neg he))

end CutReduction

/-- A cut on a formula `p` of complexity at most `r` that has complexity zero or is existential,
where the end-sequent of a derivation of cut rank at most `r` is covered by `p` beside the context,
is replaced by a derivation of cut rank at most `r`. -/
private lemma cut_aux (r : V) :
    ∀ d p s e : V, formulaComplexity L p ≤ r → IsZeroOrExs L p →
      RankedDerivation (∅ : Theory L) r d → fstIdx d ⊆ insert p s →
      RankedDerivationOf (∅ : Theory L) r e (insert (neg L p) s) →
      RankedDerivable (∅ : Theory L) r s := by
  obtain ⟨ρ, hρ, hρR⟩ := exists_rewriting (L := L) r
  have hfy : 𝚺ᴬ₁-Function₄ fun d p (_ _ : V) ↦ formulaBound L d p := by
    unfold formulaBound
    definability
  have hfz : 𝚺ᴬ₁-Function₄ fun d (_ : V) s (_ : V) ↦ contextBound L d s := by
    unfold contextBound
    definability
  intro d p s e
  induction d, p, s, e using bounded_all_sigma1_order_induction₃' (V := V) hfy hfz
      (partnerBound_definable (L := L) hρ) with
  | definable => unfold IsZeroOrExs; definability
  | ind d p s e ih =>
    intro hpc hpg hd hsub he
    have ih' : CutBelow L r d (formulaBound L d p) (contextBound L d s)
        (partnerBound L ρ d p s e) := ih
    have hsF : IsFormulaSet L s := (IsFormulaSet.insert_iff.mp he.isFormulaSet).2
    have hpF : IsFormula L p := (IsFormulaSet.insert_iff.mp he.isFormulaSet).1.elim_neg
    have hΓF := hd.isFormulaSet
    rcases hd.case.2 with (⟨Γ, q, rfl, hq, hnq⟩ | ⟨Γ, rfl, hv⟩ |
      ⟨Γ, a, b, da, db, rfl, hab, hda, hdb⟩ | ⟨Γ, a, b, d₀, rfl, hab, hd₀⟩ |
      ⟨Γ, a, d₀, rfl, ha, hd₀⟩ | ⟨Γ, a, t, d₀, rfl, ha, ht, hd₀⟩ |
      ⟨Γ, d₀, rfl, hΓ, hd₀⟩ | ⟨Γ, d₀, rfl, rfl, hd₀⟩ | ⟨Γ, q, d₁, d₂, rfl, hq, hd₁, hd₂⟩ |
      ⟨Γ, q, rfl, -, hT⟩)
    · rw [fstIdx_axL] at hsub hΓF
      exact cut_aux_axL hΓF hsF hpF hq hnq hsub he
    · rw [fstIdx_verumIntro] at hsub
      exact cut_aux_verum hsF hv hsub he
    · rw [fstIdx_andIntro] at hsub hΓF
      exact cut_aux_and ih' hpc hpg hΓF hab hda hdb hsub he
    · rw [fstIdx_orIntro] at hsub hΓF
      exact cut_aux_or ih' hpc hpg hΓF hab hd₀ hsub he
    · rw [fstIdx_allIntro] at hsub hΓF
      exact cut_aux_all ih' hpc hpg hpF hΓF ha hd₀ hsub he
    · rw [fstIdx_exsIntro] at hsub hΓF
      exact cut_aux_exs ih' hpc hpg hΓF ha ht hd₀ hsub he
    · rw [fstIdx_wkRule] at hsub
      exact ih' d₀ (d_lt_wkRule _ _) p (le_formulaBound _ p) s
        (le_trans (le_of_subset (subset_widen _ s)) (le_trans le_self_add le_self_add)) e
        (le_trans (le_of_lt (d_lt_wkRule _ _)) (le_trans le_self_add le_self_add)) hpc hpg hd₀
        (fun x hx ↦ hsub (hΓ hx)) he
    · rw [fstIdx_shiftRule] at hsub
      exact cut_aux_shift hρR ih' hpc hpg hsF hd₀ hsub he
    · rw [fstIdx_cutRule] at hsub
      exact cut_aux_cut ih' hpc hpg hq hd₁ hd₂ hsub he
    · exact absurd hT (not_mem_empty_Δ₁Class q)

/-! ### Lowering the cut rank -/

variable {r : V}

/-- A cut on a conjunction of complexity at most `r` between derivations of cut rank at most `r`
becomes two cuts on its conjuncts. -/
private lemma cut_and {q q' s : V} (hc : formulaComplexity L (q ^⋏ q') ≤ r)
    (h₁ : RankedDerivable (∅ : Theory L) r (insert (q ^⋏ q') s))
    (h₂ : RankedDerivable (∅ : Theory L) r (insert (neg L (q ^⋏ q')) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  have hqF : IsFormula L q ∧ IsFormula L q' := by
    simpa using (IsFormulaSet.insert_iff.mp h₁.isFormulaSet).1
  rw [neg_and hqF.1.isUFormula hqF.2.isUFormula] at h₂
  rw [formulaComplexity_and hqF.1.isUFormula hqF.2.isUFormula] at hc
  obtain ⟨d₁, hd₁⟩ := h₁
  obtain ⟨d₂, hd₂⟩ := h₂
  obtain ⟨e₂, he₂⟩ := RankedDerivation.inversion_and (Or.inr rfl) hd₁
  have h₃ : RankedDerivable (∅ : Theory L) r (insert (neg L q) s) :=
    .cut (lt_of_lt_of_le (lt_max_succ_right _ _) hc) ⟨_, RankedDerivationOf.wk_insert hqF.1.neg he₂⟩
      (by rw [insert_comm]; exact RankedDerivation.inversion_or hd₂)
  exact .cut (lt_of_lt_of_le (lt_max_succ_left _ _) hc)
    (RankedDerivation.inversion_and (Or.inl rfl) hd₁) h₃

private lemma cut_of_isZeroOrExs {p s : V} (hp : formulaComplexity L p ≤ r) (hpg : IsZeroOrExs L p)
    (h₁ : RankedDerivable (∅ : Theory L) r (insert p s))
    (h₂ : RankedDerivable (∅ : Theory L) r (insert (neg L p) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  obtain ⟨d₁, hd₁⟩ := h₁
  obtain ⟨d₂, hd₂⟩ := h₂
  exact cut_aux r d₁ p s d₂ hp hpg hd₁.2 (by rw [hd₁.1]) hd₂

/-- A cut on a formula of complexity at most `r` between derivations of cut rank at most `r` over
the empty theory is replaced by a derivation of cut rank at most `r`.
- [Bus98, Lemma 2.4.2.1] -/
lemma RankedDerivable.cut_of_le {p s : V} (hp : formulaComplexity L p ≤ r)
    (h₁ : RankedDerivable (∅ : Theory L) r (insert p s))
    (h₂ : RankedDerivable (∅ : Theory L) r (insert (neg L p) s)) :
    RankedDerivable (∅ : Theory L) r s := by
  have hpF : IsUFormula L p := (IsFormulaSet.insert_iff.mp h₁.isFormulaSet).1.isUFormula
  rcases hpF.case with (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl |
    ⟨q, q', hq, hq', rfl⟩ | ⟨q, q', hq, hq', rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact cut_of_isZeroOrExs hp (.inl (by simp [hR, hv])) h₁ h₂
  · exact cut_of_isZeroOrExs hp (.inl (by simp [hR, hv])) h₁ h₂
  · exact cut_of_isZeroOrExs hp (.inl (by simp)) h₁ h₂
  · exact cut_of_isZeroOrExs hp (.inl (by simp)) h₁ h₂
  · exact cut_and hp h₁ h₂
  · rw [neg_or hq hq'] at h₂
    apply cut_and (by simpa [hq, hq', hq.neg, hq'.neg] using hp) h₂
    rw [neg_and hq.neg hq'.neg, hq.neg_neg, hq'.neg_neg]
    exact h₁
  · rw [neg_all hq] at h₂
    exact cut_of_isZeroOrExs (by simpa [hq, hq.neg] using hp) (.inr ⟨neg L q, by simp, rfl⟩) h₂
      (by rwa [neg_ex hq.neg, hq.neg_neg])
  · exact cut_of_isZeroOrExs hp (.inr ⟨q, by simp, rfl⟩) h₁ h₂

/-- A derivation of cut rank at most `r + 1` over the empty theory has a counterpart of cut rank
at most `r` with the same end-sequent.
- [Bus98, Lemma 2.4.2.2] -/
lemma RankedDerivable.of_succ {s : V} (h : RankedDerivable (∅ : Theory L) (r + 1) s) :
    RankedDerivable (∅ : Theory L) r s := by
  obtain ⟨d, rfl, hd, hr⟩ := h
  revert hr
  induction hd using Derivation.induction1' 𝚺 with
  | definable => definability
  | hAxL s hs p hp hn =>
    intro _
    simpa using RankedDerivable.em hs p hp hn
  | hVerumIntro s hs hv =>
    intro _
    simpa using RankedDerivable.verum hs hv
  | hAnd s _ p q dp dq hpq hdp hdq ihp ihq =>
    intro hr
    rw [cutRank_andIntro, max_le_iff] at hr
    simpa using RankedDerivable.and_m hpq (hdp.1 ▸ ihp hr.1) (hdq.1 ▸ ihq hr.2)
  | hOr s _ p q d hpq hd ih =>
    intro hr
    simpa using RankedDerivable.or_m hpq (hd.1 ▸ ih (by simpa using hr))
  | hAll s _ p d hp hd ih =>
    intro hr
    simpa using RankedDerivable.all_m hp (hd.1 ▸ ih (by simpa using hr))
  | hExs s _ p t d hp ht hd ih =>
    intro hr
    simpa using RankedDerivable.ex_m hp ht (hd.1 ▸ ih (by simpa using hr))
  | hWk s hs d hsd _ ih =>
    intro hr
    simpa using RankedDerivable.wk hs hsd (ih (by simpa using hr))
  | hShift _ _ d h _ ih =>
    subst h
    intro hr
    simpa using (ih (by simpa using hr)).shift_m
  | hCut s _ p d₁ d₂ hd₁ hd₂ ih₁ ih₂ =>
    intro hr
    simp only [cutRank_cutRule, max_le_iff] at hr
    simpa using RankedDerivable.cut_of_le (le_of_add_le_add_right hr.2) (hd₁.1 ▸ ih₁ hr.1.1)
      (hd₂.1 ▸ ih₂ hr.1.2)
  | hRoot s _ p _ hT =>
    exact absurd hT (not_mem_empty_Δ₁Class p)

/-- Cut elimination: every sequent derivable over the empty theory is cut-free derivable.
- [Bus98, Theorem 2.4.2]
- [AB05, Theorem 152] -/
theorem Derivable.cutFree {s : V} (h : Derivable (∅ : Theory L) s) :
    CutFreeDerivable (∅ : Theory L) s := by
  obtain ⟨d, rfl, hd⟩ := h
  have key : ∀ j ≤ cutRank L d, RankedDerivable (∅ : Theory L) (cutRank L d - j) (fstIdx d) := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => exact fun _ ↦ ⟨d, rfl, hd, by simp⟩
    case succ j ih =>
      intro hj
      apply RankedDerivable.of_succ
      rw [← sub_sub, sub_add_self_of_le (le_tsub_of_add_le_left hj)]
      exact ih (le_trans le_self_add hj)
  exact RankedDerivable.iff_cutFreeDerivable.mp (by simpa using key _ le_rfl)

/-- The cut rule is admissible in the cut-free calculus over the empty theory.
- [Bus98, Lemma 2.4.2.1] -/
lemma CutFreeDerivable.cut {p s : V} (h₁ : CutFreeDerivable (∅ : Theory L) (insert p s))
    (h₂ : CutFreeDerivable (∅ : Theory L) (insert (neg L p) s)) :
    CutFreeDerivable (∅ : Theory L) s :=
  Derivable.cutFree (.cut p h₁.toDerivable h₂.toDerivable)

end CutEliminationTheorem

section Subformulas

namespace Subformula

/-- Blueprint of the primitive recursion computing, for a formula code, the coded set of all
its subformula codes. -/
noncomputable def blueprint (L : Language) [L.Encodable] [L.LORDefinable] :
    UformulaRec1.Blueprint where
  rel := .mkSigma
    “y param k R v. ∃ z, !qqRelDef z k R v ∧ !insertDef y z 0”
  nrel := .mkSigma
    “y param k R v. ∃ z, !qqNRelDef z k R v ∧ !insertDef y z 0”
  verum := .mkSigma
    “y param. ∃ z, !qqVerumDef z ∧ !insertDef y z 0”
  falsum := .mkSigma
    “y param. ∃ z, !qqFalsumDef z ∧ !insertDef y z 0”
  and := .mkSigma
    “y param p₁ p₂ y₁ y₂. ∃ z, !qqAndDef z p₁ p₂ ∧ ∃ u, !unionDef u y₁ y₂ ∧ !insertDef y z u”
  or := .mkSigma
    “y param p₁ p₂ y₁ y₂. ∃ z, !qqOrDef z p₁ p₂ ∧ ∃ u, !unionDef u y₁ y₂ ∧ !insertDef y z u”
  all := .mkSigma
    “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ ∃ z, !qqAllDef z p₁ ∧ !insertDef y z y₁”
  exs := .mkSigma
    “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ ∃ z, !qqExsDef z p₁ ∧ !insertDef y z y₁”

/-- Construction realizing `blueprint`: the immediate subformulas of a compound code are
inserted into the union of the subformula sets already computed for its parts; the parameter
is unused. -/
noncomputable def construction (L : Language) [L.Encodable] [L.LORDefinable] :
    UformulaRec1.Construction V (blueprint L) where
  rel _ := fun k R v ↦ insert (^rel k R v) (∅ : V)
  nrel _ := fun k R v ↦ insert (^nrel k R v) (∅ : V)
  verum _ := insert (^⊤ : V) ∅
  falsum _ := insert (^⊥ : V) ∅
  and _ := fun p₁ p₂ y₁ y₂ ↦ insert (p₁ ^⋏ p₂) (y₁ ∪ y₂)
  or _ := fun p₁ p₂ y₁ y₂ ↦ insert (p₁ ^⋎ p₂) (y₁ ∪ y₂)
  all _ := fun p₁ ys ↦ insert (^∀ p₁) ys.[0]
  exs _ := fun p₁ ys ↦ insert (^∃ p₁) ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  nrel_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  verum_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  falsum_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end Subformula

open Subformula

variable (L)

/-- The coded set of all subformula codes of the formula code `p`, including `p` itself:
codes of relation and negated-relation atoms are singletons, and the codes of a compound
formula's immediate parts are inserted into the union of their own subformula sets.

- [HP98, §V.3(g)]
-/
noncomputable def subformulas (p : V) : V := (Subformula.construction L).result L 0 p

/-- The Σ₁ graph of `subformulas`. -/
noncomputable def subformulasGraph : 𝚺ᴬ₁.Semisentence 2 :=
  ((Subformula.blueprint L).result L).rew (Rew.subst ![#0, ‘0’, #1])

variable {L}

section

variable {Γ : SigmaPiDelta} {m : ℕ}

instance subformulas.defined : 𝚺ᴬ₁-Function₁ subformulas (V := V) L via subformulasGraph L :=
  .mk fun v ↦ by
    simpa [subformulasGraph, subformulas, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using!
      (Subformula.construction L).result_defined.defined ![v 0, 0, v 1]

instance subformulas.definable : 𝚺ᴬ₁-Function₁ subformulas (V := V) L :=
  subformulas.defined.to_definable

instance subformulas.definable' : Γᴬ_[m + 1]-Function₁ subformulas (V := V) L :=
  subformulas.definable.of_sigmaOne

end

@[simp]
lemma subformulas_rel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    subformulas L (^rel k R v) = insert (^rel k R v) ∅ := by
  simp [subformulas, hR, hv, Subformula.construction]

@[simp]
lemma subformulas_nrel {k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    subformulas L (^nrel k R v) = insert (^nrel k R v) ∅ := by
  simp [subformulas, hR, hv, Subformula.construction]

@[simp]
lemma subformulas_verum : subformulas L (^⊤ : V) = insert (^⊤ : V) ∅ := by
  simp [subformulas, Subformula.construction]

@[simp]
lemma subformulas_falsum : subformulas L (^⊥ : V) = insert (^⊥ : V) ∅ := by
  simp [subformulas, Subformula.construction]

@[simp]
lemma subformulas_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    subformulas L (p ^⋏ q) = insert (p ^⋏ q) (subformulas L p ∪ subformulas L q) := by
  simp [subformulas, hp, hq, Subformula.construction]

@[simp]
lemma subformulas_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    subformulas L (p ^⋎ q) = insert (p ^⋎ q) (subformulas L p ∪ subformulas L q) := by
  simp [subformulas, hp, hq, Subformula.construction]

@[simp]
lemma subformulas_all {p : V} (hp : IsUFormula L p) :
    subformulas L (^∀ p) = insert (^∀ p) (subformulas L p) := by
  simp [subformulas, hp, Subformula.construction]

@[simp]
lemma subformulas_exs {p : V} (hp : IsUFormula L p) :
    subformulas L (^∃ p) = insert (^∃ p) (subformulas L p) := by
  simp [subformulas, hp, Subformula.construction]

/-- Every formula code is a subformula of itself.

- [HP98, §V.3(g)]
-/
lemma mem_subformulas_self {p : V} (hp : IsUFormula L p) : p ∈ subformulas L p := by
  induction hp using IsUFormula.ISigma1.sigma1_succ_induction' with
  | definable => definability
  | rel k R v hR hv => simp [hR, hv]
  | nrel k R v hR hv => simp [hR, hv]
  | verum => simp
  | falsum => simp
  | and p q hp hq _ _ => simp [hp, hq]
  | or p q hp hq _ _ => simp [hp, hq]
  | all p hp _ => simp [hp]
  | exs p hp _ => simp [hp]

variable (L) in
/-- `r` is an immediate subformula of `p`. -/
def IsImmediateSub (r p : V) : Prop :=
  IsUFormula L r ∧ ((∃ s, IsUFormula L s ∧
    (p = r ^⋏ s ∨ p = s ^⋏ r ∨ p = r ^⋎ s ∨ p = s ^⋎ r)) ∨ p = ^∀ r ∨ p = ^∃ r)

namespace IsImmediateSub

variable {r p : V}

lemma isUFormula (h : IsImmediateSub L r p) : IsUFormula L p := by
  rcases h with ⟨hr, ⟨s, hs, rfl | rfl | rfl | rfl⟩ | rfl | rfl⟩ <;> simp [*]

lemma lt (h : IsImmediateSub L r p) : r < p := by
  rcases h with ⟨hr, ⟨s, hs, rfl | rfl | rfl | rfl⟩ | rfl | rfl⟩ <;> simp

lemma subformulas_subset (h : IsImmediateSub L r p) : subformulas L r ⊆ subformulas L p := by
  rcases h with ⟨hr, ⟨s, hs, rfl | rfl | rfl | rfl⟩ | rfl | rfl⟩
  · rw [subformulas_and hr hs]
    exact subset_trans (union_succ_union_left _ _) (susbset_insert _ _)
  · rw [subformulas_and hs hr]
    exact subset_trans (union_succ_union_right _ _) (susbset_insert _ _)
  · rw [subformulas_or hr hs]
    exact subset_trans (union_succ_union_left _ _) (susbset_insert _ _)
  · rw [subformulas_or hs hr]
    exact subset_trans (union_succ_union_right _ _) (susbset_insert _ _)
  · rw [subformulas_all hr]
    exact susbset_insert _ _
  · rw [subformulas_exs hr]
    exact susbset_insert _ _

end IsImmediateSub

/-- Induction on the subformula relation: a property of pairs `(p, q)` with `q` a subformula of
`p` holds if it holds reflexively and is passed from an immediate subformula to the formula. -/
@[elab_as_elim]
lemma subformulas_induction {motive : (p q : V) → IsUFormula L p → q ∈ subformulas L p → Prop}
    (definable : 𝚷ᴬ₁-Predicate fun p : V ↦ ∀ hp : IsUFormula L p, ∀ q,
      ∀ hq : q ∈ subformulas L p, motive p q hp hq)
    (self : ∀ p hp, motive p p hp (mem_subformulas_self hp))
    (step : ∀ r p q (h : IsImmediateSub L r p) (hq : q ∈ subformulas L r), motive r q h.1 hq →
      motive p q h.isUFormula (h.subformulas_subset hq))
    {p q : V} (hp : IsUFormula L p) (hq : q ∈ subformulas L p) : motive p q hp hq := by
  have H (p : V) (hp : IsUFormula L p) : ∀ q, ∀ hq : q ∈ subformulas L p, motive p q hp hq := by
    induction hp using IsUFormula.ISigma1.pi1_succ_induction' with
    | definable => exact definable
    | rel k R v hR hv =>
      intro q hq
      have hq' := hq
      rw [subformulas_rel hR hv, mem_bitInsert_iff] at hq'
      obtain rfl := hq'.resolve_right (not_mem_empty _)
      exact self _ (by simp [hR, hv])
    | nrel k R v hR hv =>
      intro q hq
      have hq' := hq
      rw [subformulas_nrel hR hv, mem_bitInsert_iff] at hq'
      obtain rfl := hq'.resolve_right (not_mem_empty _)
      exact self _ (by simp [hR, hv])
    | verum =>
      intro q hq
      have hq' := hq
      rw [subformulas_verum, mem_bitInsert_iff] at hq'
      obtain rfl := hq'.resolve_right (not_mem_empty _)
      exact self _ (by simp)
    | falsum =>
      intro q hq
      have hq' := hq
      rw [subformulas_falsum, mem_bitInsert_iff] at hq'
      obtain rfl := hq'.resolve_right (not_mem_empty _)
      exact self _ (by simp)
    | and p₁ p₂ hp₁ hp₂ ih₁ ih₂ =>
      intro q hq
      have hq' := hq
      rw [subformulas_and hp₁ hp₂, mem_bitInsert_iff, mem_cup_iff] at hq'
      rcases hq' with rfl | hq' | hq'
      · exact self _ (by simp [hp₁, hp₂])
      · exact step _ _ _ ⟨hp₁, Or.inl ⟨p₂, hp₂, Or.inl rfl⟩⟩ hq' (ih₁ q hq')
      · exact step _ _ _ ⟨hp₂, Or.inl ⟨p₁, hp₁, Or.inr <| Or.inl rfl⟩⟩ hq' (ih₂ q hq')
    | or p₁ p₂ hp₁ hp₂ ih₁ ih₂ =>
      intro q hq
      have hq' := hq
      rw [subformulas_or hp₁ hp₂, mem_bitInsert_iff, mem_cup_iff] at hq'
      rcases hq' with rfl | hq' | hq'
      · exact self _ (by simp [hp₁, hp₂])
      · exact step _ _ _ ⟨hp₁, Or.inl ⟨p₂, hp₂, Or.inr <| Or.inr <| Or.inl rfl⟩⟩ hq'
          (ih₁ q hq')
      · exact step _ _ _ ⟨hp₂, Or.inl ⟨p₁, hp₁, Or.inr <| Or.inr <| Or.inr rfl⟩⟩ hq'
          (ih₂ q hq')
    | all p₁ hp₁ ih₁ =>
      intro q hq
      have hq' := hq
      rw [subformulas_all hp₁, mem_bitInsert_iff] at hq'
      rcases hq' with rfl | hq'
      · exact self _ (by simp [hp₁])
      · exact step _ _ _ ⟨hp₁, Or.inr <| Or.inl rfl⟩ hq' (ih₁ q hq')
    | exs p₁ hp₁ ih₁ =>
      intro q hq
      have hq' := hq
      rw [subformulas_exs hp₁, mem_bitInsert_iff] at hq'
      rcases hq' with rfl | hq'
      · exact self _ (by simp [hp₁])
      · exact step _ _ _ ⟨hp₁, Or.inr <| Or.inr rfl⟩ hq' (ih₁ q hq')
  exact H p hp q hq

/-- Every subformula code of a formula code is bounded by it.

- [HP98, §V.3(g)]
-/
lemma le_of_mem_subformulas {p q : V} (hp : IsUFormula L p) (hq : q ∈ subformulas L p) : q ≤ p := by
  induction hp, hq using subformulas_induction with
  | definable => definability
  | self p hp => exact le_rfl
  | step r p q h hq ih => exact ih.trans h.lt.le

/-- Every subformula code of a formula code is itself a formula code.

- [HP98, §V.3(g)]
-/
lemma IsUFormula.of_mem_subformulas {p q : V} (hp : IsUFormula L p) (hq : q ∈ subformulas L p) :
    IsUFormula L q := by
  induction hp, hq using subformulas_induction with
  | definable => definability
  | self p hp => exact hp
  | step r p q h hq ih => exact ih

/-- The subformula relation is transitive: the subformulas of a subformula of `p` and the
subformulas of `p`.

- [HP98, §V.3(g)]
-/
lemma subformulas_subset_of_mem {p q : V} (hp : IsUFormula L p) (hq : q ∈ subformulas L p) :
    subformulas L q ⊆ subformulas L p := by
  induction hp, hq using subformulas_induction with
  | definable => definability
  | self p hp => exact subset_refl _
  | step r p q h hq ih => exact subset_trans ih h.subformulas_subset

end Subformulas

section Instance

variable (L) in
/-- `Instance L X p`: `p` is obtained from a member of the coded set `X` of formula codes by
substituting terms for its bound variables. -/
def Instance (X p : V) : Prop :=
  ∃ r ∈ X, ∃ n w, IsSemiformula L n r ∧ IsSemitermVec L n 0 w ∧ p = subst L w r

instance Instance.definable : 𝚺ᴬ₁-Relation (Instance (V := V) L) := by
  unfold Instance
  definability

/-- A substitution vector sending `^&0` to itself and `^&(x + 1)` to `^&x` for every `x < N`
undoes the shift of the formulas coded by a number at most `N`. -/
lemma fvSubst_fvar_zero_cons_shift {N ι p : V} (hι : ∀ x < N, x < len ι ∧ ι.[x] = ^&x)
    (hp : IsUFormula L p) (hpN : p ≤ N) : fvSubst L (^&0 ∷ ι) (shift L p) = p := by
  have hv : ∀ x < N, x < len ι ∧ ι.[x] = termFvSubst L (^&0 ∷ ι) ^&(x + 1) := by
    intro x hx
    simp [(hι x hx).1]
  rw [fvSubst_shift hv hp.isSemiformula hpN, fvSubst_eq_self hι hp.isSemiformula hpN]

namespace Instance

variable {X : V}

/-- The shift of an instance of a set of formula codes without free variables is again an
instance. -/
lemma shift (hX : ∀ r ∈ X, ∃ n, L.IsSemisentence n r) {p : V} (h : Instance L X p) :
    Instance L X (shift L p) := by
  obtain ⟨r, hrX, n, w, hr, hw, rfl⟩ := h
  exact ⟨r, hrX, n, termShiftVec L n w, hr, hw.termShiftVec, by
    rw [shift_substs hr hw, (hX r hrX).choose_spec.shift_eq]⟩

/-- A formula code whose shift is an instance of a set of formula codes without free variables is
itself an instance. -/
lemma of_shift (hX : ∀ r ∈ X, ∃ n, L.IsSemisentence n r) {p : V} (hp : IsUFormula L p)
    (h : Instance L X (Bootstrapping.shift L p)) : Instance L X p := by
  obtain ⟨r, hrX, n, w, hr, hw, he⟩ := h
  obtain ⟨ι, hιl, hι⟩ := sigmaOne_skolem_vec (R := fun x y : V ↦ y = ^&x) (by definability)
    (l := p + X) (fun x _ ↦ ⟨_, rfl⟩)
  have hι' : ∀ x < p + X, x < len ι ∧ ι.[x] = ^&x := fun x hx ↦ ⟨by rwa [hιl], hι x hx⟩
  have hu : IsSemitermVec L (len (^&0 ∷ ι)) 0 (^&0 ∷ ι) := by
    simpa using IsSemitermVec.iff.mpr ⟨rfl, fun i hi ↦ by
      rw [hι i (by rwa [hιl] at hi)]
      simp⟩
  have hrN : r ≤ p + X := le_of_lt <| lt_of_lt_of_le (lt_of_mem hrX) (by simp)
  have h₁ : fvSubst L (^&0 ∷ ι) r = r := by
    simpa [(hX r hrX).choose_spec.shift_eq] using fvSubst_fvar_zero_cons_shift hι' hr.isUFormula hrN
  exact ⟨r, hrX, n, termFvSubstVec L n (^&0 ∷ ι) w, hr, hu.termFvSubstVec hw, by
    rw [← fvSubst_fvar_zero_cons_shift hι' hp (by simp), he, fvSubst_subst hu hw hr, h₁]⟩

/-- The left conjunct of an instance of a set closed under subformulas is an instance. -/
lemma of_and_left (hsub : ∀ r ∈ X, ∀ q ∈ subformulas L r, q ∈ X) {p q : V}
    (h : Instance L X (p ^⋏ q)) : Instance L X p := by
  obtain ⟨r, hrX, n, w, hr, hw, he⟩ := h
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := exists_eq_and_of_subst_eq hr.isUFormula he.symm
  obtain ⟨hr₁, hr₂⟩ := IsUFormula.and.mp hr.isUFormula
  have h₃ : IsSemiformula L n r₁ ∧ IsSemiformula L n r₂ := by simpa using hr
  exact ⟨r₁, hsub _ hrX r₁ (by simp [subformulas_and hr₁ hr₂, mem_subformulas_self hr₁]), n, w,
    h₃.1, hw, h₁.symm⟩

/-- The right conjunct of an instance of a set closed under subformulas is an instance. -/
lemma of_and_right (hsub : ∀ r ∈ X, ∀ q ∈ subformulas L r, q ∈ X) {p q : V}
    (h : Instance L X (p ^⋏ q)) : Instance L X q := by
  obtain ⟨r, hrX, n, w, hr, hw, he⟩ := h
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := exists_eq_and_of_subst_eq hr.isUFormula he.symm
  obtain ⟨hr₁, hr₂⟩ := IsUFormula.and.mp hr.isUFormula
  have h₃ : IsSemiformula L n r₁ ∧ IsSemiformula L n r₂ := by simpa using hr
  exact ⟨r₂, hsub _ hrX r₂ (by simp [subformulas_and hr₁ hr₂, mem_subformulas_self hr₂]), n, w,
    h₃.2, hw, h₂.symm⟩

/-- The left disjunct of an instance of a set closed under subformulas is an instance. -/
lemma of_or_left (hsub : ∀ r ∈ X, ∀ q ∈ subformulas L r, q ∈ X) {p q : V}
    (h : Instance L X (p ^⋎ q)) : Instance L X p := by
  obtain ⟨r, hrX, n, w, hr, hw, he⟩ := h
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := exists_eq_or_of_subst_eq hr.isUFormula he.symm
  obtain ⟨hr₁, hr₂⟩ := IsUFormula.or.mp hr.isUFormula
  have h₃ : IsSemiformula L n r₁ ∧ IsSemiformula L n r₂ := by simpa using hr
  exact ⟨r₁, hsub _ hrX r₁ (by simp [subformulas_or hr₁ hr₂, mem_subformulas_self hr₁]), n, w,
    h₃.1, hw, h₁.symm⟩

/-- The right disjunct of an instance of a set closed under subformulas is an instance. -/
lemma of_or_right (hsub : ∀ r ∈ X, ∀ q ∈ subformulas L r, q ∈ X) {p q : V}
    (h : Instance L X (p ^⋎ q)) : Instance L X q := by
  obtain ⟨r, hrX, n, w, hr, hw, he⟩ := h
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := exists_eq_or_of_subst_eq hr.isUFormula he.symm
  obtain ⟨hr₁, hr₂⟩ := IsUFormula.or.mp hr.isUFormula
  have h₃ : IsSemiformula L n r₁ ∧ IsSemiformula L n r₂ := by simpa using hr
  exact ⟨r₂, hsub _ hrX r₂ (by simp [subformulas_or hr₁ hr₂, mem_subformulas_self hr₂]), n, w,
    h₃.2, hw, h₂.symm⟩

/-- The free instance of the body of a universal instance of a set closed under subformulas and
without free variables is an instance. -/
lemma free_of_all (hsub : ∀ r ∈ X, ∀ q ∈ subformulas L r, q ∈ X)
    (hX : ∀ r ∈ X, ∃ n, L.IsSemisentence n r) {p : V} (h : Instance L X (^∀ p)) :
    Instance L X (free L p) := by
  obtain ⟨r, hrX, n, w, hr, hw, he⟩ := h
  obtain ⟨r₁, rfl, h₁⟩ := exists_eq_all_of_subst_eq hr.isUFormula he.symm
  have hr₁ := IsUFormula.all.mp hr.isUFormula
  have hr₁' : IsSemiformula L (n + 1) r₁ := by simpa using hr
  have hr₁X : r₁ ∈ X := hsub _ hrX r₁ (by simp [subformulas_all hr₁, mem_subformulas_self hr₁])
  exact ⟨r₁, hr₁X, n + 1, ^&0 ∷ termShiftVec L n w, hr₁', by simp [hw.termShiftVec], by
    rw [← h₁, free, shift_substs hr₁' hw.qVec, termShift_qVec hw, (hX r₁ hr₁X).choose_spec.shift_eq,
      substs1_subst_qVec hw.termShiftVec hr₁' (by simp)]⟩

/-- The instance at a term of the body of an existential instance of a set closed under
subformulas is an instance. -/
lemma substs1_of_exs (hsub : ∀ r ∈ X, ∀ q ∈ subformulas L r, q ∈ X) {p t : V}
    (h : Instance L X (^∃ p)) (ht : IsTerm L t) : Instance L X (substs1 L t p) := by
  obtain ⟨r, hrX, n, w, hr, hw, he⟩ := h
  obtain ⟨r₁, rfl, h₁⟩ := exists_eq_exs_of_subst_eq hr.isUFormula he.symm
  have hr₁ := IsUFormula.ex.mp hr.isUFormula
  have hr₁' : IsSemiformula L (n + 1) r₁ := by simpa using hr
  exact ⟨r₁, hsub _ hrX r₁ (by simp [subformulas_exs hr₁, mem_subformulas_self hr₁]), n + 1,
    t ∷ w, hr₁', by simp [ht, hw], by rw [← h₁, substs1_subst_qVec hw hr₁' ht]⟩

/-- The shift of a coded set of instances of a set without free variables consists of
instances. -/
lemma forall_mem_setShift (hX : ∀ r ∈ X, ∃ n, L.IsSemisentence n r) {s : V}
    (h : ∀ p ∈ s, Instance L X p) : ∀ p ∈ setShift L s, Instance L X p := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_setShift_iff.mp hp
  exact (h q hq).shift hX

/-- A coded formula set whose shift consists of instances of a set without free variables
consists of instances. -/
lemma of_forall_mem_setShift (hX : ∀ r ∈ X, ∃ n, L.IsSemisentence n r) {s : V}
    (hs : IsFormulaSet L s) (h : ∀ p ∈ setShift L s, Instance L X p) :
    ∀ p ∈ s, Instance L X p := by
  intro p hp
  exact of_shift hX (hs p hp).isUFormula (h _ (shift_mem_setShift hp))

/-- Adding an instance to a coded set of instances yields a set of instances. -/
lemma insert {x s : V} (hx : Instance L X x) (hs : ∀ y ∈ s, Instance L X y) :
    ∀ y ∈ insert x s, Instance L X y := by
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · exact hx
  · exact hs y hy

end Instance

/-- A cut-free derivation over the empty theory whose end-sequent consists of instances of a set
`X` closed under subformulas and without free variables unfolds one step as in `case_iff`, with
the end-sequent of each immediate subderivation again consisting of instances of `X`; an axiom of
the empty theory never occurs. -/
lemma CutFreeDerivation.case_instance {X d : V} (hsub : ∀ r ∈ X, ∀ q ∈ subformulas L r, q ∈ X)
    (hsent : ∀ r ∈ X, ∃ n, L.IsSemisentence n r) (hd : CutFreeDerivation (∅ : Theory L) d)
    (hX : ∀ p ∈ fstIdx d, Instance L X p) :
    IsFormulaSet L (fstIdx d) ∧
    ( (∃ s p, d = Bootstrapping.axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
      (∃ s, d = Bootstrapping.verumIntro s ∧ ^⊤ ∈ s) ∨
      (∃ s p q dp dq, d = Bootstrapping.andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
        (CutFreeDerivationOf (∅ : Theory L) dp (insert p s) ∧
          ∀ x ∈ insert p s, Instance L X x) ∧
        (CutFreeDerivationOf (∅ : Theory L) dq (insert q s) ∧
          ∀ x ∈ insert q s, Instance L X x)) ∨
      (∃ s p q dpq, d = Bootstrapping.orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧
        CutFreeDerivationOf (∅ : Theory L) dpq (insert p (insert q s)) ∧
        ∀ x ∈ insert p (insert q s), Instance L X x) ∨
      (∃ s p dp, d = Bootstrapping.allIntro s p dp ∧ ^∀ p ∈ s ∧
        CutFreeDerivationOf (∅ : Theory L) dp (insert (free L p) (setShift L s)) ∧
        ∀ x ∈ insert (free L p) (setShift L s), Instance L X x) ∨
      (∃ s p t dp, d = Bootstrapping.exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
        CutFreeDerivationOf (∅ : Theory L) dp (insert (substs1 L t p) s) ∧
        ∀ x ∈ insert (substs1 L t p) s, Instance L X x) ∨
      (∃ s d', d = Bootstrapping.wkRule s d' ∧ fstIdx d' ⊆ s ∧ CutFreeDerivation (∅ : Theory L) d' ∧
        ∀ x ∈ fstIdx d', Instance L X x) ∨
      (∃ s d', d = Bootstrapping.shiftRule s d' ∧ s = setShift L (fstIdx d') ∧
        CutFreeDerivation (∅ : Theory L) d' ∧ ∀ x ∈ fstIdx d', Instance L X x) ) := by
  rcases hd.case with ⟨hs,
    (h | h | ⟨s, p, q, dp, dq, rfl, hpq, hdp, hdq⟩ | ⟨s, p, q, dpq, rfl, hpq, hdpq⟩ |
      ⟨s, p, dp, rfl, hp, hdp⟩ | ⟨s, p, t, dp, rfl, hp, ht, hdp⟩ | ⟨s, d', rfl, hd's, hd'⟩ |
      ⟨s, d', rfl, rfl, hd'⟩ | ⟨s, p, rfl, -, hT⟩)⟩
  · exact ⟨hs, Or.inl h⟩
  · exact ⟨hs, Or.inr <| Or.inl h⟩
  · rw [fstIdx_andIntro] at hX
    exact ⟨hs, by
      disj 3
      exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hdp, ((hX _ hpq).of_and_left hsub).insert hX⟩,
        ⟨hdq, ((hX _ hpq).of_and_right hsub).insert hX⟩⟩⟩
  · rw [fstIdx_orIntro] at hX
    exact ⟨hs, by
      disj 4
      exact ⟨s, p, q, dpq, rfl, hpq, hdpq,
        ((hX _ hpq).of_or_left hsub).insert <| ((hX _ hpq).of_or_right hsub).insert hX⟩⟩
  · rw [fstIdx_allIntro] at hX
    exact ⟨hs, by
      disj 5
      exact ⟨s, p, dp, rfl, hp, hdp,
        ((hX _ hp).free_of_all hsub hsent).insert <| Instance.forall_mem_setShift hsent hX⟩⟩
  · rw [fstIdx_exsIntro] at hX
    exact ⟨hs, by
      disj 6
      exact ⟨s, p, t, dp, rfl, hp, ht, hdp, ((hX _ hp).substs1_of_exs hsub ht).insert hX⟩⟩
  · rw [fstIdx_wkRule] at hX
    exact ⟨hs, by
      disj 7
      exact ⟨s, d', rfl, hd's, hd', fun x hx ↦ hX x (hd's hx)⟩⟩
  · rw [fstIdx_shiftRule] at hX
    exact ⟨hs, by
      disj 8
      exact ⟨_, d', rfl, rfl, hd', Instance.of_forall_mem_setShift hsent hd'.isFormulaSet hX⟩⟩
  · exact absurd hT (not_mem_empty_Δ₁Class p)

end Instance

section AtomicIdentity

/-- `p` is a relation atom or a negated relation atom. -/
def IsLiteral (p : V) : Prop := fstIdx p = 0 ∨ fstIdx p = 1

instance IsLiteral.definable : 𝚫ᴬ₁-Predicate (IsLiteral : V → Prop) := by
  unfold IsLiteral
  definability

@[simp]
lemma isLiteral_rel (k R v : V) : IsLiteral (^rel k R v) := by
  simp [IsLiteral, qqRel, fstIdx]

@[simp]
lemma isLiteral_nrel (k R v : V) : IsLiteral (^nrel k R v) := by
  simp [IsLiteral, qqNRel, fstIdx]

namespace HasAtomicAxioms

open Classical in
/-- The first immediate subderivation of a derivation code. -/
noncomputable def firstPremise (d : V) : V :=
  if tag d = 2 then pre₄ d
  else if tag d = 3 ∨ tag d = 5 then last₃ d
  else if tag d = 4 then last₂ d
  else if tag d = 6 ∨ tag d = 7 then last₁ d
  else 0

open Classical in
/-- The second immediate subderivation of a derivation code. -/
noncomputable def secondPremise (d : V) : V := if tag d = 2 then last₄ d else 0

open Classical in
instance firstPremise_definable : 𝚺ᴬ₁-Function₁ (firstPremise : V → V) := by
  unfold firstPremise
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
instance secondPremise_definable : 𝚺ᴬ₁-Function₁ (secondPremise : V → V) := by
  unfold secondPremise
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- `1` if the identity axioms of `d` are literals, given the values `r` and `s` at its immediate
subderivations. -/
noncomputable def indicatorStep (d r s : V) : V :=
  if (tag d = 0 ∧ IsLiteral (last₁ d)) ∨ tag d = 1 ∨ (tag d = 2 ∧ r = 1 ∧ s = 1) ∨
      ((tag d = 3 ∨ tag d = 4 ∨ tag d = 5 ∨ tag d = 6 ∨ tag d = 7) ∧ r = 1) then 1
  else 0

open Classical in
instance indicatorStep_definable : 𝚺ᴬ₁-Function₃ (indicatorStep : V → V → V → V) := by
  unfold indicatorStep
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- `1` if the identity axioms of `d` are literals, `0` otherwise. -/
noncomputable def indicator : V → V := CourseOfValues.TreeRec.result firstPremise secondPremise
  indicatorStep

instance indicator_definable : 𝚺ᴬ₁-Function₁ (indicator : V → V) := by
  unfold indicator
  infer_instance

end HasAtomicAxioms

open HasAtomicAxioms in
/-- Every identity axiom `axL s p` occurring in the derivation code `d` is on a literal `p`. -/
def HasAtomicAxioms (d : V) : Prop := indicator d = 1

instance HasAtomicAxioms.definable : 𝚫ᴬ₁-Predicate (HasAtomicAxioms : V → Prop) := by
  unfold HasAtomicAxioms
  definability

namespace HasAtomicAxioms

private lemma iff_step {d : V} (h₁ : firstPremise d < d) (h₂ : secondPremise d < d) :
    HasAtomicAxioms d ↔ (tag d = 0 ∧ IsLiteral (last₁ d)) ∨ tag d = 1 ∨
      (tag d = 2 ∧ HasAtomicAxioms (firstPremise d) ∧ HasAtomicAxioms (secondPremise d)) ∨
      ((tag d = 3 ∨ tag d = 4 ∨ tag d = 5 ∨ tag d = 6 ∨ tag d = 7) ∧
        HasAtomicAxioms (firstPremise d)) := by
  have e : indicator d =
      indicatorStep d (indicator (firstPremise d)) (indicator (secondPremise d)) :=
    CourseOfValues.TreeRec.result_eq_of_lt h₁ h₂
  rw [HasAtomicAxioms, e, indicatorStep]
  split_ifs with h
  · simpa [HasAtomicAxioms] using h
  · simpa [HasAtomicAxioms] using h

@[simp]
lemma axL_iff {s p : V} : HasAtomicAxioms (axL s p : V) ↔ IsLiteral p := by
  rw [iff_step (by simp [firstPremise]; simp [axL]) (by simp [secondPremise]; simp [axL])]
  simp

@[simp]
lemma verumIntro (s : V) : HasAtomicAxioms (verumIntro s : V) := by
  rw [iff_step (by simp [firstPremise]; simp [Bootstrapping.verumIntro])
    (by simp [secondPremise]; simp [Bootstrapping.verumIntro])]
  simp

@[simp]
lemma andIntro_iff {s p q dp dq : V} :
    HasAtomicAxioms (andIntro s p q dp dq : V) ↔ HasAtomicAxioms dp ∧ HasAtomicAxioms dq := by
  rw [iff_step (by simp [firstPremise, tag_andIntro, pre₄_andIntro])
    (by simp [secondPremise, tag_andIntro, last₄_andIntro])]
  simp [tag_andIntro, firstPremise, secondPremise, pre₄_andIntro, last₄_andIntro]

@[simp]
lemma orIntro_iff {s p q d : V} :
    HasAtomicAxioms (orIntro s p q d : V) ↔ HasAtomicAxioms d := by
  rw [iff_step (by simp [firstPremise, tag_orIntro, last₃_orIntro])
    (by simp [secondPremise]; simp [orIntro])]
  simp [tag_orIntro, firstPremise, last₃_orIntro]

@[simp]
lemma allIntro_iff {s p d : V} :
    HasAtomicAxioms (allIntro s p d : V) ↔ HasAtomicAxioms d := by
  rw [iff_step (by simp [firstPremise, tag_allIntro, last₂_allIntro])
    (by simp [secondPremise]; simp [allIntro])]
  simp [tag_allIntro, firstPremise, last₂_allIntro]

@[simp]
lemma exsIntro_iff {s p t d : V} :
    HasAtomicAxioms (exsIntro s p t d : V) ↔ HasAtomicAxioms d := by
  rw [iff_step (by simp [firstPremise, tag_exsIntro, last₃_exsIntro])
    (by simp [secondPremise]; simp [exsIntro])]
  simp [tag_exsIntro, firstPremise, last₃_exsIntro]

@[simp]
lemma wkRule_iff {s d : V} : HasAtomicAxioms (wkRule s d : V) ↔ HasAtomicAxioms d := by
  rw [iff_step (by simp [firstPremise, tag_wkRule, last₁_wkRule])
    (by simp [secondPremise]; simp [wkRule])]
  simp [tag_wkRule, firstPremise, last₁_wkRule]

@[simp]
lemma shiftRule_iff {s d : V} :
    HasAtomicAxioms (shiftRule s d : V) ↔ HasAtomicAxioms d := by
  rw [iff_step (by simp [firstPremise, tag_shiftRule, last₁_shiftRule])
    (by simp [secondPremise]; simp [shiftRule])]
  simp [tag_shiftRule, firstPremise, last₁_shiftRule]

end HasAtomicAxioms

variable (L) in
/-- `s` has a cut-free derivation without non-logical axioms whose identity axioms are literals. -/
def AtomicCutFreeDerivable (s : V) : Prop :=
  ∃ d, CutFreeDerivationOf (∅ : Theory L) d s ∧ HasAtomicAxioms d

instance AtomicCutFreeDerivable.definable :
    𝚺ᴬ₁-Predicate (AtomicCutFreeDerivable L : V → Prop) := by
  unfold AtomicCutFreeDerivable
  definability

namespace AtomicCutFreeDerivable

variable {s s' p q t : V}

lemma isFormulaSet (h : AtomicCutFreeDerivable L s) : IsFormulaSet L s := by
  obtain ⟨d, hd, -⟩ := h
  exact hd.isFormulaSet

lemma wk (hs : IsFormulaSet L s) (h : s' ⊆ s) (hd : AtomicCutFreeDerivable L s') :
    AtomicCutFreeDerivable L s := by
  obtain ⟨d, hd, ha⟩ := hd
  exact ⟨_, ⟨by simp, CutFreeDerivation.wkRule hs h hd⟩, by simpa using ha⟩

lemma literal (hs : IsFormulaSet L s) (hp : IsLiteral p) (h : p ∈ s) (hn : neg L p ∈ s) :
    AtomicCutFreeDerivable L s :=
  ⟨_, ⟨by simp, CutFreeDerivation.axL hs h hn⟩, by simpa using hp⟩

lemma verum (hs : IsFormulaSet L s) (h : ^⊤ ∈ s) : AtomicCutFreeDerivable L s :=
  ⟨_, ⟨by simp, CutFreeDerivation.verumIntro hs h⟩, by simp⟩

lemma and_m (h : p ^⋏ q ∈ s) (hp : AtomicCutFreeDerivable L (insert p s))
    (hq : AtomicCutFreeDerivable L (insert q s)) : AtomicCutFreeDerivable L s := by
  obtain ⟨dp, hdp, hap⟩ := hp
  obtain ⟨dq, hdq, haq⟩ := hq
  exact ⟨_, ⟨by simp, CutFreeDerivation.andIntro h hdp hdq⟩, by simp [hap, haq]⟩

lemma or_m (h : p ^⋎ q ∈ s) (hpq : AtomicCutFreeDerivable L (insert p (insert q s))) :
    AtomicCutFreeDerivable L s := by
  obtain ⟨d, hd, ha⟩ := hpq
  exact ⟨_, ⟨by simp, CutFreeDerivation.orIntro h hd⟩, by simpa using ha⟩

lemma all_m (h : ^∀ p ∈ s) (hp : AtomicCutFreeDerivable L (insert (free L p) (setShift L s))) :
    AtomicCutFreeDerivable L s := by
  obtain ⟨d, hd, ha⟩ := hp
  exact ⟨_, ⟨by simp, CutFreeDerivation.allIntro h hd⟩, by simpa using ha⟩

lemma ex_m (h : ^∃ p ∈ s) (ht : IsTerm L t)
    (hp : AtomicCutFreeDerivable L (insert (substs1 L t p) s)) : AtomicCutFreeDerivable L s := by
  obtain ⟨d, hd, ha⟩ := hp
  exact ⟨_, ⟨by simp, CutFreeDerivation.exsIntro h ht hd⟩, by simpa using ha⟩

lemma shift_m (hd : AtomicCutFreeDerivable L s) : AtomicCutFreeDerivable L (setShift L s) := by
  obtain ⟨d, hd, ha⟩ := hd
  exact ⟨_, ⟨by simp, CutFreeDerivation.shiftRule hd⟩, by simpa using ha⟩

private lemma pair_isFormulaSet {p : V} (hp : IsFormula L p) :
    IsFormulaSet L (insert p ({neg L p} : V)) := by
  simp [hp]

private lemma of_pair {s p : V} (hs : IsFormulaSet L s) (h : p ∈ s) (hn : neg L p ∈ s)
    (hd : AtomicCutFreeDerivable L (insert p ({neg L p} : V))) : AtomicCutFreeDerivable L s :=
  wk hs (by intro x hx; grind [mem_bitInsert_iff, mem_singleton_iff]) hd

private lemma identity_pair (p : V) (hp : IsFormula L p) :
    AtomicCutFreeDerivable L (insert p ({neg L p} : V)) := by
  suffices ∀ c q : V, IsFormula L q → formulaComplexity L q = c →
      AtomicCutFreeDerivable L (insert q ({neg L q} : V)) from this _ p hp rfl
  intro c q
  induction c, q using bounded_all_sigma1_order_induction'' (V := V)
      (f := fun _ q ↦ q + free L (sndIdx q)) (by definability) with
  | definable => definability
  | ind c q ih =>
    intro hq hc
    have ih' : ∀ r, IsFormula L r → formulaComplexity L r < c → r ≤ q + free L (sndIdx q) →
        AtomicCutFreeDerivable L (insert r ({neg L r} : V)) := by
      intro r hr hrc hrq
      exact ih _ hrc r hrq hr rfl
    have hsub : ∀ r < q, r ≤ q + free L (sndIdx q) := by
      intro r hr
      exact le_trans hr.le (by simp)
    rcases IsSemiformula.case_iff.mp hq with
      (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
        ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
    · exact literal (p := ^rel k R v) (pair_isFormulaSet hq) (by simp) (by simp) (by simp)
    · exact literal (p := ^nrel k R v) (pair_isFormulaSet hq) (by simp) (by simp) (by simp)
    · exact verum (pair_isFormulaSet hq) (by simp)
    · exact verum (pair_isFormulaSet hq) (by simp)
    · rw [formulaComplexity_and h₁.isUFormula h₂.isUFormula] at hc
      have hs := pair_isFormulaSet hq
      rw [neg_and h₁.isUFormula h₂.isUFormula] at hs ⊢
      apply and_m (p := p₁) (q := p₂) (by simp)
      · apply or_m (p := neg L p₁) (q := neg L p₂) (by simp)
        apply of_pair (p := p₁) (by simp_all) (by simp) (by simp)
        exact ih' p₁ h₁ (by rw [← hc]; exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
          (hsub _ (by simp))
      · apply or_m (p := neg L p₁) (q := neg L p₂) (by simp)
        apply of_pair (p := p₂) (by simp_all) (by simp) (by simp)
        exact ih' p₂ h₂ (by rw [← hc]; exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
          (hsub _ (by simp))
    · rw [formulaComplexity_or h₁.isUFormula h₂.isUFormula] at hc
      have hs := pair_isFormulaSet hq
      rw [neg_or h₁.isUFormula h₂.isUFormula] at hs ⊢
      apply and_m (p := neg L p₁) (q := neg L p₂) (by simp)
      · apply or_m (p := p₁) (q := p₂) (by simp)
        apply of_pair (p := p₁) (by simp_all) (by simp) (by simp)
        exact ih' p₁ h₁ (by rw [← hc]; exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
          (hsub _ (by simp))
      · apply or_m (p := p₁) (q := p₂) (by simp)
        apply of_pair (p := p₂) (by simp_all) (by simp) (by simp)
        exact ih' p₂ h₂ (by rw [← hc]; exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
          (hsub _ (by simp))
    · replace h₁ : IsSemiformula L 1 p₁ := by simpa using h₁
      rw [formulaComplexity_all h₁.isUFormula] at hc
      have hs := pair_isFormulaSet hq
      have he : substs1 L ^&0 (neg L (shift L p₁)) = neg L (free L p₁) :=
        substs_neg h₁.shift (m := 0) (by simp)
      rw [neg_all h₁.isUFormula] at hs ⊢
      apply all_m (p := p₁) (by simp)
      apply ex_m (p := neg L (shift L p₁)) (t := ^&0) ?_ (by simp)
      · rw [he]
        apply of_pair (p := free L p₁) (by simp_all) (by simp) (by simp)
        exact ih' _ h₁.free (by rw [← hc, fomulaComplexity_free h₁]; exact lt_add_one _)
          (by simp [qqAll, sndIdx])
      · rw [← shift_neg h₁, ← shift_exs h₁.neg.isUFormula]
        exact mem_bitInsert_iff.mpr (Or.inr (shift_mem_setShift (by simp)))
    · replace h₁ : IsSemiformula L 1 p₁ := by simpa using h₁
      rw [formulaComplexity_ex h₁.isUFormula] at hc
      have hs := pair_isFormulaSet hq
      have he : free L (neg L p₁) = neg L (free L p₁) := by
        rw [free, free, shift_neg h₁]
        exact substs_neg h₁.shift (m := 0) (by simp)
      rw [neg_ex h₁.isUFormula] at hs ⊢
      apply all_m (p := neg L p₁) (by simp)
      apply ex_m (p := shift L p₁) (t := ^&0) ?_ (by simp)
      · change AtomicCutFreeDerivable L (insert (free L p₁) _)
        rw [he]
        apply of_pair (p := free L p₁) (by simp_all) (by simp) (by simp)
        exact ih' _ h₁.free (by rw [← hc, fomulaComplexity_free h₁]; exact lt_add_one _)
          (by simp [qqExs, sndIdx])
      · rw [← shift_exs h₁.isUFormula]
        exact mem_bitInsert_iff.mpr (Or.inr (shift_mem_setShift (by simp)))

/-- Every sequent containing a formula and its negation has a cut-free derivation whose identity
axioms are literals. -/
lemma em {s : V} (hs : IsFormulaSet L s) (p : V) (h : p ∈ s) (hn : neg L p ∈ s) :
    AtomicCutFreeDerivable L s :=
  of_pair hs h hn (identity_pair p (hs p h))

end AtomicCutFreeDerivable

/-- A cut-free derivation without non-logical axioms can be taken with literal identity axioms. -/
theorem CutFreeDerivable.atomicCutFreeDerivable {s : V}
    (h : CutFreeDerivable (∅ : Theory L) s) : AtomicCutFreeDerivable L s := by
  obtain ⟨d, rfl, hd⟩ := h
  induction hd using CutFreeDerivation.induction1 𝚺 with
  | definable => definability
  | hAxL s hs p hp hn => simpa using AtomicCutFreeDerivable.em hs p hp hn
  | hVerumIntro s hs h => simpa using AtomicCutFreeDerivable.verum hs h
  | hAnd s hs p q dp dq h hdp hdq ihp ihq =>
    rw [hdp.1] at ihp
    rw [hdq.1] at ihq
    simpa using AtomicCutFreeDerivable.and_m h ihp ihq
  | hOr s hs p q d h hd ih =>
    rw [hd.1] at ih
    simpa using AtomicCutFreeDerivable.or_m h ih
  | hAll s hs p d h hd ih =>
    rw [hd.1] at ih
    simpa using AtomicCutFreeDerivable.all_m h ih
  | hExs s hs p t d h ht hd ih =>
    rw [hd.1] at ih
    simpa using AtomicCutFreeDerivable.ex_m h ht ih
  | hWk s hs d h hd ih => simpa using AtomicCutFreeDerivable.wk hs h ih
  | hShift s hs d h hd ih => simpa [h] using AtomicCutFreeDerivable.shift_m ih
  | hRoot s hs p hp hT => exact absurd hT (not_mem_empty_Δ₁Class p)

end AtomicIdentity

end FFL.FirstOrder.Arithmetic.Bootstrapping
