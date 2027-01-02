module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Assignment
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.CutElimination
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Schemata
public import Foundation.FirstOrder.Arithmetic.EA.Basic
public import Foundation.FirstOrder.Incompleteness.Consistency
public import Foundation.FirstOrder.Incompleteness.Definability

/-!
# Soundness of the internal calculus and uniform reflection

## References

- [HP98, Theorem I.4.33, Corollary I.4.34]
- [Kay91, Exercise 10.8]
- [Bek05, Theorem 7]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanoMinus ISigma0 ISigma1
open Arithmetic (numeral numeral_semiterm substNumerals)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section FalseBlock

/-- `IsPartialInstance E r φ`: `φ` is obtained from a member `qqExss χ m` of `E`, whose matrix `χ`
is not existential, by instantiating the outermost `m - r` existential quantifiers with closed
terms. -/
def IsPartialInstance (E r φ : V) : Prop :=
  ∃ m χ, qqExss χ m ∈ E ∧ IsSemiformula ℒₒᵣ m χ ∧ (∀ p < χ, χ ≠ ^∃ p) ∧ r ≤ m ∧
    ∃ w, IsSemitermVec ℒₒᵣ m r w ∧ (∀ i < r, w.[i] = ^#i) ∧
      (∀ i < m, r ≤ i → IsSemiterm ℒₒᵣ 0 w.[i]) ∧ φ = qqExss (subst ℒₒᵣ w χ) r

variable {k D : ℕ} {E : V}

instance IsPartialInstance.definable :
    𝚺ᴬ₁-Relation₃ (IsPartialInstance : V → V → V → Prop) := by
  unfold IsPartialInstance
  definability

instance IsPartialInstance.definable' (m : ℕ) :
    𝚺ᴬ_[m + 1]-Relation₃ (IsPartialInstance : V → V → V → Prop) := by
  rcases m with _ | m
  · exact IsPartialInstance.definable
  · exact IsPartialInstance.definable.of_lt (by simp)

lemma IsPartialInstance.of_mem {m χ : V} (hχ : IsSemiformula ℒₒᵣ m χ) (hmax : ∀ p, χ ≠ ^∃ p)
    (h : qqExss χ m ∈ E) : IsPartialInstance E m (qqExss χ m) := by
  obtain ⟨w, hwl, hw⟩ := sigmaOne_skolem_vec (R := fun i y : V ↦ y = ^#i) (by definability)
    (l := m) (fun i _ ↦ ⟨_, rfl⟩)
  have hwv : IsSemitermVec ℒₒᵣ m m w :=
    IsSemitermVec.iff.mpr ⟨hwl, fun i hi ↦ by simp [hw i hi, hi]⟩
  exact ⟨m, χ, h, hχ, fun p _ ↦ hmax p, le_rfl, w, hwv, hw,
    fun i hi hmi ↦ absurd hi (not_lt.mpr hmi), by rw [subst_eq_self hχ hwv hw]⟩

lemma IsPartialInstance.isFormula {r φ : V} (h : IsPartialInstance E r φ) :
    IsFormula ℒₒᵣ φ := by
  obtain ⟨m, χ, -, hχ, -, -, w, hw, -, -, rfl⟩ := h
  exact IsSemiformula.qqExss (by simpa using hχ.subst hw)

lemma IsPartialInstance.succ {r φ : V} (h : IsPartialInstance E (r + 1) φ) :
    ∃ p, φ = ^∃ p ∧ IsSemiformula ℒₒᵣ 1 p ∧
      ∀ t, IsSemiterm ℒₒᵣ 0 t → IsPartialInstance E r (substs1 ℒₒᵣ t p) := by
  obtain ⟨m, χ, hmem, hχ, hmax, hrm, w, hw, hwb, hwc, rfl⟩ := h
  have hχw : IsSemiformula ℒₒᵣ (r + 1) (subst ℒₒᵣ w χ) := hχ.subst hw
  use qqExss (subst ℒₒᵣ w χ) r
  and_intros
  · exact qqExss_succ _ _
  · exact IsSemiformula.qqExss (by rwa [add_comm])
  intro t ht
  obtain ⟨v, hvl, hvb, hvr⟩ := exists_vec_bvar_term r t
  have hvs : IsSemitermVec ℒₒᵣ (r + 1) r v := by
    apply IsSemitermVec.iff.mpr
    constructor
    · exact hvl
    intro i hi
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hir | rfl
    · simp [hvb i hir, hir]
    · rw [hvr]
      exact IsSemiterm.def.mpr ⟨ht.isUTerm, le_trans (IsSemiterm.def.mp ht).2 (by simp)⟩
  have hrm' : r < m := lt_of_lt_of_le (by simp) hrm
  rw [substs1_qqExss ht hχw hvl hvb hvr, substs_substs hχ hvs hw]
  have h₁ : ∀ i < r, (termSubstVec ℒₒᵣ m v w).[i] = ^#i := by
    intro i hi
    rw [nth_termSubstVec hw.isUTerm (lt_trans hi hrm'), hwb i (lt_trans hi (by simp)),
      termSubst_bvar, hvb i hi]
  have h₂ : ∀ i < m, r ≤ i → IsSemiterm ℒₒᵣ 0 (termSubstVec ℒₒᵣ m v w).[i] := by
    intro i hi hri
    rw [nth_termSubstVec hw.isUTerm hi]
    rcases eq_or_lt_of_le hri with rfl | hri
    · rwa [hwb r (by simp), termSubst_bvar, hvr]
    · rw [termSubst_eq_self (hwc i hi (succ_le_iff_lt.mpr hri)) (by simp)]
      exact hwc i hi (succ_le_iff_lt.mpr hri)
  exact ⟨m, χ, hmem, hχ, hmax, hrm'.le, _, hvs.termSubstVec hw, h₁, h₂, rfl⟩


/-- `IsFalseBlock k D e`: `e` is a block `qqExss χ m` of existential quantifiers over a matrix `χ`
that has no free variables, is not existential, and belongs to `IsReadable k D`, such that every
instance of `χ` by closed terms is false under `ReadableTruth k D`. -/
def IsFalseBlock (k D : ℕ) (e : V) : Prop :=
  ∃ m χ, e = qqExss χ m ∧ (ℒₒᵣ).IsSemisentence m χ ∧ (∀ p, χ ≠ ^∃ p) ∧
    IsReadable k D χ ∧ ∀ w, IsSemitermVec ℒₒᵣ m 0 w → ¬ReadableTruth k D (subst ℒₒᵣ w χ)

lemma IsFalseBlock.isFormula {k D : ℕ} {e : V} (h : IsFalseBlock k D e) : IsFormula ℒₒᵣ e := by
  obtain ⟨m, χ, rfl, hχ, -⟩ := h
  exact IsSemiformula.qqExss (by simpa using hχ.isSemiformula)

lemma IsFalseBlock.isSentence {k D : ℕ} {e : V} (h : IsFalseBlock k D e) :
    (ℒₒᵣ).IsSentence e := by
  apply Language.IsSemisentence.of_shift_eq h.isFormula
  obtain ⟨m, χ, rfl, hχ, -⟩ := h
  rw [shift_qqExss hχ.isSemiformula.isUFormula, hχ.shift_eq]

private lemma exists_forall_nth_eq_adjoin (f : V) : ∃ b g : V, ∀ i, f.[i] = (b ∷ g).[i] := by
  rcases adjoin_cases f with rfl | ⟨b, g, rfl⟩
  · use 0, 0
    intro i
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩ <;> simp
  · exact ⟨b, g, fun _ ↦ rfl⟩

/-- `φ` is readable or a partial instance of a block of `E`. -/
private def Admissible (k D : ℕ) (E φ : V) : Prop :=
  IsReadable k D φ ∨ ∃ r, IsPartialInstance E r φ

/-- Some formula of `s` is true under `f`, and its value under `f` is not a partial instance of a
block of `E` with a quantifier left. -/
private def HasWitness (k D : ℕ) (E s f : V) : Prop :=
  ∃ ψ ∈ s, (∀ r, ¬IsPartialInstance E (r + 1) (fvAssign f ψ)) ∧ ReadableSatisfaction k D ψ f

lemma IsPartialInstance.zero (hE : ∀ e ∈ E, IsFalseBlock k D e) {φ : V}
    (h : IsPartialInstance E 0 φ) : IsReadable k D φ ∧ ¬ReadableTruth k D φ := by
  obtain ⟨m, χ, hmem, hχ, hmax, -, w, hw, -, -, rfl⟩ := h
  obtain ⟨m', χ', he, -, hmax', hr, hf⟩ := hE _ hmem
  obtain ⟨rfl, rfl⟩ := qqExss_inj (fun a ha ↦ hmax a (by simp [ha]) ha) hmax' he
  exact ⟨by simpa using hr.subst hw hχ, by simpa using hf w hw⟩

private lemma not_isPartialInstance_succ {φ : V} (h : ∀ p, φ ≠ ^∃ p) (r : V) :
    ¬IsPartialInstance E (r + 1) φ := by
  intro hr
  obtain ⟨p, rfl, -⟩ := hr.succ
  exact h p rfl

private lemma isReadable_of_admissible (hE : ∀ e ∈ E, IsFalseBlock k D e) {φ : V}
    (h : Admissible k D E φ) (hN : ∀ r, ¬IsPartialInstance E (r + 1) φ) : IsReadable k D φ := by
  rcases h with h | ⟨r, hr⟩
  · exact h
  · rcases zero_or_succ r with rfl | ⟨r, rfl⟩
    · exact (hr.zero hE).1
    · exact absurd hr (hN r)

private lemma admissible_insert {p s f : V} (hp : Admissible k D E (fvAssign f p))
    (hs : ∀ ψ ∈ s, Admissible k D E (fvAssign f ψ)) :
    ∀ ψ ∈ insert p s, Admissible k D E (fvAssign f ψ) := by
  intro ψ hψ
  rcases mem_bitInsert_iff.mp hψ with rfl | hψ
  · exact hp
  · exact hs ψ hψ

private lemma hasWitness_of_insert {p s f : V} (h : HasWitness k D E (insert p s) f)
    (hp : ¬ReadableSatisfaction k D p f) : HasWitness k D E s f := by
  obtain ⟨ψ, hψ, hψN, hψT⟩ := h
  rcases mem_bitInsert_iff.mp hψ with rfl | hψ
  · exact absurd hψT hp
  · exact ⟨ψ, hψ, hψN, hψT⟩

private lemma hasWitness_of_and (hE : ∀ e ∈ E, IsFalseBlock k D e) {s p q f : V}
    (hs : IsFormulaSet ℒₒᵣ s) (hpq : p ^⋏ q ∈ s) (hadm : ∀ ψ ∈ s, Admissible k D E (fvAssign f ψ))
    (ihp : (∀ ψ ∈ insert p s, Admissible k D E (fvAssign f ψ)) → HasWitness k D E (insert p s) f)
    (ihq : (∀ ψ ∈ insert q s, Admissible k D E (fvAssign f ψ)) → HasWitness k D E (insert q s) f) :
    HasWitness k D E s f := by
  have hF : IsFormula ℒₒᵣ p ∧ IsFormula ℒₒᵣ q := by simpa using hs _ hpq
  have e : fvAssign f (p ^⋏ q) = fvAssign f p ^⋏ fvAssign f q :=
    fvAssign_and hF.1.isUFormula hF.2.isUFormula
  have hN : ∀ r, ¬IsPartialInstance E (r + 1) (fvAssign f (p ^⋏ q)) :=
    not_isPartialInstance_succ (by rw [e]; simp [qqAnd, qqExs])
  have hR := isReadable_of_admissible hE (hadm _ hpq) hN
  rw [e] at hR
  by_cases ht : ReadableSatisfaction k D (p ^⋏ q) f
  · exact ⟨_, hpq, hN, ht⟩
  rw [ReadableSatisfaction, e, ReadableTruth.and_iff hR hF.1.isUFormula.fvAssign
    hF.2.isUFormula.fvAssign, not_and_or] at ht
  rcases ht with ht | ht
  · exact hasWitness_of_insert (ihp (admissible_insert (.inl hR.of_and.1) hadm)) ht
  · exact hasWitness_of_insert (ihq (admissible_insert (.inl hR.of_and.2) hadm)) ht

private lemma hasWitness_of_or (hE : ∀ e ∈ E, IsFalseBlock k D e) {s p q f : V}
    (hs : IsFormulaSet ℒₒᵣ s) (hpq : p ^⋎ q ∈ s) (hadm : ∀ ψ ∈ s, Admissible k D E (fvAssign f ψ))
    (ih : (∀ ψ ∈ insert p (insert q s), Admissible k D E (fvAssign f ψ)) →
      HasWitness k D E (insert p (insert q s)) f) :
    HasWitness k D E s f := by
  have hF : IsFormula ℒₒᵣ p ∧ IsFormula ℒₒᵣ q := by simpa using hs _ hpq
  have e : fvAssign f (p ^⋎ q) = fvAssign f p ^⋎ fvAssign f q :=
    fvAssign_or hF.1.isUFormula hF.2.isUFormula
  have hN : ∀ r, ¬IsPartialInstance E (r + 1) (fvAssign f (p ^⋎ q)) :=
    not_isPartialInstance_succ (by rw [e]; simp [qqOr, qqExs])
  have hR := isReadable_of_admissible hE (hadm _ hpq) hN
  rw [e] at hR
  by_cases ht : ReadableSatisfaction k D (p ^⋎ q) f
  · exact ⟨_, hpq, hN, ht⟩
  rw [ReadableSatisfaction, e, ReadableTruth.or_iff hR hF.1.isUFormula.fvAssign
    hF.2.isUFormula.fvAssign, not_or] at ht
  exact hasWitness_of_insert (hasWitness_of_insert
    (ih (admissible_insert (.inl hR.of_or.1) (admissible_insert (.inl hR.of_or.2) hadm))) ht.1) ht.2

private lemma hasWitness_of_all (hE : ∀ e ∈ E, IsFalseBlock k D e) {s p f : V}
    (hs : IsFormulaSet ℒₒᵣ s) (hp : ^∀ p ∈ s) (hadm : ∀ ψ ∈ s, Admissible k D E (fvAssign f ψ))
    (ih : ∀ g, (∀ ψ ∈ insert (free ℒₒᵣ p) (setShift ℒₒᵣ s), Admissible k D E (fvAssign g ψ)) →
      HasWitness k D E (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)) g) :
    HasWitness k D E s f := by
  have hpF : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hp
  have e : fvAssign f (^∀ p) = ^∀ (fvAssign f p) := fvAssign_all hpF.isUFormula
  have hN : ∀ r, ¬IsPartialInstance E (r + 1) (fvAssign f (^∀ p)) :=
    not_isPartialInstance_succ (by rw [e]; simp [qqAll, qqExs])
  have hR := isReadable_of_admissible hE (hadm _ hp) hN
  rw [e] at hR
  by_cases ht : ReadableSatisfaction k D (^∀ p) f
  · exact ⟨_, hp, hN, ht⟩
  rw [ReadableSatisfaction, e, ReadableTruth.all_iff hR hpF.fvAssign, not_forall] at ht
  obtain ⟨x, hx⟩ := ht
  have hsh : ∀ q ∈ s, fvAssign (x ∷ f) (shift ℒₒᵣ q) = fvAssign f q := by
    intro q hq
    exact fvAssign_shift (hs q hq).isUFormula
  have hfree : fvAssign (x ∷ f) (free ℒₒᵣ p) = substs1 ℒₒᵣ (numeral x) (fvAssign f p) :=
    fvAssign_free hpF
  have hadm' : ∀ ψ ∈ insert (free ℒₒᵣ p) (setShift ℒₒᵣ s),
      Admissible k D E (fvAssign (x ∷ f) ψ) := by
    apply admissible_insert
    · rw [hfree]
      exact .inl (hR.substs1_of_all (numeral_semiterm 0 x) hpF.fvAssign)
    · intro ψ hψ
      obtain ⟨q, hq, rfl⟩ := mem_setShift_iff.mp hψ
      rw [hsh q hq]
      exact hadm q hq
  obtain ⟨ψ, hψ, hψN, hψT⟩ :=
    hasWitness_of_insert (ih (x ∷ f) hadm') (by rwa [ReadableSatisfaction, hfree])
  obtain ⟨q, hq, rfl⟩ := mem_setShift_iff.mp hψ
  rw [hsh q hq] at hψN
  exact ⟨q, hq, hψN, ReadableSatisfaction.shift_iff.mp hψT⟩

private lemma hasWitness_of_exs_of_isPartialInstance (hE : ∀ e ∈ E, IsFalseBlock k D e)
    {s p t f q r : V} (hpq : fvAssign f p = q) (ht : IsSemiterm ℒₒᵣ 0 t)
    (hinst : ∀ u, IsSemiterm ℒₒᵣ 0 u → IsPartialInstance E r (substs1 ℒₒᵣ u q))
    (et : fvAssign f (substs1 ℒₒᵣ t p) = substs1 ℒₒᵣ (termFvAssign f t) (fvAssign f p))
    (hadm : ∀ ψ ∈ s, Admissible k D E (fvAssign f ψ))
    (ih : (∀ ψ ∈ insert (substs1 ℒₒᵣ t p) s, Admissible k D E (fvAssign f ψ)) →
      HasWitness k D E (insert (substs1 ℒₒᵣ t p) s) f) :
    HasWitness k D E s f := by
  have hnew : IsPartialInstance E r (fvAssign f (substs1 ℒₒᵣ t p)) := by
    rw [et, hpq]
    exact hinst _ ht.termFvAssign
  obtain ⟨ψ, hψ, hψN, hψT⟩ := ih (admissible_insert (.inr ⟨r, hnew⟩) hadm)
  rcases mem_bitInsert_iff.mp hψ with rfl | hψ
  · rcases zero_or_succ r with rfl | ⟨r, rfl⟩
    · exact absurd hψT (hnew.zero hE).2
    · exact absurd hnew (hψN r)
  · exact ⟨ψ, hψ, hψN, hψT⟩

private lemma hasWitness_of_exs (hE : ∀ e ∈ E, IsFalseBlock k D e) {s p t f : V}
    (hs : IsFormulaSet ℒₒᵣ s) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hadm : ∀ ψ ∈ s, Admissible k D E (fvAssign f ψ))
    (ih : (∀ ψ ∈ insert (substs1 ℒₒᵣ t p) s, Admissible k D E (fvAssign f ψ)) →
      HasWitness k D E (insert (substs1 ℒₒᵣ t p) s) f) :
    HasWitness k D E s f := by
  have hpF : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hp
  have e : fvAssign f (^∃ p) = ^∃ (fvAssign f p) := fvAssign_exs hpF.isUFormula
  have et : fvAssign f (substs1 ℒₒᵣ t p) = substs1 ℒₒᵣ (termFvAssign f t) (fvAssign f p) :=
    fvAssign_substs1 ht hpF
  by_cases hφ : ∃ r, IsPartialInstance E (r + 1) (fvAssign f (^∃ p))
  · obtain ⟨r, hr⟩ := hφ
    obtain ⟨q, hq, -, hinst⟩ := hr.succ
    rw [e, qqExs_inj] at hq
    exact hasWitness_of_exs_of_isPartialInstance hE hq ht hinst et hadm ih
  rw [not_exists] at hφ
  have hR := isReadable_of_admissible hE (hadm _ hp) hφ
  rw [e] at hR
  have hnew : IsReadable k D (fvAssign f (substs1 ℒₒᵣ t p)) := by
    rw [et]
    exact hR.substs1_of_exs ht.termFvAssign hpF.fvAssign
  obtain ⟨ψ, hψ, hψN, hψT⟩ := ih (admissible_insert (.inl hnew) hadm)
  rcases mem_bitInsert_iff.mp hψ with rfl | hψ
  · rw [ReadableSatisfaction, et] at hψT
    exact ⟨_, hp, hφ, by
      rw [ReadableSatisfaction, e]
      exact ReadableTruth.exs_of_substs1 hR hpF.fvAssign ht.termFvAssign hψT⟩
  · exact ⟨ψ, hψ, hψN, hψT⟩

private lemma hasWitness_of_shift {Γ f : V} (hΓ : IsFormulaSet ℒₒᵣ Γ)
    (hadm : ∀ ψ ∈ setShift ℒₒᵣ Γ, Admissible k D E (fvAssign f ψ))
    (ih : ∀ g, (∀ ψ ∈ Γ, Admissible k D E (fvAssign g ψ)) → HasWitness k D E Γ g) :
    HasWitness k D E (setShift ℒₒᵣ Γ) f := by
  obtain ⟨b, g, hfg⟩ := exists_forall_nth_eq_adjoin f
  have hsh : ∀ q ∈ Γ, fvAssign f (shift ℒₒᵣ q) = fvAssign g q := by
    intro q hq
    rw [fvAssign_congr hfg, fvAssign_shift (hΓ q hq).isUFormula]
  have hadm' : ∀ ψ ∈ Γ, Admissible k D E (fvAssign g ψ) := by
    intro ψ hψ
    rw [← hsh ψ hψ]
    exact hadm _ (shift_mem_setShift hψ)
  obtain ⟨ψ, hψ, hψN, hψT⟩ := ih g hadm'
  exact ⟨_, shift_mem_setShift hψ, by rwa [hsh ψ hψ],
    (ReadableSatisfaction.congr hfg).mpr (ReadableSatisfaction.shift_iff.mpr hψT)⟩

private lemma hasWitness_definable :
    𝚷ᴬ_[k + 1].DefinablePred fun d : V ↦ ∀ f, CutFreeDerivation (∅ : Theory ℒₒᵣ) d →
      (∀ ψ ∈ fstIdx d, Admissible k D E (fvAssign f ψ)) → HasWitness k D E (fstIdx d) f := by
  unfold Admissible HasWitness
  definability

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(k + 1)]

private lemma IsPartialInstance.readableTruth_neg (hE : ∀ e ∈ E, IsFalseBlock k D e) {r φ : V}
    (h : IsPartialInstance E r φ) (hn : IsReadable k D (neg ℒₒᵣ φ)) :
    ReadableTruth k D (neg ℒₒᵣ φ) := by
  induction r using InductionOnHierarchy.succ_induction_sigma' (V := V) 𝚷 (k + 1)
    generalizing φ with
  | definable => definability
  | zero =>
    obtain ⟨hr, hf⟩ := h.zero hE
    exact (ReadableTruth.neg_iff hr hn h.isFormula.isUFormula).mpr hf
  | succ r ih =>
    obtain ⟨p, rfl, hp, hinst⟩ := h.succ
    rw [neg_ex hp.isUFormula] at hn ⊢
    apply (ReadableTruth.all_iff hn hp.neg).mpr
    intro x
    have e : substs1 ℒₒᵣ (numeral x) (neg ℒₒᵣ p) = neg ℒₒᵣ (substs1 ℒₒᵣ (numeral x) p) :=
      substs_neg hp (by simp : IsSemitermVec ℒₒᵣ 1 0 (?[numeral x] : V))
    have hx := hn.substs1_of_all (m := 0) (numeral_semiterm 0 x) hp.neg
    rw [e] at hx ⊢
    exact ih (hinst _ (numeral_semiterm 0 x)) hx

private lemma hasWitness_of_axL (hE : ∀ e ∈ E, IsFalseBlock k D e) {s p f : V}
    (hs : IsFormulaSet ℒₒᵣ s) (hp : p ∈ s) (hnp : neg ℒₒᵣ p ∈ s)
    (hadm : ∀ ψ ∈ s, Admissible k D E (fvAssign f ψ)) :
    HasWitness k D E s f := by
  have hpU : IsUFormula ℒₒᵣ (fvAssign f p) := (hs p hp).isUFormula.fvAssign
  have e : fvAssign f (neg ℒₒᵣ p) = neg ℒₒᵣ (fvAssign f p) := fvAssign_neg (hs p hp).isUFormula
  have h₂ := hadm _ hnp
  rw [e] at h₂
  by_cases h₁ : ∃ r, IsPartialInstance E (r + 1) (fvAssign f p)
  · obtain ⟨r, hr⟩ := h₁
    obtain ⟨q, hq, hqF, -⟩ := hr.succ
    have hN : ∀ r, ¬IsPartialInstance E (r + 1) (neg ℒₒᵣ (fvAssign f p)) :=
      not_isPartialInstance_succ (by rw [hq, neg_ex hqF.isUFormula]; simp [qqAll, qqExs])
    exact ⟨_, hnp, by rwa [e], by
      rw [ReadableSatisfaction, e]
      exact hr.readableTruth_neg hE (isReadable_of_admissible hE h₂ hN)⟩
  rw [not_exists] at h₁
  have hR₁ := isReadable_of_admissible hE (hadm p hp) h₁
  by_cases h₂' : ∃ r, IsPartialInstance E (r + 1) (neg ℒₒᵣ (fvAssign f p))
  · obtain ⟨r, hr⟩ := h₂'
    have h := hr.readableTruth_neg hE (by rwa [hpU.neg_neg])
    rw [hpU.neg_neg] at h
    exact ⟨p, hp, h₁, h⟩
  rw [not_exists] at h₂'
  have hR₂ := isReadable_of_admissible hE h₂ h₂'
  by_cases ht : ReadableSatisfaction k D p f
  · exact ⟨p, hp, h₁, ht⟩
  exact ⟨_, hnp, by rwa [e], by
    rw [ReadableSatisfaction, e]
    exact (ReadableTruth.neg_iff hR₁ hR₂ hpU).mpr ht⟩

private lemma hasWitness_aux (hE : ∀ e ∈ E, IsFalseBlock k D e) :
    ∀ d f : V, CutFreeDerivation (∅ : Theory ℒₒᵣ) d →
      (∀ ψ ∈ fstIdx d, Admissible k D E (fvAssign f ψ)) → HasWitness k D E (fstIdx d) f := by
  intro d
  induction d using InductionOnHierarchy.order_induction_sigma' (V := V) 𝚷 (k + 1) with
  | definable => exact hasWitness_definable
  | ind d ih =>
    intro f hd hadm
    have ih' : ∀ d₀ < d, ∀ s, CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d₀ s → ∀ g,
        (∀ ψ ∈ s, Admissible k D E (fvAssign g ψ)) → HasWitness k D E s g := by
      rintro d₀ hd₀ s ⟨rfl, hd₀'⟩ g hg
      exact ih d₀ hd₀ g hd₀' hg
    have hs := hd.isFormulaSet
    rcases hd.case.2 with (⟨s, p, rfl, hp, hnp⟩ | ⟨s, rfl, hv⟩ |
      ⟨s, p, q, dp, dq, rfl, hpq, hdp, hdq⟩ | ⟨s, p, q, d₀, rfl, hpq, hd₀⟩ |
      ⟨s, p, d₀, rfl, hp, hd₀⟩ | ⟨s, p, t, d₀, rfl, hp, ht, hd₀⟩ |
      ⟨s, d₀, rfl, hsub, hd₀⟩ | ⟨s, d₀, rfl, rfl, hd₀⟩ | ⟨s, p, w, rfl, -, -, hw⟩)
    · rw [fstIdx_axL] at hs hadm ⊢
      exact hasWitness_of_axL hE hs hp hnp hadm
    · rw [fstIdx_verumIntro] at hadm ⊢
      exact ⟨_, hv, not_isPartialInstance_succ (by rw [fvAssign_verum]; simp [qqVerum, qqExs]),
        by simp⟩
    · rw [fstIdx_andIntro] at hs hadm ⊢
      exact hasWitness_of_and hE hs hpq hadm (ih' dp (dp_lt_andIntro _ _ _ _ _) _ hdp f)
        (ih' dq (dq_lt_andIntro _ _ _ _ _) _ hdq f)
    · rw [fstIdx_orIntro] at hs hadm ⊢
      exact hasWitness_of_or hE hs hpq hadm (ih' d₀ (d_lt_orIntro _ _ _ _) _ hd₀ f)
    · rw [fstIdx_allIntro] at hs hadm ⊢
      exact hasWitness_of_all hE hs hp hadm (ih' d₀ (s_lt_allIntro _ _ _) _ hd₀)
    · rw [fstIdx_exsIntro] at hs hadm ⊢
      exact hasWitness_of_exs hE hs hp ht hadm (ih' d₀ (d_lt_exsIntro _ _ _ _) _ hd₀ f)
    · rw [fstIdx_wkRule] at hadm ⊢
      obtain ⟨ψ, hψ, hψN, hψT⟩ := ih d₀ (d_lt_wkRule _ _) f hd₀ (fun ψ hψ ↦ hadm ψ (hsub hψ))
      exact ⟨ψ, hsub hψ, hψN, hψT⟩
    · rw [fstIdx_shiftRule] at hadm ⊢
      exact hasWitness_of_shift hd₀.isFormulaSet hadm (ih d₀ (d_lt_shiftRule _ _) · hd₀)
    · exact absurd hw Theory.not_isAxiomWitness_empty

/-- A sequent of blocks of existential quantifiers whose readable matrices have only false
instances has no cut-free derivation in pure logic.
- [HP98, Theorem I.4.33]
- [Kay91, Exercise 10.8] -/
theorem not_cutFreeDerivable_of_isFalseBlock (hE : ∀ e ∈ E, IsFalseBlock k D e) :
    ¬CutFreeDerivable (∅ : Theory ℒₒᵣ) E := by
  rintro ⟨d, rfl, hd⟩
  have key : ∀ e ∈ fstIdx d, fvAssign 0 e = e ∧ ∃ m, IsPartialInstance (fstIdx d) m e := by
    intro e he
    obtain ⟨m, χ, rfl, hχ, hmax, -, -⟩ := hE e he
    exact ⟨by rw [fvAssign_qqExss hχ.isSemiformula.isUFormula, fvAssign_eq_self hχ],
      m, .of_mem hχ.isSemiformula hmax he⟩
  obtain ⟨e, he, hN, hT⟩ := hasWitness_aux hE d 0 hd (by
    intro e he
    rw [(key e he).1]
    exact Or.inr (key e he).2)
  obtain ⟨hfix, m, hm⟩ := key e he
  rw [hfix] at hN
  rw [ReadableSatisfaction, hfix] at hT
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · exact (hm.zero hE).2 hT
  · exact hN m hm

/-- A sequent of blocks of existential quantifiers whose readable matrices have only false
instances has no derivation in pure logic.
- [HP98, Theorem I.4.33]
- [Kay91, Exercise 10.8] -/
theorem not_derivable_of_isFalseBlock (hE : ∀ e ∈ E, IsFalseBlock k D e) :
    ¬Derivable (∅ : Theory ℒₒᵣ) E :=
  fun h ↦ not_cutFreeDerivable_of_isFalseBlock hE h.cutFree

end FalseBlock

section ComplexitySoundness

/-- Some formula of `s` is satisfied under `ComplexitySatisfied N` once its free variables are
assigned by `f`. -/
private def HasSatisfied (N : ℕ) (s f : V) : Prop :=
  ∃ p ∈ s, ComplexitySatisfied N 0 (fvAssign f p)

variable {N : ℕ} {s p q f : V}

private lemma hasSatisfied_of_insert (h : HasSatisfied N (insert p s) f)
    (hp : ¬ComplexitySatisfied N 0 (fvAssign f p)) : HasSatisfied N s f := by
  obtain ⟨r, hr, hrT⟩ := h
  rcases mem_bitInsert_iff.mp hr with rfl | hr
  · exact absurd hrT hp
  · exact ⟨r, hr, hrT⟩

private lemma formulaComplexity_insert_le (hp : formulaComplexity ℒₒᵣ p ≤ N)
    (hs : ∀ r ∈ s, formulaComplexity ℒₒᵣ r ≤ N) :
    ∀ r ∈ insert p s, formulaComplexity ℒₒᵣ r ≤ N := by
  intro r hr
  rcases mem_bitInsert_iff.mp hr with rfl | hr <;> grind

private lemma formulaComplexity_fvAssign_le (hs : IsFormulaSet ℒₒᵣ s) (hp : p ∈ s)
    (hb : ∀ r ∈ s, formulaComplexity ℒₒᵣ r ≤ N) : formulaComplexity ℒₒᵣ (fvAssign f p) ≤ N := by
  rw [formulaComplexity_fvAssign (hs p hp).isUFormula]
  exact hb p hp

private lemma hasSatisfied_of_and (hs : IsFormulaSet ℒₒᵣ s) (hpq : p ^⋏ q ∈ s)
    (hb : ∀ r ∈ s, formulaComplexity ℒₒᵣ r ≤ N)
    (ihp : (∀ r ∈ insert p s, formulaComplexity ℒₒᵣ r ≤ N) → HasSatisfied N (insert p s) f)
    (ihq : (∀ r ∈ insert q s, formulaComplexity ℒₒᵣ r ≤ N) → HasSatisfied N (insert q s) f) :
    HasSatisfied N s f := by
  have hF : IsFormula ℒₒᵣ p ∧ IsFormula ℒₒᵣ q := by simpa using hs _ hpq
  have e : fvAssign f (p ^⋏ q) = fvAssign f p ^⋏ fvAssign f q :=
    fvAssign_and hF.1.isUFormula hF.2.isUFormula
  have hc := hb _ hpq
  have hc' : formulaComplexity ℒₒᵣ (fvAssign f p ^⋏ fvAssign f q) ≤ N := by
    rwa [← e, formulaComplexity_fvAssign (hs _ hpq).isUFormula]
  by_cases ht : ComplexitySatisfied N 0 (fvAssign f (p ^⋏ q))
  · exact ⟨_, hpq, ht⟩
  rw [e, ComplexitySatisfied.and_iff hF.1.isUFormula.fvAssign hF.2.isUFormula.fvAssign hc',
    not_and_or] at ht
  rw [formulaComplexity_and hF.1.isUFormula hF.2.isUFormula] at hc
  obtain ⟨hp, hq⟩ := max_le_iff.mp (le_self_add.trans hc)
  rcases ht with ht | ht
  · exact hasSatisfied_of_insert (ihp (formulaComplexity_insert_le hp hb)) ht
  · exact hasSatisfied_of_insert (ihq (formulaComplexity_insert_le hq hb)) ht

private lemma hasSatisfied_of_or (hs : IsFormulaSet ℒₒᵣ s) (hpq : p ^⋎ q ∈ s)
    (hb : ∀ r ∈ s, formulaComplexity ℒₒᵣ r ≤ N)
    (ih : (∀ r ∈ insert p (insert q s), formulaComplexity ℒₒᵣ r ≤ N) →
      HasSatisfied N (insert p (insert q s)) f) :
    HasSatisfied N s f := by
  have hF : IsFormula ℒₒᵣ p ∧ IsFormula ℒₒᵣ q := by simpa using hs _ hpq
  have e : fvAssign f (p ^⋎ q) = fvAssign f p ^⋎ fvAssign f q :=
    fvAssign_or hF.1.isUFormula hF.2.isUFormula
  have hc := hb _ hpq
  have hc' : formulaComplexity ℒₒᵣ (fvAssign f p ^⋎ fvAssign f q) ≤ N := by
    rwa [← e, formulaComplexity_fvAssign (hs _ hpq).isUFormula]
  by_cases ht : ComplexitySatisfied N 0 (fvAssign f (p ^⋎ q))
  · exact ⟨_, hpq, ht⟩
  rw [e, ComplexitySatisfied.or_iff hF.1.isUFormula.fvAssign hF.2.isUFormula.fvAssign hc',
    not_or] at ht
  rw [formulaComplexity_or hF.1.isUFormula hF.2.isUFormula] at hc
  obtain ⟨hp, hq⟩ := max_le_iff.mp (le_self_add.trans hc)
  exact hasSatisfied_of_insert (hasSatisfied_of_insert
    (ih (formulaComplexity_insert_le hp (formulaComplexity_insert_le hq hb))) ht.1) ht.2

private lemma hasSatisfied_of_all (hs : IsFormulaSet ℒₒᵣ s) (hp : ^∀ p ∈ s)
    (hb : ∀ r ∈ s, formulaComplexity ℒₒᵣ r ≤ N)
    (ih : ∀ g, (∀ r ∈ insert (free ℒₒᵣ p) (setShift ℒₒᵣ s), formulaComplexity ℒₒᵣ r ≤ N) →
      HasSatisfied N (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)) g) :
    HasSatisfied N s f := by
  have hpF : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hp
  have hc := hb _ hp
  have hc' := formulaComplexity_fvAssign_le (f := f) hs hp hb
  by_cases ht : ComplexitySatisfied N 0 (fvAssign f (^∀ p))
  · use ^∀ p, hp
  rw [fvAssign_all hpF.isUFormula] at ht hc'
  rw [ComplexitySatisfied.all_iff hpF.fvAssign.isUFormula hc', not_forall] at ht
  obtain ⟨x, hx⟩ := ht
  have hsh : ∀ q ∈ s, fvAssign (x ∷ f) (shift ℒₒᵣ q) = fvAssign f q :=
    fun q hq ↦ fvAssign_shift (hs q hq).isUFormula
  have hfree : fvAssign (x ∷ f) (free ℒₒᵣ p) = substs1 ℒₒᵣ (numeral x) (fvAssign f p) :=
    fvAssign_free hpF
  have hb' : ∀ r ∈ insert (free ℒₒᵣ p) (setShift ℒₒᵣ s), formulaComplexity ℒₒᵣ r ≤ N := by
    apply formulaComplexity_insert_le
    · rw [fomulaComplexity_free hpF]
      rw [formulaComplexity_all hpF.isUFormula] at hc
      exact le_self_add.trans hc
    · intro r hr
      obtain ⟨q, hq, rfl⟩ := mem_setShift_iff.mp hr
      rw [formulaComplexity_shift (hs q hq).isUFormula]
      exact hb q hq
  obtain ⟨r, hr, hrT⟩ := hasSatisfied_of_insert (ih (x ∷ f) hb') (by
    rw [hfree, substs1, ComplexitySatisfied.subst (m := 0) (by simp) hpF.fvAssign]
    simpa using hx)
  obtain ⟨q, hq, rfl⟩ := mem_setShift_iff.mp hr
  rw [hsh q hq] at hrT
  exact ⟨q, hq, hrT⟩

private lemma hasSatisfied_of_exs {t : V} (hs : IsFormulaSet ℒₒᵣ s) (hp : ^∃ p ∈ s)
    (ht : IsTerm ℒₒᵣ t) (hb : ∀ r ∈ s, formulaComplexity ℒₒᵣ r ≤ N)
    (ih : (∀ r ∈ insert (substs1 ℒₒᵣ t p) s, formulaComplexity ℒₒᵣ r ≤ N) →
      HasSatisfied N (insert (substs1 ℒₒᵣ t p) s) f) :
    HasSatisfied N s f := by
  have hpF : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hp
  have et : fvAssign f (substs1 ℒₒᵣ t p) = substs1 ℒₒᵣ (termFvAssign f t) (fvAssign f p) :=
    fvAssign_substs1 ht hpF
  have hc := hb _ hp
  have hb' : ∀ r ∈ insert (substs1 ℒₒᵣ t p) s, formulaComplexity ℒₒᵣ r ≤ N := by
    apply formulaComplexity_insert_le _ hb
    rw [fomulaComplexity_substs1 hpF ht]
    rw [formulaComplexity_ex hpF.isUFormula] at hc
    exact le_self_add.trans hc
  obtain ⟨r, hr, hrT⟩ := ih hb'
  rcases mem_bitInsert_iff.mp hr with rfl | hr
  · have hc' := formulaComplexity_fvAssign_le (f := f) hs hp hb
    rw [fvAssign_exs hpF.isUFormula] at hc'
    rw [et, substs1, ComplexitySatisfied.subst (m := 0) (by simp [ht.termFvAssign])
      hpF.fvAssign, termValVec_cons₁ ht.termFvAssign.isUTerm] at hrT
    use ^∃ p, hp
    rw [fvAssign_exs hpF.isUFormula]
    exact (ComplexitySatisfied.exs_iff hpF.fvAssign.isUFormula hc').mpr ⟨_, hrT⟩
  · exact ⟨r, hr, hrT⟩

private lemma hasSatisfied_of_shift {Γ : V} (hΓ : IsFormulaSet ℒₒᵣ Γ)
    (hb : ∀ r ∈ setShift ℒₒᵣ Γ, formulaComplexity ℒₒᵣ r ≤ N)
    (ih : ∀ g, (∀ r ∈ Γ, formulaComplexity ℒₒᵣ r ≤ N) → HasSatisfied N Γ g) :
    HasSatisfied N (setShift ℒₒᵣ Γ) f := by
  obtain ⟨b, g, hfg⟩ := exists_forall_nth_eq_adjoin f
  have hsh : ∀ q ∈ Γ, fvAssign f (shift ℒₒᵣ q) = fvAssign g q := by
    intro q hq
    rw [fvAssign_congr hfg, fvAssign_shift (hΓ q hq).isUFormula]
  obtain ⟨r, hr, hrT⟩ := ih g fun r hr ↦ by
    simpa [formulaComplexity_shift (hΓ r hr).isUFormula] using hb _ (shift_mem_setShift hr)
  exact ⟨_, shift_mem_setShift hr, by rwa [hsh r hr]⟩

private lemma hasSatisfied_of_axL (hs : IsFormulaSet ℒₒᵣ s) (hp : p ∈ s) (hnp : neg ℒₒᵣ p ∈ s)
    (hb : ∀ r ∈ s, formulaComplexity ℒₒᵣ r ≤ N) : HasSatisfied N s f := by
  have hpU : IsUFormula ℒₒᵣ p := (hs p hp).isUFormula
  by_cases ht : ComplexitySatisfied N 0 (fvAssign f p)
  · use p, hp
  · use neg ℒₒᵣ p, hnp
    rw [fvAssign_neg hpU, ComplexitySatisfied.neg_iff hpU.fvAssign
      (formulaComplexity_fvAssign_le hs hp hb)]
    exact ht

private lemma hasSatisfied_definable :
    𝚷ᴬ_[N + 1].DefinablePred fun d : V ↦ ∀ f, CutFreeDerivation (∅ : Theory ℒₒᵣ) d →
      (∀ r ∈ fstIdx d, formulaComplexity ℒₒᵣ r ≤ N) → HasSatisfied N (fstIdx d) f := by
  unfold HasSatisfied
  definability

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(N + 1)]

private lemma hasSatisfied_aux :
    ∀ d f : V, CutFreeDerivation (∅ : Theory ℒₒᵣ) d →
      (∀ r ∈ fstIdx d, formulaComplexity ℒₒᵣ r ≤ N) → HasSatisfied N (fstIdx d) f := by
  intro d
  induction d using InductionOnHierarchy.order_induction_sigma' (V := V) 𝚷 (N + 1) with
  | definable => exact hasSatisfied_definable
  | ind d ih =>
    intro f hd hb
    have ih' : ∀ d₀ < d, ∀ s, CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d₀ s → ∀ g,
        (∀ r ∈ s, formulaComplexity ℒₒᵣ r ≤ N) → HasSatisfied N s g := by
      rintro d₀ hd₀ s ⟨rfl, hd₀'⟩ g hg
      exact ih d₀ hd₀ g hd₀' hg
    have hs := hd.isFormulaSet
    rcases hd.case.2 with (⟨s, p, rfl, hp, hnp⟩ | ⟨s, rfl, hv⟩ |
      ⟨s, p, q, dp, dq, rfl, hpq, hdp, hdq⟩ | ⟨s, p, q, d₀, rfl, hpq, hd₀⟩ |
      ⟨s, p, d₀, rfl, hp, hd₀⟩ | ⟨s, p, t, d₀, rfl, hp, ht, hd₀⟩ |
      ⟨s, d₀, rfl, hsub, hd₀⟩ | ⟨s, d₀, rfl, rfl, hd₀⟩ | ⟨s, p, w, rfl, -, -, hw⟩)
    · rw [fstIdx_axL] at hs hb ⊢
      exact hasSatisfied_of_axL hs hp hnp hb
    · rw [fstIdx_verumIntro] at hb ⊢
      exact ⟨_, hv, by simp⟩
    · rw [fstIdx_andIntro] at hs hb ⊢
      exact hasSatisfied_of_and hs hpq hb (ih' dp (dp_lt_andIntro _ _ _ _ _) _ hdp f)
        (ih' dq (dq_lt_andIntro _ _ _ _ _) _ hdq f)
    · rw [fstIdx_orIntro] at hs hb ⊢
      exact hasSatisfied_of_or hs hpq hb (ih' d₀ (d_lt_orIntro _ _ _ _) _ hd₀ f)
    · rw [fstIdx_allIntro] at hs hb ⊢
      exact hasSatisfied_of_all hs hp hb (ih' d₀ (s_lt_allIntro _ _ _) _ hd₀)
    · rw [fstIdx_exsIntro] at hs hb ⊢
      exact hasSatisfied_of_exs hs hp ht hb (ih' d₀ (d_lt_exsIntro _ _ _ _) _ hd₀ f)
    · rw [fstIdx_wkRule] at hb ⊢
      obtain ⟨r, hr, hrT⟩ := ih d₀ (d_lt_wkRule _ _) f hd₀ fun r hr ↦ hb r (hsub hr)
      exact ⟨r, hsub hr, hrT⟩
    · rw [fstIdx_shiftRule] at hb ⊢
      exact hasSatisfied_of_shift hd₀.isFormulaSet hb (ih d₀ (d_lt_shiftRule _ _) · hd₀)
    · exact absurd hw Theory.not_isAxiomWitness_empty

/-- A sequent of codes of sentences of complexity at most `N` derivable in pure logic contains the
code of a true sentence.
- [HP98, Corollary I.4.34] -/
theorem Derivable.exists_models (h : Derivable (∅ : Theory ℒₒᵣ) s)
    (hs : ∀ r ∈ s, ∃ σ : ArithmeticSentence, σ.complexity ≤ N ∧ r = ⌜σ⌝) :
    ∃ σ : ArithmeticSentence, (⌜σ⌝ : V) ∈ s ∧ V↓[ℒₒᵣ] ⊧ σ := by
  obtain ⟨d, rfl, hd⟩ := h.cutFree
  obtain ⟨r, hr, hrT⟩ := hasSatisfied_aux d 0 hd fun r hr ↦ by
    obtain ⟨σ, hσ, rfl⟩ := hs r hr
    simpa using hσ
  obtain ⟨σ, hσ, rfl⟩ := hs r hr
  use σ, hr
  rw [fvAssign_quote] at hrT
  exact (ComplexitySatisfied.quote_sentence_iff hσ).mp hrT

end ComplexitySoundness

section InductionAxiom

/-- `K(t)` inside the two quantifiers `∀x ∃y`: the instance of `Z` by `t` for the induction
variable, with the parameters of `Z` moved past `x` and `y`. -/
noncomputable def prenexInductionAtom (m Z t : V) : V := subst ℒₒᵣ (t ∷ bvarVec 2 m) Z

/-- `¬K(0) ∨ ((K(y) ∧ ¬K(y + 1)) ∨ K(x))`, where `y` and `x` are the bound variables `0` and `1`. -/
noncomputable def prenexInductionMatrix (m Z : V) : V :=
  neg ℒₒᵣ (prenexInductionAtom m Z (numeral 0)) ^⋎
    ((prenexInductionAtom m Z ^#0 ^⋏ neg ℒₒᵣ (prenexInductionAtom m Z (^#0 ^+ numeral 1))) ^⋎
      prenexInductionAtom m Z ^#1)

/-- The prenex form `∀p⃗ ∀x ∃y (¬K(0) ∨ ((K(y) ∧ ¬K(y + 1)) ∨ K(x)))` of the induction axiom of `Z`,
with a block of `m` universal quantifiers over the parameters.
- [HP98, Lemma I.2.4] -/
noncomputable def prenexInductionAxiom (m Z : V) : V :=
  qqAlls (^∀ ^∃ prenexInductionMatrix m Z) m

/-- `Z` is a prenex `𝚺ᴬ_[n]` formula without free variables, whose bound variable `0` is the
induction variable and whose bound variables `1, …, m` are the parameters. -/
def IsInductionMatrix (n : ℕ) (m Z : V) : Prop :=
  (ℒₒᵣ).IsSemisentence (m + 1) Z ∧ IsPrenexHierarchy 𝚺 n Z

instance prenexInductionAtom.definable :
    𝚺ᴬ₁-Function₃ (prenexInductionAtom : V → V → V → V) := by
  unfold prenexInductionAtom
  definability

instance prenexInductionMatrix.definable :
    𝚺ᴬ₁-Function₂ (prenexInductionMatrix : V → V → V) := by
  unfold prenexInductionMatrix
  definability

instance prenexInductionAxiom.definable : 𝚺ᴬ₁-Function₂ (prenexInductionAxiom : V → V → V) := by
  unfold prenexInductionAxiom
  definability

instance IsInductionMatrix.definable (n : ℕ) :
    𝚫ᴬ₁-Relation (IsInductionMatrix n : V → V → Prop) := by
  unfold IsInductionMatrix
  definability

variable {n k : ℕ} {m Z : V}

lemma IsInductionMatrix.isSemiformula (h : IsInductionMatrix n m Z) :
    IsSemiformula ℒₒᵣ (m + 1) Z := h.1.isSemiformula

private lemma isSemitermVec_cons_bvarVec {t : V} (ht : IsSemiterm ℒₒᵣ (m + 2) t) :
    IsSemitermVec ℒₒᵣ (m + 1) (m + 2) (t ∷ bvarVec 2 m) :=
  IsSemitermVec.cons_iff.mpr ⟨ht, IsSemitermVec.bvarVec (by rw [add_comm])⟩

private lemma isSemiformula_prenexInductionAtom (hZ : IsSemiformula ℒₒᵣ (m + 1) Z) {t : V}
    (ht : IsSemiterm ℒₒᵣ (m + 2) t) : IsSemiformula ℒₒᵣ (m + 2) (prenexInductionAtom m Z t) :=
  hZ.subst (isSemitermVec_cons_bvarVec ht)

private lemma isSemisentence_prenexInductionAtom (hZ : (ℒₒᵣ).IsSemisentence (m + 1) Z) {t : V}
    (ht : (ℒₒᵣ).IsClosedSemiterm (m + 2) t) :
    (ℒₒᵣ).IsSemisentence (m + 2) (prenexInductionAtom m Z t) := by
  apply Language.IsSemisentence.of_shift_eq
    (isSemiformula_prenexInductionAtom hZ.isSemiformula ht.isSemiterm)
  have hw := isSemitermVec_cons_bvarVec ht.isSemiterm
  rw [prenexInductionAtom, shift_substs hZ.isSemiformula hw, hZ.shift_eq]
  congr 1
  apply nth_ext' (m + 1) (by simp [hw.isUTerm]) (by simp)
  intro i hi
  rw [nth_termShiftVec hw.isUTerm hi]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simpa using ht.termShift_eq
  · simp [nth_bvarVec 2 m i (by simpa using hi)]

private lemma isSemiterm_bvar_zero : IsSemiterm ℒₒᵣ (m + 2) (^#0 : V) := by simp

private lemma isSemiterm_bvar_one : IsSemiterm ℒₒᵣ (m + 2) (^#1 : V) :=
  IsSemiterm.bvar.mpr <| lt_of_lt_of_le one_lt_two le_add_self

private lemma isSemiterm_succ_bvar_zero : IsSemiterm ℒₒᵣ (m + 2) (^#0 ^+ numeral 1 : V) := by
  simp [Arithmetic.qqAdd]

lemma isSemiformula_prenexInductionMatrix (hZ : IsSemiformula ℒₒᵣ (m + 1) Z) :
    IsSemiformula ℒₒᵣ (m + 2) (prenexInductionMatrix m Z) := by
  have hA {t : V} (ht : IsSemiterm ℒₒᵣ (m + 2) t) := isSemiformula_prenexInductionAtom hZ ht
  simp only [prenexInductionMatrix, IsSemiformula.or, IsSemiformula.and, IsSemiformula.neg_iff]
  exact ⟨hA (numeral_semiterm _ _), ⟨hA isSemiterm_bvar_zero, hA isSemiterm_succ_bvar_zero⟩,
    hA isSemiterm_bvar_one⟩

lemma termShift_succ_bvar_zero :
    termShift ℒₒᵣ (^#0 ^+ numeral 1 : V) = ^#0 ^+ numeral 1 := by
  have hv : IsSemitermVec ℒₒᵣ 2 1 (?[^#0, numeral 1] : V) :=
    IsSemitermVec.doubleton.mpr ⟨by simp, numeral_semiterm 1 1⟩
  rw [Arithmetic.qqAdd, termShift_func (by simp) hv.isUTerm,
    termShiftVec_cons₂ (by simp) (Arithmetic.numeral_uterm 1), termShift_bvar,
    Arithmetic.numeral_shift]

lemma isSemisentence_prenexInductionMatrix (hZ : (ℒₒᵣ).IsSemisentence (m + 1) Z) :
    (ℒₒᵣ).IsSemisentence (m + 2) (prenexInductionMatrix m Z) := by
  simp only [prenexInductionMatrix, Language.IsSemisentence.or_iff, Language.IsSemisentence.and_iff,
    Language.IsSemisentence.neg_iff]
  have hA {t : V} (ht : (ℒₒᵣ).IsClosedSemiterm (m + 2) t) :=
    isSemisentence_prenexInductionAtom hZ ht
  exact ⟨hA (.numeral _ 0),
    ⟨hA (.of_termShift_eq isSemiterm_bvar_zero (termShift_bvar 0)),
      hA (.of_termShift_eq isSemiterm_succ_bvar_zero termShift_succ_bvar_zero)⟩,
    hA (.of_termShift_eq isSemiterm_bvar_one (termShift_bvar 1))⟩

lemma neg_prenexInductionAxiom (hZ : IsSemiformula ℒₒᵣ (m + 1) Z) :
    neg ℒₒᵣ (prenexInductionAxiom m Z) =
      qqExss (^∃ ^∀ neg ℒₒᵣ (prenexInductionMatrix m Z)) m := by
  have hM := isSemiformula_prenexInductionMatrix hZ
  rw [prenexInductionAxiom, neg_qqAlls (by simp [hM.isUFormula]),
    neg_all (by simp [hM.isUFormula]), neg_ex hM.isUFormula]

private lemma isSemitermVec_of_bvar_numeral {r v w : V} (hwl : len w = r + 1)
    (hwb : ∀ i < r, w.[i] = ^#i) (hwr : w.[r] = numeral v) : IsSemitermVec ℒₒᵣ (r + 1) r w := by
  apply IsSemitermVec.iff.mpr ⟨hwl, ?_⟩
  intro i hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hir | rfl
  · simp [hwb i hir, hir]
  · rw [hwr]
    exact numeral_semiterm _ _

private lemma isSemitermVec_qVec_qVec {r w : V} (hw : IsSemitermVec ℒₒᵣ (r + 1) r w) :
    IsSemitermVec ℒₒᵣ (r + 1 + 2) (r + 2) (qVec ℒₒᵣ (qVec ℒₒᵣ w)) := by
  have := hw.qVec.qVec
  rwa [show r + 1 + 1 + 1 = r + 1 + 2 by rw [add_assoc (r + 1), one_add_one_eq_two],
    show r + 1 + 1 = r + 2 by rw [add_assoc, one_add_one_eq_two]] at this

private lemma subst_qVec_qVec_prenexInductionAtom_succ {r v w t : V}
    (hZ : IsSemiformula ℒₒᵣ (r + 1 + 1) Z) (hwl : len w = r + 1) (hwb : ∀ i < r, w.[i] = ^#i)
    (hwr : w.[r] = numeral v) (ht : IsSemiterm ℒₒᵣ 2 t) :
    subst ℒₒᵣ (qVec ℒₒᵣ (qVec ℒₒᵣ w)) (prenexInductionAtom (r + 1) Z t) =
      prenexInductionAtom r (subst ℒₒᵣ (qVec ℒₒᵣ w) Z) t := by
  have hws := isSemitermVec_of_bvar_numeral hwl hwb hwr
  have ht₁ : IsSemiterm ℒₒᵣ (r + 1 + 2) t :=
    IsSemiterm.def.mpr ⟨ht.isUTerm, (IsSemiterm.def.mp ht).2.trans le_add_self⟩
  have ht₂ : IsSemiterm ℒₒᵣ (r + 2) t :=
    IsSemiterm.def.mpr ⟨ht.isUTerm, (IsSemiterm.def.mp ht).2.trans le_add_self⟩
  have hv₁ := isSemitermVec_cons_bvarVec ht₁
  have hv₂ := isSemitermVec_cons_bvarVec ht₂
  have hq : IsSemitermVec ℒₒᵣ (r + 1 + 1) (r + 1) (qVec ℒₒᵣ w) := hws.qVec
  have hqq := isSemitermVec_qVec_qVec hws
  rw [prenexInductionAtom, prenexInductionAtom, substs_substs hZ hqq hv₁, substs_substs hZ hv₂ hq]
  congr 1
  apply nth_ext' (r + 1 + 1) (hqq.termSubstVec hv₁).lh (hv₂.termSubstVec hq).lh
  intro i hi
  rw [nth_termSubstVec hv₁.isUTerm hi, nth_termSubstVec hq.isUTerm hi]
  rcases zero_or_succ i with rfl | ⟨k, rfl⟩
  · rw [nth_qVec_zero, termSubst_bvar, nth_adjoin_zero, nth_adjoin_zero]
    apply termSubst_eq_self ht
    intro i hi
    rcases zero_or_succ i with rfl | ⟨j, rfl⟩
    · exact nth_qVec_zero _
    · obtain rfl : j = 0 := by simpa [← one_add_one_eq_two] using hi
      rw [zero_add, ← zero_add 1, nth_qVec_succ hq.isUTerm (by simp), nth_qVec_zero,
        termBShift_bvar]
  · have hk : k < r + 1 := by simpa using hi
    have e₂ : (2 + k : V) = k + 1 + 1 := by rw [add_comm, add_assoc, one_add_one_eq_two]
    rw [nth_adjoin_succ, nth_bvarVec 2 (r + 1) k hk, termSubst_bvar, e₂,
      nth_qVec_succ hq.isUTerm (by simpa using hk), nth_qVec_succ hws.isUTerm hk]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hk) with hkr | rfl
    · rw [hwb k hkr, termBShift_bvar, termBShift_bvar, termSubst_bvar, nth_adjoin_succ,
        nth_bvarVec 2 r k hkr, e₂]
    · rw [hwr, Arithmetic.numeral_bShift, Arithmetic.numeral_bShift,
        Arithmetic.numeral_substs hv₂]

/-- Instantiating the outermost parameter of `Z` by the numeral `v`, for the vector
`w = (#0, …, #(r - 1), v)`. -/
lemma subst_qVec_qVec_prenexInductionMatrix {r v w : V} (hZ : IsSemiformula ℒₒᵣ (r + 1 + 1) Z)
    (hwl : len w = r + 1) (hwb : ∀ i < r, w.[i] = ^#i) (hwr : w.[r] = numeral v) :
    subst ℒₒᵣ (qVec ℒₒᵣ (qVec ℒₒᵣ w)) (prenexInductionMatrix (r + 1) Z) =
      prenexInductionMatrix r (subst ℒₒᵣ (qVec ℒₒᵣ w) Z) := by
  have hqq := isSemitermVec_qVec_qVec (isSemitermVec_of_bvar_numeral hwl hwb hwr)
  have hA {t : V} (ht : IsSemiterm ℒₒᵣ 2 t) :=
    isSemiformula_prenexInductionAtom hZ (IsSemiterm.def.mpr
      ⟨ht.isUTerm, (IsSemiterm.def.mp ht).2.trans (le_add_self : (2 : V) ≤ r + 1 + 2)⟩)
  have h₀ : IsSemiterm ℒₒᵣ 2 (numeral 0 : V) := numeral_semiterm _ _
  have h₁ : IsSemiterm ℒₒᵣ 2 (^#0 : V) := by simp
  have h₂ : IsSemiterm ℒₒᵣ 2 (^#0 ^+ numeral 1 : V) := by simp [Arithmetic.qqAdd]
  have h₃ : IsSemiterm ℒₒᵣ 2 (^#1 : V) := IsSemiterm.bvar.mpr one_lt_two
  have h₁₂ := IsSemiformula.and.mpr ⟨hA h₁, (hA h₂).neg⟩
  have e {t : V} (ht : IsSemiterm ℒₒᵣ 2 t) :=
    subst_qVec_qVec_prenexInductionAtom_succ hZ hwl hwb hwr ht
  rw [prenexInductionMatrix, prenexInductionMatrix,
    substs_or (hA h₀).neg.isUFormula (IsSemiformula.or.mpr ⟨h₁₂, hA h₃⟩).isUFormula,
    substs_or h₁₂.isUFormula (hA h₃).isUFormula,
    substs_and (hA h₁).isUFormula (hA h₂).neg.isUFormula, substs_neg (hA h₀) hqq,
    substs_neg (hA h₂) hqq, e h₀, e h₁, e h₂, e h₃]

lemma subst_prenexInductionAtom_zero {k t w : V} (hZ : IsSemiformula ℒₒᵣ 1 Z)
    (hw : IsSemitermVec ℒₒᵣ 2 k w) (ht : IsSemiterm ℒₒᵣ 2 t) :
    subst ℒₒᵣ w (prenexInductionAtom 0 Z t) = substs1 ℒₒᵣ (termSubst ℒₒᵣ w t) Z := by
  rw [prenexInductionAtom, bvarVec_zero, substs_substs hZ hw (by simp [ht]),
    termSubstVec_cons₁ ht.isUTerm, substs1]

lemma coe_substCode_zero :
    ((substCode (‘0’ : ArithmeticSemiterm ℕ 0) : ℕ) : V) =
      SemitermVec.val (![Arithmetic.typedNumeral 0] : SemitermVec V ℒₒᵣ 1 0) := by
  have := Semiterm.quote_eq_encode' (V := V) ![(‘0’ : ArithmeticSemiterm ℕ 0)]
  unfold substCode
  rw [← this]
  congr 1
  ext i
  obtain rfl := Fin.fin_one_eq_zero i
  simp

lemma coe_substCode_succ :
    ((substCode (‘#0 + 1’ : ArithmeticSemiterm ℕ 1) : ℕ) : V) =
      SemitermVec.val (![Semiterm.bvar 0 + Arithmetic.typedNumeral 1] : SemitermVec V ℒₒᵣ 1 1) := by
  have := Semiterm.quote_eq_encode' (V := V) ![(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)]
  unfold substCode
  rw [← this]
  congr 1
  ext i
  obtain rfl := Fin.fin_one_eq_zero i
  simp

private lemma subst_qVec_qVec_prenexInductionAtom {t : V} (hZ : IsSemiformula ℒₒᵣ (m + 1) Z)
    (ht : IsSemiterm ℒₒᵣ 2 t) :
    subst ℒₒᵣ (qVec ℒₒᵣ (qVec ℒₒᵣ (fvarVec m))) (prenexInductionAtom m Z t) =
      subst ℒₒᵣ (t ∷ fvarVec m) Z := by
  have ht' : IsSemiterm ℒₒᵣ (m + 2) t :=
    IsSemiterm.def.mpr ⟨ht.isUTerm, (IsSemiterm.def.mp ht).2.trans le_add_self⟩
  have hv : IsSemitermVec ℒₒᵣ (m + 2) 2 (qVec ℒₒᵣ (qVec ℒₒᵣ (fvarVec m))) := by
    simpa [add_assoc, one_add_one_eq_two] using (isSemitermVec_fvarVec (L := ℒₒᵣ) m 0).qVec.qVec
  have hb : IsSemitermVec ℒₒᵣ m (m + 2) (bvarVec 2 m) := IsSemitermVec.bvarVec (by rw [add_comm])
  have h₂ : IsUTermVec ℒₒᵣ (m + 1) (qVec ℒₒᵣ (fvarVec m)) :=
    (isSemitermVec_fvarVec (L := ℒₒᵣ) m 0).qVec.isUTerm
  rw [prenexInductionAtom, substs_substs hZ hv (isSemitermVec_cons_bvarVec ht'),
    termSubstVec_cons ht'.isUTerm hb.isUTerm]
  congr 2
  · apply termSubst_eq_self ht
    intro i hi
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp [qVec]
    · have hi' : i + 1 < 1 + 1 := by rwa [one_add_one_eq_two]
      obtain rfl : i = 0 := lt_one_iff_eq_zero.mp (lt_of_add_lt_add_right hi')
      rw [nth_qVec_succ h₂ (by simp : (0 : V) < m + 1)]
      simp [qVec]
  · apply nth_ext' m (hv.termSubstVec hb).lh (by simp)
    intro i hi
    rw [nth_termSubstVec hb.isUTerm hi, nth_bvarVec 2 m i hi, termSubst_bvar,
      show (2 + i : V) = i + 1 + 1 by rw [add_comm, add_assoc, one_add_one_eq_two],
      nth_qVec_qVec_fvarVec hi, nth_fvarVec m i hi]

section typed

variable (K : Semiformula V ℒₒᵣ 1)

/-- `K(0) → ∀x (K(x) → K(x + 1)) → ∀x K(x)`. -/
noncomputable def indFormula : Formula V ℒₒᵣ :=
  K.subst ![Arithmetic.typedNumeral 0] 🡒
    ((∀¹ (K 🡒 K.subst ![Semiterm.bvar 0 + Arithmetic.typedNumeral 1])) 🡒 ∀¹ K)

/-- `∀x ∃y (¬K(0) ∨ ((K(y) ∧ ¬K(y + 1)) ∨ K(x)))`. -/
private noncomputable def prenexIndFormula : Formula V ℒₒᵣ :=
  ∀¹ ∃¹ (∼K.subst ![Arithmetic.typedNumeral 0] ⋎
    ((K.subst ![Semiterm.bvar 0] ⋏ ∼K.subst ![Semiterm.bvar 0 + Arithmetic.typedNumeral 1]) ⋎
      K.subst ![Semiterm.bvar 1]))

private lemma derivable_prenexIndFormula :
    Derivable (∅ : Theory ℒₒᵣ)
      (insert (neg ℒₒᵣ (prenexIndFormula K).val) ({(indFormula K).val} : V)) := by
  have d : (∅ : Theory ℒₒᵣ).internalize V ⊢!ᵈᵉʳ indFormula K ⫽ ∼prenexIndFormula K ⫽ ∅ := by
    simp only [indFormula, Semiformula.imp_def]
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.all
    simp only [Sequent.shift_insert, Sequent.shift_empty]
    apply TDerivation.rotate₃
    simp only [prenexIndFormula, Semiformula.shift_neg, Semiformula.shift_all,
      Semiformula.shift_exs, Semiformula.neg_all, Semiformula.neg_ex]
    apply TDerivation.exs (Semiterm.fvar 0)
    simp only [Semiformula.substs_all]
    apply TDerivation.all
    simp only [Semiformula.free, Semiformula.shift_substs, Semiformula.substs_substs,
      SemitermVec.q, Fin.isValue, Semiformula.shift_or, Semiformula.shift_neg,
      Semiformula.shift_and,
      LogicalConnective.DeMorgan.or, TildeInvolutive.tilde_involutive,
      LogicalConnective.DeMorgan.and, Semiformula.substs_and, Semiformula.substs_or,
      Semiformula.substs_neg, Sequent.shift_insert, Semiformula.shift_exs, Sequent.shift_empty]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.Fin1.eq_one, Fin.isValue,
      Matrix.vecMap_cons', Matrix.head_cons, Semiterm.bShift_fvar, Matrix.tail_cons,
      Matrix.vecMap_nil, Arithmetic.shift_numeral, Arithmetic.subst_numeral, Semiterm.shift_bvar,
      Semiterm.substs_bvar, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Arithmetic.shift_add,
      Arithmetic.subst_add, Matrix.cons_val_one, Semiterm.shift_fvar, zero_add,
      Semiterm.substs_fvar]
    generalize K.shift.shift = K
    apply TDerivation.and (TDerivation.em (K.subst ![Arithmetic.typedNumeral 0]))
    apply TDerivation.and ?_ (TDerivation.em (K.subst ![Semiterm.fvar 1]))
    apply TDerivation.or
    apply TDerivation.rotate₂
    apply TDerivation.exs (Semiterm.fvar 0)
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Semiformula.substs_and,
      Semiformula.substs_neg, Semiformula.substs_substs, Matrix.vecMap_cons', Matrix.head_cons,
      Arithmetic.subst_add, Semiterm.substs_bvar, Matrix.cons_val_fin_one,
      Arithmetic.subst_numeral, Matrix.tail_cons, Matrix.vecMap_nil]
    exact TDerivation.and (TDerivation.em (K.subst ![Semiterm.fvar 0]))
      (TDerivation.em (K.subst ![Semiterm.fvar 0 + Arithmetic.typedNumeral 1]))
  exact d.toDerivable.ofSetEq fun x ↦ by simp; tauto

lemma indBodyVal_val : indBodyVal K.val = (indFormula K).val := by
  rw [indBodyVal, coe_substCode_zero, coe_substCode_succ]
  simp [indFormula]

private lemma prenexIndFormula_val {n : ℕ} (h : IsInductionMatrix n m Z)
    (hK : K.val = subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) Z) :
    (prenexIndFormula K).val = subst ℒₒᵣ (fvarVec m) (^∀ ^∃ prenexInductionMatrix m Z) := by
  simp only [prenexIndFormula, Nat.reduceAdd, Nat.succ_eq_add_one, Fin.isValue,
    Semiformula.val_all, Semiformula.val_exs, Semiformula.val_or, Semiformula.val_neg,
    Semiformula.val_substs, SemitermVec.val_succ, Matrix.head_cons, Arithmetic.val_numeral,
    Matrix.tail_cons, SemitermVec.val_nil, Semiformula.val_and, Semiterm.bvar_val,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Arithmetic.val_add, Nat.mod_succ,
    Nat.cast_one]
  have hv : IsSemitermVec ℒₒᵣ (m + 2) 2 (qVec ℒₒᵣ (qVec ℒₒᵣ (fvarVec m))) := by
    simpa [add_assoc, one_add_one_eq_two] using (isSemitermVec_fvarVec (L := ℒₒᵣ) m 0).qVec.qVec
  have hB := isSemiformula_prenexInductionMatrix h.isSemiformula
  have h₀ := isSemiformula_prenexInductionAtom h.isSemiformula (numeral_semiterm _ 0)
  have h₁ := isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_bvar_zero
  have h₂ := isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_succ_bvar_zero
  have h₃ := isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_bvar_one
  have hY := IsUFormula.and.mpr ⟨h₁.isUFormula, h₂.isUFormula.neg⟩
  rw [substs_all (by simpa using hB.isUFormula), substs_ex hB.isUFormula, prenexInductionMatrix,
    substs_or h₀.isUFormula.neg (IsUFormula.or.mpr ⟨hY, h₃.isUFormula⟩), substs_neg h₀ hv,
    substs_or hY h₃.isUFormula, substs_and h₁.isUFormula h₂.isUFormula.neg, substs_neg h₂ hv,
    subst_qVec_qVec_prenexInductionAtom h.isSemiformula (numeral_semiterm _ 0),
    subst_qVec_qVec_prenexInductionAtom h.isSemiformula (by simp),
    subst_qVec_qVec_prenexInductionAtom h.isSemiformula (by simp [Arithmetic.qqAdd]),
    subst_qVec_qVec_prenexInductionAtom h.isSemiformula (IsSemiterm.bvar.mpr one_lt_two), hK,
    subst_subst_qVec_fvarVec h.isSemiformula (numeral_semiterm _ 0),
    subst_subst_qVec_fvarVec h.isSemiformula (by simp),
    subst_subst_qVec_fvarVec h.isSemiformula (by simp [Arithmetic.qqAdd]),
    subst_subst_qVec_fvarVec h.isSemiformula (IsSemiterm.bvar.mpr one_lt_two)]

end typed

private lemma derivable_neg_prenexInductionAxiom {n : ℕ} {m b K Z : V}
    (hM : IsInductionMatrix n m Z) (hb : (ℒₒᵣ).IsSemisentence m b)
    (hKs : IsSemiformula ℒₒᵣ 1 K) (hZK : subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) Z = K)
    (hsub : subst ℒₒᵣ (fvarVec m) b = indBodyVal K) :
    Derivable (∅ : Theory ℒₒᵣ)
      (insert (neg ℒₒᵣ (prenexInductionAxiom m Z)) ({qqAlls b m} : V)) := by
  have hq : (ℒₒᵣ).IsSemisentence m (^∀ ^∃ prenexInductionMatrix m Z) := by
    simpa [add_assoc, one_add_one_eq_two] using isSemisentence_prenexInductionMatrix hM.1
  let Kt : Semiformula V ℒₒᵣ 1 := ⟨K, by simpa using hKs⟩
  have d := derivable_prenexIndFormula Kt
  rw [prenexIndFormula_val Kt hM hZK.symm, ← indBodyVal_val Kt, ← hsub] at d
  exact Derivable.neg_qqAlls_qqAlls hb hq d

/-- In pure logic, every induction axiom of `𝗜𝚺 n` follows from the prenex form of the induction
axiom of a matrix `Z` coded below it.
- [HP98, Lemma I.2.4] -/
theorem exists_derivable_prenexInductionAxiom {n : ℕ} {p : V}
    (h : InductionR (IsPrenexHierarchy 𝚺 n) p) (hσ : (ℒₒᵣ).IsSentence p) :
    ∃ m ≤ p, ∃ Z ≤ p, IsInductionMatrix n m Z ∧
      Derivable (∅ : Theory ℒₒᵣ) (insert (neg ℒₒᵣ (prenexInductionAxiom m Z)) ({p} : V)) := by
  obtain ⟨b, K, rfl, hU, hKs, hKS, hsub⟩ := h
  have hbs : (ℒₒᵣ).IsSemisentence (bv ℒₒᵣ b) b :=
    ⟨hU.isSemiformula, by simpa [hU] using hσ.freeVariables_eq⟩
  set m := bv ℒₒᵣ b
  have hfv := isSemitermVec_fvarVec (L := ℒₒᵣ) m 0
  have hsub₀ := hsub
  rw [show indBodyVal K = _ ^⋎ (_ ^⋎ ^∀ K) from rfl] at hsub
  obtain ⟨b₁, b₂, rfl, -, h₂⟩ := exists_eq_or_of_subst_eq hU hsub
  obtain ⟨b₃, b₄, rfl, -, h₄⟩ := exists_eq_or_of_subst_eq (IsUFormula.or.mp hU).2 h₂
  obtain ⟨Z, rfl, hZK⟩ := exists_eq_all_of_subst_eq (IsUFormula.or.mp (IsUFormula.or.mp hU).2).2 h₄
  have hZs : (ℒₒᵣ).IsSemisentence (m + 1) Z := by
    exact Language.IsSemisentence.all_iff.mp (Language.IsSemisentence.or_iff.mp
      (Language.IsSemisentence.or_iff.mp hbs).2).2
  have hZp : IsPrenexHierarchy 𝚺 n Z :=
    IsPrenexHierarchy.of_subst hfv.qVec hZs.isSemiformula (hZK ▸ hKS)
  have hM : IsInductionMatrix n m Z := ⟨hZs, hZp⟩
  have hZle : Z ≤ qqAlls (b₁ ^⋎ b₃ ^⋎ ^∀ Z) m :=
    (le_qqAll Z).trans <| (lt_or_right b₃ _).le.trans <| (lt_or_right b₁ _).le.trans (le_qqAlls _ _)
  exact ⟨m, index_le_qqAlls _ _, Z, hZle, hM,
    derivable_neg_prenexInductionAxiom hM hbs hKs hZK hsub₀⟩

lemma IsInductionMatrix.isPrenexHierarchy_prenexInductionAtom (h : IsInductionMatrix n m Z)
    {t : V} (ht : IsSemiterm ℒₒᵣ (m + 2) t) :
    IsPrenexHierarchy 𝚺 n (prenexInductionAtom m Z t) :=
  h.2.subst (isSemitermVec_cons_bvarVec ht) h.isSemiformula

lemma IsInductionMatrix.neg_prenexInductionMatrix (h : IsInductionMatrix n m Z) :
    neg ℒₒᵣ (prenexInductionMatrix m Z) =
      prenexInductionAtom m Z (numeral 0) ^⋏
        ((neg ℒₒᵣ (prenexInductionAtom m Z ^#0) ^⋎
            prenexInductionAtom m Z (^#0 ^+ numeral 1)) ^⋏
          neg ℒₒᵣ (prenexInductionAtom m Z ^#1)) := by
  have h₀ := (isSemiformula_prenexInductionAtom h.isSemiformula (numeral_semiterm _ 0)).isUFormula
  have h₁ := (isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_bvar_zero).isUFormula
  have h₂ :=
    (isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_succ_bvar_zero).isUFormula
  have h₃ := (isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_bvar_one).isUFormula
  have h₄ := IsUFormula.and.mpr ⟨h₁, h₂.neg⟩
  rw [prenexInductionMatrix, neg_or h₀.neg (IsUFormula.or.mpr ⟨h₄, h₃⟩), h₀.neg_neg,
    neg_or h₄ h₃, neg_and h₁ h₂.neg, h₂.neg_neg]

private lemma IsInductionMatrix.isCombination_prenexInductionAtom (h : IsInductionMatrix n m Z)
    (hn : n ≤ k) {t : V} (ht : IsSemiterm ℒₒᵣ (m + 2) t) {D : ℕ} :
    IsCombination k D (prenexInductionAtom m Z t) :=
  .of_isPrenexAtMost ⟨𝚺, n, hn, h.isPrenexHierarchy_prenexInductionAtom ht⟩

private lemma IsInductionMatrix.isCombination_neg_prenexInductionAtom
    (h : IsInductionMatrix n m Z) (hn : n ≤ k) {t : V} (ht : IsSemiterm ℒₒᵣ (m + 2) t) {D : ℕ} :
    IsCombination k D (neg ℒₒᵣ (prenexInductionAtom m Z t)) :=
  (h.isCombination_prenexInductionAtom hn ht).neg
    (isSemiformula_prenexInductionAtom h.isSemiformula ht).isUFormula

lemma IsInductionMatrix.isCombination_neg_prenexInductionMatrix (h : IsInductionMatrix n m Z)
    (hn : n ≤ k) : IsCombination k 3 (neg ℒₒᵣ (prenexInductionMatrix m Z)) := by
  rw [h.neg_prenexInductionMatrix]
  exact (h.isCombination_prenexInductionAtom hn (numeral_semiterm _ 0)).and <|
    (((h.isCombination_neg_prenexInductionAtom hn isSemiterm_bvar_zero).or
      (h.isCombination_prenexInductionAtom hn isSemiterm_succ_bvar_zero)).and
        (h.isCombination_neg_prenexInductionAtom hn isSemiterm_bvar_one))

lemma IsInductionMatrix.isReadable_all_neg_prenexInductionMatrix (h : IsInductionMatrix n m Z)
    (hn : n ≤ k) : IsReadable k 3 (^∀ neg ℒₒᵣ (prenexInductionMatrix m Z)) :=
  .all (h.isCombination_neg_prenexInductionMatrix hn)

private lemma subst_prenexInductionAtom {a b w' t : V} (ha : IsSemiterm ℒₒᵣ 0 a)
    (hb : IsSemiterm ℒₒᵣ 0 b) (hw' : IsSemitermVec ℒₒᵣ m 0 w') (hZ : IsSemiformula ℒₒᵣ (m + 1) Z)
    (ht : IsSemiterm ℒₒᵣ (m + 2) t) :
    subst ℒₒᵣ (a ∷ b ∷ w') (prenexInductionAtom m Z t) =
      subst ℒₒᵣ (termSubst ℒₒᵣ (a ∷ b ∷ w') t ∷ w') Z := by
  have hu := isSemitermVec_cons_cons ha hb hw'
  have hv : IsSemitermVec ℒₒᵣ m (m + 2) (bvarVec 2 m) := IsSemitermVec.bvarVec (by rw [add_comm])
  rw [prenexInductionAtom, substs_substs hZ hu (isSemitermVec_cons_bvarVec ht),
    termSubstVec_cons ht.isUTerm hv.isUTerm]
  congr 2
  apply nth_ext' m (hu.termSubstVec hv).lh hw'.lh
  intro i hi
  rw [nth_termSubstVec hv.isUTerm hi, nth_bvarVec 2 m i hi, termSubst_bvar,
    show (2 + i : V) = i + 1 + 1 by rw [add_comm, add_assoc, one_add_one_eq_two]]
  simp

private lemma readableTruth_subst_prenexInductionAtom_iff {D : ℕ} {θ a b w' t : V}
    (hθ : Z = qqToPrenex 𝚺 n θ) (hθb : IsBounded θ) (hZ : IsSemiformula ℒₒᵣ (m + 1) Z)
    (hn : n ≤ k) (ha : IsSemiterm ℒₒᵣ 0 a) (hb : IsSemiterm ℒₒᵣ 0 b)
    (hw' : IsSemitermVec ℒₒᵣ m 0 w') (ht : IsSemiterm ℒₒᵣ (m + 2) t) :
    ReadableTruth k D (subst ℒₒᵣ (a ∷ b ∷ w') (prenexInductionAtom m Z t)) ↔
      PrenexSatisfied 𝚺 n (termVal 0 (termSubst ℒₒᵣ (a ∷ b ∷ w') t) ∷ termValVec 0 m w') θ := by
  have hu := isSemitermVec_cons_cons ha hb hw'
  have hc : IsSemiterm ℒₒᵣ 0 (termSubst ℒₒᵣ (a ∷ b ∷ w') t) := hu.termSubst ht
  have hcons : IsSemitermVec ℒₒᵣ (m + 1) 0 (termSubst ℒₒᵣ (a ∷ b ∷ w') t ∷ w') :=
    IsSemitermVec.cons_iff.mpr ⟨hc, hw'⟩
  have hθs : IsSemiformula ℒₒᵣ (m + 1 + n) θ := isSemiformula_qqToPrenex.mp (hθ ▸ hZ)
  rw [subst_prenexInductionAtom ha hb hw' hZ ht, hθ,
    ReadableTruth.subst_qqToPrenex_iff (.of_le hn) hθs hθb hcons,
    termValVec_cons hc.isUTerm hw'.isUTerm]

private lemma subst_neg_prenexInductionMatrix {a b w' : V} (h : IsInductionMatrix n m Z)
    (hu : IsSemitermVec ℒₒᵣ (m + 2) 0 (a ∷ b ∷ w')) :
    subst ℒₒᵣ (a ∷ b ∷ w') (neg ℒₒᵣ (prenexInductionMatrix m Z)) =
      subst ℒₒᵣ (a ∷ b ∷ w') (prenexInductionAtom m Z (numeral 0)) ^⋏
        ((neg ℒₒᵣ (subst ℒₒᵣ (a ∷ b ∷ w') (prenexInductionAtom m Z ^#0)) ^⋎
            subst ℒₒᵣ (a ∷ b ∷ w') (prenexInductionAtom m Z (^#0 ^+ numeral 1))) ^⋏
          neg ℒₒᵣ (subst ℒₒᵣ (a ∷ b ∷ w') (prenexInductionAtom m Z ^#1))) := by
  have h₀ := isSemiformula_prenexInductionAtom h.isSemiformula (numeral_semiterm _ 0)
  have h₁ := isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_bvar_zero
  have h₂ := isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_succ_bvar_zero
  have h₃ := isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_bvar_one
  have hY := IsUFormula.or.mpr ⟨h₁.isUFormula.neg, h₂.isUFormula⟩
  rw [h.neg_prenexInductionMatrix, substs_and h₀.isUFormula
    (IsUFormula.and.mpr ⟨hY, h₃.isUFormula.neg⟩), substs_and hY h₃.isUFormula.neg,
    substs_or h₁.isUFormula.neg h₂.isUFormula, substs_neg h₁ hu, substs_neg h₃ hu]

private lemma termVal_prenexInductionTerms {a b w' : V}
    (hu : IsSemitermVec ℒₒᵣ (m + 2) 0 (a ∷ b ∷ w')) :
    termVal (termValVec 0 (m + 2) (a ∷ b ∷ w')) (^#0 : V) = termVal 0 a ∧
      termVal (termValVec 0 (m + 2) (a ∷ b ∷ w')) (^#1 : V) = termVal 0 b ∧
      termVal (termValVec 0 (m + 2) (a ∷ b ∷ w')) (^#0 ^+ numeral 1 : V) = termVal 0 a + 1 := by
  have e₀ : termVal (termValVec 0 (m + 2) (a ∷ b ∷ w')) (^#0 : V) = termVal 0 a := by
    rw [termVal_bvar, nth_termValVec hu.isUTerm (by simp)]
    simp
  and_intros
  · exact e₀
  · rw [termVal_bvar, nth_termValVec hu.isUTerm (lt_of_lt_of_le one_lt_two le_add_self)]
    simp
  · rw [termVal_add (by simp) (Arithmetic.numeral_uterm 1), e₀, termVal_numeral]

private lemma readableTruth_subst_neg_prenexInductionMatrix_iff {θ a b w' : V}
    (h : IsInductionMatrix n m Z) (hn : n ≤ k) (hθ : Z = qqToPrenex 𝚺 n θ) (hθb : IsBounded θ)
    (ha : IsSemiterm ℒₒᵣ 0 a) (hb : IsSemiterm ℒₒᵣ 0 b) (hw' : IsSemitermVec ℒₒᵣ m 0 w') :
    ReadableTruth k 3 (subst ℒₒᵣ (a ∷ b ∷ w') (neg ℒₒᵣ (prenexInductionMatrix m Z))) ↔
      PrenexSatisfied 𝚺 n (0 ∷ termValVec 0 m w') θ ∧
        (¬PrenexSatisfied 𝚺 n (termVal 0 a ∷ termValVec 0 m w') θ ∨
          PrenexSatisfied 𝚺 n ((termVal 0 a + 1) ∷ termValVec 0 m w') θ) ∧
        ¬PrenexSatisfied 𝚺 n (termVal 0 b ∷ termValVec 0 m w') θ := by
  have hu := isSemitermVec_cons_cons ha hb hw'
  have hA {t : V} (ht : IsSemiterm ℒₒᵣ (m + 2) t) :
      IsSemiformula ℒₒᵣ 0 (subst ℒₒᵣ (a ∷ b ∷ w') (prenexInductionAtom m Z t)) :=
    (isSemiformula_prenexInductionAtom h.isSemiformula ht).subst hu
  have hRd {t : V} (ht : IsSemiterm ℒₒᵣ (m + 2) t) :
      IsReadable k 3 (subst ℒₒᵣ (a ∷ b ∷ w') (prenexInductionAtom m Z t)) :=
    .of_isCombination <|
      (h.isCombination_prenexInductionAtom hn ht).subst hu
        (isSemiformula_prenexInductionAtom h.isSemiformula ht)
  have hT {t : V} (ht : IsSemiterm ℒₒᵣ (m + 2) t) :=
    readableTruth_subst_prenexInductionAtom_iff (D := 3) hθ hθb h.isSemiformula hn ha hb hw' ht
  have hV {t : V} (ht : IsSemiterm ℒₒᵣ (m + 2) t) :
      termVal 0 (termSubst ℒₒᵣ (a ∷ b ∷ w') t) = termVal (termValVec 0 (m + 2) (a ∷ b ∷ w')) t :=
    termVal_termSubst hu ht
  have hr : IsReadable k 3 (subst ℒₒᵣ (a ∷ b ∷ w') (neg ℒₒᵣ (prenexInductionMatrix m Z))) :=
    .of_isCombination <| (h.isCombination_neg_prenexInductionMatrix hn).subst hu
      (isSemiformula_prenexInductionMatrix h.isSemiformula).neg
  rw [subst_neg_prenexInductionMatrix h hu] at hr ⊢
  obtain ⟨e₀, e₁, e₂⟩ := termVal_prenexInductionTerms hu
  rw [ReadableTruth.and_or_neg_iff (hA (numeral_semiterm _ 0)).isUFormula
    (hA isSemiterm_bvar_zero).isUFormula (hA isSemiterm_succ_bvar_zero).isUFormula
    (hA isSemiterm_bvar_one).isUFormula (hRd isSemiterm_bvar_zero) (hRd isSemiterm_bvar_one) hr,
    hT (numeral_semiterm _ 0), hT isSemiterm_bvar_zero, hT isSemiterm_succ_bvar_zero,
    hT isSemiterm_bvar_one, hV (numeral_semiterm _ 0), hV isSemiterm_bvar_zero,
    hV isSemiterm_succ_bvar_zero, hV isSemiterm_bvar_one, termVal_numeral, e₀, e₁, e₂]

private lemma readableTruth_subst_all_neg_prenexInductionMatrix_iff {θ w₀ w' : V}
    (h : IsInductionMatrix n m Z) (hn : n ≤ k) (hθ : Z = qqToPrenex 𝚺 n θ) (hθb : IsBounded θ)
    (hw₀ : IsSemiterm ℒₒᵣ 0 w₀) (hw' : IsSemitermVec ℒₒᵣ m 0 w') :
    ReadableTruth k 3 (subst ℒₒᵣ (w₀ ∷ w') (^∀ neg ℒₒᵣ (prenexInductionMatrix m Z))) ↔
      ∀ x : V, PrenexSatisfied 𝚺 n (0 ∷ termValVec 0 m w') θ ∧
        (¬PrenexSatisfied 𝚺 n (x ∷ termValVec 0 m w') θ ∨
          PrenexSatisfied 𝚺 n ((x + 1) ∷ termValVec 0 m w') θ) ∧
        ¬PrenexSatisfied 𝚺 n (termVal 0 w₀ ∷ termValVec 0 m w') θ := by
  have hw : IsSemitermVec ℒₒᵣ (m + 1) 0 (w₀ ∷ w') := IsSemitermVec.cons_iff.mpr ⟨hw₀, hw'⟩
  have hB : IsSemiformula ℒₒᵣ (m + 1 + 1) (neg ℒₒᵣ (prenexInductionMatrix m Z)) := by
    rw [add_assoc, one_add_one_eq_two]
    exact (isSemiformula_prenexInductionMatrix h.isSemiformula).neg
  have hR : IsReadable k 3
      (^∀ subst ℒₒᵣ (qVec ℒₒᵣ (w₀ ∷ w')) (neg ℒₒᵣ (prenexInductionMatrix m Z))) := by
    rw [← substs_all hB.isUFormula]
    exact (h.isReadable_all_neg_prenexInductionMatrix hn).subst hw (IsSemiformula.all.mpr hB)
  have hq : IsSemiformula ℒₒᵣ 1 (subst ℒₒᵣ (qVec ℒₒᵣ (w₀ ∷ w'))
      (neg ℒₒᵣ (prenexInductionMatrix m Z))) := hB.subst (by simpa using hw.qVec)
  rw [substs_all hB.isUFormula, ReadableTruth.all_iff hR hq]
  apply forall_congr'
  intro x
  rw [substs1_subst_qVec hw hB (numeral_semiterm 0 x),
    readableTruth_subst_neg_prenexInductionMatrix_iff h hn hθ hθb (numeral_semiterm 0 x) hw₀ hw',
    termVal_numeral]

/-- In a model of `𝗜𝚺⁺ (k + 1)` with `n ≤ k`, no instance of `∀y ¬B(p⃗, x, y)` by closed terms is
true.
- [HP98, Lemma I.2.4] -/
theorem IsInductionMatrix.not_readableTruth_subst [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(k + 1)]
    (h : IsInductionMatrix n m Z) (hn : n ≤ k) {w : V} (hw : IsSemitermVec ℒₒᵣ (m + 1) 0 w) :
    ¬ReadableTruth k 3 (subst ℒₒᵣ w (^∀ neg ℒₒᵣ (prenexInductionMatrix m Z))) := by
  obtain ⟨w₀, w', rfl, hw₀, hw'⟩ := hw.exists_cons
  obtain ⟨θ, hθ, hθb⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h.2
  intro hT
  have hP := (readableTruth_subst_all_neg_prenexInductionMatrix_iff h hn hθ hθb hw₀ hw').mp hT
  have hall (a : V) : PrenexSatisfied 𝚺 n (a ∷ termValVec 0 m w') θ := by
    induction a using InductionOnHierarchy.succ_induction_sigma' (V := V) 𝚷 (k + 1) with
    | definable =>
      have := PrenexSatisfied.definable_of_isAtomLevel (V := V) (Γ := 𝚺) (.of_le hn)
      definability
    | zero => exact (hP 0).1
    | succ x ih => exact ((hP x).2.1).resolve_left (not_not.mpr ih)
  exact (hP 0).2.2 (hall _)

/-- The negation of the prenex form of an induction axiom of `𝗜𝚺 n`, with `n ≤ k`, is a block of
existential quantifiers over a closed matrix in `IsReadable k 3` all of whose instances are false.
- [HP98, Lemma I.2.4] -/
theorem IsInductionMatrix.isFalseBlock_neg_prenexInductionAxiom [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(k + 1)]
    (h : IsInductionMatrix n m Z) (hn : n ≤ k) :
    IsFalseBlock k 3 (neg ℒₒᵣ (prenexInductionAxiom m Z)) := by
  have hB := isSemiformula_prenexInductionMatrix h.isSemiformula
  have e : neg ℒₒᵣ (prenexInductionAxiom m Z) =
      qqExss (^∀ neg ℒₒᵣ (prenexInductionMatrix m Z)) (m + 1) := by
    rw [prenexInductionAxiom, neg_qqAlls (IsUFormula.all.mpr (IsUFormula.ex.mpr hB.isUFormula)),
      neg_all (IsUFormula.ex.mpr hB.isUFormula), neg_ex hB.isUFormula, qqExss_succ']
  have hs : (ℒₒᵣ).IsSemisentence (m + 1) (^∀ neg ℒₒᵣ (prenexInductionMatrix m Z)) := by
    simpa [add_assoc, one_add_one_eq_two] using isSemisentence_prenexInductionMatrix h.1
  use m + 1, ^∀ neg ℒₒᵣ (prenexInductionMatrix m Z)
  exact ⟨e, hs, fun p ↦ by simp [qqAll, qqExs], h.isReadable_all_neg_prenexInductionMatrix hn,
    fun _ hw ↦ h.not_readableTruth_subst hn hw⟩

end InductionAxiom

section PeanoMinusAxiom

lemma mem_peanoMinus_axiomClass_iff (p : V) :
    p ∈ (𝗣𝗔⁻ : ArithmeticTheory).axiomClass ↔ ∃ σ ∈ 𝗣𝗔⁻, p = (⌜σ⌝ : V) :=
  mem_axiomClass_ofFinite_iff PeanoMinus.finite p

lemma neg_quote_allClosure {m : ℕ} (θ : ArithmeticSemisentence m) :
    neg ℒₒᵣ (⌜∀¹* θ⌝ : V) = qqExss (⌜∼θ⌝ : V) (m : V) := by
  rw [quote_allClosure_sentence, neg_qqAlls (Sentence.quote_isUFormula θ), quote_neg_sentence]

/-- The negation of the code of a universal closure of a `𝚫ᴬ₀` formula that is true in `V`
is a block of existential quantifiers whose instances are all false. -/
private lemma isFalseBlock_neg_quote_allClosure {k D m : ℕ} {θ : ArithmeticSemisentence m}
    (hθ : ℬ[<, ℒₒᵣ].Closure θ) (hn : ∀ ψ, θ ≠ ∀¹ ψ)
    (hσ : V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence)) :
    IsFalseBlock k D (neg ℒₒᵣ (⌜∀¹* θ⌝ : V)) := by
  have hb : IsBounded (⌜∼θ⌝ : V) := (isBounded_quote_iff _).mpr hθ.neg
  have hT : ∀ w : V, IsSemitermVec ℒₒᵣ (m : V) 0 w → ¬ReadableTruth k D (subst ℒₒᵣ w ⌜∼θ⌝) := by
    intro w hw
    have := ReadableTruth.subst_quote_iff (V := V) (k := k) (D := D) (Γ := 𝚺) (s := 0)
      (.of_le (Nat.zero_le k)) ⟨⟨∼θ, hθ.neg⟩⟩ hw
    have e : ((⟨⟨∼θ, hθ.neg⟩⟩ : ℬ[<, ℒₒᵣ].Prenex 𝚺 0 Empty m) : ArithmeticSemisentence m) = ∼θ :=
      rfl
    rw [e] at this
    rw [this]
    rw [models_iff, Semiformula.eval_allClosure] at hσ
    simpa using hσ _
  use m, ⌜∼θ⌝
  exact ⟨neg_quote_allClosure θ, .quote _, quote_neg_ne_exs hn,
    .of_isPrenexAtom (IsPrenexAtMost.of_isBounded hb).isPrenexAtom, hT⟩

private lemma exists_allClosure_closure_of_peanoMinus {σ : ArithmeticSentence} (h : σ ∈ 𝗣𝗔⁻) :
    ∃ m, ∃ θ : ArithmeticSemisentence m, σ = ∀¹* θ ∧ ℬ[<, ℒₒᵣ].Closure θ ∧ ∀ ψ, θ ≠ ∀¹ ψ := by
  rcases h with ⟨φ, hφ⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · rcases hφ with _ | _ | _ | @⟨k, f⟩ | @⟨k, r⟩
    all_goals
      first
      | refine ⟨k + k, _, rfl, ?_, ?_⟩
      | refine ⟨3, _, rfl, ?_, ?_⟩
      | refine ⟨2, _, rfl, ?_, ?_⟩
      | refine ⟨1, _, rfl, ?_, ?_⟩
    all_goals first
      | (rw [← Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)]
         simp [Semiformula.Operator.operator, Semiformula.Operator.Eq.eq])
      | (intro ψ h; cases h)
  all_goals
    first
    | refine ⟨3, _, rfl, ?_, ?_⟩
    | refine ⟨2, _, rfl, ?_, ?_⟩
    | refine ⟨1, _, rfl, ?_, ?_⟩
    | refine ⟨0, _, rfl, ?_, ?_⟩
  all_goals first
    | (rw [← Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)]
       simp [Semiformula.Operator.operator, Semiformula.Operator.Eq.eq,
         Semiformula.Operator.LT.lt, Semiformula.Operator.LE.sentence_eq])
    | (intro ψ h; cases h)

/-- The axioms of `𝗣𝗔⁻` are universal closures of `𝚫ᴬ₀` formulas with boundedly many variables. -/
lemma exists_bound_allClosure_closure_of_peanoMinus :
    ∃ N : ℕ, ∀ σ ∈ 𝗣𝗔⁻, ∃ m ≤ N, ∃ θ : ArithmeticSemisentence m,
      σ = ∀¹* θ ∧ ℬ[<, ℒₒᵣ].Closure θ := by
  classical
  let f : ArithmeticSentence → ℕ := fun σ ↦
    if h : σ ∈ 𝗣𝗔⁻ then (exists_allClosure_closure_of_peanoMinus h).choose else 0
  obtain ⟨N, hN⟩ := (PeanoMinus.finite.image f).bddAbove
  use N
  intro σ hσ
  have hf : f σ = (exists_allClosure_closure_of_peanoMinus hσ).choose :=
    dite_eq_left hσ
  obtain ⟨θ, e, hθ, -⟩ := (exists_allClosure_closure_of_peanoMinus hσ).choose_spec
  exact ⟨_, hf ▸ hN (Set.mem_image_of_mem f hσ), θ, e, hθ⟩

lemma isFalseBlock_neg_of_mem_peanoMinus_axiomClass {p : V}
    (hp : p ∈ (𝗣𝗔⁻ : ArithmeticTheory).axiomClass) (k D : ℕ) : IsFalseBlock k D (neg ℒₒᵣ p) := by
  obtain ⟨σ, hσ, rfl⟩ := (mem_peanoMinus_axiomClass_iff p).mp hp
  obtain ⟨m, θ, rfl, hθ, hn⟩ := exists_allClosure_closure_of_peanoMinus hσ
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := 1)
  exact isFalseBlock_neg_quote_allClosure hθ hn (Semantics.ModelsSet.models _ hσ)

lemma derivable_of_mem_peanoMinus_axiomClass {p : V}
    (hp : p ∈ (𝗣𝗔⁻ : ArithmeticTheory).axiomClass) :
    Derivable (∅ : Theory ℒₒᵣ) (insert (neg ℒₒᵣ p) ({p} : V)) := by
  obtain ⟨σ, -, rfl⟩ := (mem_peanoMinus_axiomClass_iff p).mp hp
  have hf : IsFormula ℒₒᵣ (⌜σ⌝ : V) := Sentence.quote_isSemiformula₀ σ
  exact Derivable.em (by simp [hf]) (⌜σ⌝ : V) (by simp) (by simp)

end PeanoMinusAxiom

section AxiomReplacement

variable {k D : ℕ}

/-- The instance by the numerals of `v` of the code of `∃y ρ(y, x⃗)`, with `ρ` a prenex
`𝚷ᴬ_[s + 1]` formula and `s ≤ k`, is a false block when `ρ(b, v)` fails for every `b`. -/
lemma isFalseBlock_substNumerals_exs {s m : ℕ} (hs : s ≤ k)
    (ρ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) Empty (m + 1)) (v : Fin m → V)
    (h : ∀ b : V, ¬V ⊧/(b :> v) ρ.val) :
    IsFalseBlock k D (substNumerals (⌜∃¹ ρ.val⌝ : V) v) := by
  set w : V := matrixToVec fun i ↦ numeral (v i)
  have hw : IsSemitermVec ℒₒᵣ (m : V) 0 w :=
    SemitermVec.isSemitermVec (V := V) (L := ℒₒᵣ) (k := m) (n := 0)
      fun i ↦ Arithmetic.typedNumeral (v i)
  have hr : IsSemiformula ℒₒᵣ (m + 1 : V) (⌜ρ.val⌝ : V) := by
    simpa using Sentence.quote_isSemiformula (V := V) ρ.val
  have hq : IsSemitermVec ℒₒᵣ (m + 1 : V) 1 (qVec ℒₒᵣ w) := by simpa using hw.qVec
  have hlevel : IsAtomLevel k 𝚷 (s + 1) := by
    rcases hs.lt_or_eq with hs | rfl
    · exact .inl hs
    · exact .inr ⟨rfl, rfl⟩
  have hshift : termShiftVec ℒₒᵣ (m : V) w = w := by
    apply nth_ext' (m : V) (len_termShiftVec hw.isUTerm) hw.lh
    intro i hi
    obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hi
    have hj : j < m := by exact_mod_cast hi
    have e := matrixToVec_nth (fun i : Fin m ↦ numeral (v i)) ⟨j, hj⟩
    rw [nth_termShiftVec hw.isUTerm hi, e, Arithmetic.numeral_shift]
  use 1, subst ℒₒᵣ (qVec ℒₒᵣ w) ⌜ρ.val⌝
  and_intros
  · rw [substNumerals, Sentence.quote_ex, substs_ex hr.isUFormula, ← zero_add (1 : V),
      qqExss_succ, qqExss_zero]
  · apply Language.IsSemisentence.of_shift_eq (hr.subst hq)
    rw [shift_substs hr hq, Semisentence.shift_quote, termShift_qVec hw, hshift]
  · intro p
    rw [ρ.val_piInv, Sentence.quote_all, substs_all (Sentence.quote_isUFormula _)]
    simp [qqAll, qqExs]
  · exact .subst hq hr <| .of_isPrenexAtom
      ⟨𝚷, s + 1, hlevel, (isPrenexHierarchy_quote_iff ρ.val).mpr ⟨ρ, rfl⟩⟩
  · intro u hu hT
    obtain ⟨u₀, u', rfl, hu₀, hu'⟩ := IsSemitermVec.exists_cons (V := V) (m := 0) (w := u)
      (by simpa using hu)
    obtain rfl : u' = 0 := by simpa using hu'.lh
    rw [show (u₀ ∷ (0 : V)) = ?[u₀] from rfl, ← substs1, substs1_subst_qVec hw hr hu₀,
      ReadableTruth.subst_quote_iff hlevel ρ (n := m + 1)
        (by simpa using IsSemitermVec.cons_iff.mpr ⟨hu₀, hw⟩)] at hT
    apply h (termVal 0 u₀)
    convert hT using 2
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [w]

/-- `q` is the replacement of the axiom `p` of `𝗜𝚺 n`: an axiom of `𝗣𝗔⁻` is its own
replacement, and an induction axiom is replaced by the prenex form of the induction axiom of the
matrix it is built from. -/
def IsAxiomReplacement (n : ℕ) (p q : V) : Prop :=
  Derivable (∅ : Theory ℒₒᵣ) (insert (neg ℒₒᵣ q) ({p} : V)) ∧
    ((p ∈ (𝗣𝗔⁻ : ArithmeticTheory).axiomClass ∧ q = p) ∨
      ∃ m ≤ p, ∃ Z ≤ p, IsInductionMatrix n m Z ∧ q = prenexInductionAxiom m Z)

instance IsAxiomReplacement.definable (n : ℕ) :
    𝚺ᴬ₁-Relation (IsAxiomReplacement n : V → V → Prop) := by
  unfold IsAxiomReplacement
  definability

theorem exists_isAxiomReplacement {n : ℕ} {p : V} (hp : p ∈ (𝗜𝚺n).axiomClass)
    (hσ : (ℒₒᵣ).IsSentence p) : ∃ q, IsAxiomReplacement n p q := by
  rcases InductionOnPrenexHierarchy.mem_axiomClass_iff.mp hp with h | h
  · exact ⟨p, derivable_of_mem_peanoMinus_axiomClass h, Or.inl ⟨h, rfl⟩⟩
  · obtain ⟨m, hm, Z, hZ, hM, hd⟩ := exists_derivable_prenexInductionAxiom h hσ
    exact ⟨_, hd, Or.inr ⟨m, hm, Z, hZ, hM, rfl⟩⟩

lemma IsAxiomReplacement.isSentence_neg {n : ℕ} {p q : V} (h : IsAxiomReplacement n p q) :
    (ℒₒᵣ).IsSentence (neg ℒₒᵣ q) := by
  apply Language.IsSemisentence.neg_iff.mpr
  rcases h.2 with ⟨hp, rfl⟩ | ⟨m, -, Z, -, hM, rfl⟩
  · obtain ⟨σ, -, rfl⟩ := (mem_peanoMinus_axiomClass_iff _).mp hp
    exact Language.IsSentence.quote σ
  · have hq : (ℒₒᵣ).IsSemisentence m (^∀ ^∃ prenexInductionMatrix m Z) := by
      simpa [add_assoc, one_add_one_eq_two] using isSemisentence_prenexInductionMatrix hM.1
    apply Language.IsSemisentence.of_shift_eq
      (IsSemiformula.qqAlls (by simpa using hq.isSemiformula))
    rw [shift_qqAlls hq.isSemiformula.isUFormula, hq.shift_eq]

theorem IsAxiomReplacement.isFalseBlock {n k : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(k + 1)] (hn : n ≤ k)
    {p q : V} (h : IsAxiomReplacement n p q) : IsFalseBlock k 3 (neg ℒₒᵣ q) := by
  rcases h.2 with ⟨hp, rfl⟩ | ⟨m, -, Z, -, hM, rfl⟩
  · exact isFalseBlock_neg_of_mem_peanoMinus_axiomClass hp k 3
  · exact hM.isFalseBlock_neg_prenexInductionAxiom hn

private lemma isFalseBlock_neg_quote_expAxiom : IsFalseBlock k D (neg ℒₒᵣ (⌜expAxiom⌝ : V)) := by
  let E : ArithmeticSemisentence 2 :=
    (Rew.subst ![#1, #0] : Rew ℒₒᵣ Empty 2 Empty 2) ▹
      (exponentialDef.val : ArithmeticSemisentence 2)
  have hE : ℬ[<, ℒₒᵣ].Closure (∼E) := by
    rw [← Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)]
    simp [E]
  let ρ : ℬ[<, ℒₒᵣ].Prenex 𝚷 1 Empty 1 := (⟨⟨∼E, hE⟩⟩ : ℬ[<, ℒₒᵣ].Prenex 𝚺 0 Empty 2).pi
  have hρ : ρ.val = ∀¹ ∼E := Bounding.Prenex.val_pi
  have e : ∼expAxiom = ∃¹ ρ.val := by
    rw [hρ]
    simp [expAxiom, E]
  have h := isFalseBlock_substNumerals_exs (k := k) (D := D) (Nat.zero_le k) ρ ![] fun (b : V) ↦ by
    obtain ⟨y, hy⟩ := ElementaryArithmetic.exponential_total b
    rw [hρ]
    simpa [E] using ⟨y, hy⟩
  rwa [substNumerals_quote_of_isEmpty, ← e, quote_neg_sentence] at h

/-- Every axiom `p` of the internal `T` has a replacement `q`, chosen by a `𝚺ᴬ₁` relation, such
that `p` follows in pure logic from the negation of `q` and the negation of `q` is a false block. -/
def AdmitsFalseBlockReplacement (T : ArithmeticTheory) [T.Presentation 𝚺 1] (V : Type*)
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : ℕ) : Prop :=
  ∃ R : V → V → Prop, (𝚺ᴬ₁-Relation R) ∧ (∀ p ∈ T.axiomClass, (ℒₒᵣ).IsSentence p → ∃ q, R p q) ∧
    ∀ p q, R p q →
      Derivable (∅ : Theory ℒₒᵣ) (insert (neg ℒₒᵣ q) ({p} : V)) ∧ IsFalseBlock k 3 (neg ℒₒᵣ q)

lemma admitsFalseBlockReplacement_ISigma {n : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(k + 1)] (hn : n ≤ k) :
    AdmitsFalseBlockReplacement (𝗜𝚺 n) V k := by
  use IsAxiomReplacement n
  and_intros
  · infer_instance
  · intro p hp hσ
    exact exists_isAxiomReplacement hp hσ
  · intro p q h
    exact ⟨h.1, h.isFalseBlock hn⟩

lemma admitsFalseBlockReplacement_ElementaryArithmetic [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(k + 1)] :
    AdmitsFalseBlockReplacement 𝗘𝗔 V k := by
  use fun p q ↦ IsAxiomReplacement 0 p q ∨ (p = ⌜expAxiom⌝ ∧ q = p)
  and_intros
  · definability
  · intro p hp hσ
    rcases Theory.mem_axiomClass_union.mp hp with hp | hp
    · obtain ⟨q, hq⟩ := exists_isAxiomReplacement hp hσ
      use q
      exact .inl hq
    · use p
      right
      simpa using hp
  · rintro p q (h | ⟨rfl, rfl⟩)
    · exact ⟨h.1, h.isFalseBlock (Nat.zero_le k)⟩
    · have hf : IsFormula ℒₒᵣ (⌜expAxiom⌝ : V) := Sentence.quote_isSemiformula₀ expAxiom
      exact ⟨Derivable.em (by simp [hf]) (⌜expAxiom⌝ : V) (by simp) (by simp),
        isFalseBlock_neg_quote_expAxiom⟩

end AxiomReplacement

section ReplacementSet

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] {R : V → V → Prop}

/-- Given a `𝚺ᴬ₁` relation `R` assigning to every axiom of the internal `T` a replacement whose
negation is a sentence, below any code `d` there is a set of such negations, closed under the shift,
that contains the negation of a replacement of each axiom of `T` below `d`. -/
lemma exists_replacementSet (hR : 𝚺ᴬ₁-Relation R)
    (hex : ∀ p ∈ T.axiomClass, (ℒₒᵣ).IsSentence p → ∃ q, R p q)
    (hsen : ∀ p q, R p q → (ℒₒᵣ).IsSentence (neg ℒₒᵣ q)) (d : V) :
    ∃ a : V, IsFormulaSet ℒₒᵣ a ∧ setShift ℒₒᵣ a = a ∧ (∀ e ∈ a, ∃ p q, R p q ∧ e = neg ℒₒᵣ q) ∧
      ∀ p ≤ d, (ℒₒᵣ).IsSentence p → p ∈ T.axiomClass → ∃ q, R p q ∧ neg ℒₒᵣ q ∈ a := by
  obtain ⟨s, hs, hsP⟩ := finset_comprehension₁ (Γ := 𝚺) 
    (P := fun p : V ↦ p ∈ T.axiomClass ∧ (ℒₒᵣ).IsSentence p) (by definability) (d + 1)
  obtain ⟨F, hF, rfl, hFR⟩ := sigmaOne_skolem
    (R := fun x y : V ↦ ∃ q, y = neg ℒₒᵣ q ∧ R x q) (by definability) (s := s) fun x hx ↦ by
      obtain ⟨hxT, hσ⟩ := (hsP x (exp_monotone.mp (lt_of_le_of_lt (exp_le_of_mem hx) hs))).mp hx
      obtain ⟨q, hq⟩ := hex x hxT hσ
      exact ⟨_, q, rfl, hq⟩
  have hmem : ∀ e ∈ range F, ∃ p q, R p q ∧ e = neg ℒₒᵣ q := by
    intro e he
    obtain ⟨x, hx⟩ := mem_range_iff.mp he
    obtain ⟨q, rfl, hq⟩ := hFR x e hx
    exact ⟨x, q, hq, rfl⟩
  have hs' : ∀ e ∈ range F, (ℒₒᵣ).IsSentence e := by
    intro e he
    obtain ⟨p, q, hq, rfl⟩ := hmem e he
    exact hsen p q hq
  use range F
  and_intros
  · intro e he
    exact (hs' e he).isSemiformula
  · apply mem_ext
    intro y
    rw [mem_setShift_iff]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ by rwa [hy, (hs' x hx).shift_eq], fun hy ↦
      ⟨y, hy, ((hs' y hy).shift_eq).symm⟩⟩
  · exact hmem
  · intro p hp hσ hpT
    obtain ⟨y, hy⟩ := mem_domain_iff.mp ((hsP p (lt_succ_iff_le.mpr hp)).mpr ⟨hpT, hσ⟩)
    obtain ⟨q, rfl, hq⟩ := hFR p y hy
    exact ⟨q, hq, mem_range_iff.mpr ⟨p, hy⟩⟩

/-- A derivation `d` from the internal `𝗜𝚺 n` yields a cut-free derivation in pure
logic of its end-sequent together with the negations of finitely many replacements of axioms.
- [HP98, Section I.4(a)] -/
theorem Derivation.exists_cutFreeDerivable_ISigma {n : ℕ} {d : V} (hd : Derivation 𝗜𝚺n d) :
    ∃ a : V, (∀ e ∈ a, ∃ p q, IsAxiomReplacement n p q ∧ e = neg ℒₒᵣ q) ∧
      CutFreeDerivable (∅ : Theory ℒₒᵣ) (fstIdx d ∪ a) := by
  obtain ⟨a, ha, hsa, hmem, hax⟩ := exists_replacementSet (T := 𝗜𝚺n) inferInstance
    (fun _ hp hσ ↦ exists_isAxiomReplacement hp hσ) (fun _ _ h ↦ h.isSentence_neg) d
  use a
  and_intros
  · exact hmem
  · apply Derivable.cutFree
    apply Derivation.derivable_union_of_replacement ha hsa _ hd
    intro p hp hσ hpT
    obtain ⟨q, hq, hqa⟩ := hax p hp hσ hpT
    exact ⟨q, hqa, hq.1⟩

end ReplacementSet

section LocalReflection

variable {k n : ℕ} {T : ArithmeticTheory} [T.Presentation 𝚺 1]

/-- Below any code `d` there is a set of false blocks, closed under the shift, that contains the
negation of a replacement of each axiom of `T` below `d`. -/
private lemma exists_falseBlock_set (hT : AdmitsFalseBlockReplacement T V k) (d : V) :
    ∃ a : V, IsFormulaSet ℒₒᵣ a ∧ setShift ℒₒᵣ a = a ∧ (∀ e ∈ a, IsFalseBlock k 3 e) ∧
      ∀ p ≤ d, (ℒₒᵣ).IsSentence p → p ∈ T.axiomClass →
        ∃ q, neg ℒₒᵣ q ∈ a ∧ Derivable (∅ : Theory ℒₒᵣ) (insert (neg ℒₒᵣ q) ({p} : V)) := by
  obtain ⟨R, hRdef, hRex, hR⟩ := hT
  obtain ⟨a, ha, hsa, hmem, hax⟩ :=
    exists_replacementSet hRdef hRex (fun p q h ↦ (hR p q h).2.isSentence) d
  use a
  and_intros
  · exact ha
  · exact hsa
  · intro e he
    obtain ⟨p, q, hq, rfl⟩ := hmem e he
    exact (hR p q hq).2
  · intro p hp hσ hpT
    obtain ⟨q, hq, hqa⟩ := hax p hp hσ hpT
    exact ⟨q, hqa, (hR p q hq).1⟩

/-- In a model of `𝗜𝚺⁺(k + 1)`, a prenex `𝚷ᴬ_[k + 3]` formula holds of
`v` if the internal `T`, each of whose axioms has a replacement by a false block, proves its
instance by the numerals of `v`.
- [HP98, Corollary I.4.34]
- [Bek05, Theorem 7] -/
theorem models_of_provable_substNumerals [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(k + 1)]
    (hT : AdmitsFalseBlockReplacement T V k) {m : ℕ}
    (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (k + 3) Empty m) (v : Fin m → V)
    (h : Provable T (substNumerals (⌜φ.val⌝ : V) v)) : V ⊧/v φ.val := by
  by_contra hV
  let ρ := φ.piInv.sigmaInv
  rw [show φ.val = ∀¹ ∃¹ ρ.val by rw [φ.val_piInv, φ.piInv.val_sigmaInv]] at h hV
  rw [Semiformula.eval_all] at hV
  obtain ⟨a, ha⟩ := not_forall.mp hV
  rw [Semiformula.eval_ex, not_exists] at ha
  obtain ⟨d, hd⟩ := provable_substNumerals_of_provable_substNumerals_all (∃¹ ρ.val) h a
  obtain ⟨A, hA, hAs, hAfb, hAax⟩ := exists_falseBlock_set hT d
  apply not_derivable_of_isFalseBlock (E := fstIdx d ∪ A) (k := k) (D := 3) _
    (Derivation.derivable_union_of_replacement hA hAs hAax hd.2)
  intro e he
  rcases mem_cup_iff.mp he with he | he
  · rw [hd.1, mem_singleton_iff] at he
    exact he ▸ isFalseBlock_substNumerals_exs le_rfl ρ (a :> v) ha
  · exact hAfb e he

/-- In a model of `𝗜𝚺⁺(k + 1)`, the internal `𝗜𝚺 n` is consistent for
`n ≤ k`.
- [HP98, Corollary I.4.34] -/
lemma consistent_ISigma [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(k + 1)] (hn : n ≤ k) :
    (𝗜𝚺 n).Consistent V := by
  intro h
  let π : ℬ[<, ℒₒᵣ].Prenex 𝚷 (k + 3) Empty 0 := .falsum
  have hπ : Provable 𝗜𝚺n (⌜π.val⌝ : V) := by
    apply Derivable.toProvable
    apply Derivable.cut (^⊥ : V)
    · apply Derivable.wk (s' := insert (^⊥ : V) ∅) (by simp [-Bounding.Prenex.val_piInv])
      · exact insert_subset_insert_of_subset _ (by simp)
      · have := h.toDerivable
        rwa [Sentence.quote_falsum] at this
    · exact Derivable.verum (by simp [-Bounding.Prenex.val_piInv]) (by simp)
  have := models_of_provable_substNumerals (admitsFalseBlockReplacement_ISigma hn) π
    (![] : Fin 0 → V) (by rwa [substNumerals_quote_of_isEmpty])
  simpa using (Bounding.Prenex.models_falsum ![]).mp this

end LocalReflection

end FFL.FirstOrder.Arithmetic.Bootstrapping
