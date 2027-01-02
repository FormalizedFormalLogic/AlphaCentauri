module

public import AlphaCentauri.ToMathlib.FieldTheory.IsRealClosed.Basic
public import AlphaCentauri.ToMathlib.FieldTheory.IsRealClosed.FilterProduct
public import AlphaCentauri.ToMathlib.FieldTheory.IsRealClosed.RealClosure
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.SetTheory.Cardinal.Subfield

/-!
# Integer parts of real closed fields

Every discretely ordered semiring with Euclidean division by the positive integers embeds into an
integer part of a real closed field.
-/

public section

open Polynomial Filter

universe u

/-- A subring of an ordered field which is discretely ordered and admits Euclidean division by the
positive integers. -/
structure Subring.IsZRing {Ω : Type*} [Ring Ω] [LinearOrder Ω] (S : Subring Ω) : Prop where
  one_le_of_pos : ∀ x ∈ S, 0 < x → 1 ≤ x
  exists_eq_mul_add : ∀ a ∈ S, ∀ n : ℕ, 0 < n → ∃ q ∈ S, ∃ r < n, a = n * q + r

namespace Subring.IsZRing

variable {Ω : Type*} [Field Ω] [LinearOrder Ω] [IsStrictOrderedRing Ω] {S : Subring Ω} {α : Ω}

lemma exists_intCast_eq (hS : S.IsZRing) {x : Ω} (hx : x ∈ S) {N : ℕ} (h : |x| ≤ N) :
    ∃ z : ℤ, x = z := by
  have key (N : ℕ) : ∀ x ∈ S, 0 ≤ x → x ≤ N → ∃ k : ℕ, x = k := by
    induction N with
    | zero => exact fun x _ h₀ h₁ ↦ ⟨0, le_antisymm h₁ (by simpa using h₀)⟩
    | succ N ih =>
      intro x hx h₀ h₁
      rcases h₀.eq_or_lt with rfl | h₀
      · exact ⟨0, by simp⟩
      have := hS.one_le_of_pos x hx h₀
      push_cast at h₁
      obtain ⟨k, hk⟩ := ih (x - 1) (sub_mem hx (one_mem _)) (by linarith) (by linarith)
      use k + 1
      push_cast
      linear_combination hk
  rcases le_total 0 x with h₀ | h₀
  · obtain ⟨k, hk⟩ := key N x hx h₀ ((le_abs_self x).trans h)
    exact ⟨k, by simpa using hk⟩
  · obtain ⟨k, hk⟩ := key N (-x) (neg_mem hx) (by simpa using h₀) ((neg_le_abs x).trans h)
    use -k
    push_cast
    linear_combination -hk

lemma exists_floor_of_abs_sub_le {s : Ω} (hs : s ∈ S) {T : ℕ} (h : |α - s| ≤ T) :
    ∃ r ∈ S, r ≤ α ∧ α < r + 1 := by
  have key (n : ℕ) : ∀ r ∈ S, r ≤ α → α < r + n → ∃ r ∈ S, r ≤ α ∧ α < r + 1 := by
    induction n with
    | zero =>
      intro r _ h₁ h₂
      simp only [CharP.cast_eq_zero, add_zero] at h₂
      exact absurd h₂ h₁.not_gt
    | succ n ih =>
      intro r hr h₁ h₂
      rcases lt_or_ge α (r + 1) with h | h
      · exact ⟨r, hr, h₁, h⟩
      push_cast at h₂
      exact ih (r + 1) (add_mem hr (one_mem _)) h (by linarith)
  have := abs_le.mp h
  apply key (2 * T + 1) (s - T) (sub_mem hs (natCast_mem _ _)) (by linarith)
  push_cast
  linarith

omit [IsStrictOrderedRing Ω] in
lemma iSup {S : ℕ → Subring Ω} (hmono : Monotone S) (hS : ∀ n, (S n).IsZRing) :
    (⨆ n, S n).IsZRing := by
  have hdir : Directed (· ≤ ·) S := hmono.directed_le
  constructor
  · intro x hx
    obtain ⟨n, hn⟩ := (Subring.mem_iSup_of_directed hdir).mp hx
    exact (hS n).one_le_of_pos x hn
  · intro a ha m hm
    obtain ⟨n, hn⟩ := (Subring.mem_iSup_of_directed hdir).mp ha
    obtain ⟨q, hq, h⟩ := (hS n).exists_eq_mul_add a hn m hm
    exact ⟨q, le_iSup S n hq, h⟩

end Subring.IsZRing

lemma Subring.countable_iSup {Ω : Type*} [Ring Ω] {S : ℕ → Subring Ω} (hmono : Monotone S)
    (hS : ∀ n, (S n : Set Ω).Countable) : ((⨆ n, S n : Subring Ω) : Set Ω).Countable := by
  rw [Subring.coe_iSup_of_directed hmono.directed_le]
  exact Set.countable_iUnion hS

namespace RealClosure

section

variable {L Ω : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]
  [Field Ω] [LinearOrder Ω] [IsStrictOrderedRing Ω]

/-- A monic polynomial over a real closed field takes a value far from `0` at any point which is
far from the field, and is bounded there only if the point is close to the mean of its roots. -/
lemma exists_le_abs_eval_of_monic (φ : L →+* Ω) (hφ : StrictMono φ) {B : Ω}
    (hB : ∀ c : L, ∃ δ : ℕ, 1 ≤ δ * |B - φ c|) {g : L[X]} (hg : g.Monic) :
    ∃ δ : ℕ, 1 ≤ δ * |(g.map φ).eval B| ∧ ∀ C : ℕ, ∃ D : ℕ,
      |(g.map φ).eval B| ≤ C → |g.natDegree * B + φ g.nextCoeff| ≤ D := by
  induction hn : g.natDegree using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    subst hn
    rcases eq_or_ne g 1 with rfl | hg1
    · exact ⟨1, by simp, fun _ ↦ ⟨0, fun _ ↦ by simp [nextCoeff]⟩⟩
    obtain ⟨h, hh, hirr, k, rfl⟩ := exists_monic_irreducible_factor g (mt hg.isUnit_iff.mp hg1)
    have hk : k.Monic := hh.of_mul_monic_left hg
    have factor : ∃ δ : ℕ, 1 ≤ δ * |(h.map φ).eval B| ∧ ∀ C : ℕ, ∃ D : ℕ,
        |(h.map φ).eval B| ≤ C → |h.natDegree * B + φ h.nextCoeff| ≤ D := by
      have h₁ := hirr.natDegree_pos
      have h₂ := IsRealClosed.natDegree_le_two_of_irreducible hirr
      rcases (show h.natDegree = 1 ∨ h.natDegree = 2 by omega) with hd | hd
      · obtain ⟨c, rfl⟩ : ∃ c, h = X + C c := ⟨_, hh.eq_X_add_C hd⟩
        obtain ⟨δ, hδ⟩ := hB (-c)
        use δ
        constructor
        · simpa using hδ
        · intro C
          use C
          simp
      · obtain ⟨b, c, rfl⟩ : ∃ b c, h = X ^ 2 + C b * X + C c := by
          use h.coeff 1, h.coeff 0
          conv_lhs => rw [hh.as_sum, hd]
          simp [Finset.sum_range_succ]
          ring
        have hdisc : 0 < c - (b / 2) ^ 2 := by
          by_contra! hle
          obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.mp
            (show 0 ≤ (b / 2) ^ 2 - c by linarith)
          apply hirr.not_isRoot_of_natDegree_ne_one (by omega) (x := s - b / 2)
          simp only [IsRoot, eval_add, eval_pow, eval_mul, eval_X, eval_C]
          linear_combination -hs
        have heval : ((X ^ 2 + C b * X + C c).map φ).eval B =
            (B + φ (b / 2)) ^ 2 + φ (c - (b / 2) ^ 2) := by
          simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, map_X, map_C,
            eval_add, eval_pow, eval_mul, eval_X, eval_C, map_sub, map_pow, map_div₀, map_ofNat]
          ring
        have hpos : 0 < φ (c - (b / 2) ^ 2) := by simpa using hφ hdisc
        have hnext : (X ^ 2 + C b * X + C c).nextCoeff = b := by
          rw [nextCoeff_of_natDegree_pos (by omega), hd]
          simp [coeff_X_pow]
        obtain ⟨δ, hδ⟩ := hB (-(b / 2))
        rw [map_neg, sub_neg_eq_add] at hδ
        have hsq : (B + φ (b / 2)) ^ 2 ≤ |((X ^ 2 + C b * X + C c).map φ).eval B| := by
          rw [heval, abs_of_pos (by positivity)]
          linarith
        use δ ^ 2
        constructor
        · push_cast
          calc (1 : Ω) ≤ (δ * |B + φ (b / 2)|) ^ 2 := one_le_pow₀ hδ
            _ = δ ^ 2 * (B + φ (b / 2)) ^ 2 := by rw [mul_pow, sq_abs]
            _ ≤ _ := by gcongr
        · intro C'
          use 2 * (C' + 1)
          intro hC
          have : |B + φ (b / 2)| ≤ C' + 1 := by
            apply abs_le_of_sq_le_sq _ (by positivity)
            have : (C' : Ω) ≤ (C' + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := Ω) C']
            linarith
          have e : (2 : ℕ) * B + φ b = 2 * (B + φ (b / 2)) := by
            rw [map_div₀, map_ofNat]
            push_cast
            ring
          rw [hd, hnext, e, abs_mul, abs_two]
          push_cast
          linarith
    obtain ⟨δ₁, h₁, H₁⟩ := factor
    obtain ⟨δ₂, h₂, H₂⟩ := ih k.natDegree
      (by rw [hh.natDegree_mul hk]; have := hirr.natDegree_pos; omega) hk rfl
    have habs : |((h * k).map φ).eval B| = |(h.map φ).eval B| * |(k.map φ).eval B| := by
      rw [Polynomial.map_mul, eval_mul, abs_mul]
    use δ₁ * δ₂
    constructor
    · rw [habs]
      push_cast
      calc (1 : Ω) ≤ (δ₁ * |(h.map φ).eval B|) * (δ₂ * |(k.map φ).eval B|) :=
            one_le_mul_of_one_le_of_one_le h₁ h₂
        _ = _ := by ring
    · intro C'
      obtain ⟨D₁, H₁⟩ := H₁ (C' * δ₂)
      obtain ⟨D₂, H₂⟩ := H₂ (C' * δ₁)
      use D₁ + D₂
      intro hC
      rw [habs] at hC
      have hb₁ : |(h.map φ).eval B| ≤ (C' * δ₂ : ℕ) := by
        push_cast
        calc |(h.map φ).eval B| ≤ |(h.map φ).eval B| * (δ₂ * |(k.map φ).eval B|) :=
              le_mul_of_one_le_right (abs_nonneg _) h₂
          _ = |(h.map φ).eval B| * |(k.map φ).eval B| * δ₂ := by ring
          _ ≤ C' * δ₂ := by gcongr
      have hb₂ : |(k.map φ).eval B| ≤ (C' * δ₁ : ℕ) := by
        push_cast
        calc |(k.map φ).eval B| ≤ |(k.map φ).eval B| * (δ₁ * |(h.map φ).eval B|) :=
              le_mul_of_one_le_right (abs_nonneg _) h₁
          _ = |(h.map φ).eval B| * |(k.map φ).eval B| * δ₁ := by ring
          _ ≤ C' * δ₁ := by gcongr
      have e : ((h * k).natDegree : Ω) * B + φ (h * k).nextCoeff =
          (h.natDegree * B + φ h.nextCoeff) + (k.natDegree * B + φ k.nextCoeff) := by
        rw [hh.natDegree_mul hk, hh.nextCoeff_mul hk, map_add]
        push_cast
        ring
      rw [e]
      push_cast
      exact (abs_add_le _ _).trans <| add_le_add (H₁ hb₁) (H₂ hb₂)

end

/-- An ultrapower of an ordered field has an element of any unit interval which is far from each of
countably many given points. -/
lemma exists_mem_Ioo_forall_le_abs_sub {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (α : Germ (hyperfilter ℕ : Filter ℕ) K)
    (θ : ℕ → Germ (hyperfilter ℕ : Filter ℕ) K) :
    ∃ B, α < B ∧ B < α + 1 ∧ ∀ n, ∃ δ : ℕ, 1 ≤ δ * |B - θ n| := by
  induction α using Germ.inductionOn with
  | _ a =>
    choose f hf using fun n ↦ Quot.exists_rep (θ n)
    let w (n : ℕ) : K := (1 / 5) ^ n / 2
    have hw (n : ℕ) : 0 < w n := by positivity
    have hw5 (n : ℕ) : w n = 5 * w (n + 1) := by
      simp only [w, pow_succ]
      ring
    -- Nested intervals `[l k n, l k n + w n]` avoiding the first `n` of the points `f i k - a k`.
    let l (k : ℕ) : ℕ → K := fun n ↦ Nat.rec (1 / 4)
      (fun n x ↦ if f n k - a k < x + 2 * w (n + 1) then x + 3 * w (n + 1) else x) n
    have hsucc (k n : ℕ) : l k (n + 1) =
        if f n k - a k < l k n + 2 * w (n + 1) then l k n + 3 * w (n + 1) else l k n := rfl
    have hstep (k n : ℕ) : l k n ≤ l k (n + 1) ∧ l k (n + 1) + w (n + 1) ≤ l k n + w n := by
      rw [hsucc, hw5 n]
      have := hw (n + 1)
      split_ifs <;> constructor <;> linarith
    have hnest (k : ℕ) {n m : ℕ} (h : n ≤ m) : l k n ≤ l k m ∧ l k m + w m ≤ l k n + w n := by
      induction m, h using Nat.le_induction with
      | base => simp
      | succ m _ ih => exact ⟨ih.1.trans (hstep k m).1, (hstep k m).2.trans ih.2⟩
    have hfar (k n : ℕ) (h : n < k) : w (n + 1) ≤ |a k + l k k - f n k| := by
      obtain ⟨h₁, h₂⟩ := hnest k (Nat.succ_le_of_lt h)
      have := hw k
      have := hw (n + 1)
      rw [le_abs]
      rw [Nat.succ_eq_add_one, hsucc] at h₁ h₂
      split_ifs at h₁ h₂ with hc
      · left
        linarith
      · right
        linarith
    have hbound (k : ℕ) : 0 < l k k ∧ l k k < 1 := by
      obtain ⟨h₁, h₂⟩ := hnest k (Nat.zero_le k)
      have := hw k
      have e₀ : l k 0 = 1 / 4 := rfl
      have e₁ : w 0 = 1 / 2 := by simp [w]
      rw [e₀] at h₁ h₂
      rw [e₁] at h₂
      exact ⟨lt_of_lt_of_le (by norm_num) h₁,
        (lt_add_of_pos_right _ this).trans_le h₂ |>.trans (by norm_num)⟩
    use ((fun k ↦ a k + l k k : ℕ → K) : Germ (hyperfilter ℕ : Filter ℕ) K)
    constructor
    · exact Germ.coe_lt.mpr <| .of_forall fun k ↦ by linarith [(hbound k).1]
    constructor
    · change (a : Germ (hyperfilter ℕ : Filter ℕ) K) + 1 > _
      exact Germ.coe_lt.mpr <| .of_forall fun k ↦ by
        change a k + l k k < a k + 1
        linarith [(hbound k).2]
    · intro n
      use 2 * 5 ^ (n + 1)
      have e : θ n = (f n : Germ (hyperfilter ℕ : Filter ℕ) K) := (hf n).symm
      rw [e, Germ.abs_def]
      apply Germ.coe_le.mpr
      apply Eventually.mono (f := (hyperfilter ℕ : Filter ℕ))
        (Nat.hyperfilter_le_atTop (eventually_gt_atTop n))
      intro k hk
      have e : ((2 * 5 ^ (n + 1) : ℕ) : K) * w (n + 1) = 1 := by
        simp only [w, one_div, inv_pow]
        push_cast
        field_simp
      change 1 ≤ ((2 * 5 ^ (n + 1) : ℕ) : K) * |a k + l k k - f n k|
      exact e ▸ mul_le_mul_of_nonneg_left (hfar k n hk) (by positivity)

section

variable {Ω : Type*} [Field Ω] [LinearOrder Ω] [IsStrictOrderedRing Ω] [IsRealClosed Ω]

instance (F : Subfield Ω) : IsRealClosed (algebraicClosure F Ω) := by
  have mem (y : Ω) (hy : IsIntegral (algebraicClosure F Ω) y) : y ∈ algebraicClosure F Ω :=
    mem_algebraicClosure_iff'.mpr <| isIntegral_trans y hy
  apply IsRealClosed.of_linearOrderedField
  · intro x hx
    obtain ⟨y, hy⟩ := IsRealClosed.nonneg_iff_isSquare.mp (show (0 : Ω) ≤ x from hx)
    have : y ∈ algebraicClosure F Ω := by
      apply mem
      use X ^ 2 - C x, monic_X_pow_sub_C x two_ne_zero
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, sq, ← hy]
      exact sub_self _
    exact ⟨⟨y, this⟩, Subtype.ext hy⟩
  · intro f hf
    obtain ⟨y, hy⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
      (f := f.map (algebraMap (algebraicClosure F Ω) Ω)) (by rwa [natDegree_map])
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    have : y ∈ algebraicClosure F Ω := by
      apply mem
      apply IsAlgebraic.isIntegral
      exact ⟨f, hf0, by rwa [aeval_def, ← eval_map]⟩
    use ⟨y, this⟩
    apply (algebraMap (algebraicClosure F Ω) Ω).injective
    rw [map_zero, ← eval_map_apply]
    exact hy

omit [LinearOrder Ω] [IsStrictOrderedRing Ω] [IsRealClosed Ω] in
lemma countable_subfield_closure {s : Set Ω} (hs : s.Countable) :
    (Subfield.closure s : Set Ω).Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  exact (Subfield.cardinalMk_closure_le_max s).trans <| max_le
    (Cardinal.le_aleph0_iff_set_countable.mpr hs) le_rfl

omit [LinearOrder Ω] [IsStrictOrderedRing Ω] [IsRealClosed Ω] in
lemma countable_setOf_isRoot {S : Subring Ω} (hS : (S : Set Ω).Countable) :
    {α | ∃ p : Ω[X], p ≠ 0 ∧ (∀ i, p.coeff i ∈ S) ∧ p.IsRoot α}.Countable := by
  let F := Subfield.closure (S : Set Ω)
  have : Countable F := (countable_subfield_closure hS).to_subtype
  apply (Algebraic.countable F Ω).mono
  rintro α ⟨p, hp, hS, hα⟩
  obtain ⟨q, rfl⟩ := (lifts_iff_coeff_lifts p).mpr
    (fun i ↦ ⟨⟨p.coeff i, Subfield.subset_closure (hS i)⟩, rfl⟩ : ∀ i, p.coeff i ∈ Set.range
      (algebraMap F Ω))
  use q
  constructor
  · rintro rfl
    simp at hp
  rwa [aeval_def, ← eval_map]

variable (hsat : ∀ (α : Ω) (θ : ℕ → Ω), ∃ B, α < B ∧ B < α + 1 ∧ ∀ n, ∃ δ : ℕ, 1 ≤ δ * |B - θ n|)
include hsat

/-- Wilkie's extension step: a countable `ℤ`-ring extends to one containing the integer part of a
given element.
- [Wil78, Lemma 3.1] -/
lemma exists_isZRing_floor {S : Subring Ω} (hS : S.IsZRing) (hc : (S : Set Ω).Countable) (α : Ω) :
    ∃ T : Subring Ω, S ≤ T ∧ T.IsZRing ∧ (T : Set Ω).Countable ∧ ∃ r ∈ T, r ≤ α ∧ α < r + 1 := by
  by_cases hfloor : ∃ r ∈ S, r ≤ α ∧ α < r + 1
  · exact ⟨S, le_rfl, hS, hc, hfloor⟩
  let F := Subfield.closure (S : Set Ω)
  let L := algebraicClosure F Ω
  have : Countable F := (countable_subfield_closure hc).to_subtype
  have hL : (L : Set Ω) ⊆ {x | IsAlgebraic F x} := fun x hx ↦ mem_algebraicClosure_iff.mp hx
  have : Countable L := ((Algebraic.countable F Ω).mono hL).to_subtype
  obtain ⟨θ, hθ⟩ := exists_surjective_nat L
  obtain ⟨B, hαB, hBα, hB⟩ := hsat α fun n ↦ θ n
  have : Countable S := hc.to_subtype
  have : Countable S[X] :=
    AddMonoidAlgebra.coeffEquiv.injective.countable
  let ρ : S →+* L := (algebraMap F L).comp <|
    Subring.inclusion (show S ≤ F.toSubring from Subfield.subset_closure)
  have hρ (s : S) : algebraMap L Ω (ρ s) = s := by
    simp [ρ, ← IsScalarTower.algebraMap_apply]
    rfl
  have hρmap : (algebraMap L Ω).comp ρ = algebraMap S Ω := RingHom.ext hρ
  have hmap (s : S) : algebraMap S Ω s = s := rfl
  let T : Subring Ω :=
    { carrier := {x | ∃ f : S[X], ∃ a : S, ∃ n : ℕ, 0 < n ∧ x = B * aeval B f / n + a}
      zero_mem' := ⟨0, 0, 1, one_pos, by simp⟩
      one_mem' := ⟨0, 1, 1, one_pos, by simp⟩
      add_mem' := by
        rintro _ _ ⟨f, a, n, hn, rfl⟩ ⟨g, b, m, hm, rfl⟩
        use m * f + n * g, a + b, n * m, Nat.mul_pos hn hm
        have : (n : Ω) ≠ 0 := by positivity
        have : (m : Ω) ≠ 0 := by positivity
        simp only [map_add, map_mul, map_natCast, Nat.cast_mul, AddMemClass.coe_add]
        field_simp
        ring
      neg_mem' := by
        rintro _ ⟨f, a, n, hn, rfl⟩
        use -f, -a, n, hn
        simp only [map_neg, NegMemClass.coe_neg]
        ring
      mul_mem' := by
        rintro _ _ ⟨f, a, n, hn, rfl⟩ ⟨g, b, m, hm, rfl⟩
        use X * f * g + C (m * b) * f + C (n * a) * g, a * b, n * m, Nat.mul_pos hn hm
        have : (n : Ω) ≠ 0 := by positivity
        have : (m : Ω) ≠ 0 := by positivity
        simp only [map_add, map_mul, aeval_X, aeval_C, map_natCast, Nat.cast_mul,
          MulMemClass.coe_mul, hmap]
        field_simp
        ring }
  have hST : S ≤ T := fun a ha ↦ ⟨0, ⟨a, ha⟩, 1, one_pos, by simp⟩
  have hBT : B ∈ T := ⟨1, 0, 1, one_pos, by simp⟩
  have hdisc : ∀ x ∈ T, 0 < x → 1 ≤ x := by
    rintro _ ⟨f, a, n, hn, rfl⟩ hx
    rcases eq_or_ne f 0 with rfl | hf
    · simp only [map_zero, mul_zero, zero_div, zero_add] at hx ⊢
      exact hS.one_le_of_pos a a.property hx
    set p : S[X] := X * f + C (n * a) with hp
    have hpB : B * aeval B f / n + a = aeval B p / n := by
      have : (n : Ω) ≠ 0 := by positivity
      simp only [hp, map_add, map_mul, aeval_X, aeval_C, map_natCast, hmap]
      field_simp
    have hdeg : p.natDegree = f.natDegree + 1 := by
      rw [hp, natDegree_add_C, natDegree_X_mul hf]
    have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    suffices (n : Ω) < |aeval B p| by
      rw [hpB] at hx ⊢
      rw [abs_of_pos ((div_pos_iff_of_pos_right (by positivity)).mp hx)] at this
      exact ((one_lt_div (by positivity)).mpr this).le
    by_contra! hle
    set lc : S := p.leadingCoeff
    have hlc : lc ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    have hρinj : Function.Injective ρ := fun x y h ↦ Subtype.ext <| by
      simpa only [hρ] using congrArg (algebraMap L Ω) h
    have hρlc : ρ lc ≠ 0 := (map_ne_zero_iff ρ hρinj).mpr hlc
    set g : L[X] := p.map ρ * C (ρ lc)⁻¹ with hg
    have hgm : g.Monic := by
      have := monic_mul_leadingCoeff_inv ((Polynomial.map_ne_zero_iff hρinj).mpr hp0)
      rwa [leadingCoeff_map_of_injective hρinj] at this
    have hgdeg : g.natDegree = p.natDegree := by
      rw [hg, natDegree_mul_C (inv_ne_zero hρlc), natDegree_map_eq_of_injective hρinj]
    have hgeval : (g.map (algebraMap L Ω)).eval B = aeval B p / (lc : Ω) := by
      rw [hg, Polynomial.map_mul, Polynomial.map_map, map_C, eval_mul, eval_C, eval_map, map_inv₀,
        hρ, hρmap, div_eq_mul_inv, aeval_def]
    have hgnext : algebraMap L Ω g.nextCoeff = (p.coeff f.natDegree : Ω) / lc := by
      rw [nextCoeff_of_natDegree_pos (by omega), hgdeg, hdeg, Nat.add_sub_cancel, hg, coeff_mul_C,
        coeff_map, map_mul, map_inv₀, hρ, hρ, div_eq_mul_inv]
    have hlc0 : (lc : Ω) ≠ 0 := by simpa using hlc
    obtain ⟨δ, hδ, hD⟩ := exists_le_abs_eval_of_monic (algebraMap L Ω) (fun _ _ h ↦ h)
      (fun c ↦ by
        obtain ⟨m, rfl⟩ := hθ c
        exact hB m) hgm
    have habs : |aeval B p| = |(g.map (algebraMap L Ω)).eval B| * |(lc : Ω)| := by
      rw [hgeval, ← abs_mul, div_mul_cancel₀ _ hlc0]
    have hlc1 : 1 ≤ |(lc : Ω)| :=
      hS.one_le_of_pos |(lc : Ω)| (by rcases abs_choice (lc : Ω) with h | h <;> simp [h])
        (abs_pos.mpr hlc0)
    have hlcbound : |(lc : Ω)| ≤ (n * δ : ℕ) := by
      push_cast
      calc |(lc : Ω)| ≤ |(lc : Ω)| * (δ * |(g.map (algebraMap L Ω)).eval B|) :=
            le_mul_of_one_le_right (abs_nonneg _) hδ
        _ = |aeval B p| * δ := by rw [habs]; ring
        _ ≤ n * δ := by gcongr
    obtain ⟨z, hz⟩ := hS.exists_intCast_eq lc.property hlcbound
    obtain ⟨D, hD⟩ := hD n
    replace hD := hD <| (le_mul_of_one_le_right (abs_nonneg _) hlc1).trans (habs ▸ hle)
    rw [hgdeg, hgnext] at hD
    -- The leading coefficient is an integer, so `α` is close to an element of `S`.
    set k : ℤ := p.natDegree * z with hk
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hlc0 (by simpa using hz)
    have hk0 : k ≠ 0 := mul_ne_zero (by omega) hz0
    set c : S := p.coeff f.natDegree
    have hkc : |(k : Ω) * B + c| ≤ (z.natAbs * D : ℕ) := by
      have e : (k : Ω) * B + c = z * (p.natDegree * B + c / lc) := by
        rw [hz, hk]
        have : (z : Ω) ≠ 0 := by exact_mod_cast hz0
        push_cast
        field_simp
      rw [e, abs_mul, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
      gcongr
    have hkα : |(k : Ω) * α + c| ≤ (z.natAbs * D + k.natAbs : ℕ) := by
      have h₁ : |(k : Ω) * (α - B)| ≤ (k.natAbs : ℕ) := by
        rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have e : (k : Ω) * α + c = ((k : Ω) * B + c) + k * (α - B) := by ring
      rw [e, Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add hkc h₁)
    have hm : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
    obtain ⟨q, hq, r, hr, hqr⟩ := hS.exists_eq_mul_add (-c) (neg_mem c.property) k.natAbs hm
    obtain ⟨s, hs, hks⟩ : ∃ s ∈ S, (k : Ω) * s = k.natAbs * q := by
      rcases Int.natAbs_eq k with h | h
      · exact ⟨q, hq, by rw [← Int.cast_natCast k.natAbs, ← h]⟩
      · use -q, neg_mem hq
        rw [← Int.cast_natCast k.natAbs, show (k.natAbs : ℤ) = -k by omega]
        push_cast
        ring
    apply hfloor
    apply Subring.IsZRing.exists_floor_of_abs_sub_le hs (T := z.natAbs * D + 2 * k.natAbs)
    have hk1 : 1 ≤ |(k : Ω)| := by exact_mod_cast Int.one_le_abs hk0
    have e : (k : Ω) * (α - s) = (k * α + c) + r := by
      linear_combination -hks + hqr
    have hr' : |(r : Ω)| ≤ k.natAbs := by
      rw [Nat.abs_cast]
      exact_mod_cast hr.le
    calc |α - s| ≤ |(k : Ω)| * |α - s| := le_mul_of_one_le_left (abs_nonneg _) hk1
      _ = |(k * α + c) + r| := by rw [← abs_mul, e]
      _ ≤ (z.natAbs * D + k.natAbs : ℕ) + k.natAbs := (abs_add_le _ _).trans (add_le_add hkα hr')
      _ = (z.natAbs * D + 2 * k.natAbs : ℕ) := by
        push_cast
        ring
  use T, hST
  constructor
  · use hdisc
    rintro _ ⟨f, a, n, hn, rfl⟩ m hm
    obtain ⟨q, hq, r, hr, e⟩ := hS.exists_eq_mul_add a a.property m hm
    use B * aeval B f / (n * m : ℕ) + q, ⟨f, ⟨q, hq⟩, n * m, Nat.mul_pos hn hm, rfl⟩, r, hr
    have : (n : Ω) ≠ 0 := by positivity
    have : (m : Ω) ≠ 0 := by positivity
    rw [e]
    push_cast
    field_simp
    ring
  constructor
  · apply (Set.countable_range
      fun x : S[X] × S × ℕ ↦ B * aeval B x.1 / x.2.2 + (x.2.1 : Ω)).mono
    rintro _ ⟨f, a, n, _, rfl⟩
    use (f, a, n)
  use B - 1, sub_mem hBT (one_mem _)
  constructor <;> linarith

lemma exists_isZRing_floor_isRoot {S : Subring Ω} (hS : S.IsZRing) (hc : (S : Set Ω).Countable) :
    ∃ T : Subring Ω, S ≤ T ∧ T.IsZRing ∧ (T : Set Ω).Countable ∧
      ∀ p : Ω[X], p ≠ 0 → (∀ i, p.coeff i ∈ S) → ∀ α, p.IsRoot α → ∃ r ∈ T, r ≤ α ∧ α < r + 1 := by
  obtain ⟨e, he⟩ := (countable_setOf_isRoot hc).exists_eq_range
    ⟨0, X, X_ne_zero, fun i ↦ by rw [coeff_X]; split_ifs <;> simp, by simp [IsRoot]⟩
  have step (T : {T : Subring Ω // T.IsZRing ∧ (T : Set Ω).Countable}) (α : Ω) :
      ∃ U : {U : Subring Ω // U.IsZRing ∧ (U : Set Ω).Countable},
        T.val ≤ U.val ∧ ∃ r ∈ U.val, r ≤ α ∧ α < r + 1 := by
    obtain ⟨U, hTU, hU, hUc, h⟩ := exists_isZRing_floor hsat T.property.1 T.property.2 α
    exact ⟨⟨U, hU, hUc⟩, hTU, h⟩
  choose next hnext hfl using step
  let T : ℕ → {T : Subring Ω // T.IsZRing ∧ (T : Set Ω).Countable} :=
    fun n ↦ Nat.rec ⟨S, hS, hc⟩ (fun n U ↦ next U (e n)) n
  have hmono : Monotone fun n ↦ (T n).val := monotone_nat_of_le_succ fun n ↦ hnext (T n) (e n)
  use ⨆ n, (T n).val, le_iSup (fun n ↦ (T n).val) 0, .iSup hmono fun n ↦ (T n).property.1,
    Subring.countable_iSup hmono fun n ↦ (T n).property.2
  intro p hp hpS α hα
  obtain ⟨n, rfl⟩ : α ∈ Set.range e := he ▸ ⟨p, hp, hpS, hα⟩
  obtain ⟨r, hr, h⟩ := hfl (T n) (e n)
  exact ⟨r, le_iSup (fun n ↦ (T n).val) (n + 1) hr, h⟩

/-- A countable `ℤ`-ring extends to a `ℤ`-ring containing the integer parts of all roots of its
polynomials.
- [Wil78, Lemma 3.2] -/
lemma exists_isZRing_integerPart {S : Subring Ω} (hS : S.IsZRing) (hc : (S : Set Ω).Countable) :
    ∃ T : Subring Ω, S ≤ T ∧ T.IsZRing ∧
      ∀ p : Ω[X], p ≠ 0 → (∀ i, p.coeff i ∈ T) → ∀ α, p.IsRoot α → ∃ r ∈ T, r ≤ α ∧ α < r + 1 := by
  have step (T : {T : Subring Ω // T.IsZRing ∧ (T : Set Ω).Countable}) :
      ∃ U : {U : Subring Ω // U.IsZRing ∧ (U : Set Ω).Countable}, T.val ≤ U.val ∧
        ∀ p : Ω[X], p ≠ 0 → (∀ i, p.coeff i ∈ T.val) → ∀ α, p.IsRoot α →
          ∃ r ∈ U.val, r ≤ α ∧ α < r + 1 := by
    obtain ⟨U, hTU, hU, hUc, h⟩ := exists_isZRing_floor_isRoot hsat T.property.1 T.property.2
    exact ⟨⟨U, hU, hUc⟩, hTU, h⟩
  choose next hnext hfl using step
  let T : ℕ → {T : Subring Ω // T.IsZRing ∧ (T : Set Ω).Countable} :=
    fun n ↦ Nat.rec ⟨S, hS, hc⟩ (fun _ U ↦ next U) n
  have hmono : Monotone fun n ↦ (T n).val := monotone_nat_of_le_succ fun n ↦ hnext (T n)
  use ⨆ n, (T n).val, le_iSup (fun n ↦ (T n).val) 0, .iSup hmono fun n ↦ (T n).property.1
  intro p hp hpT α hα
  have hdir : Directed (· ≤ ·) fun n ↦ (T n).val := hmono.directed_le
  choose i hi using fun k ↦ (Subring.mem_iSup_of_directed hdir).mp (hpT k)
  have hcoeff (k : ℕ) : p.coeff k ∈ (T (p.support.sup i)).val := by
    by_cases hk : k ∈ p.support
    · exact hmono (Finset.le_sup hk) (hi k)
    · rw [notMem_support_iff.mp hk]
      exact zero_mem _
  obtain ⟨r, hr, h⟩ := hfl _ p hp hcoeff α hα
  exact ⟨r, le_iSup (fun n ↦ (T n).val) (p.support.sup i + 1) hr, h⟩

end

section

variable (M : Type u) [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M]

open scoped IsMulCommutative in
/-- A canonically ordered semiring embeds into an ordered field. -/
lemma exists_field_strictMono :
    ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K) (e : M →+* K),
      StrictMono e := by
  classical
  let G := Algebra.GrothendieckAddGroup M
  let ι : M →+ G := Algebra.GrothendieckAddGroup.of
  have hι : Function.Injective ι := Algebra.GrothendieckAddGroup.of_injective
  let lift : (M →+ G) ≃ (G →+ G) := Algebra.GrothendieckAddGroup.lift
  have hlift (f : M →+ G) (a : M) : lift f (ι a) = f a :=
    DFunLike.congr_fun (lift.symm_apply_apply f) a
  have hext {f g : G →+ G} (h : ∀ a, f (ι a) = g (ι a)) : f = g :=
    lift.symm.injective <| DFunLike.ext _ _ h
  -- Multiplication by the elements of `M`, as endomorphisms of the group of differences.
  let m : M →+* AddMonoid.End G :=
    { toFun a := lift (ι.comp (AddMonoidHom.mulLeft a))
      map_one' := hext fun a ↦ by
        change _ = ι a
        simp [hlift]
      map_zero' := hext fun a ↦ by
        change _ = (0 : G)
        simp [hlift]
      map_add' x y := hext fun a ↦ by
        change _ = lift _ (ι a) + lift _ (ι a)
        simp [hlift, add_mul]
      map_mul' x y := hext fun a ↦ by
        change _ = lift _ (lift _ (ι a))
        simp [hlift, mul_assoc] }
  have hm (a b : M) : m a (ι b) = ι (a * b) := hlift _ _
  have hm0 (a : M) (h : m a = 0) : a = 0 := by
    apply hι
    simpa [hm] using DFunLike.congr_fun h (ι 1)
  let R := Subring.closure (Set.range m)
  have : IsMulCommutative R := Subring.isMulCommutative_closure <| by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    change m a * m b = m b * m a
    rw [← map_mul, ← map_mul, mul_comm]
  -- Every element of `R` is `± m c`.
  have hR (x : AddMonoid.End G) (hx : x ∈ R) : ∃ c, x = m c ∨ x = -m c := by
    have hsub (a b : M) : ∃ c, m a - m b = m c ∨ m a - m b = -m c := by
      rcases le_total b a with h | h <;> obtain ⟨c, rfl⟩ := exists_add_of_le h
      · exact ⟨c, .inl (by simp)⟩
      · exact ⟨c, .inr (by simp)⟩
    have : ∃ a b, x = m a - m b := by
      induction hx using Subring.closure_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact ⟨a, 0, by simp⟩
      | zero => exact ⟨0, 0, by simp⟩
      | one => exact ⟨1, 0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, b, rfl⟩ := hx
        obtain ⟨c, d, rfl⟩ := hy
        use a + c, b + d
        rw [map_add, map_add]
        abel
      | neg x _ hx =>
        obtain ⟨a, b, rfl⟩ := hx
        exact ⟨b, a, neg_sub _ _⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a, b, rfl⟩ := hx
        obtain ⟨c, d, rfl⟩ := hy
        use a * c + b * d, a * d + b * c
        rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul]
        simp only [sub_mul, mul_sub]
        abel
    obtain ⟨a, b, rfl⟩ := this
    exact hsub a b
  let n : M →+* R := m.codRestrict R fun a ↦ Subring.subset_closure ⟨a, rfl⟩
  have hn (x : R) : ∃ c, x = n c ∨ x = -n c := by
    obtain ⟨c, h | h⟩ := hR x x.property
    · exact ⟨c, .inl (Subtype.ext h)⟩
    · exact ⟨c, .inr (Subtype.ext h)⟩
  have hn0 (c : M) : n c = 0 ↔ c = 0 :=
    ⟨fun h ↦ hm0 c (congrArg Subtype.val h), fun h ↦ by rw [h, map_zero]⟩
  have : Nontrivial R := ⟨1, 0, fun h ↦ one_ne_zero ((hn0 1).mp (by rwa [map_one]))⟩
  have : NoZeroDivisors R := ⟨fun {x y} h ↦ by
    obtain ⟨a, ha⟩ := hn x
    obtain ⟨b, hb⟩ := hn y
    have : n (a * b) = 0 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simpa using h
    rcases mul_eq_zero.mp ((hn0 _).mp this) with h | h <;> replace h := (hn0 _).mpr h
    · left
      rcases ha with ha | ha <;> rw [ha, h]
      exact neg_zero
    · right
      rcases hb with hb | hb <;> rw [hb, h]
      exact neg_zero⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  let e : M →+* K := (algebraMap R K).comp n
  have he (c : M) : e c = 0 ↔ c = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective R K)).trans (hn0 c)
  have heinj : Function.Injective e :=
    (IsFractionRing.injective R K).comp fun a b h ↦ hι <| by
      have := DFunLike.congr_fun (congrArg Subtype.val h) (ι 1)
      change m a (ι 1) = m b (ι 1) at this
      simpa only [hm, mul_one] using this
  let P : Subsemiring K :=
    { carrier := {x | ∃ a b, b ≠ 0 ∧ x = e a / e b}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        use a * d + b * c, b * d, mul_ne_zero hb hd
        rw [div_add_div _ _ (mt (he b).mp hb) (mt (he d).mp hd)]
        simp
      mul_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        use a * c, b * d, mul_ne_zero hb hd
        rw [div_mul_div_comm, map_mul, map_mul] }
  obtain ⟨o, ho, hP⟩ := P.exists_linearOrder
    (fun x ↦ by
      obtain ⟨y, z, hz, rfl⟩ := IsFractionRing.div_surjective (A := R) x
      obtain ⟨a, ha⟩ := hn y
      obtain ⟨b, hb⟩ := hn z
      have hb0 : b ≠ 0 := by
        rintro rfl
        apply nonZeroDivisors.ne_zero hz
        rcases hb with rfl | rfl <;> simp
      use a * a, b * b, mul_ne_zero hb0 hb0
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [e, div_mul_div_comm, neg_div, div_neg])
    (by
      rintro ⟨a, b, hb, h⟩
      rw [eq_div_iff (mt (he b).mp hb), neg_one_mul, neg_eq_iff_add_eq_zero, ← map_add, he] at h
      exact hb (add_eq_zero.mp h).1)
  use K, inferInstance, o, ho, e
  let := o
  have := ho
  apply Monotone.strictMono_of_injective _ heinj
  intro a b hab
  obtain ⟨c, rfl⟩ := exists_add_of_le hab
  rw [map_add]
  exact le_add_of_nonneg_right <| hP _ ⟨c, 1, one_ne_zero, by simp⟩

variable {M} in
lemma exists_natCast_eq_of_lt_natCast (hone : ∀ c : M, 0 < c → 1 ≤ c) {n : ℕ} {r : M}
    (hr : r < n) : ∃ k : ℕ, r = k := by
  induction n generalizing r with
  | zero => simp at hr
  | succ n ih =>
    rcases (zero_le : 0 ≤ r).eq_or_lt with rfl | h
    · exact ⟨0, by simp⟩
    obtain ⟨s, rfl⟩ := exists_add_of_le (hone r h)
    obtain ⟨k, rfl⟩ := ih (r := s) (by
      rw [Nat.cast_succ, add_comm 1] at hr
      exact lt_of_add_lt_add_right hr)
    exact ⟨1 + k, by simp⟩

/-- Every canonically and discretely ordered semiring with Euclidean division by the positive
integers embeds into an integer part of a real closed field.
- [Wil78, Lemma 3.2]
- [BO96, Theorem 1.2] -/
theorem exists_integerPart (hone : ∀ c : M, 0 < c → 1 ≤ c)
    (hdiv : ∀ a : M, ∀ n : ℕ, 0 < n → ∃ q r : M, r < n ∧ a = n * q + r) :
    ∃ (Φ : Type u) (_ : Field Φ) (_ : LinearOrder Φ) (_ : IsStrictOrderedRing Φ)
      (_ : IsRealClosed Φ) (S : Subring Φ) (e : M →+* S), StrictMono e ∧
      (∀ x ∈ S, 0 < x → 1 ≤ x) ∧
      ∀ p : Φ[X], p ≠ 0 → (∀ i, p.coeff i ∈ S) → ∀ α, p.IsRoot α → ∃ r ∈ S, r ≤ α ∧ α < r + 1 := by
  classical
  obtain ⟨K₀, _, _, _, e₀, he₀⟩ := exists_field_strictMono M
  obtain ⟨K, _, _, _, hι⟩ := exists_intermediateField_isRealClosed K₀ (AlgebraicClosure K₀)
  let Ω := Germ (hyperfilter ℕ : Filter ℕ) K
  let e₁ : M →+* Ω := (Germ.coeRingHom _).comp <|
    (Pi.constRingHom ℕ K).comp <| (algebraMap K₀ K).comp e₀
  have he₁ : StrictMono e₁ := fun a b h ↦ Germ.const_lt (hι (he₀ h))
  have he₁0 (c : M) : 0 ≤ e₁ c := by simpa using he₁.monotone ((zero_le : 0 ≤ c))
  let S₀ : Subring Ω :=
    { carrier := {x | ∃ c, x = e₁ c ∨ x = -e₁ c}
      zero_mem' := ⟨0, .inl (by simp)⟩
      one_mem' := ⟨1, .inl (by simp)⟩
      add_mem' := by
        have key (a b : M) : ∃ c, e₁ a + -e₁ b = e₁ c ∨ e₁ a + -e₁ b = -e₁ c := by
          rcases le_total b a with h | h <;> obtain ⟨c, rfl⟩ := exists_add_of_le h
          · exact ⟨c, .inl (by simp)⟩
          · exact ⟨c, .inr (by simp)⟩
        rintro _ _ ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩
        · exact ⟨a + b, .inl (by simp)⟩
        · exact key a b
        · rw [add_comm]
          exact key b a
        · exact ⟨a + b, .inr (by rw [map_add, neg_add])⟩
      neg_mem' := by
        rintro _ ⟨a, rfl | rfl⟩
        · exact ⟨a, .inr rfl⟩
        · exact ⟨a, .inl (neg_neg _)⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩ <;> use a * b <;> simp }
  have he₁S (c : M) : e₁ c ∈ S₀ := ⟨c, .inl rfl⟩
  have hS₀ : S₀.IsZRing := by
    constructor
    · rintro x ⟨c, rfl | rfl⟩ hx
      · have : 0 < c := by
          apply he₁.lt_iff_lt.mp
          simpa using hx
        simpa using he₁.monotone (hone c this)
      · exact absurd hx (neg_nonpos.mpr (he₁0 c)).not_gt
    · rintro x ⟨c, hx⟩ n hn
      obtain ⟨q, r, hr, h⟩ := hdiv c n hn
      obtain ⟨k, rfl⟩ := exists_natCast_eq_of_lt_natCast hone hr
      have hk : k < n := by exact_mod_cast hr
      have hc : e₁ c = n * e₁ q + k := by rw [h, map_add, map_mul, map_natCast, map_natCast]
      rcases hx with rfl | rfl
      · exact ⟨e₁ q, he₁S q, k, hk, hc⟩
      rcases k.eq_zero_or_pos with rfl | hk0
      · exact ⟨-e₁ q, neg_mem (he₁S q), 0, hn, by rw [hc]; simp⟩
      use -e₁ q - 1, sub_mem (neg_mem (he₁S q)) (one_mem _), n - k
      constructor
      · omega
      rw [hc, Nat.cast_sub hk.le]
      ring
  choose! quot hquot hrem using hS₀.exists_eq_mul_add
  -- A countable `ℤ`-ring inside `S₀` containing finitely many given elements of `M`.
  have hcountable (s : Finset M) : ∃ T : Subring Ω, T.IsZRing ∧ (T : Set Ω).Countable ∧
      ∀ a ∈ s, e₁ a ∈ T := by
    have hcl (t : Set Ω) (ht : t.Countable) : (Subring.closure t : Set Ω).Countable :=
      (countable_subfield_closure ht).mono <|
        (Subring.closure_le (t := (Subfield.closure t).toSubring)).mpr Subfield.subset_closure
    let T : ℕ → Subring Ω := fun n ↦
      Nat.rec (motive := fun _ ↦ Subring Ω) (Subring.closure (e₁ '' s))
      (fun _ (U : Subring Ω) ↦
        Subring.closure ((U : Set Ω) ∪ Set.image2 quot (U : Set Ω) (Set.Ioi 0))) n
    have hT (n : ℕ) : T n ≤ S₀ ∧ (T n : Set Ω).Countable := by
      induction n with
      | zero =>
        constructor
        · apply Subring.closure_le.mpr
          rintro _ ⟨a, _, rfl⟩
          exact he₁S a
        · exact hcl _ (s.countable_toSet.image _)
      | succ n ih =>
        constructor
        · apply Subring.closure_le.mpr
          rintro x (hx | ⟨a, ha, m, hm, rfl⟩)
          · exact ih.1 hx
          exact hquot a (ih.1 ha) m hm
        · exact hcl _ <| ih.2.union <| ih.2.image2 (Set.Ioi 0).to_countable _
    have hmono : Monotone T := monotone_nat_of_le_succ fun n x hx ↦
      Subring.subset_closure (.inl hx)
    have hdir : Directed (· ≤ ·) T := hmono.directed_le
    use ⨆ n, T n
    constructor
    swap
    · use Subring.countable_iSup hmono fun n ↦ (hT n).2
      intro a ha
      exact le_iSup T 0 <| Subring.subset_closure ⟨a, ha, rfl⟩
    constructor
    · intro x hx
      obtain ⟨n, hn⟩ := (Subring.mem_iSup_of_directed hdir).mp hx
      exact hS₀.one_le_of_pos x ((hT n).1 hn)
    · intro a ha m hm
      obtain ⟨n, hn⟩ := (Subring.mem_iSup_of_directed hdir).mp ha
      use quot a m, le_iSup T (n + 1) <| Subring.subset_closure <| .inr ⟨a, hn, m, hm, rfl⟩
      exact hrem a ((hT n).1 hn) m hm
  have hfinset (s : Finset M) : ∃ T : Subring Ω, T.IsZRing ∧ (∀ a ∈ s, e₁ a ∈ T) ∧
      ∀ p : Ω[X], p ≠ 0 → (∀ i, p.coeff i ∈ T) → ∀ α, p.IsRoot α → ∃ r ∈ T, r ≤ α ∧ α < r + 1 := by
    obtain ⟨S, hS, hc, hs⟩ := hcountable s
    obtain ⟨T, hST, hT, h⟩ :=
      exists_isZRing_integerPart exists_mem_Ioo_forall_le_abs_sub hS hc
    exact ⟨T, hT, fun a ha ↦ hST (hs a ha), h⟩
  choose T hT hsT hfl using hfinset
  -- Glue the `ℤ`-rings in an ultrapower indexed by the finite subsets of `M`.
  let V : Ultrafilter (Finset M) := Ultrafilter.of atTop
  have hV : (V : Filter (Finset M)) ≤ atTop := Ultrafilter.of_le _
  let Φ := Germ (V : Filter (Finset M)) Ω
  let S : Subring Φ :=
    { carrier := {x | ∃ f : Finset M → Ω, (f : Φ) = x ∧ ∀ᶠ s in (V : Filter (Finset M)), f s ∈ T s}
      zero_mem' := ⟨0, rfl, .of_forall fun _ ↦ zero_mem _⟩
      one_mem' := ⟨1, rfl, .of_forall fun _ ↦ one_mem _⟩
      add_mem' := by
        rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
        exact ⟨f + g, rfl, hf.mp <| hg.mono fun _ hg hf ↦ add_mem hf hg⟩
      mul_mem' := by
        rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
        exact ⟨f * g, rfl, hf.mp <| hg.mono fun _ hg hf ↦ mul_mem hf hg⟩
      neg_mem' := by
        rintro _ ⟨f, rfl, hf⟩
        exact ⟨-f, rfl, hf.mono fun _ h ↦ neg_mem h⟩ }
  have heS (a : M) : ((e₁ a : Ω) : Φ) ∈ S := by
    use fun _ ↦ e₁ a
    constructor
    · rfl
    apply hV
    apply (eventually_ge_atTop {a}).mono
    intro s hs
    exact hsT s a (Finset.singleton_subset_iff.mp hs)
  let e : M →+* S :=
    ((Germ.coeRingHom _).comp <| (Pi.constRingHom (Finset M) Ω).comp e₁).codRestrict S heS
  have he : StrictMono e := fun a b h ↦ Germ.const_lt (he₁ h)
  use Φ, inferInstance, inferInstance, inferInstance, inferInstance, S, e, he
  constructor
  · rintro _ ⟨f, rfl, hf⟩ hx
    change ((fun _ ↦ (1 : Ω) : Finset M → Ω) : Φ) ≤ f
    apply Germ.coe_le.mpr
    exact hf.mp <| (Germ.coe_pos.mp hx).mono fun s h hf ↦ (hT s).one_le_of_pos _ hf h
  · intro p hp hpS α hα
    induction α using Germ.inductionOn with
    | _ a =>
      choose g hg hgT using hpS
      let q : (Finset M → Ω)[X] := ∑ i ∈ Finset.range (p.natDegree + 1), C (g i) * X ^ i
      have hq : q.map (Germ.coeRingHom (V : Filter (Finset M))) = p := by
        conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
        simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← hg i]; rfl
      have hqT : ∀ᶠ s in (V : Filter (Finset M)),
          ∀ i ∈ Finset.range (p.natDegree + 1), g i s ∈ T s :=
        (Finset.range (p.natDegree + 1)).eventually_all.mpr fun i _ ↦ hgT i
      have hev (s : Finset M) (i : ℕ) : (q.map (Pi.evalRingHom (fun _ ↦ Ω) s)).coeff i =
          if i ∈ Finset.range (p.natDegree + 1) then g i s else 0 := by
        rw [coeff_map]
        simp only [q, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
        split_ifs <;> rfl
      have hlead : ∀ᶠ s in (V : Filter (Finset M)), g p.natDegree s ≠ 0 := by
        apply Ultrafilter.eventually_not.mpr
        intro h
        apply leadingCoeff_ne_zero.mpr hp
        rw [leadingCoeff, ← hg]
        exact Germ.coe_eq.mpr h
      have hroot : ∀ᶠ s in (V : Filter (Finset M)),
          (q.map (Pi.evalRingHom (fun _ ↦ Ω) s)).IsRoot (a s) := by
        have : ((q.eval a : Finset M → Ω) : Φ) = 0 := by
          change Germ.coeRingHom (V : Filter (Finset M)) (q.eval a) = 0
          rw [← eval_map_apply, hq]
          exact hα
        apply (Germ.coe_eq.mp this).mono
        intro s hs
        rw [IsRoot, show a s = Pi.evalRingHom (fun _ ↦ Ω) s a from rfl, eval_map_apply]
        exact hs
      have key : ∀ᶠ s in (V : Filter (Finset M)), ∃ r ∈ T s, r ≤ a s ∧ a s < r + 1 := by
        apply hqT.mp
        apply hlead.mp
        apply hroot.mono
        intro s hroot hlead hqT
        apply hfl s (q.map (Pi.evalRingHom (fun _ ↦ Ω) s)) ?_ (fun i ↦ ?_) _ hroot
        · intro h
          apply hlead
          have := hev s p.natDegree
          simpa [h] using this.symm
        · rw [hev]
          split_ifs with hi
          exacts [hqT i hi, zero_mem _]
      have (s : Finset M) : ∃ r, (∃ r ∈ T s, r ≤ a s ∧ a s < r + 1) →
          r ∈ T s ∧ r ≤ a s ∧ a s < r + 1 := by
        by_cases h : ∃ r ∈ T s, r ≤ a s ∧ a s < r + 1
        · obtain ⟨r, hr⟩ := h
          exact ⟨r, fun _ ↦ hr⟩
        · exact ⟨0, fun h' ↦ (h h').elim⟩
      choose r hr using this
      replace hr := key.mono fun s h ↦ hr s h
      use r, ⟨r, rfl, hr.mono fun _ h ↦ h.1⟩
      constructor
      · exact Germ.coe_le.mpr <| hr.mono fun _ h ↦ h.2.1
      · change _ < ((fun s ↦ r s + 1 : Finset M → Ω) : Φ)
        exact Germ.coe_lt.mpr <| hr.mono fun _ h ↦ h.2.2

end

end RealClosure
