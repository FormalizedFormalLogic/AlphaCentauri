/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

Adapted from `TauCeti/FieldTheory/RealClosure` in https://github.com/TauCetiProject/TauCeti.
-/
module

public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerBasis

/-!
# Existence of real closures

Orderings of fields extending a given cone, and the real closure of an ordered field.
-/

public section

open Polynomial

universe u

/-- A subsemiring of a field containing all squares but not `-1` consists of non-negative elements
for some ordering of the field. -/
lemma Subsemiring.exists_linearOrder {K : Type*} [Field K] (S : Subsemiring K)
    (hsq : ∀ x, x * x ∈ S) (hneg : -1 ∉ S) :
    ∃ o : LinearOrder K, letI := o; IsStrictOrderedRing K ∧ ∀ x ∈ S, 0 ≤ x := by
  classical
  obtain ⟨Q, hSQ, hQ⟩ := zorn_le_nonempty₀ {Q : Subsemiring K | -1 ∉ Q} (fun c hc hchain y hy ↦ by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    use ⨆ Q : c, Q.val
    constructor
    · intro h
      obtain ⟨Q, hQ⟩ := (Subsemiring.mem_iSup_of_directed hchain.directed).mp h
      exact hc Q.property hQ
    · exact fun Q hQ ↦ le_iSup (fun Q : c ↦ Q.val) ⟨Q, hQ⟩) S hneg
  have htotal (a : K) : a ∈ Q ∨ -a ∈ Q := by
    apply or_iff_not_imp_right.mpr
    intro ha
    let E : Subsemiring K :=
      { carrier := {x | ∃ u ∈ Q, ∃ v ∈ Q, x = u + a * v}
        zero_mem' := ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
        one_mem' := ⟨1, Q.one_mem, 0, Q.zero_mem, by simp⟩
        add_mem' := by
          rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨w, hw, z, hz, rfl⟩
          exact ⟨u + w, Q.add_mem hu hw, v + z, Q.add_mem hv hz, by ring⟩
        mul_mem' := by
          rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨w, hw, z, hz, rfl⟩
          exact ⟨u * w + a * a * (v * z), Q.add_mem (Q.mul_mem hu hw)
              (Q.mul_mem (hSQ (hsq a)) (Q.mul_mem hv hz)),
            u * z + v * w, Q.add_mem (Q.mul_mem hu hz) (Q.mul_mem hv hw), by ring⟩ }
    have hQE : Q ≤ E := fun x hx ↦ ⟨x, hx, 0, Q.zero_mem, by simp⟩
    have hE : -1 ∉ E := by
      rintro ⟨u, hu, v, hv, h⟩
      rcases eq_or_ne v 0 with rfl | hv0
      · exact hQ.prop (by simpa [h] using hu)
      have : -a = (1 + u) * (v * (v⁻¹ * v⁻¹)) := by
        field_simp
        linear_combination h
      exact ha <| this ▸ Q.mul_mem (Q.add_mem Q.one_mem hu) (Q.mul_mem hv (hSQ (hsq _)))
    exact hQ.le_of_ge hE hQE ⟨0, Q.zero_mem, 1, Q.one_mem, by simp⟩
  have hpointed (x : K) (hx : x ∈ Q) (hx' : -x ∈ Q) : x = 0 := by
    by_contra h
    have : -1 = x * -x * (x⁻¹ * x⁻¹) := by field_simp
    exact hQ.prop <| this ▸ Q.mul_mem (Q.mul_mem hx hx') (hSQ (hsq _))
  have hQp : Q.toAddSubmonoid.IsPointed := hpointed
  let o := LinearOrder.ofAddSubmonoid hQp
    (show Q.toAddSubmonoid.IsSpanning from htotal)
  have : IsOrderedRing K := IsOrderedRing.ofSubsemiring hQp
  use o, inferInstance
  intro x hx
  change x - 0 ∈ Q
  simpa using hSQ hx

namespace RealClosure

variable {K : Type*} [Field K] [LinearOrder K]

section

variable {L : Type*} [CommRing L]

/-- Finite sums of squares weighted by non-negative elements of the base. -/
def cone [IsStrictOrderedRing K] (f : K →+* L) : Subsemiring L :=
  Submonoid.subsemiringClosure
    { carrier := {x | ∃ a, 0 ≤ a ∧ ∃ y, x = f a * y ^ 2}
      one_mem' := ⟨1, zero_le_one, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, u, rfl⟩ ⟨b, hb, v, rfl⟩
        exact ⟨a * b, mul_nonneg ha hb, u * v, by rw [map_mul]; ring⟩ }

variable [IsStrictOrderedRing K]

lemma mul_sq_mem_cone (f : K →+* L) {a : K} (ha : 0 ≤ a) (y : L) : f a * y ^ 2 ∈ cone f :=
  (Submonoid.subsemiringClosure_mem _).mpr <| AddSubmonoid.subset_closure ⟨a, ha, y, rfl⟩

@[elab_as_elim]
lemma cone_induction (f : K →+* L) {motive : (x : L) → x ∈ cone f → Prop}
    (mul_sq : ∀ a (ha : 0 ≤ a) y, motive (f a * y ^ 2) (mul_sq_mem_cone f ha y))
    (zero : motive 0 (zero_mem _))
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x + y) (add_mem hx hy))
    {x : L} (hx : x ∈ cone f) : motive x hx :=
  AddSubmonoid.closure_induction
    (motive := fun x hx ↦ motive x ((Submonoid.subsemiringClosure_mem _).mpr hx))
    (by rintro _ ⟨a, ha, y, rfl⟩; exact mul_sq a ha y) zero (fun x y _ _ ↦ add x y _ _)
    ((Submonoid.subsemiringClosure_mem _).mp hx)

lemma map_mem_cone {L' : Type*} [CommRing L'] (f : K →+* L) (g : L →+* L') {x : L}
    (hx : x ∈ cone f) : g x ∈ cone (g.comp f) := by
  induction hx using cone_induction with
  | mul_sq a ha y => simpa using mul_sq_mem_cone (g.comp f) ha (g y)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy

lemma eval_nonneg_of_mem_cone {p : K[X]} (hp : p ∈ cone C) (x : K) : 0 ≤ p.eval x := by
  induction hp using cone_induction with
  | mul_sq a ha y => simpa using mul_nonneg ha (sq_nonneg _)
  | zero => simp
  | add p q _ _ hp hq => simpa using add_nonneg hp hq

/-- A polynomial sum of weighted squares has even degree and non-negative leading coefficient. -/
lemma even_natDegree_of_mem_cone {p : K[X]} (hp : p ∈ cone C) :
    Even p.natDegree ∧ 0 ≤ p.leadingCoeff := by
  induction hp using cone_induction with
  | mul_sq a ha y =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    rw [natDegree_C_mul ha0, natDegree_pow, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow]
    exact ⟨even_two_mul _, mul_nonneg ha (sq_nonneg _)⟩
  | zero => simp
  | add p q _ _ hp hq =>
    rcases eq_or_ne p 0 with rfl | hp0
    · simpa using hq
    rcases eq_or_ne q 0 with rfl | hq0
    · simpa using hp
    have hp' : 0 < p.leadingCoeff := hp.2.lt_of_ne' <| leadingCoeff_ne_zero.mpr hp0
    have hq' : 0 < q.leadingCoeff := hq.2.lt_of_ne' <| leadingCoeff_ne_zero.mpr hq0
    rcases lt_trichotomy p.degree q.degree with h | h | h
    · rwa [natDegree_add_eq_right_of_degree_lt h, leadingCoeff_add_of_degree_lt h]
    · have hsum := add_pos hp' hq'
      have hd : (p + q).natDegree = p.natDegree := by
        apply natDegree_eq_of_degree_eq
        rw [degree_add_eq_of_leadingCoeff_add_ne_zero hsum.ne', h, max_self]
      rw [hd, leadingCoeff_add_of_degree_eq h hsum.ne']
      exact ⟨hp.1, hsum.le⟩
    · rwa [natDegree_add_eq_left_of_degree_lt h, leadingCoeff_add_of_degree_lt' h]

/-- A certificate that `-1` is a sum of weighted squares in `K[X] / (p)` lifts to a multiple of
`p` of small degree. -/
lemma exists_dvd_one_add_of_neg_one_mem_cone {p : K[X]} (hp : Irreducible p)
    (h : -1 ∈ cone (AdjoinRoot.of p)) :
    ∃ s ∈ cone (C : K →+* K[X]), s.natDegree < 2 * p.natDegree ∧ p ∣ 1 + s := by
  have : Fact (Irreducible p) := ⟨hp⟩
  have lift (x : AdjoinRoot p) (hx : x ∈ cone (AdjoinRoot.of p)) :
      ∃ s ∈ cone (C : K →+* K[X]), s.natDegree < 2 * p.natDegree ∧ AdjoinRoot.mk p s = x := by
    induction hx using cone_induction with
    | mul_sq a ha y =>
      obtain ⟨q, hq, hy⟩ := (AdjoinRoot.powerBasis hp.ne_zero).exists_eq_aeval y
      simp only [AdjoinRoot.powerBasis_dim, AdjoinRoot.powerBasis_gen, AdjoinRoot.aeval_eq] at hq hy
      use C a * q ^ 2, mul_sq_mem_cone C ha q
      constructor
      · have := natDegree_C_mul_le a (q ^ 2)
        rw [natDegree_pow] at this
        omega
      · simp [hy]
    | zero => exact ⟨0, zero_mem _, by simpa using hp.natDegree_pos, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨q, hq, hqd, rfl⟩ := hx
      obtain ⟨r, hr, hrd, rfl⟩ := hy
      exact ⟨q + r, add_mem hq hr, (natDegree_add_le q r).trans_lt (max_lt hqd hrd), by simp⟩
  obtain ⟨s, hs, hsd, hsx⟩ := lift _ h
  use s, hs, hsd
  apply AdjoinRoot.mk_eq_zero.mp
  simp [hsx]

lemma neg_one_notMem_cone_of_odd {p : K[X]} (hp : Irreducible p) (hodd : Odd p.natDegree) :
    -1 ∉ cone (AdjoinRoot.of p) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    intro h
    obtain ⟨s, hs, hsd, q, hq⟩ := exists_dvd_one_add_of_neg_one_mem_cone hp h
    have hw : 1 + s ∈ cone (C : K →+* K[X]) := add_mem (one_mem _) hs
    have hq0 : q ≠ 0 := by
      rintro rfl
      have := eval_nonneg_of_mem_cone hs 0
      have h0 := congrArg (eval 0) hq
      simp only [eval_add, eval_one, mul_zero, eval_zero] at h0
      linarith
    have hdeg : (1 + s).natDegree = p.natDegree + q.natDegree := by
      rw [hq, natDegree_mul hp.ne_zero hq0]
    have hqd : q.natDegree < p.natDegree := by
      rw [natDegree_one_add] at hdeg
      omega
    have hqodd : Odd q.natDegree := by
      have := (even_natDegree_of_mem_cone hw).1
      rw [hdeg, Nat.even_add'] at this
      exact this.mp hodd
    obtain ⟨r, hr, hrodd, hrq⟩ : ∃ r, Irreducible r ∧ Odd r.natDegree ∧ r ∣ q := by
      clear hq hdeg hqd hq0
      induction q using WfDvdMonoid.induction_on_irreducible with
      | zero => simp at hqodd
      | unit u hu => simp [natDegree_eq_zero_of_isUnit hu] at hqodd
      | mul a i ha hi iha =>
        by_cases hio : Odd i.natDegree
        · exact ⟨i, hi, hio, dvd_mul_right i a⟩
        rw [natDegree_mul hi.ne_zero ha, Nat.odd_add'] at hqodd
        obtain ⟨r, hr, hrodd, hra⟩ := iha <| hqodd.mpr <| Nat.not_odd_iff_even.mp hio
        exact ⟨r, hr, hrodd, hra.mul_left i⟩
    have : Fact (Irreducible r) := ⟨hr⟩
    apply ih r.natDegree (hn ▸ (natDegree_le_of_dvd hrq hq0).trans_lt hqd) hr hrodd rfl
    have hsr : AdjoinRoot.mk r s = -1 := by
      apply eq_neg_of_add_eq_zero_right
      rw [← map_one (AdjoinRoot.mk r), ← map_add, AdjoinRoot.mk_eq_zero, hq]
      exact hrq.mul_left p
    have := map_mem_cone C (AdjoinRoot.mk r) hs
    rw [hsr] at this
    exact this

lemma neg_one_notMem_cone_X_sq_sub_C {a : K} (ha : 0 ≤ a) (hp : Irreducible (X ^ 2 - C a)) :
    -1 ∉ cone (AdjoinRoot.of (X ^ 2 - C a)) := by
  intro h
  obtain ⟨s, hs, hsd, q, hq⟩ := exists_dvd_one_add_of_neg_one_mem_cone hp h
  rw [natDegree_X_pow_sub_C] at hsd
  have hw : 1 + s ∈ cone (C : K →+* K[X]) := add_mem (one_mem _) hs
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := eval_nonneg_of_mem_cone hs 0
    have h0 := congrArg (eval 0) hq
    simp only [eval_add, eval_one, mul_zero, eval_zero] at h0
    linarith
  have hqd : q.natDegree = 0 := by
    have hdeg := congrArg natDegree hq
    rw [natDegree_one_add, natDegree_mul hp.ne_zero hq0, natDegree_X_pow_sub_C] at hdeg
    have := Nat.even_iff.mp (even_natDegree_of_mem_cone hs).1
    omega
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hqd
  have h₀ : 1 + s.eval 0 = -a * c := by simpa using congrArg (eval 0) hq
  have h₁ : 1 + s.eval (a + 1) = ((a + 1) ^ 2 - a) * c := by simpa using congrArg (eval (a + 1)) hq
  have := eval_nonneg_of_mem_cone hs 0
  have := eval_nonneg_of_mem_cone hs (a + 1)
  have hc : c < 0 := by nlinarith
  have : 0 < (a + 1) ^ 2 - a := by nlinarith
  nlinarith [mul_neg_of_pos_of_neg this hc]

end

variable [IsStrictOrderedRing K]

/-- The sets of non-negative elements of the ordered subfields of a field. -/
private def positiveCones (L : Type*) [Field L] : Set (Subsemiring L) :=
  {N | -1 ∉ N ∧ ∀ x ∈ Subfield.closure (N : Set L), x * x ∈ N}

private lemma iSup_mem_positiveCones {L ι : Type*} [Field L] [Nonempty ι] {N : ι → Subsemiring L}
    (hN : ∀ i, N i ∈ positiveCones L) (hdir : Directed (· ≤ ·) N) :
    ⨆ i, N i ∈ positiveCones L := by
  constructor
  · intro h
    obtain ⟨i, h⟩ := (Subsemiring.mem_iSup_of_directed hdir).mp h
    exact (hN i).1 h
  · intro x hx
    have hdir' : Directed (· ≤ ·) (fun i ↦ Subfield.closure (N i : Set L)) := by
      intro i j
      obtain ⟨k, hik, hjk⟩ := hdir i j
      use k
      exact ⟨Subfield.closure_mono hik, Subfield.closure_mono hjk⟩
    have : Subfield.closure ((⨆ i, N i : Subsemiring L) : Set L) ≤
        ⨆ i, Subfield.closure (N i : Set L) := by
      apply Subfield.closure_le.mpr
      intro y hy
      obtain ⟨i, hy⟩ := (Subsemiring.mem_iSup_of_directed hdir).mp hy
      exact le_iSup (fun i ↦ Subfield.closure (N i : Set L)) i <| Subfield.subset_closure hy
    obtain ⟨i, hx⟩ := (Subfield.mem_iSup_of_directed hdir').mp (this hx)
    exact le_iSup N i ((hN i).2 x hx)

private lemma map_nonneg_mem_positiveCones {L E : Type*} [Field L] [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] (f : E →+* L) :
    (Subsemiring.nonneg E).map f ∈ positiveCones L ∧
      ∀ y, f y ∈ Subfield.closure ((Subsemiring.nonneg E).map f : Set L) := by
  have hle : Subfield.closure ((Subsemiring.nonneg E).map f : Set L) ≤ f.fieldRange := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  constructor
  · constructor
    · rintro ⟨y, hy, h⟩
      have : y = -1 := f.injective (by simpa using h)
      exact (neg_one_lt_zero (R := E)).not_ge (this ▸ hy)
    · intro x hx
      obtain ⟨y, rfl⟩ := hle hx
      exact ⟨y * y, mul_self_nonneg y, map_mul f y y⟩
  · intro y
    rcases le_total 0 y with hy | hy
    · exact Subfield.subset_closure ⟨y, hy, rfl⟩
    · rw [← neg_neg y, map_neg]
      exact neg_mem <| Subfield.subset_closure ⟨-y, neg_nonneg.mpr hy, rfl⟩

variable (K) in
/-- An algebraically closed extension of an ordered field has an ordered real closed intermediate
field whose order extends the given one. -/
theorem exists_intermediateField_isRealClosed (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] :
    ∃ (F : IntermediateField K L) (_ : LinearOrder F),
      IsStrictOrderedRing F ∧ IsRealClosed F ∧ StrictMono (algebraMap K F) := by
  classical
  let cones : Set (Subsemiring L) := positiveCones L
  obtain ⟨N, hbase, hN⟩ := zorn_le_nonempty₀ cones (fun c hc hchain N hN ↦ by
    have : Nonempty c := ⟨⟨N, hN⟩⟩
    exact ⟨_, iSup_mem_positiveCones (fun N : c ↦ hc N.property) hchain.directed,
      fun N hN ↦ le_iSup (fun N : c ↦ N.val) ⟨N, hN⟩⟩)
    ((Subsemiring.nonneg K).map (algebraMap K L)) (map_nonneg_mem_positiveCones (algebraMap K L)).1
  let F := Subfield.closure (N : Set L)
  have hNF : (N : Set L) ⊆ F := Subfield.subset_closure
  obtain ⟨o, ho, hNo⟩ := (N.comap F.subtype).exists_linearOrder
    (fun x ↦ hN.prop.2 x x.property) (fun h ↦ hN.prop.1 h)
  let := o
  have := ho
  have hmax {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E] [Algebra F E]
      (hE : Monotone (algebraMap F E)) (f : E →+* L) (hf : ∀ x, f (algebraMap F E x) = x)
      (y : E) : f y ∈ F := by
    have hle : N ≤ (Subsemiring.nonneg E).map f := by
      intro x hx
      have h0 : (0 : F) ≤ ⟨x, hNF hx⟩ := hNo _ hx
      exact ⟨algebraMap F E ⟨x, hNF hx⟩, by simpa using hE h0, hf _⟩
    exact Subfield.closure_mono (hN.le_of_ge (map_nonneg_mem_positiveCones f).1 hle)
      ((map_nonneg_mem_positiveCones f).2 y)
  have hroot {p : F[X]} (hp : Irreducible p) (h : -1 ∉ cone (AdjoinRoot.of p)) :
      ∃ x, p.IsRoot x := by
    have : Fact (Irreducible p) := ⟨hp⟩
    obtain ⟨o', ho', hf⟩ := (cone (AdjoinRoot.of p)).exists_linearOrder
      (fun x ↦ by simpa [sq] using mul_sq_mem_cone (AdjoinRoot.of p) zero_le_one x) h
    let := o'
    have := ho'
    have : Module.Finite F (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
    let f : AdjoinRoot p →ₐ[F] L := IsAlgClosed.lift
    have hmono : Monotone (algebraMap F (AdjoinRoot p)) := by
      apply (monotone_iff_map_nonneg _).mpr
      intro x hx
      exact hf _ <| by simpa using mul_sq_mem_cone (AdjoinRoot.of p) hx 1
    use ⟨f (AdjoinRoot.root p), hmax hmono f f.commutes _⟩
    apply (algebraMap F L).injective
    rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval]
    change aeval (f (AdjoinRoot.root p)) p = 0
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hF : IsRealClosed F := by
    apply IsRealClosed.of_linearOrderedField
    · intro a ha
      by_contra hn
      have hp : Irreducible (X ^ 2 - C a) :=
        irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ hn ⟨b, by rw [← hb, sq]⟩
      obtain ⟨x, hx⟩ := hroot hp (neg_one_notMem_cone_X_sq_sub_C ha hp)
      apply hn
      use x
      simpa [sq, sub_eq_zero, eq_comm] using hx
    · intro f hf
      induction f using WfDvdMonoid.induction_on_irreducible with
      | zero => simp at hf
      | unit u hu => simp [natDegree_eq_zero_of_isUnit hu] at hf
      | mul a i ha hi iha =>
        by_cases hio : Odd i.natDegree
        · obtain ⟨x, hx⟩ := hroot hi (neg_one_notMem_cone_of_odd hi hio)
          exact ⟨x, hx.dvd (dvd_mul_right i a)⟩
        rw [natDegree_mul hi.ne_zero ha, Nat.odd_add'] at hf
        obtain ⟨x, hx⟩ := iha <| hf.mpr <| Nat.not_odd_iff_even.mp hio
        exact ⟨x, hx.dvd (dvd_mul_left a i)⟩
  have hK (x : K) : algebraMap K L x ∈ F := by
    rcases le_total 0 x with hx | hx
    · exact hNF <| hbase ⟨x, hx, rfl⟩
    · rw [← neg_neg x, map_neg]
      exact neg_mem <| hNF <| hbase ⟨-x, neg_nonneg.mpr hx, rfl⟩
  use F.toIntermediateField hK, o, ho, hF
  change StrictMono ((algebraMap K L).codRestrict F hK)
  apply Monotone.strictMono_of_injective
  · apply (monotone_iff_map_nonneg _).mpr
    intro x hx
    exact hNo _ <| hbase ⟨x, hx, rfl⟩
  · exact ((algebraMap K L).codRestrict F hK).injective

end RealClosure
