module

public meta import AlphaCentauri.Zoo.Attribute
public import AlphaCentauri.FirstOrder.Axiomatizability
public import AlphaCentauri.FirstOrder.Arithmetic.ZRing
public import AlphaCentauri.FirstOrder.Arithmetic.OpenFormula
public import AlphaCentauri.ToMathlib.Algebra.Polynomial.LeadingCoeffOrder
public import AlphaCentauri.ToMathlib.FieldTheory.IsRealClosed.IntegerPart
public import AlphaCentauri.ToMathlib.OpenPredicate.IntegerConstantPolynomial
public import AlphaCentauri.ToMathlib.OpenPredicate.IntegerPolynomial
public import AlphaCentauri.ToMathlib.OpenPredicate.PadicIntegralPolynomial
public import Foundation.FirstOrder.Arithmetic.IOpen.Basic
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Algebra.Order.Nonneg.Ring
public import Mathlib.Algebra.Order.Ring.Rat

/-! # Models of open induction and of `ℤ`-rings

Models of open induction and of `ℤ`-rings, and Wilkie's extension theorem.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

/-- Stopgap form of `Arithmetic.succ_induction` usable with `induction`, until it is restated in
Foundation. -/
@[elab_as_elim]
lemma succ_induction' {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻] {motive : V → Prop}
    (definable : ∃ φ : ArithmeticSemiformula V 1, φ.Open ∧ ∀ x, motive x ↔ φ.Eval ![x] id)
    (zero : motive 0) (succ : ∀ x, motive x → motive (x + 1)) (x : V) : motive x :=
  succ_induction definable zero succ x

end FFL.FirstOrder.Arithmetic

/-! ## The non-negative part of a discretely ordered ring -/

section

open FFL FirstOrder OpenPredicate

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma Nonneg.models_addEqOfLt [DiscretelyOrdered R] :
    (Nonneg R)↓[ℒₒᵣ] ⊧ Arithmetic.PeanoMinus.Axiom.addEqOfLt := by
  suffices ∀ x y : Nonneg R, x < y → ∃ z < y + 1, x + z = y by
    simpa [models_iff, Semiformula.eval_bexsLTSucc] using this
  intro x y h
  obtain ⟨z, rfl⟩ := exists_add_of_le h.le
  use z
  and_intros
  · exact le_add_self.trans_lt (lt_add_one _)
  · rfl

private lemma Nonneg.models_mulLtMul : (Nonneg R)↓[ℒₒᵣ] ⊧ Arithmetic.PeanoMinus.Axiom.mulLtMul := by
  simpa [models_iff] using fun (x y z : Nonneg R) (h : x < y) (hz : 0 < z) ↦
    mul_lt_mul_of_pos_right h hz

private lemma Nonneg.models_distr : (Nonneg R)↓[ℒₒᵣ] ⊧ Arithmetic.PeanoMinus.Axiom.distr := by
  simpa [models_iff] using fun x y z : Nonneg R ↦ mul_add x y z

/-- The non-negative part of a discretely ordered ring is a model of `𝗣𝗔⁻`.
- [Kay91, §2.1] -/
instance [DiscretelyOrdered R] : (Nonneg R)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_theory_iff.mpr fun {σ} h ↦ by
  rcases (h : Arithmetic.IsPeanoMinusAxiom σ)
  case equal h => exact models_theory_iff.mp inferInstance _ h
  case addEqOfLt => exact Nonneg.models_addEqOfLt
  case oneLeOfZeroLt =>
    suffices ∀ x : Nonneg R, 0 < x → 1 ≤ x by simpa [models_iff] using this
    intro x h
    exact DiscretelyOrdered.one_le_of_pos (x : R) h
  case addAssoc => simpa [models_iff] using fun x y z : Nonneg R ↦ add_assoc x y z
  case addComm => simpa [models_iff] using fun x y : Nonneg R ↦ add_comm x y
  case mulAssoc => simpa [models_iff] using fun x y z : Nonneg R ↦ mul_assoc x y z
  case mulComm => simpa [models_iff] using fun x y : Nonneg R ↦ mul_comm x y
  case mulLtMul => exact Nonneg.models_mulLtMul
  case distr => exact Nonneg.models_distr
  case ltTrans =>
    simpa [models_iff] using fun (x y z : Nonneg R) (h : x < y) ↦ h.trans (c := z)
  case ltTri => simpa [models_iff] using fun x y : Nonneg R ↦ lt_trichotomy x y
  all_goals simp [models_iff]

namespace Nonneg

/-- The inclusion of the non-negative part, as an embedding of `ℒₒᵣ`-structures. -/
def oRingEmbedding : Nonneg R ↪ₛ[ℒₒᵣ] R where
  toFun := Nonneg.val
  func' f v := by cases f <;> rfl
  rel' r _ := by cases r; exacts [congrArg Nonneg.val, id]
  toFun_inj := Nonneg.val_injective
  rel_inv' r _ := by cases r; exacts [Nonneg.ext, id]

@[simp]
lemma coe_oRingEmbedding : ⇑(oRingEmbedding : Nonneg R ↪ₛ[ℒₒᵣ] R) = Nonneg.val := rfl

/-- The non-negative part of a discretely ordered ring is a model of `𝗜𝗢𝗽𝗲𝗻` if and only
if the ring satisfies open induction.
- [BO96, §1]
- [GG17, §2.3] -/
theorem models_IOpen_iff [DiscretelyOrdered R] : (Nonneg R)↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 ↔ OpenInduction R := by
  constructor
  · intro _ P hP h0 hs x hx
    obtain ⟨θ, hθ, h⟩ := exists_open_eval_iff (M := Nonneg R) (ι := Nonneg.val)
      (fun x ↦ ⟨toNonneg x, toNonneg (-x), by simp⟩) hP
    have hθP (y : Nonneg R) : P ![(y : R)] ↔ θ.Eval ![y] id := by
      simpa [← h, Matrix.constant_eq_singleton] using
        (Semiformula.eval_hom_iff_of_open oRingEmbedding hθ (e₁ := ![y]) (ε₁ := id)).symm
    suffices ∀ y : Nonneg R, P ![(y : R)] from this ⟨x, hx⟩
    intro y
    induction y using Arithmetic.succ_induction' (V := Nonneg R) with
    | definable => exact ⟨θ, hθ, hθP⟩
    | zero => exact h0
    | succ y ih => exact hs y y.val_nonneg ih
  · intro h
    apply Semantics.ModelsSet.union_iff.mpr
    and_intros
    · infer_instance
    · apply Semantics.modelsSet_iff.mpr
      rintro _ ⟨φ, hφ, rfl⟩
      suffices ∀ f : ℕ → Nonneg R, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
          ∀ x, φ.Eval ![x] f by
        simpa [models_iff, Semiformula.eval_univCl, Arithmetic.succInd, Semiformula.eval_substs,
          Matrix.constant_eq_singleton] using this
      intro f h0 hs x
      have hφP (y : Nonneg R) : φ.Eval ![y] f ↔ φ.Eval ![(y : R)] fun i ↦ (f i : R) := by
        simpa [Matrix.constant_eq_singleton, Function.comp_def] using
          Semiformula.eval_hom_iff_of_open oRingEmbedding hφ (e₁ := ![y]) (ε₁ := f)
      apply (hφP x).mpr
      exact h _ (isOpen_eval _ hφ) ((hφP 0).mp h0)
        (fun r hr hB ↦ (hφP (⟨r, hr⟩ + 1)).mp (hs ⟨r, hr⟩ ((hφP ⟨r, hr⟩).mpr hB))) x x.val_nonneg

/-- The natural number cast of the semiring structure that the `𝗣𝗔⁻` model structure on
`Nonneg R` induces agrees with the cast of `Nonneg R` itself. -/
lemma natCast_foundation [DiscretelyOrdered R] (m : ℕ) :
    @Nat.cast (Nonneg R) Arithmetic.instCommSemiring_foundation.toNatCast m = (m : Nonneg R) := by
  induction m with
  | zero => rw [@Nat.cast_zero _ Arithmetic.instCommSemiring_foundation.toAddMonoidWithOne,
      Nat.cast_zero]
  | succ m ih => rw [@Nat.cast_succ _ Arithmetic.instCommSemiring_foundation.toAddMonoidWithOne,
      Nat.cast_succ, ih]

/-- The numerals of the `𝗣𝗔⁻` model structure on `Nonneg R` are those of `R`. -/
lemma coe_ofNat_foundation [DiscretelyOrdered R] (n : ℕ) [n.AtLeastTwo] :
    ((@OfNat.ofNat (Nonneg R) n (@instOfNatAtLeastTwo _ n
      Arithmetic.instCommSemiring_foundation.toNatCast _) : Nonneg R) : R) = OfNat.ofNat n := by
  rw [← @Nat.cast_ofNat (Nonneg R) n Arithmetic.instCommSemiring_foundation.toNatCast _,
    natCast_foundation]
  exact Nat.cast_ofNat

/-- The non-negative part of a discretely ordered ring in which every element can be divided with
remainder by every positive natural number is a model of `ZRing`.
- [Wil78, §2]
- [BO96, §1] -/
theorem models_ZRing [DiscretelyOrdered R]
    (h : ∀ (a : R) {n : ℕ}, 0 < n → ∃ q r : R, 0 ≤ r ∧ r < n ∧ a = n * q + r) :
    (Nonneg R)↓[ℒₒᵣ] ⊧* Arithmetic.ZRing := by
  apply models_theory_iff.mpr
  rintro σ (hσ | ⟨n, rfl⟩)
  · exact models_of_mem hσ
  · apply (Arithmetic.models_standardEuclideanDivisionBy_iff (n + 1)).mpr
    intro b
    obtain ⟨q, r, hr₀, hr, e⟩ := h (b : R) n.succ_pos
    have hq : 0 ≤ q := by
      by_contra! hq
      have := DiscretelyOrdered.one_le_of_pos (-q) (neg_pos.mpr hq)
      nlinarith [b.val_nonneg]
    have h₁ : (⟨r, hr₀⟩ : Nonneg R) < ((n + 1 : ℕ) : Nonneg R) := by exact_mod_cast hr
    have h₂ : b = ((n + 1 : ℕ) : Nonneg R) * ⟨q, hq⟩ + ⟨r, hr₀⟩ := by
      apply Nonneg.ext
      simpa using e
    use ⟨q, hq⟩, ⟨r, hr₀⟩
    rw [natCast_foundation]
    and_intros
    · exact h₁
    · exact h₂

end Nonneg

/-- A canonically and discretely ordered semiring with Euclidean division by the positive integers
embeds into the non-negative part of a ring satisfying open induction. -/
private lemma Nonneg.exists_models_IOpen_embedding (M : Type) [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] (hone : ∀ c : M, 0 < c → 1 ≤ c)
    (hdiv : ∀ a : M, ∀ n : ℕ, 0 < n → ∃ q r : M, r < n ∧ a = n * q + r) :
    ∃ (N : Type) (_ : ORingStructure N), N↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 ∧ Nonempty (M ↪ₛ[ℒₒᵣ] N) := by
  obtain ⟨Φ, _, _, _, _, S, e, he, hdisc, hint⟩ := RealClosure.exists_integerPart M hone hdiv
  have : DiscretelyOrdered S := ⟨fun x hx ↦ hdisc x x.property hx⟩
  have hopen : OpenInduction S := by
    apply openInduction_of_integerPart S.subtype (fun _ _ h ↦ h)
    · intro f a b hab ha hb
      obtain ⟨c, ⟨hc₁, hc₂⟩, hc⟩ := IsRealClosed.exists_mem_Ioo_isRoot hab ha hb
      exact ⟨c, hc₁, hc₂, hc⟩
    · intro f hf α hα
      obtain ⟨r, hr, h⟩ := hint (f.map S.subtype)
        ((Polynomial.map_ne_zero_iff S.subtype_injective).mpr hf) (fun i ↦ by simp) α hα
      exact ⟨⟨r, hr⟩, h⟩
  have h0 (a : M) : 0 ≤ e a := by
    rw [← map_zero e]
    exact he.monotone zero_le
  let Θ : M → Nonneg S := fun a ↦ ⟨e a, h0 a⟩
  have hΘ : StrictMono Θ := fun _ _ h ↦ he h
  use Nonneg S, inferInstance
  constructor
  · exact Nonneg.models_IOpen_iff.mpr hopen
  constructor
  exact
    { toFun := Θ
      func' := fun f v ↦ by
        cases f <;> apply Nonneg.ext
        exacts [map_zero e, map_one e, map_add e _ _, map_mul e _ _]
      rel' := fun r _ ↦ by
        cases r
        exacts [congrArg Θ, fun h ↦ hΘ h]
      toFun_inj := hΘ.injective
      rel_inv' := fun r _ ↦ by
        cases r
        exacts [fun h ↦ hΘ.injective h, fun h ↦ hΘ.lt_iff_lt.mp h] }

end

/-! ## Polynomials with integer constant term -/

namespace IntegerConstantPolynomial

open FFL FirstOrder Polynomial

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The non-negative part of `IntegerConstantPolynomial K` is a model of `ZRing`.
- [DAq05, §2]
- [Raf10, Introduction] -/
theorem models_ZRing : (Nonneg (IntegerConstantPolynomial K))↓[ℒₒᵣ] ⊧* Arithmetic.ZRing :=
  Nonneg.models_ZRing exists_eq_mul_add_of_pos

lemma not_models_exists_sqrt : (Nonneg (IntegerConstantPolynomial K))↓[ℒₒᵣ] ⊭
    “∀ x, ∃ y, y * y ≤ x ∧ x < (y + 1) * (y + 1)” := by
  have hX : 0 ≤ X K := by simpa using (natCast_lt_X (K := K) 0).le
  suffices ¬∀ x : Nonneg (IntegerConstantPolynomial K), ∃ y : Nonneg (IntegerConstantPolynomial K),
      y * y ≤ x ∧ x < (y + 1) * (y + 1) by
    simpa [Semantics.NotModels, models_iff]
  intro h
  obtain ⟨y, h₁, h₂⟩ := h ⟨_, hX⟩
  exact not_mul_self_le_X_and_X_lt (y : IntegerConstantPolynomial K) ⟨h₁, h₂⟩

end IntegerConstantPolynomial

/-! ## Polynomials with integer coefficients -/

namespace IntegerPolynomial

open FFL FirstOrder

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The non-negative part of `IntegerPolynomial K` does not satisfy division with remainder by
`2`.
- [Kay91, §2.1] -/
lemma not_models_standardEuclideanDivisionBy_two :
    (Nonneg (IntegerPolynomial K))↓[ℒₒᵣ] ⊭ Arithmetic.standardEuclideanDivisionBy 2 := by
  rw [Semantics.NotModels, Arithmetic.models_standardEuclideanDivisionBy_iff]
  simp only [Nonneg.natCast_foundation, not_forall, not_exists, not_and]
  use ⟨X K, zero_le_X⟩
  intro q r hr e
  apply X_ne_two_mul_add r.val_nonneg (by exact_mod_cast hr)
  exact (congrArg Nonneg.val e).trans (by push_cast; rfl)

end IntegerPolynomial

namespace FFL.FirstOrder.Arithmetic

/-- `𝗣𝗔⁻` is strictly weaker than `ZRing`.
- [Kay91, §2.1] -/
@[zoo]
theorem PeanoMinus_strictlyWeakerThan_ZRing : 𝗣𝗔⁻ ⪱ ZRing :=
  Entailment.StrictlyWeakerThan.of_unprovable_provable
    (unprovable_of_countermodel _ (IntegerPolynomial.not_models_standardEuclideanDivisionBy_two ℚ))
    (Entailment.by_axm (Set.mem_union_right _ ⟨1, rfl⟩))

/-- `𝗣𝗔⁻` is strictly weaker than `𝗜𝗢𝗽𝗲𝗻`.
- [Kay91, §2.1] -/
@[zoo]
theorem PeanoMinus_strictlyWeakerThan_IOpen : 𝗣𝗔⁻ ⪱ 𝗜𝗢𝗽𝗲𝗻 :=
  Entailment.swt_of_swt_of_wt PeanoMinus_strictlyWeakerThan_ZRing inferInstance

@[zoo]
theorem ZRing_strictlyWeakerThan_IOpen : ZRing ⪱ 𝗜𝗢𝗽𝗲𝗻 := by
  have := IntegerConstantPolynomial.models_ZRing ℚ
  apply Entailment.StrictlyWeakerThan.of_unprovable_provable
    (unprovable_of_countermodel _ (IntegerConstantPolynomial.not_models_exists_sqrt ℚ))
  apply complete.{0}
  intro V _ _
  suffices ∀ x : V, ∃ y, y * y ≤ x ∧ x < (y + 1) * (y + 1) by simpa [models_iff]
  intro x
  use √x
  and_intros
  · exact sqrt_spec_le x
  · exact sqrt_spec_lt x

end FFL.FirstOrder.Arithmetic

/-! ## Wilkie's extension theorem -/

namespace FFL.FirstOrder.Arithmetic

/-- Every model of `ZRing` embeds into a model of `𝗜𝗢𝗽𝗲𝗻`.
- [Wil78, Lemma 3.2]
- [BO96, Theorem 1.2]
- [Raf10, Wilkie's Extension Theorem] -/
theorem exists_models_IOpen_embedding_of_models_ZRing
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* ZRing] :
    ∃ (N : Type) (_ : ORingStructure N), N↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 ∧ Nonempty (M ↪ₛ[ℒₒᵣ] N) :=
  Nonneg.exists_models_IOpen_embedding M (fun _ hc ↦ pos_iff_one_le.mp hc) fun a n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
    exact (models_standardEuclideanDivisionBy_iff (m + 1)).mp
      (models_of_mem (T := ZRing) (Set.mem_union_right _ ⟨m, rfl⟩)) a

open _root_.FFL.FirstOrder.Semiformula in
/-- `𝗜𝗢𝗽𝗲𝗻` and `ZRing` prove the same universal closures of open formulas.
- [Wil78, §1]
- [Moh11, §1] -/
theorem provable_univCl_IOpen_iff {φ : ArithmeticSemiformula ℕ 0} (hφ : φ.Open) :
    𝗜𝗢𝗽𝗲𝗻 ⊢ φ.univCl ↔ ZRing ⊢ φ.univCl := by
  constructor
  · intro h
    apply complete.{0}
    intro M _ _
    obtain ⟨N, _, hN, ⟨Θ⟩⟩ := exists_models_IOpen_embedding_of_models_ZRing M
    have hN := models_iff_proposition.mp <| models_of_provable hN h
    apply models_iff_proposition.mpr
    intro f
    apply (eval_hom_iff_of_open Θ hφ).mpr
    simpa [Matrix.empty_eq] using hN (Θ ∘ f)
  · exact ZRing_weakerThan_IOpen.pbl

open _root_.FFL.FirstOrder.Semiformula in
/-- The universal closure of an open formula that fails in some model of `ZRing` is not
provable in `𝗜𝗢𝗽𝗲𝗻`.
- [Wil78, §1] -/
lemma not_provable_IOpen_allClosure {n : ℕ} {φ : ArithmeticSemisentence n} (hφ : φ.Open)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* ZRing] {e : Fin n → M} (h : ¬ Evalb e φ) :
    𝗜𝗢𝗽𝗲𝗻 ⊬ ∀¹* φ := by
  intro hp
  obtain ⟨N, _, hN, ⟨Θ⟩⟩ := exists_models_IOpen_embedding_of_models_ZRing M
  have := models_of_provable hN hp
  have := Semiformula.eval_allClosure.mp (models_iff.mp this)
  apply h
  apply (eval_hom_iff_of_open Θ hφ (ε₁ := Empty.elim)).mpr
  rw [Subsingleton.elim (Θ ∘ Empty.elim) Empty.elim]
  exact this _

end FFL.FirstOrder.Arithmetic
