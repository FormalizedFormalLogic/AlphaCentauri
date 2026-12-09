module

public import AlphaCentauri.Interpretability.Restriction
public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

/-! # Interpretation of $\mathsf{PA}^-$ in $\mathsf{Q}$ -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] {a b c d x y z : V}

/--
Addition of `x` on the right is associative, commutes with the successor on the left, has `0` as
a left unit, and is cancellable.
- [Mur24, §6, Theorem 24]
-/
@[mk_iff]
structure IsPreadditive (x : V) : Prop where
  add_assoc : ∀ u v, u + v + x = u + (v + x)
  zero_add : 0 + x = x
  add_one_add : ∀ u, u + 1 + x = u + x + 1
  add_right_cancel : ∀ u v, u + x = v + x → u = v

/-- The formula defining `IsPreadditive`. -/
def isPreadditiveDef : ArithmeticSemisentence 1 :=
  “x. (∀ u v, u + v + x = u + (v + x)) ∧ 0 + x = x ∧ (∀ u, u + 1 + x = u + x + 1) ∧
    (∀ u v, u + x = v + x → u = v)”

@[simp]
lemma eval_isPreadditiveDef : V ⊧/![x] isPreadditiveDef ↔ IsPreadditive x := by
  simp [isPreadditiveDef, isPreadditive_iff]

/--
`x` is preadditive, and commutes and is comparable with every preadditive element.
- [Mur24, §6, Theorem 24]
-/
@[mk_iff]
structure IsAdditive (x : V) : Prop extends IsPreadditive x where
  add_comm : ∀ u, IsPreadditive u → u + x = x + u
  comparable : ∀ u, IsPreadditive u → ∃ z, z + x = u ∨ z + u = x

/-- The formula defining `IsAdditive`. -/
def isAdditiveDef : ArithmeticSemisentence 1 :=
  “x. !isPreadditiveDef x ∧ (∀ u, !isPreadditiveDef u → u + x = x + u) ∧
    (∀ u, !isPreadditiveDef u → ∃ z, z + x = u ∨ z + u = x)”

@[simp]
lemma eval_isAdditiveDef : V ⊧/![x] isAdditiveDef ↔ IsAdditive x := by
  simp [isAdditiveDef, isAdditive_iff]

/--
`x` is additive, and multiplication by `x` on the right preserves the additive elements,
distributes over their sums from both sides, and has `0` and `1` as a left zero and a left unit.
- [Mur24, §6, Theorem 24]
-/
@[mk_iff]
structure IsPremultiplicative (x : V) : Prop extends IsAdditive x where
  isAdditive_mul : ∀ u, IsAdditive u → IsAdditive (u * x)
  mul_add : ∀ u v, IsAdditive u → u * (v + x) = u * v + u * x
  add_mul : ∀ u v, IsAdditive u → IsAdditive v → (u + v) * x = u * x + v * x
  zero_mul : 0 * x = 0
  one_mul : 1 * x = x

/-- The formula defining `IsPremultiplicative`. -/
def isPremultiplicativeDef : ArithmeticSemisentence 1 :=
  “x. !isAdditiveDef x ∧ (∀ u, !isAdditiveDef u → !isAdditiveDef (u * x)) ∧
    (∀ u v, !isAdditiveDef u → u * (v + x) = u * v + u * x) ∧
    (∀ u v, !isAdditiveDef u → !isAdditiveDef v → (u + v) * x = u * x + v * x) ∧
    0 * x = 0 ∧ 1 * x = x”

@[simp]
lemma eval_isPremultiplicativeDef : V ⊧/![x] isPremultiplicativeDef ↔ IsPremultiplicative x := by
  simp [isPremultiplicativeDef, isPremultiplicative_iff]

/--
Multiplication by `x` on the right is associative.
- [Mur24, §6, Theorem 24]
-/
def IsMulAssoc (x : V) : Prop :=
  ∀ u v, IsAdditive u → IsPremultiplicative v → u * v * x = u * (v * x)

/-- The formula defining `IsMulAssoc`. -/
def isMulAssocDef : ArithmeticSemisentence 1 :=
  “x. ∀ u v, !isAdditiveDef u → !isPremultiplicativeDef v → u * v * x = u * (v * x)”

@[simp]
lemma eval_isMulAssocDef : V ⊧/![x] isMulAssocDef ↔ IsMulAssoc x := by
  simp [isMulAssocDef, IsMulAssoc]

/--
`x` is premultiplicative, and multiplication by `x` on the right is associative and commutative,
and preserves the premultiplicative elements.
- [Mur24, §6, Theorem 24]
-/
@[mk_iff]
structure IsMultiplicative (x : V) : Prop extends IsPremultiplicative x where
  mul_assoc : IsMulAssoc x
  mul_comm : ∀ u, IsPremultiplicative u → IsMulAssoc u → u * x = x * u
  isPremultiplicative_mul : ∀ u, IsPremultiplicative u → IsPremultiplicative (u * x)

/-- The formula defining `IsMultiplicative`. -/
def isMultiplicativeDef : ArithmeticSemisentence 1 :=
  “x. !isPremultiplicativeDef x ∧ !isMulAssocDef x ∧
    (∀ u, !isPremultiplicativeDef u → !isMulAssocDef u → u * x = x * u) ∧
    (∀ u, !isPremultiplicativeDef u → !isPremultiplicativeDef (u * x))”

@[simp]
lemma eval_isMultiplicativeDef : V ⊧/![x] isMultiplicativeDef ↔ IsMultiplicative x := by
  simp [isMultiplicativeDef, isMultiplicative_iff]

/--
`y` is the sum of a successor and `x`.
- [Mur24, §6, Theorem 24]
-/
def LeftLT (x y : V) : Prop := ∃ z, z + 1 + x = y

/-- The formula defining `LeftLT`. -/
def leftLTDef : ArithmeticSemisentence 2 := “x y. ∃ z, z + 1 + x = y”

@[simp]
lemma eval_leftLTDef : V ⊧/![x, y] leftLTDef ↔ LeftLT x y := by
  simp [leftLTDef, LeftLT]

namespace IsPreadditive

protected lemma add (hx : IsPreadditive x) (hy : IsPreadditive y) : IsPreadditive (x + y) where
  add_assoc u v := by simp only [← hy.add_assoc, hx.add_assoc]
  zero_add := by rw [← hy.add_assoc, hx.zero_add]
  add_one_add u := by simp only [← hy.add_assoc, hx.add_one_add, hy.add_one_add]
  add_right_cancel u v h := by
    rw [← hy.add_assoc, ← hy.add_assoc] at h
    exact hx.add_right_cancel _ _ <| hy.add_right_cancel _ _ h

lemma of_add (hx : IsPreadditive x) (h : IsPreadditive (z + x)) : IsPreadditive z where
  add_assoc u v := hx.add_right_cancel _ _ <| by
    simp only [hx.add_assoc]
    rw [← hx.add_assoc v z, hx.add_assoc, h.add_assoc]
  zero_add := hx.add_right_cancel _ _ <| by rw [hx.add_assoc, h.zero_add]
  add_one_add u := hx.add_right_cancel _ _ <| by
    rw [hx.add_assoc, h.add_one_add, hx.add_one_add, hx.add_assoc]
  add_right_cancel u v huv := h.add_right_cancel _ _ <| by
    rw [← hx.add_assoc, ← hx.add_assoc, huv]

end IsPreadditive

namespace IsAdditive

protected lemma add (hx : IsAdditive x) (hy : IsAdditive y) : IsAdditive (x + y) where
  toIsPreadditive := hx.toIsPreadditive.add hy.toIsPreadditive
  add_comm u hu := by
    rw [← hy.add_assoc, hx.add_comm u hu, hy.add_assoc, hy.add_comm u hu, hu.add_assoc]
  comparable u hu := by
    obtain ⟨w, rfl | rfl⟩ := hy.comparable u hu
    · obtain ⟨v, rfl | rfl⟩ := hx.comparable w <| hy.toIsPreadditive.of_add hu <;>
        use v <;> simp [hy.add_assoc]
    · use x + w
      simp [hu.add_assoc]

lemma of_add (hx : IsAdditive x) (h : IsAdditive (z + x)) : IsAdditive z where
  toIsPreadditive := hx.toIsPreadditive.of_add h.toIsPreadditive
  add_comm u hu := hx.add_right_cancel _ _ <| by
    rw [hx.add_assoc, hx.add_assoc, hx.add_comm u hu, ← hu.add_assoc, h.add_comm u hu]
  comparable u hu := by
    obtain ⟨w, hw | hw⟩ := h.comparable (u + x) (hu.add hx.toIsPreadditive)
    · use w
      exact Or.inl <| hx.add_right_cancel _ _ <| by rw [hx.add_assoc, hw]
    · use w
      exact Or.inr <| hx.add_right_cancel _ _ <| by rw [hx.add_assoc, hw]

lemma add_add_add_comm (hb : IsPreadditive b) (hc : IsAdditive c) (hd : IsPreadditive d) (a : V) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [← hd.add_assoc, hc.add_assoc, hc.add_comm b hb, ← hb.add_assoc, hd.add_assoc]

end IsAdditive

protected lemma IsMultiplicative.mul (hx : IsMultiplicative x) (hy : IsMultiplicative y) :
    IsMultiplicative (x * y) where
  toIsPremultiplicative := hy.isPremultiplicative_mul x hx.toIsPremultiplicative
  mul_assoc u v hu hv := by
    rw [← hy.mul_assoc _ x (hv.isAdditive_mul u hu) hx.toIsPremultiplicative,
      hx.mul_assoc u v hu hv, hy.mul_assoc u _ hu (hx.isPremultiplicative_mul v hv),
      hy.mul_assoc v x hv.toIsAdditive hx.toIsPremultiplicative]
  mul_comm u hu hu' := by
    rw [← hy.mul_assoc u x hu.toIsAdditive hx.toIsPremultiplicative, hx.mul_comm u hu hu',
      hy.mul_assoc x u hx.toIsAdditive hu, hy.mul_comm u hu hu',
      hu' x y hx.toIsAdditive hy.toIsPremultiplicative]
  isPremultiplicative_mul u hu := by
    rw [← hy.mul_assoc u x hu.toIsAdditive hx.toIsPremultiplicative]
    exact hy.isPremultiplicative_mul _ <| hx.isPremultiplicative_mul u hu

section

variable [V↓[ℒₒᵣ] ⊧* 𝗤]

namespace IsPreadditive

protected lemma zero : IsPreadditive (0 : V) := by constructor <;> simp

protected lemma one : IsPreadditive (1 : V) where
  add_assoc u v := (Arithmetic.add_succ u v).symm
  zero_add := zero_add_one
  add_one_add _ := rfl
  add_right_cancel _ _ := succ_inj

end IsPreadditive

namespace IsAdditive

protected lemma zero : IsAdditive (0 : V) where
  toIsPreadditive := .zero
  add_comm u hu := by rw [hu.zero_add, Arithmetic.add_zero]
  comparable u _ := by
    use u
    simp

protected lemma one : IsAdditive (1 : V) where
  toIsPreadditive := .one
  add_comm u hu := by
    nth_rw 2 [← zero_add_one]
    rw [hu.add_one_add, hu.zero_add]
  comparable u _ := by
    rcases zero_or_succ u with rfl | ⟨z, rfl⟩
    · use 1
      simp
    · use z
      exact .inl rfl

end IsAdditive

lemma mul_one_of_zero_add (hx : 0 + x = x) : x * 1 = x := by
  rw [← zero_add_one, Arithmetic.mul_succ, Arithmetic.mul_zero, hx]

namespace IsPremultiplicative

protected lemma zero : IsPremultiplicative (0 : V) where
  toIsAdditive := .zero
  isAdditive_mul u _ := by simpa using IsAdditive.zero
  mul_add u v _ := by simp
  add_mul u v _ _ := by simp
  zero_mul := by simp
  one_mul := by simp

protected lemma one : IsPremultiplicative (1 : V) where
  toIsAdditive := .one
  isAdditive_mul u hu := by rwa [mul_one_of_zero_add hu.zero_add]
  mul_add u v hu := by rw [mul_one_of_zero_add hu.zero_add, Arithmetic.mul_succ]
  add_mul u v hu hv := by simp only [mul_one_of_zero_add, (hu.add hv).zero_add, hu.zero_add,
    hv.zero_add]
  zero_mul := by simp
  one_mul := by simp

protected lemma add (hx : IsPremultiplicative x) (hy : IsPremultiplicative y) :
    IsPremultiplicative (x + y) where
  toIsAdditive := hx.toIsAdditive.add hy.toIsAdditive
  isAdditive_mul u hu := by
    rw [hy.mul_add u x hu]
    exact (hx.isAdditive_mul u hu).add <| hy.isAdditive_mul u hu
  mul_add u v hu := by
    rw [← hy.add_assoc, hy.mul_add u _ hu, hx.mul_add u v hu, hy.mul_add u x hu,
      (hy.isAdditive_mul u hu).add_assoc]
  add_mul u v hu hv := by
    rw [hy.mul_add _ x (hu.add hv), hy.mul_add u x hu, hy.mul_add v x hv, hx.add_mul u v hu hv,
      hy.add_mul u v hu hv, IsAdditive.add_add_add_comm (hx.isAdditive_mul v hv).toIsPreadditive
        (hy.isAdditive_mul u hu) (hy.isAdditive_mul v hv).toIsPreadditive]
  zero_mul := by rw [hy.mul_add 0 x .zero, hx.zero_mul, hy.zero_mul, Arithmetic.add_zero]
  one_mul := by rw [hy.mul_add 1 x .one, hx.one_mul, hy.one_mul]

lemma of_add (hx : IsPremultiplicative x) (h : IsPremultiplicative (z + x)) :
    IsPremultiplicative z := by
  have hz (u) (hu : IsAdditive u) : IsAdditive (u * z) :=
    (hx.isAdditive_mul u hu).of_add <| by
      rw [← hx.mul_add u z hu]
      exact h.isAdditive_mul u hu
  constructor
  · exact hx.toIsAdditive.of_add h.toIsAdditive
  · exact hz
  · intro u v hu
    apply (hx.isAdditive_mul u hu).add_right_cancel
    rw [← hx.mul_add u _ hu, hx.add_assoc, h.mul_add u v hu, hx.mul_add u z hu,
      (hx.isAdditive_mul u hu).add_assoc]
  · intro u v hu hv
    apply (hx.isAdditive_mul _ (hu.add hv)).add_right_cancel
    rw [← hx.mul_add _ z (hu.add hv), h.add_mul u v hu hv, hx.mul_add u z hu, hx.mul_add v z hv,
      hx.add_mul u v hu hv, IsAdditive.add_add_add_comm (hx.isAdditive_mul u hu).toIsPreadditive
        (hz v hv) (hx.isAdditive_mul v hv).toIsPreadditive]
  · have h₁ := hx.mul_add 0 z .zero
    rwa [h.zero_mul, hx.zero_mul, Arithmetic.add_zero, eq_comm] at h₁
  · apply hx.add_right_cancel
    have h₁ := hx.mul_add 1 z .one
    rwa [h.one_mul, hx.one_mul, eq_comm] at h₁

end IsPremultiplicative

namespace IsMultiplicative

protected lemma zero : IsMultiplicative (0 : V) where
  toIsPremultiplicative := .zero
  mul_assoc u v _ _ := by simp
  mul_comm u hu _ := by simp [hu.zero_mul]
  isPremultiplicative_mul u _ := by simpa using IsPremultiplicative.zero

protected lemma one : IsMultiplicative (1 : V) where
  toIsPremultiplicative := .one
  mul_assoc u v hu hv := by
    rw [mul_one_of_zero_add hv.zero_add, mul_one_of_zero_add (hv.isAdditive_mul u hu).zero_add]
  mul_comm u hu _ := by rw [mul_one_of_zero_add hu.zero_add, hu.one_mul]
  isPremultiplicative_mul u hu := by rwa [mul_one_of_zero_add hu.zero_add]

protected lemma add (hx : IsMultiplicative x) (hy : IsMultiplicative y) :
    IsMultiplicative (x + y) where
  toIsPremultiplicative := hx.toIsPremultiplicative.add hy.toIsPremultiplicative
  mul_assoc u v hu hv := by
    rw [hy.mul_add _ x (hv.isAdditive_mul u hu), hy.mul_add v x hv.toIsAdditive,
      (hy.isPremultiplicative_mul v hv).mul_add u _ hu, hx.mul_assoc u v hu hv,
      hy.mul_assoc u v hu hv]
  mul_comm u hu hu' := by
    rw [hy.mul_add u x hu.toIsAdditive, hu.add_mul x y hx.toIsAdditive hy.toIsAdditive,
      hx.mul_comm u hu hu', hy.mul_comm u hu hu']
  isPremultiplicative_mul u hu := by
    rw [hy.mul_add u x hu.toIsAdditive]
    exact (hx.isPremultiplicative_mul u hu).add <| hy.isPremultiplicative_mul u hu

lemma of_add (hx : IsMultiplicative x) (h : IsMultiplicative (z + x)) : IsMultiplicative z where
  toIsPremultiplicative := hx.toIsPremultiplicative.of_add h.toIsPremultiplicative
  mul_assoc u v hu hv := by
    apply (hx.isAdditive_mul _ (hv.isAdditive_mul u hu)).add_right_cancel
    rw [← hx.mul_add _ z (hv.isAdditive_mul u hu), h.mul_assoc u v hu hv,
      hx.mul_add v z hv.toIsAdditive, (hx.isPremultiplicative_mul v hv).mul_add u _ hu,
      hx.mul_assoc u v hu hv]
  mul_comm u hu hu' := by
    apply (hx.isAdditive_mul u hu.toIsAdditive).add_right_cancel
    rw [← hx.mul_add u z hu.toIsAdditive, h.mul_comm u hu hu', hx.mul_comm u hu hu',
      hu.add_mul z x (hx.toIsAdditive.of_add h.toIsAdditive) hx.toIsAdditive]
  isPremultiplicative_mul u hu := by
    apply (hx.isPremultiplicative_mul u hu).of_add
    rw [← hx.mul_add u z hu.toIsAdditive]
    exact h.isPremultiplicative_mul u hu

end IsMultiplicative

end

namespace PeanoMinus

open DirectTranslation

/--
The translation of the language of arithmetic into $\mathsf{Q}$ on the multiplicative elements:
`0`, `1`, `+` and `*` are unchanged, and `<` is `LeftLT`.
- [Mur24, §6, Theorem 24]
-/
def multiplicativeTranslation : DirectTranslation 𝗤 ℒₒᵣ where
  domain := ⟨isMultiplicativeDef⟩
  rel
    | .eq => ⟨“x y. x = y”⟩
    | .lt => ⟨leftLTDef⟩
  func f := ⟨“z. z = !!(Semiterm.func f (#·.succ))”⟩
  domain_nonempty := by
    apply complete.{0}
    intro V _ _
    rw [models_domainNonempty_iff]
    use 0
    simpa [Semiformula.Operator.val] using IsMultiplicative.zero
  func_defined f := by
    apply complete.{0}
    intro V _ _
    rw [models_funcDefined_iff]
    intro e he
    have he (i) : IsMultiplicative (e i) := by simpa [Semiformula.Operator.val] using he i
    have key {a : V} (ha : IsMultiplicative a) : ∃! y : V, IsMultiplicative y ∧ y = a :=
      ⟨a, ⟨ha, rfl⟩, fun _ h ↦ h.2⟩
    cases f
    · suffices ∃! y : V, IsMultiplicative y ∧ y = 0 by
        simpa [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]
      exact key IsMultiplicative.zero
    · suffices ∃! y : V, IsMultiplicative y ∧ y = 1 by
        simpa [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]
      exact key IsMultiplicative.one
    · suffices ∃! y : V, IsMultiplicative y ∧ y = e 0 + e 1 by
        simpa [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]
      exact key ((he 0).add (he 1))
    · suffices ∃! y : V, IsMultiplicative y ∧ y = e 0 * e 1 by
        simpa [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]
      exact key ((he 0).mul (he 1))
  preserve_eq := by
    apply complete.{0}
    intro V _ _
    rw [models_preserveEq_iff]
    simp [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]

@[simp]
lemma multiplicativeTranslation.dom_iff :
    multiplicativeTranslation.Dom x ↔ IsMultiplicative x := by
  simp [DirectTranslation.dom_iff, multiplicativeTranslation, Semiformula.Operator.val]

/-- $\mathsf{Q}$ interprets $\mathsf{PA}^-$.
- [Mur24, §6, Theorem 24] -/
noncomputable abbrev interpretationInQ : 𝗤 ⊳ 𝗣𝗔⁻ where
  trln := multiplicativeTranslation
  interpret_theory σ hσ := by
    apply complete.{0}
    intro V _ _
    apply Model.translate_iff.mpr
    have h {k} (v : Fin k → multiplicativeTranslation.Model V) (o : Semiterm.Operator ℒₒᵣ k) :=
      Model.val_operator_of_func_eq (π := multiplicativeTranslation) (fun _ ↦ rfl) v o
    have hlt (a b : V) : Semiformula.Eval ![a, b] Empty.elim
        (multiplicativeTranslation.rel Language.LT.lt).sentence ↔ LeftLT a b := eval_leftLTDef
    cases hσ
    case equal hφ => exact models_theory_iff.mp inferInstance _ hφ
    all_goals
      simp only [models_iff, Semiformula.eval_all, Nat.succ_eq_add_one, Nat.reduceAdd,
        Fin.Fin1.eq_one, Fin.isValue, Semiformula.eval_operator, Semiformula.Operator.val,
        Function.comp_def, Matrix.comp_vecCons', Semiterm.val_operator, Semiterm.val_bvar,
        Matrix.cons_val_fin_one, Matrix.empty_eq, Matrix.constant_eq_singleton,
        Semiformula.Operator.Eq.sentence_eq, Semiformula.Operator.LT.sentence_eq,
        Semiformula.Operator.LE.sentence_eq, Semiformula.eval_rel, Tarski.Structure.eq_lang,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two, ← Model.val_inj_iff, h,
        Tarski.Structure.numeral_eq_numeral, ORingStructure.zero_eq_zero,
        ORingStructure.one_eq_one, Tarski.Structure.Add.add, Tarski.Structure.Mul.mul,
        Arithmetic.add_zero, Arithmetic.mul_zero, implies_true, Model.forall_iff, Model.rel_iff,
        multiplicativeTranslation.dom_iff, hlt, Semiformula.bexsLTSucc, Semiformula.bexsLT,
        Rew.finitary2, Rew.bShift_bvar, Fin.succ_zero_eq_one, Rew.finitary0,
        LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and,
        LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
        Semiformula.eval_bexs, Model.exists_iff, exists_and_left, exists_prop, and_imp,
        LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq,
        LogicalConnective.Prop.arrow_eq, LogicalConnective.Prop.neg_eq]
    · exact fun x _ y _ z hz ↦ hz.add_assoc x y
    · exact fun x hx y hy ↦ hy.add_comm x hx.toIsPreadditive
    · rintro x hx _ hy ⟨c, rfl⟩
      have hc : IsMultiplicative (c + 1) := IsMultiplicative.of_add hx hy
      use c + 1
      and_intros
      · use x
        rw [hc.add_one_add, ← hx.add_comm _ hc.toIsPreadditive]
      · exact hc
      · exact (hx.add_comm _ hc.toIsPreadditive).symm
    · intro x _
      rcases zero_or_succ x with rfl | ⟨y, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, Arithmetic.add_zero⟩
    · exact ⟨0, by simp⟩
    · rintro x _ ⟨c, rfl⟩
      rcases zero_or_succ c with rfl | ⟨d, rfl⟩
      · simp
      · exact Or.inr ⟨d, by simp⟩
    · rintro x _ _ _ z hz ⟨c, rfl⟩
      exact ⟨c, by rw [hz.add_assoc]⟩
    · exact fun x hx ↦ mul_one_of_zero_add hx.zero_add
    · exact fun x hx y hy z hz ↦ hz.mul_assoc x y hx.toIsAdditive hy.toIsPremultiplicative
    · exact fun x hx y hy ↦ hy.mul_comm x hx.toIsPremultiplicative hx.mul_assoc
    · rintro x hx _ hy z hz ⟨c, rfl⟩ ⟨e, he⟩
      obtain rfl : e + 1 = z := by simpa using he
      have hc : IsMultiplicative (c + 1) := IsMultiplicative.of_add hx hy
      use (c + 1) * e + c
      rw [← Arithmetic.add_succ, ← Arithmetic.mul_succ,
        hz.add_mul _ _ hc.toIsAdditive hx.toIsAdditive]
    · exact fun x hx y _ z hz ↦ hz.mul_add x y hx.toIsAdditive
    · rintro x hx ⟨z, h⟩
      exact Arithmetic.succ_ne_zero z <| hx.add_right_cancel _ _ <| h.trans hx.zero_add.symm
    · rintro x hx _ _ _ _ ⟨c, rfl⟩ ⟨e, rfl⟩
      exact ⟨e + 1 + c, by rw [← Arithmetic.add_succ, hx.add_assoc]⟩
    · rintro x hx y hy
      obtain ⟨z, hz | hz⟩ := hx.comparable y hy.toIsPreadditive <;>
        rcases zero_or_succ z with rfl | ⟨d, rfl⟩
      · exact Or.inr <| Or.inl <| hx.zero_add ▸ hz
      · exact Or.inl ⟨d, hz⟩
      · exact Or.inr <| Or.inl <| (hy.zero_add ▸ hz).symm
      · exact Or.inr <| Or.inr ⟨d, hz⟩

end PeanoMinus

end FFL.FirstOrder.Arithmetic
