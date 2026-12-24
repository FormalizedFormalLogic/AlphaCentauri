module

public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Entailment
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Open
public import Foundation.FirstOrder.Arithmetic.Basic.Model

@[expose] public section
/-!
# Numerals and closed sentences in extensions of `𝗶𝗣𝗔⁻`

A system of `InductionCalculus` whose base theory contains `𝗶𝗣𝗔⁻` proves that every closed term
equals the numeral of its value, and decides every closed open sentence according to its truth in
`ℕ`.
-/

namespace FFL.FirstOrder.Arithmetic.InductionCalculus

open FFL.Entailment Semiformulaᵢ

variable {𝓢 : InductionCalculus} {t u v t' u' : ClosedSemiterm ℒₒᵣ 0}

/-! ## Equality of closed terms -/

private lemma provable_conj {k : ℕ} {φ : Fin k → Sentenceᵢ ℒₒᵣ} (h : ∀ i, 𝓢 ⊢ φ i) :
    𝓢 ⊢ Matrix.conj φ := by
  induction k with
  | zero => exact Entailment.verum
  | succ k ih => exact K_intro (h 0) (ih fun i ↦ h i.succ)

private lemma provable_imply_conj {k : ℕ} {σ : Sentenceᵢ ℒₒᵣ} {φ : Fin k → Sentenceᵢ ℒₒᵣ}
    (h : ∀ i, 𝓢 ⊢ σ 🡒 φ i) : 𝓢 ⊢ σ 🡒 Matrix.conj φ := by
  induction k with
  | zero => exact C_of_conseq Entailment.verum
  | succ k ih => exact CK_of_C_of_C (h 0) (ih fun i ↦ h i.succ)

private lemma add_eq_func (t u : ClosedSemiterm ℒₒᵣ 0) :
    (‘!!t + !!u’ : ClosedSemiterm ℒₒᵣ 0) = Semiterm.func Language.Add.add ![t, u] := by
  simp only [Semiterm.Operator.operator, Semiterm.Operator.Add.term_eq, Rew.func]
  congr 1

private lemma mul_eq_func (t u : ClosedSemiterm ℒₒᵣ 0) :
    (‘!!t * !!u’ : ClosedSemiterm ℒₒᵣ 0) = Semiterm.func Language.Mul.mul ![t, u] := by
  simp only [Semiterm.Operator.operator, Semiterm.Operator.Mul.term_eq, Rew.func]
  congr 1

variable (h𝓢 : 𝗶𝗣𝗔⁻ ⊆ 𝓢.theory)
include h𝓢

@[grind .]
lemma provable_eq_refl (t : ClosedSemiterm ℒₒᵣ 0) : 𝓢 ⊢ ᵢ“!!t = !!t” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 1)
    (φ := ᵢ“x. x = x”) (provable_of_mem <| h𝓢 <| .equal _ .refl) ![t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

@[grind .]
lemma provable_eq_imply_symm (t u : ClosedSemiterm ℒₒᵣ 0) :
    𝓢 ⊢ ᵢ“!!t = !!u → !!u = !!t” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 2)
    (φ := ᵢ“y x. x = y → y = x”) (provable_of_mem <| h𝓢 <| .equal _ .symm) ![u, t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

@[grind →]
lemma provable_eq_symm (h : 𝓢 ⊢ ᵢ“!!t = !!u”) : 𝓢 ⊢ ᵢ“!!u = !!t” :=
  provable_eq_imply_symm h𝓢 t u ⨀ h

@[grind →]
lemma provable_eq_trans (h₁ : 𝓢 ⊢ ᵢ“!!t = !!u”) (h₂ : 𝓢 ⊢ ᵢ“!!u = !!v”) :
    𝓢 ⊢ ᵢ“!!t = !!v” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 3)
    (φ := ᵢ“z y x. x = y → y = z → x = z”) (provable_of_mem <| h𝓢 <| .equal _ .trans) ![v, u, t]
  have : 𝓢 ⊢ ᵢ“!!t = !!u → !!u = !!v → !!t = !!v” := by
    simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this
  exact this ⨀ h₁ ⨀ h₂

@[grind .]
lemma provable_eq_func {k : ℕ} (f : (ℒₒᵣ).Func k) {v w : Fin k → ClosedSemiterm ℒₒᵣ 0}
    (h : ∀ i, 𝓢 ⊢ ᵢ“!!(v i) = !!(w i)”) :
    𝓢 ⊢ ᵢ“!!(Semiterm.func f v) = !!(Semiterm.func f w)” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := k + k)
    (provable_of_mem <| h𝓢 <| .equal _ <| .funcExt f) (Fin.addCases v w)
  have e' : ∀ i : Fin k, Fin.addCases (motive := fun _ ↦ ClosedSemiterm ℒₒᵣ 0) v w (i.addCast k)
      = v i := fun i ↦ by
    rw [show i.addCast k = Fin.castAdd k i from Fin.ext rfl, Fin.addCases_left]
  have e : ∀ i : Fin k, Fin.addCases (motive := fun _ ↦ ClosedSemiterm ℒₒᵣ 0) v w (i.addNat k)
      = w i := fun i ↦ by
    rw [show i.addNat k = Fin.natAdd k i by ext; simp [add_comm], Fin.addCases_right]
  have : 𝓢 ⊢ (Matrix.conj fun i ↦ ᵢ“!!(v i) = !!(w i)”) 🡒
      ᵢ“!!(Semiterm.func f v) = !!(Semiterm.func f w)” := by
    simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two, Function.comp_def, Rew.func,
      e', e]
      using this
  exact this ⨀ provable_conj h

@[grind .]
lemma provable_rel_imply_rel {k : ℕ} (r : (ℒₒᵣ).Rel k) (v w : Fin k → ClosedSemiterm ℒₒᵣ 0) :
    𝓢 ⊢ (Matrix.conj fun i ↦ ᵢ“!!(v i) = !!(w i)”) 🡒 rel r v 🡒 rel r w := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := k + k)
    (provable_of_mem <| h𝓢 <| .equal _ <| .relExt r) (Fin.addCases v w)
  have e' : ∀ i : Fin k, Fin.addCases (motive := fun _ ↦ ClosedSemiterm ℒₒᵣ 0) v w (i.addCast k)
      = v i := fun i ↦ by
    rw [show i.addCast k = Fin.castAdd k i from Fin.ext rfl, Fin.addCases_left]
  have e : ∀ i : Fin k, Fin.addCases (motive := fun _ ↦ ClosedSemiterm ℒₒᵣ 0) v w (i.addNat k)
      = w i := fun i ↦ by
    rw [show i.addNat k = Fin.natAdd k i by ext; simp [add_comm], Fin.addCases_right]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two, Function.comp_def, e', e]
    using this

@[grind .]
lemma provable_rel_of_provable_eq {k : ℕ} (r : (ℒₒᵣ).Rel k) {v w : Fin k → ClosedSemiterm ℒₒᵣ 0}
    (h : ∀ i, 𝓢 ⊢ ᵢ“!!(v i) = !!(w i)”) (hv : 𝓢 ⊢ rel r v) : 𝓢 ⊢ rel r w :=
  provable_rel_imply_rel h𝓢 r v w ⨀ provable_conj h ⨀ hv

@[grind .]
lemma provable_imply_rel {k : ℕ} (r : (ℒₒᵣ).Rel k) {v w : Fin k → ClosedSemiterm ℒₒᵣ 0}
    {σ : Sentenceᵢ ℒₒᵣ} (h : ∀ i, 𝓢 ⊢ σ 🡒 ᵢ“!!(v i) = !!(w i)”) (hv : 𝓢 ⊢ σ 🡒 rel r v) :
    𝓢 ⊢ σ 🡒 rel r w :=
  C_trans (provable_imply_conj h) (provable_rel_imply_rel h𝓢 r v w) ⨀₁ hv

@[grind .]
lemma provable_eq_add (h₁ : 𝓢 ⊢ ᵢ“!!t = !!t'”) (h₂ : 𝓢 ⊢ ᵢ“!!u = !!u'”) :
    𝓢 ⊢ ᵢ“!!t + !!u = !!t' + !!u'” := by
  rw [add_eq_func, add_eq_func]
  exact provable_eq_func h𝓢 Language.Add.add (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)

@[grind .]
lemma provable_eq_mul (h₁ : 𝓢 ⊢ ᵢ“!!t = !!t'”) (h₂ : 𝓢 ⊢ ᵢ“!!u = !!u'”) :
    𝓢 ⊢ ᵢ“!!t * !!u = !!t' * !!u'” := by
  rw [mul_eq_func, mul_eq_func]
  exact provable_eq_func h𝓢 Language.Mul.mul (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)

/-! ## Instances of the axioms -/

@[grind .]
lemma provable_add_zero (t : ClosedSemiterm ℒₒᵣ 0) : 𝓢 ⊢ ᵢ“!!t + 0 = !!t” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 1)
    (φ := ᵢ“x. x + 0 = x”) (provable_of_mem <| h𝓢 .addZero) ![t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

@[grind .]
lemma provable_add_assoc (t u v : ClosedSemiterm ℒₒᵣ 0) :
    𝓢 ⊢ ᵢ“(!!t + !!u) + !!v = !!t + (!!u + !!v)” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 3)
    (φ := ᵢ“z y x. (x + y) + z = x + (y + z)”) (provable_of_mem <| h𝓢 .addAssoc) ![v, u, t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

@[grind .]
lemma provable_add_comm (t u : ClosedSemiterm ℒₒᵣ 0) : 𝓢 ⊢ ᵢ“!!t + !!u = !!u + !!t” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 2)
    (φ := ᵢ“y x. x + y = y + x”) (provable_of_mem <| h𝓢 .addComm) ![u, t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

@[grind .]
lemma provable_mul_zero (t : ClosedSemiterm ℒₒᵣ 0) : 𝓢 ⊢ ᵢ“!!t * 0 = 0” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 1)
    (φ := ᵢ“x. x * 0 = 0”) (provable_of_mem <| h𝓢 .mulZero) ![t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

@[grind .]
lemma provable_mul_one (t : ClosedSemiterm ℒₒᵣ 0) : 𝓢 ⊢ ᵢ“!!t * 1 = !!t” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 1)
    (φ := ᵢ“x. x * 1 = x”) (provable_of_mem <| h𝓢 .mulOne) ![t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

@[grind .]
lemma provable_mul_add (t u v : ClosedSemiterm ℒₒᵣ 0) :
    𝓢 ⊢ ᵢ“!!t * (!!u + !!v) = !!t * !!u + !!t * !!v” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 3)
    (φ := ᵢ“z y x. x * (y + z) = x * y + x * z”) (provable_of_mem <| h𝓢 .distr) ![v, u, t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

@[grind .]
lemma provable_add_lt_add (t u v : ClosedSemiterm ℒₒᵣ 0) :
    𝓢 ⊢ ᵢ“!!t < !!u → !!t + !!v < !!u + !!v” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 3)
    (φ := ᵢ“z y x. x < y → x + z < y + z”) (provable_of_mem <| h𝓢 .addLtAdd) ![v, u, t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

@[grind .]
lemma provable_lt_irrefl (t : ClosedSemiterm ℒₒᵣ 0) : 𝓢 ⊢ ∼ᵢ“!!t < !!t” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 1)
    (φ := ᵢ“x. ¬x < x”) (provable_of_mem <| h𝓢 .ltIrrefl) ![t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

@[grind .]
lemma provable_lt_trans (t u v : ClosedSemiterm ℒₒᵣ 0) :
    𝓢 ⊢ ᵢ“!!t < !!u ∧ !!u < !!v → !!t < !!v” := by
  have := provable_subst_of_provable_allClosure (𝓢 := 𝓢) (k := 3)
    (φ := ᵢ“z y x. x < y ∧ y < z → x < z”) (provable_of_mem <| h𝓢 .ltTrans) ![v, u, t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

/-! ## Numerals -/

@[grind .]
lemma provable_numeral_add_one (m : ℕ) :
    𝓢 ⊢ ᵢ“!!(↑m : ClosedSemiterm ℒₒᵣ 0) + 1 = !!(↑(m + 1) : ClosedSemiterm ℒₒᵣ 0)” := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact provable_eq_trans h𝓢 (provable_add_comm h𝓢 _ _) (provable_add_zero h𝓢 _)
  · have e : (↑(m + 1) : ClosedSemiterm ℒₒᵣ 0) = ‘!!(↑m : ClosedSemiterm ℒₒᵣ 0) + 1’ := by
      rw [Semiterm.numeral, Semiterm.Operator.numeral_succ hm]
      change (Semiterm.Operator.comp _ _).operator ![] = _
      rw [Semiterm.Operator.operator_comp]
      congr 1
      funext i
      cases i using Fin.cases <;> simp; rfl
    rw [e]
    exact provable_eq_refl h𝓢 _

@[grind .]
lemma provable_numeral_add (m n : ℕ) :
    𝓢 ⊢ ᵢ“!!(↑m : ClosedSemiterm ℒₒᵣ 0) + !!(↑n : ClosedSemiterm ℒₒᵣ 0)
      = !!(↑(m + n) : ClosedSemiterm ℒₒᵣ 0)” := by
  induction n with
  | zero => exact provable_add_zero h𝓢 _
  | succ n ih =>
    have h₁ := provable_eq_add h𝓢 (provable_eq_refl h𝓢 ↑m)
      (provable_eq_symm h𝓢 <| provable_numeral_add_one h𝓢 n)
    have h₂ := provable_eq_symm h𝓢 <| provable_add_assoc h𝓢 ↑m ↑n ‘1’
    have h₃ := provable_eq_add h𝓢 ih (provable_eq_refl h𝓢 ‘1’)
    exact provable_eq_trans h𝓢 h₁ <| provable_eq_trans h𝓢 h₂ <|
      provable_eq_trans h𝓢 h₃ <| provable_numeral_add_one h𝓢 (m + n)

@[grind .]
lemma provable_numeral_mul (m n : ℕ) :
    𝓢 ⊢ ᵢ“!!(↑m : ClosedSemiterm ℒₒᵣ 0) * !!(↑n : ClosedSemiterm ℒₒᵣ 0)
      = !!(↑(m * n) : ClosedSemiterm ℒₒᵣ 0)” := by
  induction n with
  | zero => exact provable_mul_zero h𝓢 _
  | succ n ih =>
    have h₁ := provable_eq_mul h𝓢 (provable_eq_refl h𝓢 ↑m)
      (provable_eq_symm h𝓢 <| provable_numeral_add_one h𝓢 n)
    have h₂ := provable_mul_add h𝓢 ↑m ↑n ‘1’
    have h₃ := provable_eq_add h𝓢 ih (provable_mul_one h𝓢 ↑m)
    exact provable_eq_trans h𝓢 h₁ <| provable_eq_trans h𝓢 h₂ <|
      provable_eq_trans h𝓢 h₃ <| provable_numeral_add h𝓢 (m * n) m

/-- Every closed term equals the numeral of its value in `ℕ`. -/
@[grind .]
lemma provable_eq_numeral (t : ClosedSemiterm ℒₒᵣ 0) :
    𝓢 ⊢ ᵢ“!!t = !!(↑(t.val (M := ℕ) ![] Empty.elim) : ClosedSemiterm ℒₒᵣ 0)” := by
  match t with
  | .bvar x => exact x.elim0
  | .fvar x => exact x.elim
  | .func Language.Zero.zero v =>
    obtain rfl : v = ![] := Matrix.empty_eq v
    have e : (↑(0 : ℕ) : ClosedSemiterm ℒₒᵣ 0) = Semiterm.func Language.Zero.zero ![] := by
      simp [Semiterm.numeral, Semiterm.Operator.numeral_zero, Semiterm.Operator.operator,
        Semiterm.Operator.Zero.term_eq, Rew.func, Matrix.empty_eq]
    change 𝓢 ⊢ ᵢ“!!(Semiterm.func Language.Zero.zero ![]) = !!(↑(0 : ℕ) : ClosedSemiterm ℒₒᵣ 0)”
    rw [e]
    exact provable_eq_refl h𝓢 _
  | .func Language.One.one v =>
    obtain rfl : v = ![] := Matrix.empty_eq v
    have e : (↑(1 : ℕ) : ClosedSemiterm ℒₒᵣ 0) = Semiterm.func Language.One.one ![] := by
      simp [Semiterm.numeral, Semiterm.Operator.numeral_one, Semiterm.Operator.operator,
        Semiterm.Operator.One.term_eq, Rew.func, Matrix.empty_eq]
    change 𝓢 ⊢ ᵢ“!!(Semiterm.func Language.One.one ![]) = !!(↑(1 : ℕ) : ClosedSemiterm ℒₒᵣ 0)”
    rw [e]
    exact provable_eq_refl h𝓢 _
  | .func Language.Add.add v =>
    have h := provable_eq_func h𝓢 Language.Add.add (v := v)
      (w := ![↑((v 0).val (M := ℕ) ![] Empty.elim), ↑((v 1).val (M := ℕ) ![] Empty.elim)])
      (Fin.forall_fin_two.mpr ⟨provable_eq_numeral (v 0), provable_eq_numeral (v 1)⟩)
    rw [← add_eq_func] at h
    exact provable_eq_trans h𝓢 h <| provable_numeral_add h𝓢 _ _
  | .func Language.Mul.mul v =>
    have h := provable_eq_func h𝓢 Language.Mul.mul (v := v)
      (w := ![↑((v 0).val (M := ℕ) ![] Empty.elim), ↑((v 1).val (M := ℕ) ![] Empty.elim)])
      (Fin.forall_fin_two.mpr ⟨provable_eq_numeral (v 0), provable_eq_numeral (v 1)⟩)
    rw [← mul_eq_func] at h
    exact provable_eq_trans h𝓢 h <| provable_numeral_mul h𝓢 _ _

@[grind .]
lemma provable_numeral_lt_succ (m : ℕ) :
    𝓢 ⊢ ᵢ“!!(↑m : ClosedSemiterm ℒₒᵣ 0) < !!(↑(m + 1) : ClosedSemiterm ℒₒᵣ 0)” := by
  have h01 : 𝓢 ⊢ ᵢ“0 < 1” := provable_of_mem <| h𝓢 .zeroLtOne
  have h := provable_add_lt_add h𝓢 ‘0’ ‘1’ ↑m ⨀ h01
  have h₀ : 𝓢 ⊢ ᵢ“0 + !!(↑m : ClosedSemiterm ℒₒᵣ 0) = !!(↑m : ClosedSemiterm ℒₒᵣ 0)” := by
    have := provable_numeral_add h𝓢 0 m
    rwa [Nat.zero_add] at this
  have h₁ : 𝓢 ⊢ ᵢ“1 + !!(↑m : ClosedSemiterm ℒₒᵣ 0)
      = !!(↑(m + 1) : ClosedSemiterm ℒₒᵣ 0)” := by
    have := provable_numeral_add h𝓢 1 m
    rwa [Nat.add_comm 1] at this
  exact provable_rel_of_provable_eq h𝓢 Language.LT.lt (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩) h

@[grind →]
lemma provable_numeral_lt {m n : ℕ} (hmn : m < n) :
    𝓢 ⊢ ᵢ“!!(↑m : ClosedSemiterm ℒₒᵣ 0) < !!(↑n : ClosedSemiterm ℒₒᵣ 0)” := by
  induction hmn with
  | refl => exact provable_numeral_lt_succ h𝓢 m
  | @step n _ ih =>
    exact provable_lt_trans h𝓢 ↑m ↑n ↑(n + 1) ⨀ K_intro ih (provable_numeral_lt_succ h𝓢 n)

@[grind .]
lemma provable_neg_numeral_eq {m n : ℕ} (hmn : m ≠ n) :
    𝓢 ⊢ ∼ᵢ“!!(↑m : ClosedSemiterm ℒₒᵣ 0) = !!(↑n : ClosedSemiterm ℒₒᵣ 0)” := by
  let σ : Sentenceᵢ ℒₒᵣ := ᵢ“!!(↑m : ClosedSemiterm ℒₒᵣ 0) = !!(↑n : ClosedSemiterm ℒₒᵣ 0)”
  have hn : 𝓢 ⊢ σ 🡒 ᵢ“!!(↑n : ClosedSemiterm ℒₒᵣ 0) = !!(↑n : ClosedSemiterm ℒₒᵣ 0)” :=
    C_of_conseq <| provable_eq_refl h𝓢 _
  suffices 𝓢 ⊢ σ 🡒 ᵢ“!!(↑n : ClosedSemiterm ℒₒᵣ 0) < !!(↑n : ClosedSemiterm ℒₒᵣ 0)” from
    C_trans this (provable_lt_irrefl h𝓢 ↑n)
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hlt
  · exact provable_imply_rel h𝓢 Language.LT.lt (v := ![↑m, ↑n]) (w := ![↑n, ↑n])
      (Fin.forall_fin_two.mpr ⟨C_id, hn⟩) (C_of_conseq <| provable_numeral_lt h𝓢 hlt)
  · exact provable_imply_rel h𝓢 Language.LT.lt (v := ![↑n, ↑m]) (w := ![↑n, ↑n])
      (Fin.forall_fin_two.mpr ⟨hn, C_id⟩) (C_of_conseq <| provable_numeral_lt h𝓢 hlt)

@[grind .]
lemma provable_neg_numeral_lt {m n : ℕ} (hmn : ¬m < n) :
    𝓢 ⊢ ∼ᵢ“!!(↑m : ClosedSemiterm ℒₒᵣ 0) < !!(↑n : ClosedSemiterm ℒₒᵣ 0)” := by
  rcases eq_or_lt_of_le (Nat.le_of_not_gt hmn) with rfl | hlt
  · exact provable_lt_irrefl h𝓢 _
  · have h := C_trans (CK_of_C_of_C (C_of_conseq <| provable_numeral_lt h𝓢 hlt) C_id)
      (provable_lt_trans h𝓢 ↑n ↑m ↑n)
    exact C_trans h (provable_lt_irrefl h𝓢 ↑n)

/-! ## Closed open sentences -/

private lemma provable_of_open_aux :
    (σ : Sentenceᵢ ℒₒᵣ) → σ.Open →
      (ℕ↓[ℒₒᵣ] ⊧ σᶜ → 𝓢 ⊢ σ) ∧ (¬ℕ↓[ℒₒᵣ] ⊧ σᶜ → 𝓢 ⊢ ∼σ)
  | .falsum, _ => ⟨False.elim, fun _ ↦ C_id (φ := (⊥ : Sentenceᵢ ℒₒᵣ))⟩
  | .rel Language.ORing.Rel.eq v, _ => by
    let w : Fin 2 → ClosedSemiterm ℒₒᵣ 0 :=
      ![↑((v 0).val (M := ℕ) ![] Empty.elim), ↑((v 1).val (M := ℕ) ![] Empty.elim)]
    have h : ∀ i, 𝓢 ⊢ ᵢ“!!(v i) = !!(w i)” :=
      Fin.forall_fin_two.mpr ⟨provable_eq_numeral h𝓢 _, provable_eq_numeral h𝓢 _⟩
    constructor
    · intro hv
      change (v 0).val (M := ℕ) ![] Empty.elim = (v 1).val (M := ℕ) ![] Empty.elim at hv
      have hw : 𝓢 ⊢ rel Language.Eq.eq w := by
        have := provable_eq_refl h𝓢 (↑((v 0).val (M := ℕ) ![] Empty.elim))
        simp only [w, ← hv]
        exact this
      exact provable_rel_of_provable_eq h𝓢 _ (fun i ↦ provable_eq_symm h𝓢 (h i)) hw
    · intro hv
      change (v 0).val (M := ℕ) ![] Empty.elim ≠ (v 1).val (M := ℕ) ![] Empty.elim at hv
      exact C_trans (provable_rel_imply_rel h𝓢 _ v w ⨀ provable_conj h)
        (provable_neg_numeral_eq h𝓢 hv)
  | .rel Language.ORing.Rel.lt v, _ => by
    let w : Fin 2 → ClosedSemiterm ℒₒᵣ 0 :=
      ![↑((v 0).val (M := ℕ) ![] Empty.elim), ↑((v 1).val (M := ℕ) ![] Empty.elim)]
    have h : ∀ i, 𝓢 ⊢ ᵢ“!!(v i) = !!(w i)” :=
      Fin.forall_fin_two.mpr ⟨provable_eq_numeral h𝓢 _, provable_eq_numeral h𝓢 _⟩
    constructor
    · intro hv
      change (v 0).val (M := ℕ) ![] Empty.elim < (v 1).val (M := ℕ) ![] Empty.elim at hv
      exact provable_rel_of_provable_eq h𝓢 _ (fun i ↦ provable_eq_symm h𝓢 (h i))
        (provable_numeral_lt h𝓢 hv)
    · intro hv
      change ¬(v 0).val (M := ℕ) ![] Empty.elim < (v 1).val (M := ℕ) ![] Empty.elim at hv
      exact C_trans (provable_rel_imply_rel h𝓢 _ v w ⨀ provable_conj h)
        (provable_neg_numeral_lt h𝓢 hv)
  | .and φ ψ, hσ => by
    have ihφ := provable_of_open_aux φ hσ.1
    have ihψ := provable_of_open_aux ψ hσ.2
    constructor
    · intro h
      exact K_intro (ihφ.1 h.1) (ihψ.1 h.2)
    · intro h
      rcases not_and_or.mp h with h | h
      · exact C_trans and₁ (ihφ.2 h)
      · exact C_trans and₂ (ihψ.2 h)
  | .or φ ψ, hσ => by
    have ihφ := provable_of_open_aux φ hσ.1
    have ihψ := provable_of_open_aux ψ hσ.2
    constructor
    · intro h
      rcases h with h | h
      · exact A_intro_left (ihφ.1 h)
      · exact A_intro_right (ihψ.1 h)
    · intro h
      obtain ⟨hφ, hψ⟩ := not_or.mp h
      exact left_A_intro (ihφ.2 hφ) (ihψ.2 hψ)
  | .imp φ ψ, hσ => by
    have ihφ := provable_of_open_aux φ hσ.1
    have ihψ := provable_of_open_aux ψ hσ.2
    constructor
    · intro h
      by_cases hφ : ℕ↓[ℒₒᵣ] ⊧ φᶜ
      · exact C_of_conseq (ihψ.1 (Semiformula.eval_toClassical_imp.mp h hφ))
      · exact C_trans (ihφ.2 hφ) efq
    · intro h
      obtain ⟨hφ, hψ⟩ := Classical.not_imp.mp <| Semiformula.eval_toClassical_imp.not.mp h
      have : 𝓢 ⊢ (φ 🡒 ψ) 🡒 ψ := C_id ⨀₁ C_of_conseq (ihφ.1 hφ)
      exact C_trans this (ihψ.2 hψ)

/-- A closed open sentence whose classical reading is true in `ℕ` is provable. -/
@[grind .]
lemma provable_of_open_of_models {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ.Open)
    (h : ℕ↓[ℒₒᵣ] ⊧ σᶜ) : 𝓢 ⊢ σ :=
  (provable_of_open_aux h𝓢 σ hσ).1 h

/-- A closed open sentence whose classical reading is false in `ℕ` is refutable. -/
@[grind .]
lemma provable_neg_of_open_of_not_models {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ.Open)
    (h : ¬ℕ↓[ℒₒᵣ] ⊧ σᶜ) : 𝓢 ⊢ ∼σ :=
  (provable_of_open_aux h𝓢 σ hσ).2 h

end FFL.FirstOrder.Arithmetic.InductionCalculus
