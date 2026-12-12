module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Henkin
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Prenex

/-!
# The internal T-schema and the provability formula
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section InternalTSchema
open FirstOrder FFL.Entailment Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n m : ℕ}

noncomputable def _root_.FFL.FirstOrder.Arithmetic.psatDef : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “a p. ∃ s, !decGraph s a ∧ !boundedSatisfied.sigma s p”

noncomputable def _root_.FFL.FirstOrder.Arithmetic.tvDef : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “y a t. ∃ s, !decGraph s a ∧ !termValGraph y s t”

@[simp]
lemma eval_psatDef (v : Fin 2 → V) : V ⊧/v psatDef.val ↔ BoundedSatisfied (dec (v 0)) (v 1) := by
  simp [psatDef]

@[simp]
lemma eval_tvDef (v : Fin 3 → V) : V ⊧/v tvDef.val ↔ v 0 = termVal (dec (v 1)) (v 2) := by
  simp [tvDef]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma add_mul_add_eq_ppair (x a : V) : (x + a) * (x + a) + a + 1 = ppair x a := rfl

/-- The internal term `(t + u) * (t + u) + u + 1`. -/
noncomputable def pTerm (t u : Semiterm V ℒₒᵣ n) : Semiterm V ℒₒᵣ n :=
  (t + u) * (t + u) + u + 𝕹 1

/-- The internal sentence that the code `p` is satisfied under the assignment coded by `a`. -/
noncomputable def psatF (a : Semiterm V ℒₒᵣ n) (p : V) : Semiformula V ℒₒᵣ n :=
  (⌜psatDef.val⌝ : Semiformula V ℒₒᵣ 2).subst ![a, 𝕹 p]

/-- The internal sentence that `y` is the value of the code `t` under the assignment coded by
`a`. -/
noncomputable def tvF (y a : Semiterm V ℒₒᵣ n) (t : V) : Semiformula V ℒₒᵣ n :=
  (⌜tvDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![y, a, 𝕹 t]

@[simp]
lemma subst_pTerm (w : SemitermVec V ℒₒᵣ n m) (t u : Semiterm V ℒₒᵣ n) :
    (pTerm t u).subst w = pTerm (t.subst w) (u.subst w) := by
  simp [pTerm]

@[simp]
lemma shift_pTerm (t u : Semiterm V ℒₒᵣ n) : (pTerm t u).shift = pTerm t.shift u.shift := by
  simp [pTerm]

@[simp]
lemma bShift_pTerm (t u : Semiterm V ℒₒᵣ n) : (pTerm t u).bShift = pTerm t.bShift u.bShift := by
  simp [pTerm]

@[simp]
lemma subst_psatF (w : SemitermVec V ℒₒᵣ n m) (a : Semiterm V ℒₒᵣ n) (p : V) :
    (psatF a p).subst w = psatF (a.subst w) p := by
  simp [psatF, Semiformula.substs_substs]

@[simp]
lemma shift_psatF (a : Semiterm V ℒₒᵣ n) (p : V) : (psatF a p).shift = psatF a.shift p := by
  simp [psatF, Semiformula.shift_substs, typed_quote_shift]

@[simp]
lemma subst_tvF (w : SemitermVec V ℒₒᵣ n m) (y a : Semiterm V ℒₒᵣ n) (t : V) :
    (tvF y a t).subst w = tvF (y.subst w) (a.subst w) t := by
  simp [tvF, Semiformula.substs_substs]

@[simp]
lemma shift_tvF (y a : Semiterm V ℒₒᵣ n) (t : V) : (tvF y a t).shift = tvF y.shift a.shift t := by
  simp [tvF, Semiformula.shift_substs, typed_quote_shift]

variable {T : ArithmeticTheory} [T.Δ₁] [𝗜𝚺₁ ⪯ T] {n p q t u : V}

lemma numeral_vec_two (a b : V) :
    (fun i ↦ (𝕹 (![a, b] i) : Term V ℒₒᵣ)) = ![𝕹 a, 𝕹 b] := by
  funext i; match i with | 0 => rfl | 1 => rfl

lemma numeral_vec_three (a b c : V) :
    (fun i ↦ (𝕹 (![a, b, c] i) : Term V ℒₒᵣ)) = ![𝕹 a, 𝕹 b, 𝕹 c] := by
  funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl

lemma numeral_vec_four (a b c d : V) :
    (fun i ↦ (𝕹 (![a, b, c, d] i) : Term V ℒₒᵣ)) = ![𝕹 a, 𝕹 b, 𝕹 c, 𝕹 d] := by
  funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

/-! ## Terms -/

private noncomputable def tvBvarZeroClause : ArithmeticSemisentence 3 :=
  qqBvarDef.val/[#2, ‘0’] 🡒 tvDef.val/[#0, ‘(#0 + #1) * (#0 + #1) + #1 + 1’, #2]

lemma tprovable_tvF_bvar_zero (x a : Term V ℒₒᵣ) :
    T.internalize V ⊢ tvF x (pTerm x a) (^#0) := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := tvBvarZeroClause) (by
    intro W _ _ e;
    simpa [tvBvarZeroClause, add_mul_add_eq_ppair] using fun (h : e 2 = ^#0) ↦ by
      simp [h]) ![x, a, 𝕹 (^#0)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) (.ofZero qqBvarDef _)
    (w := ![(^#0 : V), 0]) (by simp);
  rw [numeral_vec_two] at h₂;
  have h₃ : T.internalize V ⊢ (⌜qqBvarDef.val⌝ : Semiformula V ℒₒᵣ 2).subst ![𝕹 (^#0), 𝕹 0] 🡒
      tvF x (pTerm x a) (^#0) := by
    simpa [tvBvarZeroClause, tvF, pTerm, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

private noncomputable def bvarSuccCond : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “z z' i. !qqBvarDef z i ∧ !qqBvarDef z' (i + 1)”

private noncomputable def tvBvarSuccClause : ArithmeticSemisentence 6 :=
  bvarSuccCond.val/[#3, #4, #5] 🡒 tvDef.val/[#0, #2, #3] 🡒
    tvDef.val/[#0, ‘(#1 + #2) * (#1 + #2) + #2 + 1’, #4]

lemma tprovable_tvF_bvar_succ (y x a : Term V ℒₒᵣ) (i : V) :
    T.internalize V ⊢ tvF y a (^#i) 🡒 tvF y (pTerm x a) (^#(i + 1)) := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := tvBvarSuccClause) (by
    intro W _ _ e;
    simpa [tvBvarSuccClause, bvarSuccCond, add_mul_add_eq_ppair] using
      fun (h₁ : e 3 = ^#(e 5)) (h₂ : e 4 = ^#(e 5 + 1)) ↦ by simp [h₁, h₂])
    ![y, x, a, 𝕹 (^#i), 𝕹 (^#(i + 1)), 𝕹 i];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) bvarSuccCond
    (w := ![(^#i : V), ^#(i + 1), i]) (by simp [bvarSuccCond]);
  rw [numeral_vec_three] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜bvarSuccCond.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 (^#i), 𝕹 (^#(i + 1)), 𝕹 i] 🡒
        tvF y a (^#i) 🡒 tvF y (pTerm x a) (^#(i + 1)) := by
    simpa [tvBvarSuccClause, tvF, pTerm, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

private noncomputable def zeroCond : 𝚺ᴬ₁.Semisentence 1 := .mkSigma “t. t = ↑Arithmetic.zero”

private noncomputable def oneCond : 𝚺ᴬ₁.Semisentence 1 := .mkSigma “t. t = ↑Arithmetic.one”

private noncomputable def tvZeroClause : ArithmeticSemisentence 2 :=
  zeroCond.val/[#1] 🡒 tvDef.val/[‘0’, #0, #1]

private noncomputable def tvOneClause : ArithmeticSemisentence 2 :=
  oneCond.val/[#1] 🡒 tvDef.val/[‘1’, #0, #1]

lemma tprovable_tvF_zero (a : Term V ℒₒᵣ) : T.internalize V ⊢ tvF (𝕹 0) a 𝟎 := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := tvZeroClause) (by
    intro W _ _ e;
    simpa [tvZeroClause, zeroCond, numeral_eq_natCast] using fun (h : e 1 = 𝟎) ↦ by simp [h])
    ![a, 𝕹 (𝟎 : V)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) zeroCond
    (w := ![(𝟎 : V)]) (by simp [zeroCond, numeral_eq_natCast]);
  have h₃ : T.internalize V ⊢ (⌜zeroCond.val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 (𝟎 : V)] 🡒
      tvF (𝕹 0) a 𝟎 := by
    simpa [tvZeroClause, tvF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail, Matrix.constant_eq_singleton] using h₁;
  exact h₃ ⨀ (by simpa [Matrix.constant_eq_singleton] using h₂)

lemma tprovable_tvF_one (a : Term V ℒₒᵣ) : T.internalize V ⊢ tvF (𝕹 1) a 𝟏 := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := tvOneClause) (by
    intro W _ _ e;
    simpa [tvOneClause, oneCond, numeral_eq_natCast] using fun (h : e 1 = 𝟏) ↦ by simp [h])
    ![a, 𝕹 (𝟏 : V)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) oneCond
    (w := ![(𝟏 : V)]) (by simp [oneCond, numeral_eq_natCast]);
  have h₃ : T.internalize V ⊢ (⌜oneCond.val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 (𝟏 : V)] 🡒
      tvF (𝕹 1) a 𝟏 := by
    simpa [tvOneClause, tvF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail, Matrix.constant_eq_singleton] using h₁;
  exact h₃ ⨀ (by simpa [Matrix.constant_eq_singleton] using h₂)

private noncomputable def addCond : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “c t u. !qqAddGraph c t u ∧ !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma u”

private noncomputable def mulCond : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “c t u. !qqMulGraph c t u ∧ !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma u”

private noncomputable def tvAddClause : ArithmeticSemisentence 6 :=
  addCond.val/[#5, #3, #4] 🡒 tvDef.val/[#0, #2, #3] 🡒 tvDef.val/[#1, #2, #4] 🡒
    tvDef.val/[‘#0 + #1’, #2, #5]

private noncomputable def tvMulClause : ArithmeticSemisentence 6 :=
  mulCond.val/[#5, #3, #4] 🡒 tvDef.val/[#0, #2, #3] 🡒 tvDef.val/[#1, #2, #4] 🡒
    tvDef.val/[‘#0 * #1’, #2, #5]

lemma tprovable_tvF_add (y₁ y₂ a : Term V ℒₒᵣ) (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    T.internalize V ⊢ tvF y₁ a t 🡒 tvF y₂ a u 🡒 tvF (y₁ + y₂) a (t ^+ u) := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := tvAddClause) (by
    intro W _ _ e;
    simpa [tvAddClause, addCond] using
      fun (h : e 5 = e 3 ^+ e 4) (ht : IsUTerm ℒₒᵣ (e 3)) (hu : IsUTerm ℒₒᵣ (e 4))
        (h₁ : e 0 = termVal (dec (e 2)) (e 3)) (h₂ : e 1 = termVal (dec (e 2)) (e 4)) ↦ by
        simp [h, h₁, h₂, termVal_add ht hu])
    ![y₁, y₂, a, 𝕹 t, 𝕹 u, 𝕹 (t ^+ u)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) addCond
    (w := ![t ^+ u, t, u]) (by simp [addCond, ht, hu]);
  rw [numeral_vec_three] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜addCond.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 (t ^+ u), 𝕹 t, 𝕹 u] 🡒
        tvF y₁ a t 🡒 tvF y₂ a u 🡒 tvF (y₁ + y₂) a (t ^+ u) := by
    simpa [tvAddClause, tvF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

lemma tprovable_tvF_mul (y₁ y₂ a : Term V ℒₒᵣ) (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    T.internalize V ⊢ tvF y₁ a t 🡒 tvF y₂ a u 🡒 tvF (y₁ * y₂) a (t ^* u) := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := tvMulClause) (by
    intro W _ _ e;
    simpa [tvMulClause, mulCond] using
      fun (h : e 5 = e 3 ^* e 4) (ht : IsUTerm ℒₒᵣ (e 3)) (hu : IsUTerm ℒₒᵣ (e 4))
        (h₁ : e 0 = termVal (dec (e 2)) (e 3)) (h₂ : e 1 = termVal (dec (e 2)) (e 4)) ↦ by
        simp [h, h₁, h₂, termVal_mul ht hu])
    ![y₁, y₂, a, 𝕹 t, 𝕹 u, 𝕹 (t ^* u)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) mulCond
    (w := ![t ^* u, t, u]) (by simp [mulCond, ht, hu]);
  rw [numeral_vec_three] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜mulCond.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 (t ^* u), 𝕹 t, 𝕹 u] 🡒
        tvF y₁ a t 🡒 tvF y₂ a u 🡒 tvF (y₁ * y₂) a (t ^* u) := by
    simpa [tvMulClause, tvF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

/-! ## Formulas -/

private noncomputable def verumCond : 𝚺ᴬ₁.Semisentence 1 := .mkSigma “c. !qqVerumDef c”

private noncomputable def falsumCond : 𝚺ᴬ₁.Semisentence 1 := .mkSigma “c. !qqFalsumDef c”

private noncomputable def psatVerumClause : ArithmeticSemisentence 2 :=
  verumCond.val/[#1] 🡒 psatDef.val/[#0, #1]

private noncomputable def psatFalsumClause : ArithmeticSemisentence 2 :=
  falsumCond.val/[#1] 🡒 ∼psatDef.val/[#0, #1]

lemma tprovable_psatF_verum (a : Term V ℒₒᵣ) : T.internalize V ⊢ psatF a ^⊤ := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := psatVerumClause) (by
    intro W _ _ e;
    simpa [psatVerumClause, verumCond] using fun (h : e 1 = ^⊤) ↦ by simp [h]) ![a, 𝕹 ^⊤];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) verumCond
    (w := ![(^⊤ : V)]) (by simp [verumCond]);
  have h₃ : T.internalize V ⊢ (⌜verumCond.val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 (^⊤ : V)] 🡒
      psatF a ^⊤ := by
    simpa [psatVerumClause, psatF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail, Matrix.constant_eq_singleton] using h₁;
  exact h₃ ⨀ (by simpa [Matrix.constant_eq_singleton] using h₂)

lemma tprovable_psatF_falsum (a : Term V ℒₒᵣ) : T.internalize V ⊢ ∼psatF a ^⊥ := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := psatFalsumClause) (by
    intro W _ _ e;
    simpa [psatFalsumClause, falsumCond] using fun (h : e 1 = ^⊥) ↦ by simp [h]) ![a, 𝕹 ^⊥];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) falsumCond
    (w := ![(^⊥ : V)]) (by simp [falsumCond]);
  have h₃ : T.internalize V ⊢ (⌜falsumCond.val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 (^⊥ : V)] 🡒
      ∼psatF a ^⊥ := by
    simpa [psatFalsumClause, psatF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail, Matrix.constant_eq_singleton] using h₁;
  exact h₃ ⨀ (by simpa [Matrix.constant_eq_singleton] using h₂)

private noncomputable def andCond : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “c p q. !qqAndDef c p q”

private noncomputable def psatAndClause : ArithmeticSemisentence 4 :=
  andCond.val/[#3, #1, #2] 🡒
    (psatDef.val/[#0, #3] 🡘 psatDef.val/[#0, #1] ⋏ psatDef.val/[#0, #2])

lemma tprovable_psatF_and (a : Term V ℒₒᵣ) (p q : V) :
    T.internalize V ⊢ psatF a (p ^⋏ q) 🡘 psatF a p ⋏ psatF a q := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := psatAndClause) (by
    intro W _ _ e;
    simpa [psatAndClause, andCond] using fun (h : e 3 = e 1 ^⋏ e 2) ↦ by
      rw [h, BoundedSatisfied.and_iff]) ![a, 𝕹 p, 𝕹 q, 𝕹 (p ^⋏ q)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) andCond
    (w := ![p ^⋏ q, p, q]) (by simp [andCond]);
  rw [numeral_vec_three] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜andCond.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 (p ^⋏ q), 𝕹 p, 𝕹 q] 🡒
        (psatF a (p ^⋏ q) 🡘 psatF a p ⋏ psatF a q) := by
    simpa [psatAndClause, psatF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

private noncomputable def orCond : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “c p q. !qqOrDef c p q ∧ !isBounded.sigma p ∧ !(isUFormula ℒₒᵣ).sigma p ∧
    !isBounded.sigma q ∧ !(isUFormula ℒₒᵣ).sigma q”

private noncomputable def psatOrClause : ArithmeticSemisentence 4 :=
  orCond.val/[#3, #1, #2] 🡒
    (psatDef.val/[#0, #3] 🡘 psatDef.val/[#0, #1] ⋎ psatDef.val/[#0, #2])

lemma tprovable_psatF_or (a : Term V ℒₒᵣ) (hp : IsBounded p) (hp' : IsUFormula ℒₒᵣ p)
    (hq : IsBounded q) (hq' : IsUFormula ℒₒᵣ q) :
    T.internalize V ⊢ psatF a (p ^⋎ q) 🡘 psatF a p ⋎ psatF a q := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := psatOrClause) (by
    intro W _ _ e;
    simpa [psatOrClause, orCond] using
      fun (h : e 3 = e 1 ^⋎ e 2) (hp : IsBounded (e 1)) (hp' : IsUFormula ℒₒᵣ (e 1))
        (hq : IsBounded (e 2)) (hq' : IsUFormula ℒₒᵣ (e 2)) ↦ by
      rw [h, BoundedSatisfied.or_iff hp hp' hq hq']) ![a, 𝕹 p, 𝕹 q, 𝕹 (p ^⋎ q)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) orCond
    (w := ![p ^⋎ q, p, q]) (by simp [orCond, hp, hp', hq, hq']);
  rw [numeral_vec_three] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜orCond.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 (p ^⋎ q), 𝕹 p, 𝕹 q] 🡒
        (psatF a (p ^⋎ q) 🡘 psatF a p ⋎ psatF a q) := by
    simpa [psatOrClause, psatF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

private noncomputable def eqCond : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “c t u. !qqEQDef c t u ∧ !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma u”

private noncomputable def psatEqClause : ArithmeticSemisentence 6 :=
  eqCond.val/[#5, #3, #4] 🡒 tvDef.val/[#0, #2, #3] 🡒 tvDef.val/[#1, #2, #4] 🡒
    (psatDef.val/[#2, #5] 🡘 “#0 = #1”)

lemma tprovable_psatF_eq (y z a : Term V ℒₒᵣ) (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    T.internalize V ⊢ tvF y a t 🡒 tvF z a u 🡒 (psatF a (t ^= u) 🡘 (Semiformula.equal y z)) := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := psatEqClause) (by
    intro W _ _ e;
    simpa [psatEqClause, eqCond] using
      fun (h : e 5 = e 3 ^= e 4) (ht : IsUTerm ℒₒᵣ (e 3)) (hu : IsUTerm ℒₒᵣ (e 4))
        (h₁ : e 0 = termVal (dec (e 2)) (e 3)) (h₂ : e 1 = termVal (dec (e 2)) (e 4)) ↦ by
        simp [h, h₁, h₂, ht, hu])
    ![y, z, a, 𝕹 t, 𝕹 u, 𝕹 (t ^= u)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) eqCond
    (w := ![t ^= u, t, u]) (by simp [eqCond, ht, hu]);
  rw [numeral_vec_three] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜eqCond.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 (t ^= u), 𝕹 t, 𝕹 u] 🡒
        tvF y a t 🡒 tvF z a u 🡒 (psatF a (t ^= u) 🡘 (Semiformula.equal y z)) := by
    simpa [psatEqClause, psatF, tvF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

private noncomputable def neqCond : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “c t u. !qqNEQDef c t u ∧ !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma u”

private noncomputable def psatNeqClause : ArithmeticSemisentence 6 :=
  neqCond.val/[#5, #3, #4] 🡒 tvDef.val/[#0, #2, #3] 🡒 tvDef.val/[#1, #2, #4] 🡒
    (psatDef.val/[#2, #5] 🡘 “#0 ≠ #1”)

lemma tprovable_psatF_neq (y z a : Term V ℒₒᵣ) (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    T.internalize V ⊢ tvF y a t 🡒 tvF z a u 🡒 (psatF a (t ^≠ u) 🡘 (∼Semiformula.equal y z)) := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := psatNeqClause) (by
    intro W _ _ e;
    simpa [psatNeqClause, neqCond] using
      fun (h : e 5 = e 3 ^≠ e 4) (ht : IsUTerm ℒₒᵣ (e 3)) (hu : IsUTerm ℒₒᵣ (e 4))
        (h₁ : e 0 = termVal (dec (e 2)) (e 3)) (h₂ : e 1 = termVal (dec (e 2)) (e 4)) ↦ by
        simp [h, h₁, h₂, ht, hu])
    ![y, z, a, 𝕹 t, 𝕹 u, 𝕹 (t ^≠ u)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) neqCond
    (w := ![t ^≠ u, t, u]) (by simp [neqCond, ht, hu]);
  rw [numeral_vec_three] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜neqCond.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 (t ^≠ u), 𝕹 t, 𝕹 u] 🡒
        tvF y a t 🡒 tvF z a u 🡒 (psatF a (t ^≠ u) 🡘 (∼Semiformula.equal y z)) := by
    simpa [psatNeqClause, psatF, tvF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

private noncomputable def ltCond : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “c t u. !qqLTDef c t u ∧ !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma u”

private noncomputable def psatLtClause : ArithmeticSemisentence 6 :=
  ltCond.val/[#5, #3, #4] 🡒 tvDef.val/[#0, #2, #3] 🡒 tvDef.val/[#1, #2, #4] 🡒
    (psatDef.val/[#2, #5] 🡘 “#0 < #1”)

lemma tprovable_psatF_lt (y z a : Term V ℒₒᵣ) (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    T.internalize V ⊢ tvF y a t 🡒 tvF z a u 🡒 (psatF a (t ^< u) 🡘 (Semiterm.lessThan y z)) := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := psatLtClause) (by
    intro W _ _ e;
    simpa [psatLtClause, ltCond] using
      fun (h : e 5 = e 3 ^< e 4) (ht : IsUTerm ℒₒᵣ (e 3)) (hu : IsUTerm ℒₒᵣ (e 4))
        (h₁ : e 0 = termVal (dec (e 2)) (e 3)) (h₂ : e 1 = termVal (dec (e 2)) (e 4)) ↦ by
        simp [h, h₁, h₂, ht, hu])
    ![y, z, a, 𝕹 t, 𝕹 u, 𝕹 (t ^< u)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) ltCond
    (w := ![t ^< u, t, u]) (by simp [ltCond, ht, hu]);
  rw [numeral_vec_three] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜ltCond.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 (t ^< u), 𝕹 t, 𝕹 u] 🡒
        tvF y a t 🡒 tvF z a u 🡒 (psatF a (t ^< u) 🡘 (Semiterm.lessThan y z)) := by
    simpa [psatLtClause, psatF, tvF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

private noncomputable def nltCond : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “c t u. !qqNLTDef c t u ∧ !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma u”

private noncomputable def psatNltClause : ArithmeticSemisentence 6 :=
  nltCond.val/[#5, #3, #4] 🡒 tvDef.val/[#0, #2, #3] 🡒 tvDef.val/[#1, #2, #4] 🡒
    (psatDef.val/[#2, #5] 🡘 “¬#0 < #1”)

lemma tprovable_psatF_nlt (y z a : Term V ℒₒᵣ) (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    T.internalize V ⊢ tvF y a t 🡒 tvF z a u 🡒
      (psatF a (Arithmetic.qqNLT t u) 🡘 (Semiterm.notLessThan y z)) := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := psatNltClause) (by
    intro W _ _ e;
    simpa [psatNltClause, nltCond] using
      fun (h : e 5 = Arithmetic.qqNLT (e 3) (e 4)) (ht : IsUTerm ℒₒᵣ (e 3)) (hu : IsUTerm ℒₒᵣ (e 4))
        (h₁ : e 0 = termVal (dec (e 2)) (e 3)) (h₂ : e 1 = termVal (dec (e 2)) (e 4)) ↦ by
        simp [h, h₁, h₂, ht, hu])
    ![y, z, a, 𝕹 t, 𝕹 u, 𝕹 (Arithmetic.qqNLT t u)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) nltCond
    (w := ![Arithmetic.qqNLT t u, t, u]) (by simp [nltCond, ht, hu]);
  rw [numeral_vec_three] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜nltCond.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 (Arithmetic.qqNLT t u), 𝕹 t, 𝕹 u] 🡒
        tvF y a t 🡒 tvF z a u 🡒 (psatF a (Arithmetic.qqNLT t u) 🡘 (Semiterm.notLessThan y z)) := by
    simpa [psatNltClause, psatF, tvF, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

private noncomputable def ballCond : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “c t q u. !(termBShiftGraph ℒₒᵣ) u t ∧ !qqBallDef c u q ∧ !(isUTerm ℒₒᵣ).sigma t ∧
    !isBounded.sigma q ∧ !(isUFormula ℒₒᵣ).sigma q”

private noncomputable def psatBallClause : ArithmeticSemisentence 6 :=
  ballCond.val/[#4, #2, #3, #5] 🡒 tvDef.val/[#0, #1, #2] 🡒
    (psatDef.val/[#1, #4] 🡘 ∀¹ (“#0 < #1” 🡒 psatDef.val/[‘(#0 + #2) * (#0 + #2) + #2 + 1’, #4]))

lemma tprovable_psatF_ball (y a : Term V ℒₒᵣ) (ht : IsUTerm ℒₒᵣ t) (hq : IsBounded q)
    (hq' : IsUFormula ℒₒᵣ q) :
    T.internalize V ⊢ tvF y a t 🡒
      (psatF a (qqBall (termBShift ℒₒᵣ t) q) 🡘
        ∀¹ (Semiterm.lessThan (Semiterm.bvar 0) y.bShift 🡒
          psatF (pTerm (Semiterm.bvar 0) a.bShift) q)) := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := psatBallClause) (by
    intro W _ _ e;
    simpa [psatBallClause, ballCond, add_mul_add_eq_ppair] using
      fun (hu : e 5 = termBShift ℒₒᵣ (e 2)) (h : e 4 = qqBall (e 5) (e 3)) (ht : IsUTerm ℒₒᵣ (e 2))
        (hq : IsBounded (e 3)) (hq' : IsUFormula ℒₒᵣ (e 3))
        (h₁ : e 0 = termVal (dec (e 1)) (e 2)) ↦ by
        simp [h, hu, h₁, ht, hq, hq'])
    ![y, a, 𝕹 t, 𝕹 q, 𝕹 (qqBall (termBShift ℒₒᵣ t) q), 𝕹 (termBShift ℒₒᵣ t)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) ballCond
    (w := ![qqBall (termBShift ℒₒᵣ t) q, t, q, termBShift ℒₒᵣ t]) (by simp [ballCond, ht, hq, hq']);
  rw [numeral_vec_four] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜ballCond.val⌝ : Semiformula V ℒₒᵣ 4).subst
          ![𝕹 (qqBall (termBShift ℒₒᵣ t) q), 𝕹 t, 𝕹 q, 𝕹 (termBShift ℒₒᵣ t)] 🡒
        tvF y a t 🡒
          (psatF a (qqBall (termBShift ℒₒᵣ t) q) 🡘
            ∀¹ (Semiterm.lessThan (Semiterm.bvar 0) y.bShift 🡒
              psatF (pTerm (Semiterm.bvar 0) a.bShift) q)) := by
    simpa [psatBallClause, psatF, tvF, pTerm, typed_quote_rew_subst, Semiformula.substs_substs,
      SemitermVec.q, Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

private noncomputable def bexCond : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “c t q u. !(termBShiftGraph ℒₒᵣ) u t ∧ !qqBexDef c u q ∧ !(isUTerm ℒₒᵣ).sigma t ∧
    !isBounded.sigma q ∧ !(isUFormula ℒₒᵣ).sigma q”

private noncomputable def psatBexClause : ArithmeticSemisentence 6 :=
  bexCond.val/[#4, #2, #3, #5] 🡒 tvDef.val/[#0, #1, #2] 🡒
    (psatDef.val/[#1, #4] 🡘 ∃¹ (“#0 < #1” ⋏ psatDef.val/[‘(#0 + #2) * (#0 + #2) + #2 + 1’, #4]))

lemma tprovable_psatF_bex (y a : Term V ℒₒᵣ) (ht : IsUTerm ℒₒᵣ t) (hq : IsBounded q)
    (hq' : IsUFormula ℒₒᵣ q) :
    T.internalize V ⊢ tvF y a t 🡒
      (psatF a (qqBex (termBShift ℒₒᵣ t) q) 🡘
        ∃¹ (Semiterm.lessThan (Semiterm.bvar 0) y.bShift ⋏
          psatF (pTerm (Semiterm.bvar 0) a.bShift) q)) := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := psatBexClause) (by
    intro W _ _ e;
    simpa [psatBexClause, bexCond, add_mul_add_eq_ppair] using
      fun (hu : e 5 = termBShift ℒₒᵣ (e 2)) (h : e 4 = qqBex (e 5) (e 3)) (ht : IsUTerm ℒₒᵣ (e 2))
        (hq : IsBounded (e 3)) (hq' : IsUFormula ℒₒᵣ (e 3))
        (h₁ : e 0 = termVal (dec (e 1)) (e 2)) ↦ by
        simp [h, hu, h₁, ht])
    ![y, a, 𝕹 t, 𝕹 q, 𝕹 (qqBex (termBShift ℒₒᵣ t) q), 𝕹 (termBShift ℒₒᵣ t)];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) bexCond
    (w := ![qqBex (termBShift ℒₒᵣ t) q, t, q, termBShift ℒₒᵣ t]) (by simp [bexCond, ht, hq, hq']);
  rw [numeral_vec_four] at h₂;
  have h₃ : T.internalize V ⊢
      (⌜bexCond.val⌝ : Semiformula V ℒₒᵣ 4).subst
          ![𝕹 (qqBex (termBShift ℒₒᵣ t) q), 𝕹 t, 𝕹 q, 𝕹 (termBShift ℒₒᵣ t)] 🡒
        tvF y a t 🡒
          (psatF a (qqBex (termBShift ℒₒᵣ t) q) 🡘
            ∃¹ (Semiterm.lessThan (Semiterm.bvar 0) y.bShift ⋏
              psatF (pTerm (Semiterm.bvar 0) a.bShift) q)) := by
    simpa [psatBexClause, psatF, tvF, pTerm, typed_quote_rew_subst, Semiformula.substs_substs,
      SemitermVec.q, Matrix.vecHead, Matrix.vecTail] using h₁;
  exact h₃ ⨀ h₂

/-! ## The assignment terms -/

section assignment

/-- The code of the term `(t + u) * (t + u) + u + 1`. -/
noncomputable def pTermCode (t u : V) : V := (t ^+ u) ^* (t ^+ u) ^+ u ^+ numeral 1

noncomputable def _root_.FFL.FirstOrder.Arithmetic.pTermCodeGraph : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “y t u. ∃ a, !qqAddGraph a t u ∧ ∃ m, !qqMulGraph m a a ∧ ∃ b, !qqAddGraph b m u ∧
    ∃ o, !numeralGraph o 1 ∧ !qqAddGraph y b o”

instance pTermCode_defined : 𝚺ᴬ₁-Function₂ (pTermCode : V → V → V) via pTermCodeGraph :=
  .mk fun v ↦ by simp [pTermCodeGraph, pTermCode]

instance pTermCode_definable : 𝚺ᴬ₁-Function₂ (pTermCode : V → V → V) :=
  pTermCode_defined.to_definable

@[simp]
lemma val_pTerm {n : ℕ} (t u : Semiterm V ℒₒᵣ n) : (pTerm t u).val = pTermCode t.val u.val := by
  simp [pTerm, pTermCode]

namespace AssignmentCode

noncomputable def blueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. !numeralGraph y 0”
  succ := .mkSigma “y ih n. ∃ f, !qqFvarDef f 0 ∧ ∃ s, !(termShiftGraph ℒₒᵣ) s ih ∧
    !pTermCodeGraph y f s”

noncomputable def construction : PR.Construction V blueprint where
  zero _ := numeral 0
  succ _ _ ih := pTermCode (^&0) (termShift ℒₒᵣ ih)
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

end AssignmentCode

/-- The code of the term assigning `^&i` to the bound variable `^#i` for `i < n`. -/
noncomputable def assignmentCode (n : V) : V := AssignmentCode.construction.result ![] n

@[simp]
lemma assignmentCode_zero : assignmentCode (0 : V) = numeral 0 := by
  simp [assignmentCode, AssignmentCode.construction]

@[simp]
lemma assignmentCode_succ (n : V) :
    assignmentCode (n + 1) = pTermCode (^&0) (termShift ℒₒᵣ (assignmentCode n)) := by
  simp [assignmentCode, AssignmentCode.construction]

noncomputable def _root_.FFL.FirstOrder.Arithmetic.assignmentCodeGraph : 𝚺ᴬ₁.Semisentence 2 :=
  AssignmentCode.blueprint.resultDef

instance assignmentCode_defined : 𝚺ᴬ₁-Function₁ (assignmentCode : V → V) via assignmentCodeGraph :=
  .mk fun v ↦ by
    simp [AssignmentCode.construction.result_defined_iff, assignmentCodeGraph]; rfl

instance assignmentCode_definable : 𝚺ᴬ₁-Function₁ (assignmentCode : V → V) :=
  assignmentCode_defined.to_definable

instance assignmentCode_definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1]-Function₁ (assignmentCode : V → V) := assignmentCode_definable.of_sigmaOne

lemma isSemiterm_assignmentCode (n : V) : IsSemiterm ℒₒᵣ 0 (assignmentCode n) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    simpa using (pTerm (Semiterm.fvar 0) (⟨assignmentCode n, ih⟩ : Term V ℒₒᵣ).shift).isSemiterm

/-- The internal term assigning `&i` to the bound variable `#i` for `i < n`. -/
noncomputable def assignment (n : V) : Term V ℒₒᵣ :=
  ⟨assignmentCode n, isSemiterm_assignmentCode n⟩

@[simp]
lemma val_assignment (n : V) : (assignment n).val = assignmentCode n := rfl

lemma assignment_zero : assignment (0 : V) = 𝕹 0 := by ext; simp [assignment]

lemma assignment_succ (n : V) :
    assignment (n + 1) = pTerm (Semiterm.fvar 0) (assignment n).shift := by
  ext; simp [assignment]

lemma val_tvF (y a : Term V ℒₒᵣ) (t : V) :
    (tvF y a t).val = subst ℒₒᵣ ?[y.val, a.val, numeral t] (⌜tvDef.val⌝ : V) := by
  simp [tvF, Sentence.quote_eq]

lemma tprovable_tvF_fvar_assignment (n : V) :
    ∀ i < n, T.internalize V ⊢ tvF (Semiterm.fvar i) (assignment n) (^#i) := by
  suffices ∀ i < n,
      Provable T (subst ℒₒᵣ ?[^&i, assignmentCode n, numeral (^#i)] (⌜tvDef.val⌝ : V)) by
    intro i hi;
    apply tprovable_iff_provable.mpr;
    simpa [val_tvF] using this i hi;
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    intro i hi;
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · have h := tprovable_tvF_bvar_zero (T := T) (Semiterm.fvar 0) (assignment n).shift;
      rw [← assignment_succ] at h;
      simpa [val_tvF] using tprovable_iff_provable.mp h;
    · have h₁ : T.internalize V ⊢ tvF (Semiterm.fvar i) (assignment n) (^#i) :=
        tprovable_iff_provable.mpr <| by simpa [val_tvF] using ih i (by simpa using hi);
      have h₂ := tprovable_tvF_bvar_succ (T := T) (Semiterm.fvar (i + 1)) (Semiterm.fvar 0)
        (assignment n).shift i;
      have h₃ : T.internalize V ⊢ tvF (Semiterm.fvar (i + 1)) (assignment n).shift (^#i) := by
        simpa using TProof.shift! h₁;
      have h₄ := h₂ ⨀ h₃;
      rw [← assignment_succ] at h₄;
      simpa [val_tvF] using tprovable_iff_provable.mp h₄

end assignment

/-! ## Disquotation for terms -/

section termDisquotation

lemma LOR_func_cases {k f v : V} (hf : (ℒₒᵣ).IsFunc k f) (hv : IsUTermVec ℒₒᵣ k v) :
    (k = 0 ∧ ^func k f v = (𝟎 : V)) ∨ (k = 0 ∧ ^func k f v = (𝟏 : V)) ∨
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ k = 2 ∧ v = ?[t, u] ∧ ^func k f v = t ^+ u) ∨
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ k = 2 ∧ v = ?[t, u] ∧ ^func k f v = t ^* u) := by
  rcases Arithmetic.isFunc_iff_LOR.mp hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; simp at hv; simp [hv, qqZero_eq_qqFunc]; rfl
  · right; left; simp at hv; simp [hv, qqOne_eq_qqFunc]; rfl
  · obtain ⟨a, b, ha, hb, rfl⟩ := IsUTermVec.two_iff.mp hv
    right; right; left; use a, b; simp [ha, hb, qqAdd]; rfl
  · obtain ⟨a, b, ha, hb, rfl⟩ := IsUTermVec.two_iff.mp hv
    right; right; right; use a, b; simp [ha, hb, qqMul]; rfl

omit [𝗜𝚺₁ ⪯ T] in
lemma tprovable_tvF_iff (y a : Term V ℒₒᵣ) (t : V) :
    T.internalize V ⊢ tvF y a t ↔
      Provable T (subst ℒₒᵣ ?[y.val, a.val, numeral t] (⌜tvDef.val⌝ : V)) := by
  rw [tprovable_iff_provable, val_tvF]

/-- The value of a term without free variables under `assignment n` is the term obtained by
replacing each bound variable `#i` by `&i`. -/
lemma provable_tvF_termSubst (n : V) :
    ∀ t, (ℒₒᵣ).IsClosedSemiterm n t →
      Provable T (subst ℒₒᵣ ?[termSubst ℒₒᵣ (fvarVec n) t, assignmentCode n, numeral t]
        (⌜tvDef.val⌝ : V)) := by
  intro t ht;
  apply IsSemiterm.induction 𝚺 (P := fun t ↦ termShift ℒₒᵣ t = t →
    Provable T (subst ℒₒᵣ ?[termSubst ℒₒᵣ (fvarVec n) t, assignmentCode n, numeral t]
      (⌜tvDef.val⌝ : V))) ?_ ?_ ?_ ?_ t ht.isSemiterm ht.termShift_eq;
  · definability
  · intro z hz _;
    rw [termSubst_bvar, nth_fvarVec n z hz];
    simpa using (tprovable_tvF_iff _ _ _).mp (tprovable_tvF_fvar_assignment (T := T) n z hz);
  · intro x h;
    simp at h;
  · intro k f v hf hv ih hs;
    have hvn := isSemitermVec_fvarVec (L := ℒₒᵣ) n 0;
    rcases LOR_func_cases hf hv.isUTerm with
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨a, b, ha, hb, rfl, rfl, h⟩ | ⟨a, b, ha, hb, rfl, rfl, h⟩
    · rw [h];
      simpa [qqZero_eq_qqFunc] using
        (tprovable_tvF_iff _ _ _).mp (tprovable_tvF_zero (T := T) (assignment n));
    · rw [h];
      simpa [qqOne_eq_qqFunc] using
        (tprovable_tvF_iff _ _ _).mp (tprovable_tvF_one (T := T) (assignment n));
    · rw [h] at hs ⊢;
      have hab : termShift ℒₒᵣ a = a ∧ termShift ℒₒᵣ b = b := by simpa [qqAdd, ha, hb] using hs;
      have ha' : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (i := 0) (by simp);
      have hb' : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (i := 1) (by simp);
      let a' : Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ (fvarVec n) a, hvn.termSubst ha'⟩;
      let b' : Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ (fvarVec n) b, hvn.termSubst hb'⟩;
      have h₁ : T.internalize V ⊢ tvF a' (assignment n) a :=
        (tprovable_tvF_iff _ _ _).mpr <| by simpa using ih 0 (by simp) (by simpa using hab.1);
      have h₂ : T.internalize V ⊢ tvF b' (assignment n) b :=
        (tprovable_tvF_iff _ _ _).mpr <| by simpa using ih 1 (by simp) (by simpa using hab.2);
      simpa [a', b', qqAdd, ha, hb] using
        (tprovable_tvF_iff _ _ _).mp
          (tprovable_tvF_add (T := T) a' b' (assignment n) ha hb ⨀ h₁ ⨀ h₂);
    · rw [h] at hs ⊢;
      have hab : termShift ℒₒᵣ a = a ∧ termShift ℒₒᵣ b = b := by simpa [qqMul, ha, hb] using hs;
      have ha' : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (i := 0) (by simp);
      have hb' : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (i := 1) (by simp);
      let a' : Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ (fvarVec n) a, hvn.termSubst ha'⟩;
      let b' : Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ (fvarVec n) b, hvn.termSubst hb'⟩;
      have h₁ : T.internalize V ⊢ tvF a' (assignment n) a :=
        (tprovable_tvF_iff _ _ _).mpr <| by simpa using ih 0 (by simp) (by simpa using hab.1);
      have h₂ : T.internalize V ⊢ tvF b' (assignment n) b :=
        (tprovable_tvF_iff _ _ _).mpr <| by simpa using ih 1 (by simp) (by simpa using hab.2);
      simpa [a', b', qqMul, ha, hb] using
        (tprovable_tvF_iff _ _ _).mp
          (tprovable_tvF_mul (T := T) a' b' (assignment n) ha hb ⨀ h₁ ⨀ h₂)

/-- The term obtained from `t` by replacing each bound variable `#i` by `&i`. -/
noncomputable def instTerm (n t : V) (ht : (ℒₒᵣ).IsClosedSemiterm n t) : Term V ℒₒᵣ :=
  ⟨termSubst ℒₒᵣ (fvarVec n) t, (isSemitermVec_fvarVec n 0).termSubst ht.isSemiterm⟩

lemma tprovable_tvF_instTerm (ht : (ℒₒᵣ).IsClosedSemiterm n t) :
    T.internalize V ⊢ tvF (instTerm n t ht) (assignment n) t :=
  (tprovable_tvF_iff _ _ _).mpr <| by simpa [instTerm] using provable_tvF_termSubst n t ht

end termDisquotation

/-! ## Disquotation for `𝚺ᴬ₀` formulas -/

section formulaDisquotation

lemma adjoin_termShiftVec_fvarVec (n : V) :
    ^&0 ∷ termShiftVec ℒₒᵣ n (fvarVec n) = fvarVec (n + 1) := by
  have hv := (isSemitermVec_fvarVec (L := ℒₒᵣ) n 0).isUTerm
  apply nth_ext' (n + 1) (by simp [hv]) (by simp)
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [nth_fvarVec (n + 1) 0 (by simp)]; simp
  · have hi' : i < n := by simpa using hi
    rw [nth_fvarVec (n + 1) (i + 1) hi]; simp [nth_termShiftVec hv hi', nth_fvarVec n i hi']

lemma free_subst_qVec {w : V} (hw : IsSemitermVec ℒₒᵣ n 0 w)
    (hq : (ℒₒᵣ).IsSemisentence (n + 1) q) :
    free ℒₒᵣ (subst ℒₒᵣ (qVec ℒₒᵣ w) q) = subst ℒₒᵣ (^&0 ∷ termShiftVec ℒₒᵣ n w) q := by
  rw [free, shift_substs hq.isSemiformula hw.qVec, hq.shift_eq, termShift_qVec hw,
    substs1_subst_qVec hw.termShiftVec hq.isSemiformula (by simp)]

lemma exists_exs_eq_subst_qqExs {w : V} (hw : IsSemitermVec ℒₒᵣ n 0 w)
    (hq : (ℒₒᵣ).IsSemisentence (n + 1) q) :
    ∃ Φ : Semiformula V ℒₒᵣ 1, (∃¹ Φ).val = subst ℒₒᵣ w (^∃ q) ∧
      Φ.free.val = subst ℒₒᵣ (^&0 ∷ termShiftVec ℒₒᵣ n w) q := by
  have hΦ : IsSemiformula ℒₒᵣ ((1 : ℕ) : V) (subst ℒₒᵣ (qVec ℒₒᵣ w) q) := by
    simpa using hq.isSemiformula.subst hw.qVec
  use ⟨_, hΦ⟩
  simp [substs_ex hq.isSemiformula.isUFormula, free_subst_qVec hw hq]

lemma free_subst_qVec_fvarVec (hq : (ℒₒᵣ).IsSemisentence (n + 1) q) :
    free ℒₒᵣ (subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec n)) q) = subst ℒₒᵣ (fvarVec (n + 1)) q := by
  rw [free_subst_qVec (isSemitermVec_fvarVec n 0) hq, adjoin_termShiftVec_fvarVec]

/-- The formula obtained from `p` by replacing each bound variable `#i` by `&i`. -/
noncomputable def instFormula (n p : V) (hp : IsSemiformula ℒₒᵣ n p) : Formula V ℒₒᵣ :=
  ⟨subst ℒₒᵣ (fvarVec n) p, hp.subst (isSemitermVec_fvarVec n 0)⟩

lemma equal_eq_equals (t u : Term V ℒₒᵣ) : Semiformula.equal t u = Semiterm.equals t u := by
  ext; simp [Semiformula.equal, Arithmetic.qqEQ]

lemma neg_equals (t u : Term V ℒₒᵣ) : ∼Semiterm.equals t u = Semiterm.notEquals t u := by
  ext; simp [Arithmetic.qqNEQ]

lemma tprovable_instTerm_eq_iff (ht : (ℒₒᵣ).IsClosedSemiterm n t)
    (hu : (ℒₒᵣ).IsClosedSemiterm n u) :
    T.internalize V ⊢ Semiterm.equals (instTerm n t ht) (instTerm n u hu) 🡘
      psatF (assignment n) (t ^= u) := by
  have h₁ := tprovable_tvF_instTerm (T := T) ht;
  have h₂ := tprovable_tvF_instTerm (T := T) hu;
  have h₃ := tprovable_psatF_eq (T := T) (instTerm n t ht) (instTerm n u hu) (assignment n)
    ht.isSemiterm.isUTerm hu.isSemiterm.isUTerm;
  rw [equal_eq_equals] at h₃;
  exact E_symm (h₃ ⨀ h₁ ⨀ h₂)

lemma tprovable_instTerm_neq_iff (ht : (ℒₒᵣ).IsClosedSemiterm n t)
    (hu : (ℒₒᵣ).IsClosedSemiterm n u) :
    T.internalize V ⊢ Semiterm.notEquals (instTerm n t ht) (instTerm n u hu) 🡘
      psatF (assignment n) (t ^≠ u) := by
  have h₁ := tprovable_tvF_instTerm (T := T) ht;
  have h₂ := tprovable_tvF_instTerm (T := T) hu;
  have h₃ := tprovable_psatF_neq (T := T) (instTerm n t ht) (instTerm n u hu) (assignment n)
    ht.isSemiterm.isUTerm hu.isSemiterm.isUTerm;
  rw [equal_eq_equals, neg_equals] at h₃;
  exact E_symm (h₃ ⨀ h₁ ⨀ h₂)

lemma tprovable_instTerm_lt_iff (ht : (ℒₒᵣ).IsClosedSemiterm n t)
    (hu : (ℒₒᵣ).IsClosedSemiterm n u) :
    T.internalize V ⊢ Semiterm.lessThan (instTerm n t ht) (instTerm n u hu) 🡘
      psatF (assignment n) (t ^< u) := by
  have h₁ := tprovable_tvF_instTerm (T := T) ht;
  have h₂ := tprovable_tvF_instTerm (T := T) hu;
  have h₃ := tprovable_psatF_lt (T := T) (instTerm n t ht) (instTerm n u hu) (assignment n)
    ht.isSemiterm.isUTerm hu.isSemiterm.isUTerm;
  exact E_symm (h₃ ⨀ h₁ ⨀ h₂)

lemma tprovable_instTerm_nlt_iff (ht : (ℒₒᵣ).IsClosedSemiterm n t)
    (hu : (ℒₒᵣ).IsClosedSemiterm n u) :
    T.internalize V ⊢ Semiterm.notLessThan (instTerm n t ht) (instTerm n u hu) 🡘
      psatF (assignment n) (Arithmetic.qqNLT t u) := by
  have h₁ := tprovable_tvF_instTerm (T := T) ht;
  have h₂ := tprovable_tvF_instTerm (T := T) hu;
  have h₃ := tprovable_psatF_nlt (T := T) (instTerm n t ht) (instTerm n u hu) (assignment n)
    ht.isSemiterm.isUTerm hu.isSemiterm.isUTerm;
  exact E_symm (h₃ ⨀ h₁ ⨀ h₂)

omit [𝗜𝚺₁ ⪯ T] in
lemma tprovable_instFormula_iff (hp : IsSemiformula ℒₒᵣ n p) :
    T.internalize V ⊢ instFormula n p hp 🡘 psatF (assignment n) p ↔
      Provable T (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) p)
        (subst ℒₒᵣ ?[assignmentCode n, numeral p] (⌜psatDef.val⌝ : V))) := by
  rw [tprovable_iff_provable];
  simp [instFormula, psatF, Sentence.quote_eq]

lemma tprovable_instFormula_and (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q)
    (h₁ : T.internalize V ⊢ instFormula n p hp 🡘 psatF (assignment n) p)
    (h₂ : T.internalize V ⊢ instFormula n q hq 🡘 psatF (assignment n) q) :
    T.internalize V ⊢ instFormula n (p ^⋏ q) (by simp [hp, hq]) 🡘
      psatF (assignment n) (p ^⋏ q) := by
  have e : instFormula n (p ^⋏ q) (by simp [hp, hq]) = instFormula n p hp ⋏ instFormula n q hq := by
    ext; simp [instFormula, hp.isUFormula, hq.isUFormula];
  have h₃ := tprovable_psatF_and (T := T) (assignment n) p q;
  rw [e];
  generalize instFormula n p hp = A at h₁ ⊢;
  generalize instFormula n q hq = B at h₂ ⊢;
  generalize psatF (assignment n) p = X at h₁ h₃;
  generalize psatF (assignment n) q = Y at h₂ h₃;
  generalize psatF (assignment n) (p ^⋏ q) = Z at h₃ ⊢;
  cl_prover [h₁, h₂, h₃]

lemma tprovable_instFormula_or (hp : IsSemiformula ℒₒᵣ n p)
    (hq : IsSemiformula ℒₒᵣ n q) (hpb : IsBounded p) (hqb : IsBounded q)
    (h₁ : T.internalize V ⊢ instFormula n p hp 🡘 psatF (assignment n) p)
    (h₂ : T.internalize V ⊢ instFormula n q hq 🡘 psatF (assignment n) q) :
    T.internalize V ⊢ instFormula n (p ^⋎ q) (by simp [hp, hq]) 🡘
      psatF (assignment n) (p ^⋎ q) := by
  have e : instFormula n (p ^⋎ q) (by simp [hp, hq]) = instFormula n p hp ⋎ instFormula n q hq := by
    ext; simp [instFormula, hp.isUFormula, hq.isUFormula];
  have h₃ := tprovable_psatF_or (T := T) (assignment n) hpb hp.isUFormula hqb hq.isUFormula;
  rw [e];
  generalize instFormula n p hp = A at h₁ ⊢;
  generalize instFormula n q hq = B at h₂ ⊢;
  generalize psatF (assignment n) p = X at h₁ h₃;
  generalize psatF (assignment n) q = Y at h₂ h₃;
  generalize psatF (assignment n) (p ^⋎ q) = Z at h₃ ⊢;
  cl_prover [h₁, h₂, h₃]

lemma tprovable_instFormula_ball (ht : (ℒₒᵣ).IsClosedSemiterm n t)
    (hq : (ℒₒᵣ).IsSemisentence (n + 1) q) (hqb : IsBounded q)
    (ih : T.internalize V ⊢ instFormula (n + 1) q hq.isSemiformula 🡘 psatF (assignment (n + 1)) q)
    (hp : IsSemiformula ℒₒᵣ n (qqBall (termBShift ℒₒᵣ t) q)) :
    T.internalize V ⊢ instFormula n (qqBall (termBShift ℒₒᵣ t) q) hp 🡘
      psatF (assignment n) (qqBall (termBShift ℒₒᵣ t) q) := by
  have hw := isSemitermVec_fvarVec (L := ℒₒᵣ) n 0;
  let B : Semiformula V ℒₒᵣ 1 :=
    ⟨subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec n)) q, by simpa using hq.isSemiformula.subst hw.qVec⟩;
  have e₁ : instFormula n (qqBall (termBShift ℒₒᵣ t) q) hp =
      ∀¹ (Semiterm.lessThan (Semiterm.bvar 0) (instTerm n t ht).bShift 🡒 B) := by
    have e : instFormula n (qqBall (termBShift ℒₒᵣ t) q) hp = B.ball (instTerm n t ht) := by
      ext;
      change subst ℒₒᵣ (fvarVec n) (qqBall (termBShift ℒₒᵣ t) q) =
        (Semiformula.ball (instTerm n t ht) B).val;
      rw [subst_qqBall hw ht.isSemiterm hq.isSemiformula.isUFormula, Arithmetic.val_ball];
      rfl;
    rw [e, Semiformula.ball_eqss_imp];
  have hB : B.free = instFormula (n + 1) q hq.isSemiformula := by
    ext; simp [B, instFormula, free_subst_qVec_fvarVec hq];
  have hF : (psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q).free =
      psatF (assignment (n + 1)) q := by
    rw [assignment_succ]; simp [Semiformula.free, ← Semiterm.bShift_shift_comm];
  have h₁ : T.internalize V ⊢ ∀¹ (B 🡘 psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q) :=
    TProof.all! <| by simpa [hB, hF] using ih;
  have h₂ := tprovable_all_iff_all_domain (T := T)
    (Semiterm.lessThan (Semiterm.bvar 0) (instTerm n t ht).bShift) B
    (psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q);
  have h₃ := tprovable_psatF_ball (T := T) (instTerm n t ht) (assignment n)
    ht.isSemiterm.isUTerm hqb hq.isSemiformula.isUFormula;
  have h₄ := tprovable_tvF_instTerm (T := T) ht;
  rw [e₁];
  generalize ∀¹ (Semiterm.lessThan (Semiterm.bvar 0) (instTerm n t ht).bShift 🡒 B) = X at h₂ ⊢;
  generalize ∀¹ (Semiterm.lessThan (Semiterm.bvar 0) (instTerm n t ht).bShift 🡒
    psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q) = Y at h₂ h₃;
  generalize ∀¹ (B 🡘 psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q) = H at h₁ h₂;
  generalize tvF (instTerm n t ht) (assignment n) t = S at h₃ h₄;
  generalize psatF (assignment n) (qqBall (termBShift ℒₒᵣ t) q) = P at h₃ ⊢;
  cl_prover [h₁, h₂, h₃, h₄]

lemma tprovable_instFormula_bex (ht : (ℒₒᵣ).IsClosedSemiterm n t)
    (hq : (ℒₒᵣ).IsSemisentence (n + 1) q) (hqb : IsBounded q)
    (ih : T.internalize V ⊢ instFormula (n + 1) q hq.isSemiformula 🡘 psatF (assignment (n + 1)) q)
    (hp : IsSemiformula ℒₒᵣ n (qqBex (termBShift ℒₒᵣ t) q)) :
    T.internalize V ⊢ instFormula n (qqBex (termBShift ℒₒᵣ t) q) hp 🡘
      psatF (assignment n) (qqBex (termBShift ℒₒᵣ t) q) := by
  have hw := isSemitermVec_fvarVec (L := ℒₒᵣ) n 0;
  let B : Semiformula V ℒₒᵣ 1 :=
    ⟨subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec n)) q, by simpa using hq.isSemiformula.subst hw.qVec⟩;
  have e₁ : instFormula n (qqBex (termBShift ℒₒᵣ t) q) hp =
      ∃¹ (Semiterm.lessThan (Semiterm.bvar 0) (instTerm n t ht).bShift ⋏ B) := by
    have e : instFormula n (qqBex (termBShift ℒₒᵣ t) q) hp = B.bexs (instTerm n t ht) := by
      ext;
      change subst ℒₒᵣ (fvarVec n) (qqBex (termBShift ℒₒᵣ t) q) =
        (Semiformula.bexs (instTerm n t ht) B).val;
      rw [subst_qqBex hw ht.isSemiterm hq.isSemiformula.isUFormula, Arithmetic.val_bexs];
      rfl;
    rw [e];
    rfl;
  have hB : B.free = instFormula (n + 1) q hq.isSemiformula := by
    ext; simp [B, instFormula, free_subst_qVec_fvarVec hq];
  have hF : (psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q).free =
      psatF (assignment (n + 1)) q := by
    rw [assignment_succ]; simp [Semiformula.free, ← Semiterm.bShift_shift_comm];
  have h₁ : T.internalize V ⊢ ∀¹ (B 🡘 psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q) :=
    TProof.all! <| by simpa [hB, hF] using ih;
  have h₂ := tprovable_all_iff_exs_domain (T := T)
    (Semiterm.lessThan (Semiterm.bvar 0) (instTerm n t ht).bShift) B
    (psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q);
  have h₃ := tprovable_psatF_bex (T := T) (instTerm n t ht) (assignment n)
    ht.isSemiterm.isUTerm hqb hq.isSemiformula.isUFormula;
  have h₄ := tprovable_tvF_instTerm (T := T) ht;
  rw [e₁];
  generalize ∃¹ (Semiterm.lessThan (Semiterm.bvar 0) (instTerm n t ht).bShift ⋏ B) = X at h₂ ⊢;
  generalize ∃¹ (Semiterm.lessThan (Semiterm.bvar 0) (instTerm n t ht).bShift ⋏
    psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q) = Y at h₂ h₃;
  generalize ∀¹ (B 🡘 psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q) = H at h₁ h₂;
  generalize tvF (instTerm n t ht) (assignment n) t = S at h₃ h₄;
  generalize psatF (assignment n) (qqBex (termBShift ℒₒᵣ t) q) = P at h₃ ⊢;
  cl_prover [h₁, h₂, h₃, h₄]

omit [𝗜𝚺₁ ⪯ T] in
lemma termBShift_inj {t' : V} (ht : IsSemiterm ℒₒᵣ n t) (ht' : IsSemiterm ℒₒᵣ n t')
    (h : termBShift ℒₒᵣ t = termBShift ℒₒᵣ t') : t = t' := by
  have H : ∀ i < n, (bvarVec 0 n).[i] = ^#i := by
    intro i hi
    simp [nth_bvarVec _ _ _ hi]
  have := congrArg (termSubst ℒₒᵣ (0 ∷ bvarVec 0 n)) h
  rwa [substs_cons_bShift ht, substs_cons_bShift ht', termSubst_eq_self ht H,
    termSubst_eq_self ht' H] at this

lemma provable_iff_psat_of_isBounded (N : V) :
    ∀ p, IsBounded p → ∀ n ≤ N, n + p ≤ N → (ℒₒᵣ).IsSemisentence n p →
      Provable T (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) p)
        (subst ℒₒᵣ ?[assignmentCode n, numeral p] (⌜psatDef.val⌝ : V))) := by
  apply IsBounded.induction 𝚺 (P := fun p ↦ ∀ n ≤ N, n + p ≤ N →
    (ℒₒᵣ).IsSemisentence n p → Provable T (iff ℒₒᵣ (subst ℒₒᵣ (fvarVec n) p)
      (subst ℒₒᵣ ?[assignmentCode n, numeral p] (⌜psatDef.val⌝ : V))))
  · definability
  · intro n _ _ hp
    replace hp := hp.isSemiformula
    apply (tprovable_instFormula_iff hp).mp
    have e : instFormula n ^⊤ hp = ⊤ := by ext; simp [instFormula]
    have h := tprovable_psatF_verum (T := T) (assignment n)
    rw [e]
    generalize psatF (assignment n) ^⊤ = X at h ⊢
    cl_prover [h]
  · intro n _ _ hp
    replace hp := hp.isSemiformula
    apply (tprovable_instFormula_iff hp).mp
    have e : instFormula n ^⊥ hp = ⊥ := by ext; simp [instFormula]
    have h := tprovable_psatF_falsum (T := T) (assignment n)
    rw [e]
    generalize psatF (assignment n) ^⊥ = X at h ⊢
    cl_prover [h]
  · intro k r v n _ _ hp
    have hs := hp.shift_eq
    replace hp := hp.isSemiformula
    rcases IsUFormula.rel_cases hp.isUFormula with ⟨t, u, ht, hu, e⟩ | ⟨t, u, ht, hu, e⟩
    · rw [e] at hp hs ⊢
      have htu : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by simpa [Arithmetic.qqEQ] using hp
      have hs' : termShift ℒₒᵣ t = t ∧ termShift ℒₒᵣ u = u := by
        simpa [Arithmetic.qqEQ, ht, hu] using hs
      have ht' : (ℒₒᵣ).IsClosedSemiterm n t := .of_termShift_eq htu.1 hs'.1
      have hu' : (ℒₒᵣ).IsClosedSemiterm n u := .of_termShift_eq htu.2 hs'.2
      apply (tprovable_instFormula_iff hp).mp
      have e' : instFormula n (t ^= u) hp =
          Semiterm.equals (instTerm n t ht') (instTerm n u hu') := by
        ext; simp [instFormula, instTerm, Semiterm.equals, subst_qqEQ ht hu]
      rw [e']
      exact tprovable_instTerm_eq_iff ht' hu'
    · rw [e] at hp hs ⊢
      have htu : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by simpa [Arithmetic.qqLT] using hp
      have hs' : termShift ℒₒᵣ t = t ∧ termShift ℒₒᵣ u = u := by
        simpa [Arithmetic.qqLT, ht, hu] using hs
      have ht' : (ℒₒᵣ).IsClosedSemiterm n t := .of_termShift_eq htu.1 hs'.1
      have hu' : (ℒₒᵣ).IsClosedSemiterm n u := .of_termShift_eq htu.2 hs'.2
      apply (tprovable_instFormula_iff hp).mp
      have e' : instFormula n (t ^< u) hp =
          Semiterm.lessThan (instTerm n t ht') (instTerm n u hu') := by
        ext; simp [instFormula, instTerm, Semiterm.lessThan, subst_qqLT ht hu]
      rw [e']
      exact tprovable_instTerm_lt_iff ht' hu'
  · intro k r v n _ _ hp
    have hs := hp.shift_eq
    replace hp := hp.isSemiformula
    rcases IsUFormula.nrel_cases hp.isUFormula with ⟨t, u, ht, hu, e⟩ | ⟨t, u, ht, hu, e⟩
    · rw [e] at hp hs ⊢
      have htu : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by simpa [Arithmetic.qqNEQ] using hp
      have hs' : termShift ℒₒᵣ t = t ∧ termShift ℒₒᵣ u = u := by
        simpa [Arithmetic.qqNEQ, ht, hu] using hs
      have ht' : (ℒₒᵣ).IsClosedSemiterm n t := .of_termShift_eq htu.1 hs'.1
      have hu' : (ℒₒᵣ).IsClosedSemiterm n u := .of_termShift_eq htu.2 hs'.2
      apply (tprovable_instFormula_iff hp).mp
      have e' : instFormula n (t ^≠ u) hp =
          Semiterm.notEquals (instTerm n t ht') (instTerm n u hu') := by
        ext; simp [instFormula, instTerm, Semiterm.notEquals, subst_qqNEQ ht hu]
      rw [e']
      exact tprovable_instTerm_neq_iff ht' hu'
    · rw [e] at hp hs ⊢
      have htu : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by simpa [Arithmetic.qqNLT] using hp
      have hs' : termShift ℒₒᵣ t = t ∧ termShift ℒₒᵣ u = u := by
        simpa [Arithmetic.qqNLT, ht, hu] using hs
      have ht' : (ℒₒᵣ).IsClosedSemiterm n t := .of_termShift_eq htu.1 hs'.1
      have hu' : (ℒₒᵣ).IsClosedSemiterm n u := .of_termShift_eq htu.2 hs'.2
      apply (tprovable_instFormula_iff hp).mp
      have e' : instFormula n (Arithmetic.qqNLT t u) hp =
          Semiterm.notLessThan (instTerm n t ht') (instTerm n u hu') := by
        ext; simp [instFormula, instTerm, Semiterm.notLessThan, subst_qqNLT ht hu]
      rw [e']
      exact tprovable_instTerm_nlt_iff ht' hu'
  · intro p q hpb hqb ihp ihq n hn hnpq hpq
    have hpq' := Language.IsSemisentence.and_iff.mp hpq
    have h₁ := (tprovable_instFormula_iff hpq'.1.isSemiformula).mpr <| ihp n hn
      (le_trans (by simpa using (lt_K!_left p q).le) hnpq) hpq'.1
    have h₂ := (tprovable_instFormula_iff hpq'.2.isSemiformula).mpr <| ihq n hn
      (le_trans (by simpa using (lt_K!_right p q).le) hnpq) hpq'.2
    exact (tprovable_instFormula_iff hpq.isSemiformula).mp <| tprovable_instFormula_and
      hpq'.1.isSemiformula hpq'.2.isSemiformula h₁ h₂
  · intro p q hpb hqb ihp ihq n hn hnpq hpq
    have hpq' := Language.IsSemisentence.or_iff.mp hpq
    have h₁ := (tprovable_instFormula_iff hpq'.1.isSemiformula).mpr <| ihp n hn
      (le_trans (by simpa using (lt_or_left p q).le) hnpq) hpq'.1
    have h₂ := (tprovable_instFormula_iff hpq'.2.isSemiformula).mpr <| ihq n hn
      (le_trans (by simpa using (lt_or_right p q).le) hnpq) hpq'.2
    exact (tprovable_instFormula_iff hpq.isSemiformula).mp <|
      tprovable_instFormula_or hpq'.1.isSemiformula hpq'.2.isSemiformula hpb hqb h₁ h₂
  · intro t q ht hqb ihq n hn hnp hp
    have hs := hp.shift_eq
    replace hp := hp.isSemiformula
    have hp' : IsSemiterm ℒₒᵣ (n + 1) (termBShift ℒₒᵣ t) ∧ IsSemiformula ℒₒᵣ (n + 1) q := by
      simpa [qqBall, Arithmetic.qqNLT] using hp
    have htn : IsSemiterm ℒₒᵣ n t := IsSemiterm.of_termBShift ht hp'.1
    have hs₁ : termShift ℒₒᵣ (termBShift ℒₒᵣ t) = termBShift ℒₒᵣ t ∧ shift ℒₒᵣ q = q := by
      rw [shift_qqBall ht.termBShift hp'.2.isUFormula] at hs
      simpa [qqBall, Arithmetic.qqNLT] using hs
    have hqs : (ℒₒᵣ).IsSemisentence (n + 1) q := .of_shift_eq hp'.2 hs₁.2
    have hts : (ℒₒᵣ).IsClosedSemiterm n t := .of_termShift_eq htn <|
      termBShift_inj htn.termShift htn <| by rw [termBShift_termShift htn, hs₁.1]
    have hq : q + 1 ≤ qqBall (termBShift ℒₒᵣ t) q := by
      simpa [qqBall, lt_iff_succ_le] using lt_trans (lt_or_right _ q) (lt_forall _)
    have hb : n + (q + 1) ≤ N := le_trans (by gcongr) hnp
    have ih := (tprovable_instFormula_iff hp'.2).mpr <| ihq (n + 1)
      (le_trans (by gcongr; exact le_add_self) hb)
      (by rw [add_assoc, add_comm 1 q]; exact hb) hqs
    exact (tprovable_instFormula_iff hp).mp <|
      tprovable_instFormula_ball hts hqs hqb ih hp
  · intro t q ht hqb ihq n hn hnp hp
    have hs := hp.shift_eq
    replace hp := hp.isSemiformula
    have hp' : IsSemiterm ℒₒᵣ (n + 1) (termBShift ℒₒᵣ t) ∧ IsSemiformula ℒₒᵣ (n + 1) q := by
      simpa [qqBex, Arithmetic.qqLT] using hp
    have htn : IsSemiterm ℒₒᵣ n t := IsSemiterm.of_termBShift ht hp'.1
    have hs₁ : termShift ℒₒᵣ (termBShift ℒₒᵣ t) = termBShift ℒₒᵣ t ∧ shift ℒₒᵣ q = q := by
      rw [shift_qqBex ht.termBShift hp'.2.isUFormula] at hs
      simpa [qqBex, Arithmetic.qqLT] using hs
    have hqs : (ℒₒᵣ).IsSemisentence (n + 1) q := .of_shift_eq hp'.2 hs₁.2
    have hts : (ℒₒᵣ).IsClosedSemiterm n t := .of_termShift_eq htn <|
      termBShift_inj htn.termShift htn <| by rw [termBShift_termShift htn, hs₁.1]
    have hq : q + 1 ≤ qqBex (termBShift ℒₒᵣ t) q := by
      simpa [qqBex, lt_iff_succ_le] using lt_trans (lt_K!_right _ q) (lt_exists _)
    have hb : n + (q + 1) ≤ N := le_trans (by gcongr) hnp
    have ih := (tprovable_instFormula_iff hp'.2).mpr <| ihq (n + 1)
      (le_trans (by gcongr; exact le_add_self) hb)
      (by rw [add_assoc, add_comm 1 q]; exact hb) hqs
    exact (tprovable_instFormula_iff hp).mp <|
      tprovable_instFormula_bex hts hqs hqb ih hp

/-- An internal `𝚷ᴬ₁` formula `^∀ q` with a `𝚺ᴬ₀` matrix, its bound variables replaced by
`&0, …, &(n - 1)`, is internally equivalent to the satisfaction of `q` under every extension of
`assignment n`. -/
lemma tprovable_instFormula_qqAll_iff (hq : (ℒₒᵣ).IsSemisentence (n + 1) q) (hqb : IsBounded q)
    (hp : IsSemiformula ℒₒᵣ n (^∀ q)) :
    T.internalize V ⊢ instFormula n (^∀ q) hp 🡘
      ∀¹ psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q := by
  have hw := isSemitermVec_fvarVec (L := ℒₒᵣ) n 0
  let B : Semiformula V ℒₒᵣ 1 :=
    ⟨subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec n)) q, by simpa using hq.isSemiformula.subst hw.qVec⟩
  have e : instFormula n (^∀ q) hp = ∀¹ B := by
    ext; simp [instFormula, B, hq.isSemiformula.isUFormula]
  have hB : B.free = instFormula (n + 1) q hq.isSemiformula := by
    ext; simp [B, instFormula, free_subst_qVec_fvarVec hq]
  have hF : (psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q).free =
      psatF (assignment (n + 1)) q := by
    rw [assignment_succ]; simp [Semiformula.free, ← Semiterm.bShift_shift_comm]
  have ih := (tprovable_instFormula_iff (T := T) hq.isSemiformula).mpr <|
    provable_iff_psat_of_isBounded (n + 1 + q) q hqb (n + 1) le_self_add le_rfl hq
  have h₁ : T.internalize V ⊢ ∀¹ (B 🡘 psatF (pTerm (Semiterm.bvar 0) (assignment n).bShift) q) :=
    TProof.all! <| by simpa [hB, hF] using ih
  rw [e]
  exact tprovable_all_iff_all B _ ⨀ h₁

/-- A true internal `𝚺ᴬ₀` sentence is internally provable. -/
lemma provable_of_boundedSatisfied (hp : (ℒₒᵣ).IsSemisentence 0 p) (hpb : IsBounded p)
    (h : BoundedSatisfied (dec 0) p) : Provable T p := by
  have h₁ := (tprovable_instFormula_iff (T := T) hp.isSemiformula).mpr <|
    provable_iff_psat_of_isBounded p p hpb 0 (by simp) (by simp) hp
  have h₂ : T.internalize V ⊢ psatF (assignment 0) p := by
    have := tprovable_subst_numeral_of_sigma1 (T := T) psatDef (w := ![0, p]) (by simpa using h)
    rwa [numeral_vec_two, ← psatF, ← assignment_zero] at this
  have e : (instFormula 0 p hp.isSemiformula).val = p :=
    subst_eq_self_of_le hp.isSemiformula (by simp) le_rfl (by simp)
  simpa [e] using tprovable_iff_provable.mp (K_right h₁ ⨀ h₂)

end formulaDisquotation

/-! ## The internal T-schema for prenex `𝚺ᴬ₁` partial truth -/

private noncomputable def exsCond : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “z θ. !qqExsDef z θ”

private noncomputable def partialTrueClause : ArithmeticSemisentence 2 :=
  exsCond.val/[#0, #1] 🡒
    ((partialTrue 𝚺 1).val/[#0] 🡘 ∃¹ psatDef.val/[‘(#0 + 0) * (#0 + 0) + 0 + 1’, #2])

lemma tprovable_partialTrue_iff_exs_psatF (θ : V) :
    T.internalize V ⊢ (⌜(partialTrue 𝚺 1).val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 (^∃ θ)] 🡘
      ∃¹ psatF (pTerm (Semiterm.bvar 0) (𝕹 0)) θ := by
  have h₁ := tprovable_subst_of_models (T := T) (φ := partialTrueClause) (by
    intro W _ _ e;
    simpa [partialTrueClause, exsCond, add_mul_add_eq_ppair] using
      fun (h : e 0 = ^∃ (e 1)) ↦ by
        have hdec (x : W) : dec (x * x + 1) = x ∷ 0 := by simpa [ppair] using dec_ppair x 0;
        have hpt := (PartialTrue.sigma_defined (V := W) 1).df ![^∃ e 1];
        rw [h];
        exact hpt.trans (by simp [PartialTrue, (lt_exists (e 1)).le, hdec])) ![𝕹 (^∃ θ), 𝕹 θ];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) exsCond
    (w := ![^∃ θ, θ]) (by simp [exsCond]);
  rw [numeral_vec_two] at h₂;
  have h₃ : T.internalize V ⊢ (⌜exsCond.val⌝ : Semiformula V ℒₒᵣ 2).subst ![𝕹 (^∃ θ), 𝕹 θ] 🡒
      ((⌜(partialTrue 𝚺 1).val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 (^∃ θ)] 🡘
        ∃¹ psatF (pTerm (Semiterm.bvar 0) (𝕹 0)) θ) := by
    simpa [partialTrueClause, psatF, pTerm, typed_quote_rew_subst, Semiformula.substs_substs,
      SemitermVec.q, Matrix.vecHead, Matrix.vecTail, Matrix.constant_eq_singleton] using h₁;
  exact h₃ ⨀ h₂

/-- Every internal prenex `𝚺ᴬ₁` sentence is internally equivalent to its partial truth. -/
theorem tprovable_iff_partialTrue (φ : Formula V ℒₒᵣ) (hφ : IsPrenexHierarchy 𝚺 1 φ.val)
    (hs : φ.shift = φ) :
    T.internalize V ⊢ φ 🡘 (⌜(partialTrue 𝚺 1).val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 φ.val] := by
  obtain ⟨θ, hφθ, hθb⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp hφ;
  replace hφθ : φ.val = ^∃ θ := hφθ.trans (by simp);
  have hθ : IsSemiformula ℒₒᵣ ((1 : ℕ) : V) θ := by simpa [hφθ] using φ.isSemiformula;
  let Θ : Semiformula V ℒₒᵣ 1 := ⟨θ, hθ⟩;
  have hφΘ : φ = ∃¹ Θ := by ext; simp [Θ, hφθ];
  have hΘs : Θ.shift = Θ := by
    rw [hφΘ, Semiformula.shift_exs] at hs;
    ext; simpa using congrArg (·.val) hs;
  have hθs : shift ℒₒᵣ θ = θ := by simpa [Θ] using congrArg (·.val) hΘs;
  have hdq := (tprovable_instFormula_iff (T := T) (by simpa using hθ)).mpr <|
    provable_iff_psat_of_isBounded (T := T) (θ + 1) θ hθb 1 (by simp) (by rw [add_comm])
      (.of_shift_eq (by simpa using hθ) hθs);
  let F : Semiformula V ℒₒᵣ 1 := psatF (pTerm (Semiterm.bvar 0) (𝕹 0)) θ;
  have hFs : F.shift = F := by simp [F];
  have hfv : fvarVec (1 : V) = ?[^&0] := by
    rw [show (1 : V) = 0 + 1 from (zero_add 1).symm, fvarVec_succ]; simp;
  have e₁ : instFormula 1 θ (by simpa using hθ) = Θ.free := by
    ext; simp [instFormula, Θ, free, substs1, hθs, hfv];
  have e₂ : psatF (assignment 1) θ = F.free := by
    rw [show (1 : V) = 0 + 1 from (zero_add 1).symm, assignment_succ, assignment_zero];
    simp [F, Semiformula.free];
  rw [e₁, e₂] at hdq;
  have h₁ : T.internalize V ⊢ ∃¹ Θ 🡒 ∃¹ F := by
    apply TProof.exs_imp_of_free;
    have h := TProof.subst_imp_exs (T := T) F (Semiterm.fvar 0);
    rw [Semiformula.shift_exs, hFs];
    have e : F.free = F.subst ![Semiterm.fvar 0] := by simp [Semiformula.free, hFs];
    rw [← e] at h;
    cl_prover [hdq, h];
  have h₂ : T.internalize V ⊢ ∃¹ F 🡒 ∃¹ Θ := by
    apply TProof.exs_imp_of_free;
    have h := TProof.subst_imp_exs (T := T) Θ (Semiterm.fvar 0);
    rw [Semiformula.shift_exs, hΘs];
    have e : Θ.free = Θ.subst ![Semiterm.fvar 0] := by simp [Semiformula.free, hΘs];
    rw [← e] at h;
    cl_prover [hdq, h];
  have h₃ := tprovable_partialTrue_iff_exs_psatF (T := T) θ;
  have e₃ : (∃¹ Θ).val = ^∃ θ := by simp [Θ];
  rw [hφΘ, e₃];
  cl_prover [h₁, h₂, h₃]

end InternalTSchema

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def prenexSatDef : Polarity → ℕ → ArithmeticSemisentence 2
  | _, 0 => psatDef.val
  | 𝚺, n + 1 => “a p. ∃ x, !(prenexSatDef 𝚷 n) ((x + a) * (x + a) + a + 1) p”
  | 𝚷, n + 1 => “a p. ∀ x, !(prenexSatDef 𝚺 n) ((x + a) * (x + a) + a + 1) p”

open Bootstrapping in
noncomputable def prenexSatPiOneDef : ArithmeticSemisentence 2 :=
  “a p. ∀ x, ∀ s, !decGraph s ((x + a) * (x + a) + a + 1) → !boundedSatisfied.pi s p”

section

open Bootstrapping

variable {W : Type} [ORingStructure W]

@[simp]
lemma eval_prenexSatDef_zero [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (Γ : Polarity) (e : Fin 2 → W) :
    W ⊧/e (prenexSatDef Γ 0) ↔ BoundedSatisfied (dec (e 0)) (e 1) := by
  simp [prenexSatDef]

@[simp]
lemma eval_prenexSatDef_sigma (n : ℕ) (e : Fin 2 → W) :
    W ⊧/e (prenexSatDef .sigma (n + 1)) ↔
      ∃ x, W ⊧/![(x + e 0) * (x + e 0) + e 0 + 1, e 1] (prenexSatDef .pi n) := by
  simp [prenexSatDef]

@[simp]
lemma eval_prenexSatDef_pi (n : ℕ) (e : Fin 2 → W) :
    W ⊧/e (prenexSatDef .pi (n + 1)) ↔
      ∀ x, W ⊧/![(x + e 0) * (x + e 0) + e 0 + 1, e 1] (prenexSatDef .sigma n) := by
  simp [prenexSatDef]

lemma eval_prenexSatPiOneDef [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 2 → W) :
    W ⊧/e prenexSatPiOneDef ↔ W ⊧/e (prenexSatDef .pi 1) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, eval_prenexSatDef_pi]
  simp [prenexSatPiOneDef]

end

lemma exists_prenex_eval_iff_prenexSatDef :
    ∀ (Γ : Polarity) (n : ℕ), ∃ G : ℬ[<, ℒₒᵣ].Prenex Γ (n + 1) Empty 2,
      ∀ (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 2 → W),
        W ⊧/e G.val ↔ W ⊧/e (prenexSatDef Γ (n + 1))
  | .sigma, 0 => by
    obtain ⟨G, hG⟩ := exists_prenex_of_hierarchy 𝗜𝚺₁ (Γ := 𝚺) (s := 1) (φ := prenexSatDef .sigma 1)
      (by simp [prenexSatDef]);
    use (discharger := skip) G;
    intro W _ _ e;
    have := models_of_provable (M := W) inferInstance hG;
    have h := (Semiformula.eval_allClosure (b := ![]) (f := Empty.elim)).mp this e;
    rw [LogicalConnective.HomClass.map_iff] at h;
    exact Iff.intro h.2 h.1
  | .pi, 0 => by
    obtain ⟨G, hG⟩ := exists_prenex_of_hierarchy 𝗜𝚺₁ (Γ := 𝚷) (s := 1) (φ := prenexSatPiOneDef)
      (by simp [prenexSatPiOneDef]);
    use (discharger := skip) G;
    intro W _ _ e;
    have := models_of_provable (M := W) inferInstance hG;
    have h := (Semiformula.eval_allClosure (b := ![]) (f := Empty.elim)).mp this e;
    rw [LogicalConnective.HomClass.map_iff] at h;
    exact (Iff.intro h.2 h.1).trans (eval_prenexSatPiOneDef e)
  | .sigma, n + 1 => by
    obtain ⟨G, hG⟩ := exists_prenex_eval_iff_prenexSatDef .pi n;
    use (discharger := skip) (G.rew (Rew.subst ![‘(#0 + #1) * (#0 + #1) + #1 + 1’, #2])).sigma;
    intro W _ _ e;
    rw [eval_prenexSatDef_sigma, Bounding.Prenex.val_sigma, Bounding.Prenex.val_rew,
      Semiformula.eval_ex]
    apply exists_congr
    intro x
    rw [Semiformula.eval_rew, ← hG]
    apply iff_of_eq
    congr 2
    funext i
    cases i using Fin.cases <;> simp
  | .pi, n + 1 => by
    obtain ⟨G, hG⟩ := exists_prenex_eval_iff_prenexSatDef .sigma n;
    use (discharger := skip) (G.rew (Rew.subst ![‘(#0 + #1) * (#0 + #1) + #1 + 1’, #2])).pi;
    intro W _ _ e;
    rw [eval_prenexSatDef_pi, Bounding.Prenex.val_pi, Bounding.Prenex.val_rew,
      Semiformula.eval_all]
    apply forall_congr'
    intro x
    rw [Semiformula.eval_rew, ← hG]
    apply iff_of_eq
    congr 2
    funext i
    cases i using Fin.cases <;> simp

lemma exists_prenex_eval_iff_or_prenexSatDef (Γ : Polarity) (n : ℕ) :
    ∃ F : ℬ[<, ℒₒᵣ].Prenex Γ (n + 1) Empty 3,
      ∀ (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 3 → W),
        W ⊧/e (((Rew.subst ![#2, #0] ▹ prenexSatDef Γ (n + 1)) ⋎
          (Rew.subst ![#2, #1] ▹ prenexSatDef Γ (n + 1))) 🡘 F.val) := by
  obtain ⟨G, hG⟩ := exists_prenex_eval_iff_prenexSatDef Γ n;
  use (discharger := skip)
    Bounding.Prenex.pairOr (G.rew (Rew.subst ![#2, #0])) (G.rew (Rew.subst ![#2, #1]));
  intro W _ _ e;
  have hG' (b : Fin 2 → W) (f : Empty → W) :
      Semiformula.Eval b f G.val ↔ Semiformula.Eval b f (prenexSatDef Γ (n + 1)) := by
    obtain rfl : f = Empty.elim := funext fun x ↦ x.elim;
    exact hG W b;
  simp only [LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_or,
    Semiformula.eval_rew, Bounding.Prenex.eval_pairOr, Bounding.Prenex.val_rew, hG',
    LogicalConnective.Prop.iff_eq, LogicalConnective.Prop.or_eq]

namespace Bootstrapping

open FirstOrder FFL.Entailment Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma quote_prenexSatDef_sigma_subst (n : ℕ) (a : Term V ℒₒᵣ) (p : V) :
    (⌜prenexSatDef .sigma (n + 1)⌝ : Semiformula V ℒₒᵣ 2).subst ![a, 𝕹 p] =
      ∃¹ (⌜prenexSatDef .pi n⌝ : Semiformula V ℒₒᵣ 2).subst
        ![pTerm (Semiterm.bvar 0) a.bShift, 𝕹 p] := by
  simp [prenexSatDef, pTerm, typed_quote_rew_subst, Semiformula.substs_substs, SemitermVec.q,
    Matrix.vecHead, Matrix.vecTail]

lemma quote_prenexSatDef_pi_subst (n : ℕ) (a : Term V ℒₒᵣ) (p : V) :
    (⌜prenexSatDef .pi (n + 1)⌝ : Semiformula V ℒₒᵣ 2).subst ![a, 𝕹 p] =
      ∀¹ (⌜prenexSatDef .sigma n⌝ : Semiformula V ℒₒᵣ 2).subst
        ![pTerm (Semiterm.bvar 0) a.bShift, 𝕹 p] := by
  simp [prenexSatDef, pTerm, typed_quote_rew_subst, Semiformula.substs_substs, SemitermVec.q,
    Matrix.vecHead, Matrix.vecTail]

lemma free_quote_prenexSatDef_subst (Γ : Polarity) (n : ℕ) (k p : V) :
    ((⌜prenexSatDef Γ n⌝ : Semiformula V ℒₒᵣ 2).subst
        ![pTerm (Semiterm.bvar 0) (assignment k).bShift, 𝕹 p]).free =
      (⌜prenexSatDef Γ n⌝ : Semiformula V ℒₒᵣ 2).subst ![assignment (k + 1), 𝕹 p] := by
  simp [Semiformula.free, Semiformula.shift_substs, Semiformula.substs_substs, assignment_succ,
    typed_quote_shift, ← Semiterm.bShift_shift_comm]

variable {T : ArithmeticTheory} [T.Δ₁]

lemma TProof.exs_imp_exs_of_free {φ ψ : Semiformula V ℒₒᵣ 1}
    (h : T.internalize V ⊢ φ.free 🡒 ψ.free) : T.internalize V ⊢ ∃¹ φ 🡒 ∃¹ ψ := by
  apply TProof.exs_imp_of_free;
  have h' := TProof.subst_imp_exs (T := T) ψ.shift (Semiterm.fvar 0);
  rw [Semiformula.shift_exs];
  have e : ψ.free = ψ.shift.subst ![Semiterm.fvar 0] := rfl;
  rw [← e] at h';
  cl_prover [h, h']

variable [𝗜𝚺₁ ⪯ T]

lemma tprovable_instFormula_qqToPrenex_iff (Γ : Polarity) (n : ℕ) {θ : V} (hθ : IsBounded θ)
    (k : V) (hk : (ℒₒᵣ).IsSemisentence (k + n) θ) :
    T.internalize V ⊢ instFormula k (qqToPrenex Γ n θ)
        (isSemiformula_qqToPrenex.mpr hk.isSemiformula) 🡘
      (⌜prenexSatDef Γ n⌝ : Semiformula V ℒₒᵣ 2).subst ![assignment k, 𝕹 θ] := by
  induction n generalizing Γ k with
  | zero =>
    have h := (tprovable_instFormula_iff (T := T) (by simpa using hk.isSemiformula)).mpr <|
      provable_iff_psat_of_isBounded (T := T) (k + θ) θ hθ k le_self_add le_rfl
        (by simpa using hk);
    simpa [prenexSatDef, psatF] using h
  | succ n ih =>
    have hk' : (ℒₒᵣ).IsSemisentence ((k + 1 : V) + (n : V)) θ := by
      simpa [add_assoc, add_comm (1 : V)] using hk;
    have hq : IsSemiformula ℒₒᵣ (k + 1) (qqToPrenex Γ.alt n θ) :=
      isSemiformula_qqToPrenex.mpr hk'.isSemiformula;
    have hqs : (ℒₒᵣ).IsSemisentence (k + 1) (qqToPrenex Γ.alt n θ) :=
      .of_shift_eq hq (by rw [shift_qqToPrenex hk'.isSemiformula.isUFormula, hk'.shift_eq]);
    let L : Semiformula V ℒₒᵣ 1 :=
      ⟨subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec k)) (qqToPrenex Γ.alt n θ),
        hq.subst (isSemitermVec_fvarVec k 0).qVec⟩;
    have hL : L.free = instFormula (k + 1) (qqToPrenex Γ.alt n θ) hq := by
      ext; simp [L, instFormula, free_subst_qVec_fvarVec hqs];
    have ih' := ih Γ.alt (k + 1) hk';
    rw [← hL, ← free_quote_prenexSatDef_subst] at ih';
    cases Γ
    · have e : ∀ h, instFormula k (qqToPrenex .sigma (n + 1) θ) h = ∃¹ L := by
        intro h; ext; simp [L, instFormula, hk'.isSemiformula.isUFormula];
      rw [e, quote_prenexSatDef_sigma_subst];
      have h₁ := TProof.exs_imp_exs_of_free (T := T) (K_left ih');
      have h₂ := TProof.exs_imp_exs_of_free (T := T) (K_right ih');
      cl_prover [h₁, h₂]
    · have e : ∀ h, instFormula k (qqToPrenex .pi (n + 1) θ) h = ∀¹ L := by
        intro h; ext; simp [L, instFormula, hk'.isSemiformula.isUFormula];
      rw [e, quote_prenexSatDef_pi_subst];
      have h₁ := TProof.all_imp_all_of_free (T := T) (K_left ih');
      have h₂ := TProof.all_imp_all_of_free (T := T) (K_right ih');
      cl_prover [h₁, h₂]

lemma tprovable_iff_prenexSatDef {Γ : Polarity} {n : ℕ} {φ : Formula V ℒₒᵣ} {θ : V}
    (hφs : φ.shift = φ) (hθ : φ.val = qqToPrenex Γ n θ) (hθb : IsBounded θ) :
    T.internalize V ⊢ φ 🡘 (⌜prenexSatDef Γ n⌝ : Semiformula V ℒₒᵣ 2).subst ![𝕹 0, 𝕹 θ] := by
  have hk : IsSemiformula ℒₒᵣ ((0 : V) + n) θ := by
    simpa [hθ] using φ.isSemiformula;
  have hsh : shift ℒₒᵣ θ = θ := by
    have := congrArg (·.val) hφs;
    simpa [hθ, shift_qqToPrenex hk.isUFormula] using this;
  have h := tprovable_instFormula_qqToPrenex_iff (T := T) Γ n hθb 0
    (.of_shift_eq hk hsh);
  have e : instFormula 0 (qqToPrenex Γ n θ) (isSemiformula_qqToPrenex.mpr hk) = φ := by
    have e₁ : instFormula 0 (qqToPrenex Γ n θ) (isSemiformula_qqToPrenex.mpr hk) =
        φ.subst (![] : SemitermVec V ℒₒᵣ 0 0) := by
      ext; simp [instFormula, hθ, -Semiformula.subst_nil_eq_self];
    rw [e₁, Semiformula.subst_nil_eq_self];
  rwa [e, assignment_zero] at h

/-- The disjunction of two internal prenex `Γ n` sentences is internally equivalent to an
internal prenex `Γ n` sentence. -/
theorem exists_isPrenexHierarchy_tprovable_or_iff {Γ : Polarity} {n : ℕ}
    {φ ψ : Formula V ℒₒᵣ} (hφs : φ.shift = φ) (hψs : ψ.shift = ψ)
    (hφ : IsPrenexHierarchy Γ n φ.val) (hψ : IsPrenexHierarchy Γ n ψ.val) :
    ∃ χ : Formula V ℒₒᵣ, χ.shift = χ ∧ IsPrenexHierarchy Γ n χ.val ∧
      T.internalize V ⊢ φ ⋎ ψ 🡘 χ := by
  cases n with
  | zero =>
    use (discharger := skip) φ ⋎ ψ;
    and_intros;
    · simp [hφs, hψs];
    · simpa [IsPrenexHierarchy] using IsBounded.or_iff.mpr ⟨hφ, hψ⟩;
    · cl_prover;
  | succ n =>
    obtain ⟨θ, hθ, hθb⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp hφ;
    obtain ⟨η, hη, hηb⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp hψ;
    obtain ⟨F, hF⟩ := exists_prenex_eval_iff_or_prenexSatDef Γ n;
    use (discharger := skip) (⌜F.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 θ, 𝕹 η, 𝕹 0];
    and_intros;
    · simp [Semiformula.shift_substs, typed_quote_shift];
    · have hF := (isPrenexHierarchy_quote_iff (V := V) F.val).mpr
        Bounding.Prenex.val_prenexHierarchy;
      simpa [Sentence.quote_eq] using IsPrenexHierarchy.subst
        (SemitermVec.isSemitermVec (![𝕹 θ, 𝕹 η, 𝕹 0] : SemitermVec V ℒₒᵣ 3 0))
        (Sentence.quote_isSemiformula F.val) hF;
    · have h₁ := tprovable_iff_prenexSatDef (T := T) hφs hθ hθb;
      have h₂ := tprovable_iff_prenexSatDef (T := T) hψs hη hηb;
      have h₃ : T.internalize V ⊢
          (⌜prenexSatDef Γ (n + 1)⌝ : Semiformula V ℒₒᵣ 2).subst ![𝕹 0, 𝕹 θ] ⋎
            (⌜prenexSatDef Γ (n + 1)⌝ : Semiformula V ℒₒᵣ 2).subst ![𝕹 0, 𝕹 η] 🡘
          (⌜F.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 θ, 𝕹 η, 𝕹 0] := by
        simpa [typed_quote_rew_subst, Semiformula.substs_substs, Matrix.vecHead,
          Matrix.vecTail] using
          tprovable_subst_of_models (T := T) (fun W _ _ e ↦ hF W e) ![𝕹 θ, 𝕹 η, 𝕹 0];
      cl_prover [h₁, h₂, h₃]

end Bootstrapping

end FFL.FirstOrder.Arithmetic

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section ProvabilityFormula
open FirstOrder Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : ArithmeticTheory} [T.Δ₁]

lemma isPrenexHierarchy_allBallOrBall {A B : Semiformula V ℒₒᵣ 1} (hA : IsBounded A.val)
    (hB : IsBounded B.val) : IsPrenexHierarchy 𝚷 1 (allBallOrBall A B).val := by
  have hw := SemitermVec.isSemitermVec (V := V) (L := ℒₒᵣ) (k := 1) (n := 2) ![Semiterm.bvar 0]
  have hsubst (C : Semiformula V ℒₒᵣ 1) (hC : IsBounded C.val) :
      IsBounded (C.subst ![Semiterm.bvar 0] : Semiformula V ℒₒᵣ 2).val := by
    rw [Semiformula.val_substs]; exact IsBounded.subst hw C.isSemiformula hC
  have ht := (Semiterm.bvar 0 + 𝕹 1 : Semiterm V ℒₒᵣ 1).isSemiterm.isUTerm
  change IsPrenexHierarchy 𝚷 (0 + 1) (qqQuant 𝚷 _)
  rw [IsPrenexHierarchy.quant_iff]
  simpa [IsPrenexHierarchy, qqBall] using
    And.intro (IsBounded.ball ht (hsubst A hA)) (IsBounded.ball ht (hsubst B hB))

@[simp]
lemma models_provabilityPred_iff (σ : ArithmeticSentence) :
    V↓[ℒₒᵣ] ⊧ provabilityPred T σ ↔ Provable T (⌜σ⌝ : V) := by
  simp [models_iff]

variable (T) in
noncomputable def provabilityFormula (x : V) : Formula V ℒₒᵣ :=
  (⌜(provable T).val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 x]

@[simp]
lemma typed_quote_provabilityPred (σ : ArithmeticSentence) :
    (⌜provabilityPred T σ⌝ : Formula V ℒₒᵣ) = provabilityFormula T ⌜σ⌝ := by
  simp [provabilityPred, typed_quote_rew_subst, provabilityFormula, Matrix.constant_eq_singleton]

lemma tprovable_provabilityFormula [𝗣𝗔⁻ ⪯ T] {x : V} (h : Provable T x) :
    T.internalize V ⊢ provabilityFormula T x := by
  simpa [provabilityFormula, Matrix.constant_eq_singleton] using
    bold_sigma_one_complete (V := V) T (φ := (provable T).val) (by simp) (w := ![x])
      (by simpa using h)

variable (T) in
private noncomputable def provableImpFormula : ArithmeticSemisentence 3 :=
  (impGraph ℒₒᵣ).val 🡒 (Rew.subst ![#0] ▹ (provable T).val) 🡒
    (Rew.subst ![#1] ▹ (provable T).val) 🡒 (Rew.subst ![#2] ▹ (provable T).val)

lemma tprovable_provabilityFormula_imp [𝗜𝚺₁ ⪯ T] (φ ψ : Formula V ℒₒᵣ) :
    T.internalize V ⊢
      provabilityFormula T (φ 🡒 ψ).val 🡒 provabilityFormula T φ.val 🡒
        provabilityFormula T ψ.val := by
  have h₁ := tprovable_subst_numeral_of_models (T := T) (φ := provableImpFormula T)
    (fun W _ _ e ↦ by
      unfold provableImpFormula;
      simpa using fun h ↦ h ▸ provable_of_provable_imp_of_provable)
    ![(φ 🡒 ψ).val, φ.val, ψ.val];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) (impGraph ℒₒᵣ)
    (w := ![(φ 🡒 ψ).val, φ.val, ψ.val]) (by simp);
  simp [provableImpFormula, typed_quote_rew_subst, Semiformula.substs_substs] at h₁;
  simpa [provabilityFormula, Matrix.constant_eq_singleton] using h₁ ⨀ h₂

private noncomputable def provableSubstNumeralFormula (ψ : ArithmeticSemisentence 1) :
    ArithmeticSemisentence 2 :=
  (Rew.subst ![#0] ▹ ψ) 🡒 ssnum.val/[#1, ⌜ψ⌝, #0] 🡒 (Rew.subst ![#1] ▹ (provable T).val)

lemma val_subst_numeral (φ : Semiformula V ℒₒᵣ 1) (z : V) :
    (φ.subst ![𝕹 z] : Formula V ℒₒᵣ).val = substNumeral φ.val z := by
  simp [substNumeral]

/-- A standard `𝚺ᴬ₁` formula with one parameter internally implies its own provability at
every numeral. -/
lemma tprovable_imp_provabilityFormula_subst [𝗜𝚺₁ ⪯ T] (ψ : 𝚺ᴬ₁.Semisentence 1) (z : V) :
    T.internalize V ⊢ (⌜ψ.val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 z] 🡒
      provabilityFormula T ((⌜ψ.val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 z] : Formula V ℒₒᵣ).val := by
  have h₁ := tprovable_subst_numeral_of_models (T := T)
    (φ := provableSubstNumeralFormula (T := T) ψ.val)
    (fun W _ _ e ↦ by
      have key : W ⊧/![e 0] ψ.val → Provable T (substNumeral (⌜ψ.val⌝ : W) (e 0)) := by
        intro hz
        simpa [substNumeral, Matrix.constant_eq_singleton, Sentence.quote_eq] using
          tprovable_iff_provable.mp <|
            bold_sigma_one_complete (V := W) T ψ.sigma_prop (w := ![e 0]) hz;
      simpa [provableSubstNumeralFormula] using fun hz (he : e 1 = _) ↦ he ▸ key hz)
    ![z, substNumeral ⌜ψ.val⌝ z];
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := T) ssnum
    (w := ![substNumeral ⌜ψ.val⌝ z, ⌜ψ.val⌝, z]) (by simp);
  have h₃ : T.internalize V ⊢ (⌜ψ.val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 z] 🡒
      (⌜ssnum.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 (substNumeral ⌜ψ.val⌝ z), 𝕹 ⌜ψ.val⌝, 𝕹 z] 🡒
      (⌜(provable T).val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 (substNumeral ⌜ψ.val⌝ z)] := by
    simpa [provableSubstNumeralFormula, typed_quote_rew_subst, Semiformula.substs_substs,
      Matrix.vecHead, Matrix.vecTail, Matrix.constant_eq_singleton] using h₁;
  have h₄ : T.internalize V ⊢ (⌜ψ.val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 z] 🡒
      (⌜(provable T).val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 (substNumeral ⌜ψ.val⌝ z)] := by
    cl_prover [h₂, h₃];
  simpa [provabilityFormula, val_subst_numeral, substNumeral, Sentence.quote_eq] using h₄

/-- Every internal prenex `𝚺ᴬ₁` sentence internally implies its own provability. -/
theorem tprovable_imp_provabilityFormula_of_sigma1 [𝗜𝚺₁ ⪯ T] (φ : Formula V ℒₒᵣ)
    (hφ : IsPrenexHierarchy 𝚺 1 φ.val) (hs : φ.shift = φ) :
    T.internalize V ⊢ φ 🡒 provabilityFormula T φ.val := by
  have h₁ := tprovable_iff_partialTrue (T := T) φ hφ hs;
  have h₂ := tprovable_imp_provabilityFormula_subst (T := T) (partialTrue 𝚺 1) φ.val;
  have h₃ := tprovable_provabilityFormula <| tprovable_iff_provable.mp <| Entailment.K_right h₁;
  have h₄ := tprovable_provabilityFormula_imp (T := T)
    ((⌜(partialTrue 𝚺 1).val⌝ : Semiformula V ℒₒᵣ 1).subst ![𝕹 φ.val]) φ;
  cl_prover [h₁, h₂, h₃, h₄]

end ProvabilityFormula

end FFL.FirstOrder.Arithmetic.Bootstrapping
