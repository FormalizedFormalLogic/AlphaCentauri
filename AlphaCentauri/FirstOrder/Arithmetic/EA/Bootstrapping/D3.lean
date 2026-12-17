module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.PeanoMinus
/-! # Formalized completeness for bounded formulas and provability along cuts in models of `𝗘𝗔` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic
namespace EA
namespace Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder Arithmetic Theory.ElementaryPresented UniformlyProvable

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] {k n : ℕ}

variable {T : ArithmeticTheory} [T.ElementaryPresented] [𝗣𝗔⁻ ⪯ T]

open LocallyDelta0Function in
private lemma atom_complete {Q : V → V → Prop} (χ : ArithmeticSemisentence 2)
    (hχ : UniformlyProvable T (fun v : Fin 2 → V ↦ Q (v 0) (v 1)) fun v ↦
      substNumerals ((⌜χ⌝ : ℕ) : V) ![v 0, v 1])
    (t₁ t₂ : ArithmeticSemiterm Empty n) :
    UniformlyProvable T (fun v ↦ Q (t₁.valb v) (t₂.valb v)) fun v ↦
      substNumerals ((⌜χ ⇜ ![t₁, t₂]⌝ : ℕ) : V) v := by
  -- `z₁ = t₁(x⃗) → z₂ = t₂(x⃗) → χ(z₁, z₂) → χ(t₁(x⃗), t₂(x⃗))`
  have hT : T ⊢ ∀¹* (Rew.subst (#0 :> fun i ↦ #i.succ.succ :
        Fin (n + 1) → ArithmeticSemiterm Empty (n + 2)) ▹
      (“#0 = !!(Rew.bShift t₁)” : ArithmeticSemisentence (n + 1)) 🡒
    Rew.subst (#1 :> fun i ↦ #i.succ.succ : Fin (n + 1) → ArithmeticSemiterm Empty (n + 2)) ▹
      (“#0 = !!(Rew.bShift t₂)” : ArithmeticSemisentence (n + 1)) 🡒
    Rew.subst (![#0, #1] : Fin 2 → ArithmeticSemiterm Empty (n + 2)) ▹ χ 🡒
    Rew.subst (fun i ↦ #i.succ.succ : Fin n → ArithmeticSemiterm Empty (n + 2)) ▹
      (χ ⇜ ![t₁, t₂])) :=
    provable_of_models_PeanoMinus fun M _ _ ↦ by
      simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
        Semiformula.eval_substs, LogicalConnective.Prop.arrow_eq]
      intro e h₁ h₂ h
      convert h using 2
      funext i
      match i with
      | 0 =>
        rw [eq_comm]
        simpa [Function.comp_def, Semiterm.val_bShift'] using h₁
      | 1 =>
        rw [eq_comm]
        simpa [Function.comp_def, Semiterm.val_bShift'] using h₂
  set a : (Fin n → V) → V := fun v ↦ t₁.valb v
  set b : (Fin n → V) → V := fun v ↦ t₂.valb v
  have ha : LocallyDelta0Function a := valb_locallyDelta0 t₁
  have hb : LocallyDelta0Function b := valb_locallyDelta0 t₂
  set f : Fin (n + 2) → (Fin n → V) → V := Fin.cons a (Fin.cons b fun i v ↦ v i)
  have hf : ∀ i, LocallyDelta0Function (f i) := Fin.cases ha (Fin.cases hb var)
  have h₁ := ((term_complete (T := T) t₁).mono fun _ _ ↦ trivial).to_rew_subst
    (P := fun v ↦ Q (a v) (b v)) (f := f)
    (u := #0 :> fun i ↦ #i.succ.succ) fun v _ i ↦ by
      cases i using Fin.cases with
      | zero => exact IsNumeralInstance.bvar_of_eq _ 0 rfl
      | succ i => exact IsNumeralInstance.bvar_of_eq _ i.succ.succ rfl
  have h₂ := ((term_complete (T := T) t₂).mono fun _ _ ↦ trivial).to_rew_subst
    (P := fun v ↦ Q (a v) (b v)) (f := f)
    (u := #1 :> fun i ↦ #i.succ.succ) fun v _ i ↦ by
      cases i using Fin.cases with
      | zero => exact IsNumeralInstance.bvar_of_eq _ 1 rfl
      | succ i => exact IsNumeralInstance.bvar_of_eq _ i.succ.succ rfl
  have h₃ := (hχ.comp (f := ![a, b]) fun i ↦ by
    match i with
    | 0 => exact ha
    | 1 => exact hb).to_rew_subst (f := f) (u := ![#0, #1]) fun v _ i ↦ by
      match i with
      | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 rfl
      | 1 => exact IsNumeralInstance.bvar_of_eq _ 1 rfl
  apply (modusPonens_substNumerals hf (of_provable_imp₂ hT hf h₁ h₂) h₃).rew_subst
  intro v _ i
  exact IsNumeralInstance.bvar_of_eq _ i.succ.succ rfl

open LocallyDelta0Function in
private lemma ball_complete (t : ArithmeticSemiterm Empty n) (φ : ArithmeticSemisentence (n + 1))
    (ih : UniformlyProvable T (fun w : Fin (n + 1) → V ↦ φ.Evalb w) fun w ↦
      substNumerals ((⌜φ⌝ : ℕ) : V) w) :
    UniformlyProvable T (fun v : Fin n → V ↦ (∀¹[“#0 < !!(Rew.bShift t)”] φ).Evalb v) fun v ↦
      substNumerals ((⌜∀¹[“#0 < !!(Rew.bShift t)”] φ⌝ : ℕ) : V) v := by
  set ψ : ArithmeticSemisentence (n + 1) :=
    ∀¹[“#0 < #1”] (Rew.subst (#0 :> fun i ↦ #i.succ.succ) ▹ φ)
  have hA : LocallyDelta0Function fun w : Fin (n + 1) → V ↦ substNumerals ((⌜ψ⌝ : ℕ) : V) w :=
    substNumerals_locallyDelta0 (f := fun i w ↦ w i) _ var
  -- `∀ x < 0, φ(x, p⃗)`
  have h₀ : UniformlyProvable T (fun _ ↦ True) fun p : Fin n → V ↦
      substNumerals ((⌜ψ⌝ : ℕ) : V) (0 :> p) := by
    have : T ⊢ ∀¹* (Rew.subst (↑(0 : ℕ) :> fun i ↦ #i :
        Fin (n + 1) → ArithmeticSemiterm Empty n) ▹ ψ) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by
        simp only [models_iff, Semiformula.eval_allClosure, Semiformula.eval_substs]
        simp [ψ, Function.comp_def, Matrix.empty_eq]
    apply of_provable_rew_subst this (f := fun i p ↦ p i) var
    intro p _ i
    cases i using Fin.cases with
    | zero => exact IsNumeralInstance.numeral _ 0 (by simp)
    | succ i => exact IsNumeralInstance.bvar_of_eq _ i (by simp)
  -- `φ(0, p⃗) → ∀ x < 1, φ(x, p⃗)`
  have h₁ : UniformlyProvable T (fun p ↦ φ.Evalb (0 :> p)) fun p : Fin n → V ↦
      substNumerals ((⌜ψ⌝ : ℕ) : V) (1 :> p) := by
    have : T ⊢ ∀¹* (Rew.subst (↑(0 : ℕ) :> fun i ↦ #i :
          Fin (n + 1) → ArithmeticSemiterm Empty n) ▹ φ 🡒
        Rew.subst (↑(1 : ℕ) :> fun i ↦ #i : Fin (n + 1) → ArithmeticSemiterm Empty n) ▹ ψ) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by
        simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
          Semiformula.eval_substs, LogicalConnective.Prop.arrow_eq]
        simp only [ψ]
        simp only [Nat.succ_eq_add_one, Function.comp_def, Semiformula.eval_ball,
          Semiformula.eval_operator, Tarski.Structure.lt_iff_lt, Fin.isValue, Matrix.cons_val_zero,
          Semiterm.val_bvar, Matrix.cons_val_one, Fin.Fin1.eq_one, Matrix.cons_val_fin_one,
          Semiterm.val_operator, Matrix.empty_eq, Tarski.Structure.numeral_eq_numeral,
          ORingStructure.one_eq_one, iff_le_one_eq_zero, Semiformula.eval_substs, forall_eq]
        intro e h
        convert h using 2
        funext i
        cases i using Fin.cases <;> simp [Matrix.empty_eq]
    have h0 := (ih.comp (f := fun i p ↦ (0 :> p) i) (Fin.cases (const 0) var)).to_rew_subst
      (f := fun i p ↦ p i) (u := ↑(0 : ℕ) :> fun i ↦ #i) fun p _ i ↦ by
        cases i using Fin.cases with
        | zero => exact IsNumeralInstance.numeral _ 0 (by simp)
        | succ i => exact IsNumeralInstance.bvar_of_eq _ i (by simp)
    apply (of_provable_imp this var h0).rew_subst
    intro p _ i
    cases i using Fin.cases with
    | zero => exact IsNumeralInstance.numeral _ 1 (by simp)
    | succ i => exact IsNumeralInstance.bvar_of_eq _ i (by simp)
  -- `φ(y, p⃗) → (∀ x < y, φ(x, p⃗)) → ∀ x < y + 1, φ(x, p⃗)`
  have hs : UniformlyProvable T (fun w ↦ 0 < w 0 ∧ φ.Evalb w) fun w ↦
      imp ℒₒᵣ (substNumerals ((⌜ψ⌝ : ℕ) : V) w)
        (substNumerals ((⌜ψ⌝ : ℕ) : V) ((w 0 + 1) :> (w ·.succ))) := by
    have : T ⊢ ∀¹* (φ 🡒 ψ 🡒 Rew.subst (‘#0 + 1’ :> fun i ↦ #i.succ :
        Fin (n + 1) → ArithmeticSemiterm Empty (n + 1)) ▹ ψ) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by
        simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
          Semiformula.eval_substs, LogicalConnective.Prop.arrow_eq]
        simp only [ψ]
        simp only [Nat.succ_eq_add_one, Semiformula.eval_ball, Semiformula.eval_operator,
          Matrix.comp₂, Nat.reduceAdd, Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one,
          Tarski.Structure.lt_iff_lt, Fin.isValue, Fin.Fin1.eq_one, Matrix.cons_val_fin_one,
          Semiformula.eval_substs, Function.comp_apply, Semiterm.val_operator, Matrix.empty_eq,
          Tarski.Structure.numeral_eq_numeral, ORingStructure.one_eq_one, Tarski.Structure.Add.add,
          Arithmetic.lt_succ_iff_le]
        intro e hφ h x hx
        rcases hx.lt_or_eq with hx | rfl
        · convert h x hx using 2
          funext i
          cases i using Fin.cases <;> simp
        · convert hφ using 2
          funext i
          cases i using Fin.cases <;> simp
    apply (of_provable_imp this (f := fun i w ↦ w i) var (ih.mono fun _ h ↦ h.2)).congr
    intro w hw
    rw [substNumerals_natCast_quote_imply, substNumerals_natCast_quote_rew_subst w _ _
      (g := (w 0 + 1) :> (w ·.succ))]
    intro i
    cases i using Fin.cases with
    | zero => exact IsNumeralInstance.bvar_add_one w 0 hw.1
    | succ i => exact IsNumeralInstance.bvar w i.succ
  have hchain := chain_of_pos hA (fun _ ↦ isFormula_substNumerals_natCast_quote ψ _) h₀ h₁ hs
  -- `z = t(x⃗) → (∀ x < z, φ(x, x⃗)) → ∀ x < t(x⃗), φ(x, x⃗)`
  have : T ⊢ ∀¹* (“#0 = !!(Rew.bShift t)” 🡒 ψ 🡒
      Rew.subst (fun i ↦ #i.succ : Fin n → ArithmeticSemiterm Empty (n + 1)) ▹
        (∀¹[“#0 < !!(Rew.bShift t)”] φ)) :=
    provable_of_models_PeanoMinus fun M _ _ ↦ by
      simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
        Semiformula.eval_substs, LogicalConnective.Prop.arrow_eq]
      simp only [ψ]
      simp only [Semiformula.eval_operator, Function.comp_def, Tarski.Structure.eq_iff_eq,
        Fin.isValue, Matrix.cons_val_zero, Semiterm.val_bvar, Matrix.cons_val_one, Fin.Fin1.eq_one,
        Matrix.cons_val_fin_one, Semiterm.val_bShift', Nat.succ_eq_add_one, Semiformula.eval_ball,
        Tarski.Structure.lt_iff_lt, Semiformula.eval_substs, Matrix.cons_val_succ]
      intro e he h x hx
      convert h x (by rwa [he]) using 2
      funext i
      cases i using Fin.cases <;> simp
  have hf : ∀ i, LocallyDelta0Function fun v : Fin n → V ↦ (t.valb v :> v) i :=
    Fin.cases (valb_locallyDelta0 t) var
  apply (of_provable_imp₂ this hf ((term_complete t).mono fun _ _ ↦ trivial)
    (hchain.comp hf)).rew_subst (g := fun i v ↦ v i) (fun v _ i ↦ IsNumeralInstance.bvar _ i.succ)
    |>.mono
  intro v h y hy
  simpa using Semiformula.eval_ball.mp h y (by simpa using hy)

open LocallyDelta0Function in
private lemma bex_complete (t : ArithmeticSemiterm Empty n) (φ : ArithmeticSemisentence (n + 1))
    (ih : UniformlyProvable T (fun w : Fin (n + 1) → V ↦ φ.Evalb w) fun w ↦
      substNumerals ((⌜φ⌝ : ℕ) : V) w) :
    UniformlyProvable T (fun v : Fin n → V ↦ (∃¹[“#0 < !!(Rew.bShift t)”] φ).Evalb v) fun v ↦
      substNumerals ((⌜∃¹[“#0 < !!(Rew.bShift t)”] φ⌝ : ℕ) : V) v := by
  -- `z = t(x⃗) → x < z → φ(x, x⃗) → ∃ x < t(x⃗), φ(x, x⃗)`
  have : T ⊢ ∀¹* (Rew.subst (#0 :> fun i ↦ #i.succ.succ :
        Fin (n + 1) → ArithmeticSemiterm Empty (n + 2)) ▹
      (“#0 = !!(Rew.bShift t)” : ArithmeticSemisentence (n + 1)) 🡒
    Rew.subst (![#1, #0] : Fin 2 → ArithmeticSemiterm Empty (n + 2)) ▹
      (“x y. x < y” : ArithmeticSemisentence 2) 🡒
    Rew.subst (fun i ↦ #i.succ : Fin (n + 1) → ArithmeticSemiterm Empty (n + 2)) ▹ φ 🡒
    Rew.subst (fun i ↦ #i.succ.succ : Fin n → ArithmeticSemiterm Empty (n + 2)) ▹
      (∃¹[“#0 < !!(Rew.bShift t)”] φ)) :=
    provable_of_models_PeanoMinus fun M _ _ ↦ by
      simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
        Semiformula.eval_substs, LogicalConnective.Prop.arrow_eq]
      simp only [Nat.succ_eq_add_one, Function.comp_def, Semiformula.eval_operator,
        Tarski.Structure.eq_iff_eq, Fin.isValue, Matrix.cons_val_zero, Semiterm.val_bvar,
        Matrix.cons_val_one, Fin.Fin1.eq_one, Matrix.cons_val_fin_one, Semiterm.val_bShift',
        Matrix.cons_val_succ, Nat.reduceAdd, Tarski.Structure.lt_iff_lt, Semiformula.eval_bexs,
        LogicalConnective.Prop.and_eq]
      intro e h₀ h₁ h₂
      use e 1, h₀ ▸ h₁
      convert h₂ using 2
      funext i
      cases i using Fin.cases <;> simp
  have hb : LocallyDelta0Function fun w : Fin (n + 1) → V ↦ t.valb (w ·.succ) :=
    (valb_locallyDelta0 t).comp fun j ↦ var j.succ
  set f : Fin (n + 2) → (Fin (n + 1) → V) → V := fun i w ↦ (t.valb (w ·.succ) :> w) i
  have hf : ∀ i, LocallyDelta0Function (f i) := Fin.cases hb var
  have h₁ := (((term_complete (T := T) t).comp (f := fun j w ↦ w j.succ) fun j ↦ var j.succ).mono
    (P' := fun w ↦ w 0 < t.valb (w ·.succ) ∧ φ.Evalb w) fun _ _ ↦ trivial).to_rew_subst (f := f)
    (u := #0 :> fun i ↦ #i.succ.succ) fun w _ i ↦ by
      cases i using Fin.cases with
      | zero => exact IsNumeralInstance.bvar_of_eq _ 0 rfl
      | succ i => exact IsNumeralInstance.bvar_of_eq _ i.succ.succ rfl
  have h₂ := ((numeral_lt (T := T)).comp (f := ![fun w ↦ w 0, fun w ↦ t.valb (w ·.succ)]) fun i ↦ by
    match i with
    | 0 => exact var 0
    | 1 => exact hb).mono (P' := fun w ↦ w 0 < t.valb (w ·.succ) ∧ φ.Evalb w) (fun _ h ↦ h.1)
    |>.to_rew_subst (f := f) (u := ![#1, #0]) fun w _ i ↦ by
      match i with
      | 0 => exact IsNumeralInstance.bvar_of_eq _ 1 rfl
      | 1 => exact IsNumeralInstance.bvar_of_eq _ 0 rfl
  have h₃ := (ih.mono (P' := fun w ↦ w 0 < t.valb (w ·.succ) ∧ φ.Evalb w) fun _ h ↦ h.2)
    |>.to_rew_subst (f := f) (u := fun i ↦ #i.succ) fun w _ i ↦
      IsNumeralInstance.bvar_of_eq _ i.succ rfl
  have hw := (modusPonens_substNumerals hf (of_provable_imp₂ this hf h₁ h₂) h₃).rew_subst
    (g := fun i w ↦ w i.succ) fun w _ i ↦ IsNumeralInstance.bvar_of_eq _ i.succ.succ rfl
  apply (exists_le (A := fun v ↦ substNumerals ((⌜∃¹[“#0 < !!(Rew.bShift t)”] φ⌝ : ℕ) : V) v)
    (valb_locallyDelta0 t) hw).mono
  intro v h
  obtain ⟨x, hx, hφ⟩ : ∃ x < t.valb v, φ.Evalb (x :> v) := by simpa using h
  exact ⟨x, hx.le, by simpa using hx, by simpa using hφ⟩

open LocallyDelta0Function in
/-- The instance of a bounded `θ` by the numerals of `v` is uniformly provable where `θ` holds
at `v`. -/
theorem bounded_complete (θ : ℬ[<, ℒₒᵣ].Semisentence k) :
    UniformlyProvable T (fun v ↦ θ.val.Evalb v) fun v ↦ substNumerals ((⌜θ.val⌝ : ℕ) : V) v := by
  apply Bounding.Closure.arithmetic_induction (P := fun n (φ : ArithmeticSemisentence n) ↦
    UniformlyProvable T (fun v : Fin n → V ↦ φ.Evalb v) fun v ↦ substNumerals ((⌜φ⌝ : ℕ) : V) v)
    _ _ _ _ _ _ _ _ _ _ k θ.val θ.bounded
  · intro n
    have : T ⊢ ∀¹* (⊤ : ArithmeticSemisentence n) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by simp [models_iff]
    exact substNumerals_of_provable (f := fun i v ↦ v i) _ this var
  · intro n X
    use 0
    intro v _ h
    simp at h
  · intro n t₁ t₂
    have hχ : UniformlyProvable T (fun v : Fin 2 → V ↦ v 0 = v 1) fun v ↦
        substNumerals ((⌜(“x y. x = y” : ArithmeticSemisentence 2)⌝ : ℕ) : V) ![v 0, v 1] :=
      ((numeral_eq (T := T)).comp (f := ![fun v ↦ v 0]) fun i ↦ by
        match i with
        | 0 => exact var 0).mono (fun _ _ ↦ trivial) |>.congr fun v h ↦ by
          rw [← h]
          rfl
    apply ((atom_complete _ hχ t₁ t₂).mono fun v h ↦ by simpa using h).congr
    intro v _
    congr 3
    simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two,
      Semiformula.Operator.Eq.sentence_eq]
  · intro n t₁ t₂
    apply ((atom_complete _ (numeral_ne (T := T)) t₁ t₂).mono fun v h ↦ by simpa using h).congr
    intro v _
    congr 3
    simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two,
      Semiformula.Operator.Eq.sentence_eq]
  · intro n t₁ t₂
    apply ((atom_complete _ (numeral_lt (T := T)) t₁ t₂).mono fun v h ↦ by simpa using h).congr
    intro v _
    congr 3
    simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two,
      Semiformula.Operator.LT.sentence_eq]
  · intro n t₁ t₂
    apply ((atom_complete (Q := fun a b ↦ b ≤ a) _ (numeral_nlt (T := T)) t₁ t₂).mono
      fun v h ↦ by simpa using h).congr
    intro v _
    congr 3
    simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two,
      Semiformula.Operator.LT.sentence_eq]
  · intro n φ ψ _ _ hφ hψ
    have : T ⊢ ∀¹* (φ 🡒 ψ 🡒 φ ⋏ ψ) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by simp +contextual [models_iff]
    exact of_provable_imp₂ this (f := fun i v ↦ v i) var (hφ.mono fun _ h ↦ h.1)
      (hψ.mono fun _ h ↦ h.2)
  · intro n φ ψ _ _ hφ hψ
    apply cases fun v ↦ φ.Evalb v
    · have : T ⊢ ∀¹* (φ 🡒 φ ⋎ ψ) :=
        provable_of_models_PeanoMinus fun M _ _ ↦ by simp +contextual [models_iff]
      exact of_provable_imp this (f := fun i v ↦ v i) var (hφ.mono fun _ h ↦ h.2)
    · have : T ⊢ ∀¹* (ψ 🡒 φ ⋎ ψ) :=
        provable_of_models_PeanoMinus fun M _ _ ↦ by simp +contextual [models_iff]
      exact of_provable_imp this (f := fun i v ↦ v i) var
        (hψ.mono fun _ h ↦ by simpa [h.2] using h.1)
  · intro n t φ _ ih
    exact ball_complete t φ ih
  · intro n t φ _ ih
    exact bex_complete t φ ih

private lemma substs1_eq_self {t β : V} (ht : IsSemiterm ℒₒᵣ 0 t) (hβ : IsFormula ℒₒᵣ β) :
    substs1 ℒₒᵣ t β = β := by
  have e : subst ℒₒᵣ 0 β = β := subst_eq_self (by simpa using hβ) (by simp) (by simp)
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[t] : V) := by simp [ht]
  have hv : IsSemitermVec ℒₒᵣ 0 1 (0 : V) := by simp
  calc substs1 ℒₒᵣ t β = subst ℒₒᵣ ?[t] (subst ℒₒᵣ 0 β) := by rw [e]; rfl
    _ = β := by rw [substs_substs (by simpa using hβ) hw hv, termSubstVec_nil, e]

private lemma substs1_numeral_imp_substs1_succ {j y : V} (hj : IsSemiformula ℒₒᵣ 1 j)
    (hy : 0 < y) :
    substs1 ℒₒᵣ (numeral y) (imp ℒₒᵣ j (substs1 ℒₒᵣ (^#0 ^+ 𝟏 : V) j)) =
      imp ℒₒᵣ (substs1 ℒₒᵣ (numeral y) j) (substs1 ℒₒᵣ (numeral (y + 1)) j) := by
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral y] : V) := by simp [numeral_semiterm]
  have ht : IsSemiterm ℒₒᵣ 1 (^#0 ^+ 𝟏 : V) := by simp [qqAdd, qqOne_eq_qqFunc]
  have hv : IsSemitermVec ℒₒᵣ 1 1 (?[(^#0 ^+ 𝟏 : V)] : V) := by simp [ht]
  have h₁ : termSubst ℒₒᵣ (?[numeral y] : V) 𝟏 = 𝟏 := by simpa using numeral_substs hw 1
  rw [substs1, subst_imp hj (hj.substs1 ht) hw, substs1, substs1, substs_substs hj hw hv,
    termSubstVec_cons₁ ht.isUTerm, termSubst_qqAdd (by simp) (by simpa using numeral_uterm (1 : V)),
    h₁, numeral_succ_pos hy]
  simp [substs1]

/-- If `T` proves that the formula `j` with one free variable holds at `0` and `1` and is closed
under successor, and that `j` and the instance of `θ` by `p⃗` together imply the sentence `β`, then
`β` is internally provable in `T` whenever `θ` holds at `(x, p⃗)`. -/
theorem provable_of_cut (θ : ℬ[<, ℒₒᵣ].Semisentence (k + 1)) (p : Fin k → V) {j β x : V}
    (hj : IsSemiformula ℒₒᵣ 1 j) (hβ : IsFormula ℒₒᵣ β)
    (h₀ : Provable T (substs1 ℒₒᵣ (𝟎 : V) j)) (h₁ : Provable T (substs1 ℒₒᵣ (𝟏 : V) j))
    (hs : Provable T (^∀ imp ℒₒᵣ j (substs1 ℒₒᵣ (^#0 ^+ 𝟏 : V) j)))
    (hθβ : Provable T (^∀ imp ℒₒᵣ j (imp ℒₒᵣ
      (subst ℒₒᵣ (qVec ℒₒᵣ (matrixToVec fun i ↦ numeral (p i))) ((⌜θ.val⌝ : ℕ) : V)) β)))
    (hθ : θ.val.Evalb (x :> p)) : Provable T β := by
  set A : V → V := fun y ↦ substs1 ℒₒᵣ (numeral y) j
  have hAf (y : V) : IsFormula ℒₒᵣ (A y) := hj.substs1 (numeral_semiterm 0 y)
  -- `j` holds provably at the numeral of `x`.
  have hjx : Provable T (A x) := by
    rcases zero_or_succ x with (rfl | ⟨y, rfl⟩)
    · simpa [A, numeral_zero] using h₀
    obtain ⟨e, he⟩ := hs
    obtain ⟨d, hd⟩ := h₁
    have ht : IsSemiterm ℒₒᵣ 1 (^#0 ^+ 𝟏 : V) := by simp [qqAdd, qqOne_eq_qqFunc]
    apply provable_succ_of_derivationOf_all (A := A)
      ((substs1_locallyDelta0 (L := ℒₒᵣ)).comp₂ (numeral_locallyDelta0.comp₁ (.var 0)) (.const j))
      (by simp [hj, hj.substs1 ht]) hAf he (by simpa [A, numeral_one, Proof] using hd)
    intro y hy
    exact substs1_numeral_imp_substs1_succ hj hy
  -- The instance of `θ` at `(x, p⃗)` is provable.
  have hθx := (bounded_complete (T := T) θ).provable hθ
  have hθ' := isFormula_substNumerals_natCast_quote (V := V) θ.val (x :> p)
  -- Specialize `∀ y, j(y) → θ(y, p⃗) → β` at the numeral of `x`.
  obtain ⟨d, hd⟩ := hθβ
  obtain ⟨d₁, hd₁⟩ := hjx
  obtain ⟨d₂, hd₂⟩ := hθx
  have hq := isSemiformula_subst_qVec_numerals (V := V) θ.val p
  have hβ₁ : IsSemiformula ℒₒᵣ 1 β := hβ.weaken (by simp)
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral x] : V) := by simp [numeral_semiterm]
  have hspec := derivationOf_specializeCode (by simp [hj, hq, hβ₁]) (numeral_semiterm 0 x) hd
  rw [substs1, subst_imp hj (by simp [hq, hβ₁]) hw, subst_imp hq hβ₁ hw, ← substs1, ← substs1,
    ← substs1, substs1_subst_qVec_numerals, substs1_eq_self (numeral_semiterm 0 x) hβ] at hspec
  exact ⟨_, derivationOf_modusPonensCode hθ' hβ
    (derivationOf_modusPonensCode (hAf x) (by simp [hθ', hβ]) hspec hd₁) hd₂⟩

/-- The instance by the numerals of `v` of `∃ y, φ(y, x⃗)` with `φ` bounded is internally provable
where it holds at `v`. -/
theorem sigma1_complete (φ : ℬ[<, ℒₒᵣ].Semisentence (k + 1)) (v : Fin k → V)
    (h : ∃ w, φ.val.Evalb (w :> v)) :
    Provable T (substNumerals ((⌜(∃¹ φ.val : ArithmeticSemisentence k)⌝ : ℕ) : V) v) := by
  obtain ⟨w, hw⟩ := h
  have hT : T ⊢ ∀¹* (φ.val 🡒 Rew.subst (fun i ↦ #i.succ) ▹ (∃¹ φ.val)) :=
    provable_of_models_PeanoMinus fun M _ _ ↦ by
      simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
        Semiformula.eval_substs, LogicalConnective.Prop.arrow_eq]
      intro e h
      apply Semiformula.eval_ex.mpr
      use e 0
      convert h
      funext i
      cases i using Fin.cases <;> simp
  have := provable_substNumerals_of_provable_imp hT ((bounded_complete (T := T) φ).provable hw)
  rwa [substNumerals_natCast_quote_rew_subst (w :> v) (∃¹ φ.val) _ (g := v)
    fun i ↦ IsNumeralInstance.bvar_of_eq _ i.succ rfl] at this

lemma sigma1_complete_of_prenexHierarchy {φ : ArithmeticSemisentence k}
    (hφ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 φ) {v : Fin k → V} (h : φ.Evalb v) :
    Provable T (substNumerals ((⌜φ⌝ : ℕ) : V) v) := by
  obtain ⟨ψ, hψ, rfl⟩ := Bounding.PrenexHierarchy.sigma_succ_iff.mp hφ
  exact sigma1_complete ⟨ψ, Bounding.PrenexHierarchy.zero_iff_bounded.mp hψ⟩ v (by simpa using h)

end Bootstrapping
end EA
end FFL.FirstOrder.Arithmetic
