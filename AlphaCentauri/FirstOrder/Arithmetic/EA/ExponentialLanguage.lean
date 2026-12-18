module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.LocallyDelta0
public import AlphaCentauri.Syntax.Predicate.Language
public import Mathlib.Data.Fintype.Order

/-!
# Elementary arithmetic in `ℒₑₓₚ`

Bounded formulas of `ℒₑₓₚ`, read in a model of `𝗘𝗔` with `exp` as `x ↦ 2 ^ x`, are `𝚫ᴬ₁` and
locally `𝚺ᴬ₀`, and `𝗘𝗔(exp)` is conservative over `𝗘𝗔`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Language Semiterm Semiformula Bounding

def expZeroAxiom : Sentence ℒₑₓₚ := “!!(func ORingExp.Func.exp ![‘0’]) = 1”

def expSuccAxiom : Sentence ℒₑₓₚ :=
  “∀ x, !!(func ORingExp.Func.exp ![‘#0 + 1’]) =
    !!(func ORingExp.Func.exp ![#0]) + !!(func ORingExp.Func.exp ![#0])”

/-- `𝗣𝗔⁻` in `ℒₑₓₚ`, with the equality axioms of `ℒₑₓₚ` and the recursion equations of `exp`. -/
abbrev PeanoMinusExp : Theory ℒₑₓₚ :=
  𝗘𝗤 ℒₑₓₚ ∪ 𝗣𝗔⁻.lMap Hom.oRingExp ∪ {expZeroAxiom, expSuccAxiom}

@[inherit_doc]
notation "𝗣𝗔⁻(exp)" => PeanoMinusExp

/-- Elementary arithmetic in `ℒₑₓₚ`: `𝗣𝗔⁻(exp)` with induction for bounded formulas of `ℒₑₓₚ`.
- [AB05, §3.1] -/
abbrev ElementaryArithmeticExp : Theory ℒₑₓₚ :=
  𝗣𝗔⁻(exp) ∪ InductionScheme ℒₑₓₚ (ℬ[<, ℒₑₓₚ].PrenexHierarchy 𝚺 0)

@[inherit_doc]
notation "𝗘𝗔(exp)" => ElementaryArithmeticExp

instance : 𝗘𝗤 ℒₑₓₚ ⪯ 𝗘𝗔(exp) :=
  Entailment.WeakerThan.ofSubset fun _ h ↦ Or.inl (Or.inl (Or.inl h))

namespace EA

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] {n k : ℕ} {ξ : Type*} {b y : V}
  {e : Fin n → V}

/-- In `ℕ`, the exponential of `𝗘𝗔` is `x ↦ 2 ^ x`. -/
lemma exp_nat_eq_two_pow (a : ℕ) : Exp.exp a = 2 ^ a := by
  induction a with
  | zero => exact exp_zero
  | succ a ih => rw [exp_succ, ih, pow_succ']; rfl

lemma lMap_oRingExp_lt (t u : Semiterm ℒₒᵣ ξ n) :
    lMap Hom.oRingExp (Semiformula.Operator.LT.lt.operator ![t, u]) =
      Semiformula.Operator.LT.lt.operator ![t.lMap Hom.oRingExp, u.lMap Hom.oRingExp] := by
  rw [Semiformula.Operator.lt_def, Semiformula.Operator.lt_def, lMap_rel]
  congr
  funext i
  cases i using Fin.cases <;> simp

lemma closure_lMap_oRingExp {φ : Semiformula ℒₒᵣ ξ n} (h : ℬ[<, ℒₒᵣ].Closure φ) :
    ℬ[<, ℒₑₓₚ].Closure (lMap Hom.oRingExp φ) := by
  induction h with
  | verum => simp
  | falsum => simp
  | rel => simp [lMap_rel]
  | nrel => simp [lMap_nrel]
  | and _ _ ihφ ihψ => simpa using ihφ.and ihψ
  | or _ _ ihφ ihψ => simpa using ihφ.or ihψ
  | @ball _ _ _ t hR ht _ ih =>
    rcases hR
    rw [lMap_ball, lMap_oRingExp_lt]
    exact Closure.ball rfl ((lMap_positive Hom.oRingExp t).mpr ht) ih
  | @bexs _ _ _ t hR ht _ ih =>
    rcases hR
    rw [lMap_bexs, lMap_oRingExp_lt]
    exact Closure.bexs rfl ((lMap_positive Hom.oRingExp t).mpr ht) ih

/-- The term `exp (exp (⋯ (exp t)))` with `m` occurrences of `exp`. -/
def expIterate (m : ℕ) (t : Semiterm ℒₑₓₚ ξ n) : Semiterm ℒₑₓₚ ξ n :=
  (fun u ↦ func ORingExp.Func.exp ![u])^[m] t

@[simp]
lemma val_expIterate {ε : ξ → V} (m : ℕ) (t : Semiterm ℒₑₓₚ ξ n) :
    (expIterate m t).val e ε = Exp.exp^[m] (t.val e ε) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [expIterate, Function.iterate_succ_apply', ← ih]

/-! ### Bounding -/

private lemma lt_mem_lt : (Semiformula.Operator.LT.lt : Semiformula.Operator ℒₒᵣ 2) ∈ ℬ[<, ℒₒᵣ] :=
  rfl

@[simp]
private lemma closure_lt (t u : Semiterm ℒₒᵣ ξ n) :
    ℬ[<, ℒₒᵣ].Closure (Semiformula.Operator.LT.lt.operator ![t, u]) := by
  simp [Semiformula.Operator.lt_def]

@[simp]
private lemma closure_eq (t u : Semiterm ℒₒᵣ ξ n) :
    ℬ[<, ℒₒᵣ].Closure (Semiformula.Operator.Eq.eq.operator ![t, u]) := by
  simp [Semiformula.Operator.eq_def]

/-- `expGraph t` says that `#0` is the value of `t` at the other variables, and that the value of
every subterm of `t` is below the free variable `&0`. -/
def expGraph : Semiterm ℒₑₓₚ Empty n → Semiformula ℒₒᵣ ℕ (n + 1)
  | #i => Operator.Eq.eq.operator ![#0, #i.succ]
  | &x => x.elim
  | .func .zero _ => Operator.Eq.eq.operator ![#0, ‘0’]
  | .func .one _ => Operator.Eq.eq.operator ![#0, ‘1’]
  | .func .add v => ∃¹[“#0 < &0”] ∃¹[“#0 < &0”]
      ((expGraph (v 0) ⇜ (#1 :> fun i ↦ #i.succ.succ.succ)) ⋏
        (expGraph (v 1) ⇜ (#0 :> fun i ↦ #i.succ.succ.succ)) ⋏ “#2 = #1 + #0”)
  | .func .mul v => ∃¹[“#0 < &0”] ∃¹[“#0 < &0”]
      ((expGraph (v 0) ⇜ (#1 :> fun i ↦ #i.succ.succ.succ)) ⋏
        (expGraph (v 1) ⇜ (#0 :> fun i ↦ #i.succ.succ.succ)) ⋏ “#2 = #1 * #0”)
  | .func .exp v => ∃¹[“#0 < &0”]
      ((expGraph (v 0) ⇜ (#0 :> fun i ↦ #i.succ.succ)) ⋏ (Rew.embSubsts ![#1, #0] ▹ expDef.val))

/-- `atomBound t u ρ` says that the values of `t` and `u` are below the free variable `&0` and
satisfy `ρ`. -/
def atomBound (t u : Semiterm ℒₑₓₚ Empty n) (ρ : Semiformula ℒₒᵣ ℕ 2) : Semiformula ℒₒᵣ ℕ n :=
  ∃¹[“#0 < &0”] ∃¹[“#0 < &0”]
    ((expGraph t ⇜ (#1 :> fun i ↦ #i.succ.succ)) ⋏ (expGraph u ⇜ (#0 :> fun i ↦ #i.succ.succ)) ⋏
      (ρ ⇜ ![#1, #0]))

/-- The bounding `φ ↦ φ^b` of a bounded formula of `ℒₑₓₚ`, with the bound `b` as the free variable
`&0`: `φ^b` says that `φ` holds and that the value of every term met in evaluating it is below
`b`. -/
def expBound : {n : ℕ} → Semiformula ℒₑₓₚ Empty n → Semiformula ℒₒᵣ ℕ n
  | _, .verum => ⊤
  | _, .falsum => ⊥
  | _, .rel .eq v => atomBound (v 0) (v 1) “#0 = #1”
  | _, .rel .lt v => atomBound (v 0) (v 1) “#0 < #1”
  | _, .nrel .eq v => atomBound (v 0) (v 1) “#0 ≠ #1”
  | _, .nrel .lt v => atomBound (v 0) (v 1) “¬#0 < #1”
  | _, .and φ ψ => expBound φ ⋏ expBound ψ
  | _, .or φ ψ => expBound φ ⋎ expBound ψ
  | _, .all (.or (.nrel .lt v) φ) => ∃¹[“#0 < &0”]
      (expGraph (Rew.subst (‘0’ :> bvar) (v 1)) ⋏
        (∀¹[“#0 < #1”] (expBound φ ⇜ (#0 :> fun i ↦ #i.succ.succ))))
  | _, .exs (.and (.rel .lt v) φ) => ∃¹[“#0 < &0”]
      (expGraph (Rew.subst (‘0’ :> bvar) (v 1)) ⋏
        (∃¹[“#0 < #1”] (expBound φ ⇜ (#0 :> fun i ↦ #i.succ.succ))))
  | _, .all _ => ⊥
  | _, .exs _ => ⊥

lemma expGraph_closure (t : Semiterm ℒₑₓₚ Empty n) : ℬ[<, ℒₒᵣ].Closure (expGraph t) := by
  induction t with
  | bvar i => simp [expGraph]
  | fvar x => exact x.elim
  | func f v ih =>
    cases f <;> simp [expGraph, ih, Closure.bexs_iff lt_mem_lt,
      (Hierarchy.zero_iff_bounded (Γ := 𝚺)).mp expDef.sigma_prop]

lemma expBound_closure (φ : Semiformula ℒₑₓₚ Empty n) : ℬ[<, ℒₒᵣ].Closure (expBound φ) := by
  induction φ using expBound.induct <;> simp [expBound, atomBound, expGraph_closure,
    Closure.bexs_iff lt_mem_lt, Closure.ball_iff lt_mem_lt, *]

omit [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] in
lemma eval_atomBound_iff {t u : Semiterm ℒₑₓₚ Empty n} {ρ : Semiformula ℒₒᵣ ℕ 2} :
    Eval e (fun _ ↦ b) (atomBound t u ρ) ↔
      ∃ w < b, ∃ w' < b, Eval (w :> e) (fun _ ↦ b) (expGraph t) ∧
        Eval (w' :> e) (fun _ ↦ b) (expGraph u) ∧ Eval ![w, w'] (fun _ ↦ b) ρ := by
  simp [atomBound, Matrix.comp_vecCons, Function.comp_def, ← Matrix.vec_single_eq_const]

omit [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] in
lemma eval_expGraph_add {v : Fin 2 → Semiterm ℒₑₓₚ Empty n} :
    Eval (y :> e) (fun _ ↦ b) (expGraph (func ORingExp.Func.add v)) ↔
      ∃ w < b, ∃ w' < b, Eval (w :> e) (fun _ ↦ b) (expGraph (v 0)) ∧
        Eval (w' :> e) (fun _ ↦ b) (expGraph (v 1)) ∧ y = w + w' := by
  simp [expGraph, Matrix.comp_vecCons, Function.comp_def, Semiterm.Operator.val,
    Semiterm.Operator.Add.term_eq]

omit [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] in
lemma eval_expGraph_mul {v : Fin 2 → Semiterm ℒₑₓₚ Empty n} :
    Eval (y :> e) (fun _ ↦ b) (expGraph (func ORingExp.Func.mul v)) ↔
      ∃ w < b, ∃ w' < b, Eval (w :> e) (fun _ ↦ b) (expGraph (v 0)) ∧
        Eval (w' :> e) (fun _ ↦ b) (expGraph (v 1)) ∧ y = w * w' := by
  simp [expGraph, Matrix.comp_vecCons, Function.comp_def, Semiterm.Operator.val,
    Semiterm.Operator.Mul.term_eq]

lemma eval_expGraph_exp {v : Fin 1 → Semiterm ℒₑₓₚ Empty n} :
    Eval (y :> e) (fun _ ↦ b) (expGraph (func ORingExp.Func.exp v)) ↔
      ∃ w < b, Eval (w :> e) (fun _ ↦ b) (expGraph (v 0)) ∧ y = Exp.exp w := by
  simp [expGraph, Matrix.comp_vecCons, Function.comp_def]

omit [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] in
lemma eval_expBound_ball {t : Semiterm ℒₑₓₚ Empty (n + 1)} {φ : Semiformula ℒₑₓₚ Empty (n + 1)} :
    Eval e (fun _ ↦ b) (expBound (∀¹[Semiformula.Operator.LT.lt.operator ![#0, t]] φ)) ↔
      ∃ w < b, Eval (w :> e) (fun _ ↦ b) (expGraph (Rew.subst (‘0’ :> bvar) t)) ∧
        ∀ y < w, Eval (y :> e) (fun _ ↦ b) (expBound φ) := by
  change Eval e (fun _ ↦ b) (∃¹[“#0 < &0”] (expGraph (Rew.subst (‘0’ :> bvar) t) ⋏
    (∀¹[“#0 < #1”] (expBound φ ⇜ (#0 :> fun i ↦ #i.succ.succ))))) ↔ _
  simp [Matrix.comp_vecCons, Function.comp_def]

omit [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] in
lemma eval_expBound_bexs {t : Semiterm ℒₑₓₚ Empty (n + 1)} {φ : Semiformula ℒₑₓₚ Empty (n + 1)} :
    Eval e (fun _ ↦ b) (expBound (∃¹[Semiformula.Operator.LT.lt.operator ![#0, t]] φ)) ↔
      ∃ w < b, Eval (w :> e) (fun _ ↦ b) (expGraph (Rew.subst (‘0’ :> bvar) t)) ∧
        ∃ y < w, Eval (y :> e) (fun _ ↦ b) (expBound φ) := by
  change Eval e (fun _ ↦ b) (∃¹[“#0 < &0”] (expGraph (Rew.subst (‘0’ :> bvar) t) ⋏
    (∃¹[“#0 < #1”] (expBound φ ⇜ (#0 :> fun i ↦ #i.succ.succ))))) ↔ _
  simp [Matrix.comp_vecCons, Function.comp_def]

lemma eq_of_eval_expGraph {t : Semiterm ℒₑₓₚ Empty n} (h : Eval (y :> e) (fun _ ↦ b) (expGraph t)) :
    y = t.val e Empty.elim := by
  induction t generalizing y with
  | bvar i => simpa [expGraph] using h
  | fvar x => exact x.elim
  | func f v ih =>
    cases f
    · simpa [expGraph] using h
    · simpa [expGraph] using h
    · obtain ⟨w, -, w', -, h₀, h₁, rfl⟩ := eval_expGraph_add.mp h
      rw [val_add_oRingExp, ← ih 0 h₀, ← ih 1 h₁]
    · obtain ⟨w, -, w', -, h₀, h₁, rfl⟩ := eval_expGraph_mul.mp h
      rw [val_mul_oRingExp, ← ih 0 h₀, ← ih 1 h₁]
    · obtain ⟨w, -, h₀, rfl⟩ := eval_expGraph_exp.mp h
      rw [val_exp_oRingExp, ← ih 0 h₀]

lemma exists_bound_expGraph (t : Semiterm ℒₑₓₚ Empty n) (X : V) :
    ∃ Y, ∀ e : Fin n → V, (∀ i, e i ≤ X) → t.val e Empty.elim < Y ∧
      ∀ b, Y ≤ b → Eval (t.val e Empty.elim :> e) (fun _ ↦ b) (expGraph t) := by
  induction t with
  | bvar i =>
    use X + 1
    intro e he
    simpa [expGraph] using lt_succ_iff_le.mpr (he i)
  | fvar x => exact x.elim
  | func f v ih =>
    cases f
    · use 1
      intro e _
      simp [expGraph]
    · use 2
      intro e _
      simp [expGraph]
    · obtain ⟨Y₀, h₀⟩ := ih 0
      obtain ⟨Y₁, h₁⟩ := ih 1
      use Y₀ + Y₁
      intro e he
      obtain ⟨hv₀, hb₀⟩ := h₀ e he
      obtain ⟨hv₁, hb₁⟩ := h₁ e he
      and_intros
      · simpa using _root_.add_lt_add hv₀ hv₁
      · intro b hb
        have hY₀ : Y₀ ≤ b := le_trans le_self_add hb
        have hY₁ : Y₁ ≤ b := le_trans le_add_self hb
        exact eval_expGraph_add.mpr ⟨_, lt_of_lt_of_le hv₀ hY₀, _, lt_of_lt_of_le hv₁ hY₁,
          hb₀ b hY₀, hb₁ b hY₁, rfl⟩
    · obtain ⟨Y₀, h₀⟩ := ih 0
      obtain ⟨Y₁, h₁⟩ := ih 1
      use Y₀ * Y₁ + (Y₀ + Y₁) + 1
      intro e he
      obtain ⟨hv₀, hb₀⟩ := h₀ e he
      obtain ⟨hv₁, hb₁⟩ := h₁ e he
      have hY : Y₀ + Y₁ ≤ Y₀ * Y₁ + (Y₀ + Y₁) + 1 := le_trans le_add_self le_self_add
      and_intros
      · simpa [lt_succ_iff_le] using le_trans (mul_le_mul' hv₀.le hv₁.le) le_self_add
      · intro b hb
        have hY₀ : Y₀ ≤ b := le_trans (le_trans le_self_add hY) hb
        have hY₁ : Y₁ ≤ b := le_trans (le_trans le_add_self hY) hb
        exact eval_expGraph_mul.mpr ⟨_, lt_of_lt_of_le hv₀ hY₀, _, lt_of_lt_of_le hv₁ hY₁,
          hb₀ b hY₀, hb₁ b hY₁, rfl⟩
    · obtain ⟨Y₀, h₀⟩ := ih 0
      use Exp.exp Y₀ + Y₀
      intro e he
      obtain ⟨hv₀, hb₀⟩ := h₀ e he
      and_intros
      · simpa using lt_of_lt_of_le (exp_monotone.mpr hv₀) le_self_add
      · intro b hb
        have hY₀ : Y₀ ≤ b := le_trans le_add_self hb
        exact eval_expGraph_exp.mpr ⟨_, lt_of_lt_of_le hv₀ hY₀, hb₀ b hY₀, rfl⟩

lemma val_subst_zero {t : Semiterm ℒₑₓₚ Empty (n + 1)} (ht : t.Positive) (a : V) (e : Fin n → V) :
    (Rew.subst (‘0’ :> bvar) t).val e Empty.elim = t.val (a :> e) Empty.elim := by
  obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
  simp [val_substs, val_bShift', Function.comp_def]

/-- The bounding `φ^b` of a bounded formula `φ` of `ℒₑₓₚ` implies `φ` in models of `𝗘𝗔`. -/
theorem eval_of_eval_expBound {φ : Semiformula ℒₑₓₚ Empty n} (hφ : ℬ[<, ℒₑₓₚ].Closure φ)
    (h : Eval e (fun _ ↦ b) (expBound φ)) : V ⊧/e φ := by
  induction hφ with
  | verum => simp
  | falsum => simp [expBound] at h
  | rel r v | nrel r v =>
    cases r <;>
    · obtain ⟨w, -, w', -, h₀, h₁, hw⟩ := eval_atomBound_iff.mp h
      simpa [← eq_of_eval_expGraph h₀, ← eq_of_eval_expGraph h₁] using hw
  | and _ _ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | or _ _ ihφ ihψ => exact h.imp ihφ ihψ
  | @ball _ _ _ t hR ht _ ih =>
    rcases hR
    obtain ⟨w, -, hw, hφ⟩ := eval_expBound_ball.mp h
    apply eval_ball.mpr
    intro y hy
    replace hy : y < t.val (y :> e) Empty.elim := by simpa using hy
    rw [← val_subst_zero ht y e, ← eq_of_eval_expGraph hw] at hy
    exact ih (hφ y hy)
  | @bexs _ _ _ t hR ht _ ih =>
    rcases hR
    obtain ⟨w, -, hw, y, hy, hφ⟩ := eval_expBound_bexs.mp h
    apply eval_bexs.mpr
    use y
    and_intros
    · rw [eq_of_eval_expGraph hw, val_subst_zero ht y e] at hy
      simpa using hy
    · exact ih hφ

lemma exists_eval_atomBound (t u : Semiterm ℒₑₓₚ Empty n) (X : V) :
    ∃ Y, ∀ e : Fin n → V, (∀ i, e i ≤ X) → ∀ b, Y ≤ b → ∀ ρ : Semiformula ℒₒᵣ ℕ 2,
      Eval ![t.val e Empty.elim, u.val e Empty.elim] (fun _ ↦ b) ρ →
        Eval e (fun _ ↦ b) (atomBound t u ρ) := by
  obtain ⟨Y₀, h₀⟩ := exists_bound_expGraph t X
  obtain ⟨Y₁, h₁⟩ := exists_bound_expGraph u X
  use max Y₀ Y₁
  intro e he b hb ρ h
  obtain ⟨hv₀, hb₀⟩ := h₀ e he
  obtain ⟨hv₁, hb₁⟩ := h₁ e he
  exact eval_atomBound_iff.mpr ⟨_, lt_of_lt_of_le hv₀ (le_of_max_le_left hb), _,
    lt_of_lt_of_le hv₁ (le_of_max_le_right hb), hb₀ b (le_of_max_le_left hb),
    hb₁ b (le_of_max_le_right hb), h⟩

lemma cons_le_max {X Z : V} (he : ∀ i, e i ≤ X) (hy : y ≤ Z) : ∀ i, (y :> e) i ≤ max X Z := by
  intro i
  cases i using Fin.cases
  · exact le_max_of_le_right hy
  · exact le_max_of_le_left (he _)

/-- In models of `𝗘𝗔`, a bounded formula `φ` of `ℒₑₓₚ` implies its bounding `φ^b` for every `b`
large enough with respect to a bound of the arguments. -/
theorem exists_eval_expBound {φ : Semiformula ℒₑₓₚ Empty n} (hφ : ℬ[<, ℒₑₓₚ].Closure φ) (X : V) :
    ∃ Y, ∀ e : Fin n → V, (∀ i, e i ≤ X) → ∀ b, Y ≤ b → V ⊧/e φ →
      Eval e (fun _ ↦ b) (expBound φ) := by
  induction hφ generalizing X with
  | verum => simp [expBound]
  | falsum => simp
  | rel r v | nrel r v =>
    cases r <;>
    · obtain ⟨Y, hY⟩ := exists_eval_atomBound (v 0) (v 1) X
      use Y
      intro e he b hb h
      exact hY e he b hb _ (by simpa using h)
  | and _ _ ihφ ihψ =>
    obtain ⟨Y₀, h₀⟩ := ihφ X
    obtain ⟨Y₁, h₁⟩ := ihψ X
    use max Y₀ Y₁
    intro e he b hb h
    exact ⟨h₀ e he b (le_of_max_le_left hb) h.1, h₁ e he b (le_of_max_le_right hb) h.2⟩
  | or _ _ ihφ ihψ =>
    obtain ⟨Y₀, h₀⟩ := ihφ X
    obtain ⟨Y₁, h₁⟩ := ihψ X
    use max Y₀ Y₁
    intro e he b hb h
    exact h.imp (h₀ e he b (le_of_max_le_left hb)) (h₁ e he b (le_of_max_le_right hb))
  | @ball _ _ _ t hR ht _ ih =>
    rcases hR
    obtain ⟨Y₀, h₀⟩ := exists_bound_expGraph (Rew.subst (‘0’ :> bvar) t) X
    obtain ⟨Y₁, h₁⟩ := ih (max X Y₀)
    use max Y₀ Y₁
    intro e he b hb h
    obtain ⟨hv, hg⟩ := h₀ e he
    apply eval_expBound_ball.mpr ⟨_, lt_of_lt_of_le hv (le_of_max_le_left hb),
      hg b (le_of_max_le_left hb), ?_⟩
    intro y hy
    have hy' : y < t.val (y :> e) Empty.elim := by rwa [← val_subst_zero ht y e]
    exact h₁ (y :> e) (cons_le_max he (lt_trans hy hv).le) b (le_of_max_le_right hb)
      (eval_ball.mp h y (by simpa using hy'))
  | @bexs _ _ _ t hR ht _ ih =>
    rcases hR
    obtain ⟨Y₀, h₀⟩ := exists_bound_expGraph (Rew.subst (‘0’ :> bvar) t) X
    obtain ⟨Y₁, h₁⟩ := ih (max X Y₀)
    use max Y₀ Y₁
    intro e he b hb h
    obtain ⟨hv, hg⟩ := h₀ e he
    obtain ⟨y, hy, hφ⟩ := eval_bexs.mp h
    have hy' : y < (Rew.subst (‘0’ :> bvar) t).val e Empty.elim := by
      rw [val_subst_zero ht y e]
      simpa using hy
    exact eval_expBound_bexs.mpr ⟨_, lt_of_lt_of_le hv (le_of_max_le_left hb),
      hg b (le_of_max_le_left hb), y, hy',
      h₁ (y :> e) (cons_le_max he (lt_trans hy' hv).le) b (le_of_max_le_right hb) hφ⟩

lemma exists_eval_expBound_iff {φ : Semiformula ℒₑₓₚ Empty k} (hφ : ℬ[<, ℒₑₓₚ].Closure φ)
    (e : Fin k → V) : (∃ b, Eval e (fun _ ↦ b) (expBound φ)) ↔ V ⊧/e φ := by
  constructor
  · rintro ⟨b, h⟩
    exact eval_of_eval_expBound hφ h
  · intro h
    obtain ⟨X, hX⟩ := Finite.exists_le e
    obtain ⟨Y, hY⟩ := exists_eval_expBound hφ X
    exact ⟨Y, hY e hX Y le_rfl h⟩

/-! ### The `𝚫ᴬ₁` formula of a bounded formula of `ℒₑₓₚ` -/

/-- The `𝚫ᴬ₁` formula `∃ b, φ^b`, with `∀ b, ¬(∼φ)^b` as its `𝚷ᴬ₁` part. -/
def expDelta1 (φ : ℬ[<, ℒₑₓₚ].Semisentence k) : 𝚫ᴬ₁.Semisentence k := .mkDelta
  (.mkSigma (∃¹ (Rew.bind (fun i ↦ #i.succ) (fun _ ↦ #0) ▹ expBound φ.val))
    (.sigma (.bounded _ _ _ ((expBound_closure _).rew _))))
  (.mkPi (∀¹ ∼(Rew.bind (fun i ↦ #i.succ) (fun _ ↦ #0) ▹ expBound (∼φ.val)))
    (.pi (.bounded _ _ _ ((expBound_closure _).rew _).neg)))

lemma eval_expDelta1 (φ : ℬ[<, ℒₑₓₚ].Semisentence k) (e : Fin k → V) :
    V ⊧/e (expDelta1 φ).val ↔ V ⊧/e φ.val := by
  simpa [expDelta1, eval_rew, Function.comp_def] using exists_eval_expBound_iff φ.bounded e

lemma expDelta1_properOn (φ : ℬ[<, ℒₑₓₚ].Semisentence k) : (expDelta1 φ).ProperOn V := by
  intro e
  have h := exists_eval_expBound_iff φ.bounded.neg e
  simp [expDelta1, eval_rew, Function.comp_def] at h ⊢
  simpa [← not_exists, h] using exists_eval_expBound_iff φ.bounded e

/-- In models of `𝗘𝗔`, a bounded formula of `ℒₑₓₚ` defines a locally `𝚺ᴬ₀` relation. -/
lemma LocallyDelta0.of_oRingExp (φ : ℬ[<, ℒₑₓₚ].Semisentence k) :
    LocallyDelta0 fun e : Fin k → V ↦ V ⊧/e φ.val := by
  intro X
  obtain ⟨Y, hY⟩ := exists_eval_expBound φ.bounded X
  use fun e ↦ Eval e (fun _ ↦ Y) (expBound φ.val),
    definable_of_hierarchy (Γ := 𝚺) (.bounded _ _ _ (expBound_closure _)) _
  intro e he
  exact ⟨hY e he Y le_rfl, eval_of_eval_expBound φ.bounded⟩

/-- In models of `𝗘𝗔`, a bounded formula of `ℒₑₓₚ` with parameters defines a locally `𝚺ᴬ₀`
relation. -/
lemma LocallyDelta0.of_oRingExp_formula {φ : Semiformula ℒₑₓₚ ℕ k}
    (hφ : ℬ[<, ℒₑₓₚ].Closure φ) (ε : ℕ → V) : LocallyDelta0 fun e : Fin k → V ↦ Eval e ε φ := by
  let m := φ.fvSup
  let ω : Rew ℒₑₓₚ ℕ k Empty (k + m) := Rew.bind (fun i ↦ #(i.castAdd m))
    (fun x ↦ if h : x < m then #(Fin.natAdd k ⟨x, h⟩) else func ORingExp.Func.zero ![])
  have h := (LocallyDelta0.of_oRingExp ⟨ω ▹ φ, hφ.rew ω⟩).comp
    (f := fun i e ↦ Fin.append e (fun j : Fin m ↦ ε j) i) fun i ↦ by
      cases i using Fin.addCases with
      | left i => simpa using LocallyDelta0Function.var i
      | right j => simpa using LocallyDelta0Function.const (ε j)
  apply h.of_iff
  intro e
  rw [eval_rew]
  simp only [ω, Function.comp_def, Rew.bind_bvar, Rew.bind_fvar, val_bvar, Fin.append_left]
  apply eval_iff_of_funEqOn
  intro x hx
  have hm : x < m := lt_fvSup_of_fvar? hx
  simp only [hm, ↓reduceDIte, val_bvar]
  exact (Fin.append_right e (fun j : Fin m ↦ ε j) ⟨x, hm⟩).symm

instance models_ElementaryArithmeticExp : V↓[ℒₑₓₚ] ⊧* 𝗘𝗔(exp) := by
  apply Semantics.modelsSet_iff.mpr
  rintro _ (((h | ⟨σ, hσ, rfl⟩) | h) | ⟨φ, hφ, rfl⟩)
  · exact Semantics.modelsSet_iff.mp inferInstance h
  · have : V↓[ℒₒᵣ] ⊧ σ := Theory.models V 𝗣𝗔⁻ hσ
    simpa [models_iff] using this
  · rcases h with rfl | rfl
    · simp [models_iff, expZeroAxiom, exp_zero]
    · simp [models_iff, expSuccAxiom, exp_succ, two_mul]
  · suffices ∀ f : ℕ → V, Eval ![0] f φ → (∀ x, Eval ![x] f φ → Eval ![x + 1] f φ) →
        ∀ x, Eval ![x] f φ by
      simpa [models_iff, succInd, eval_substs, Matrix.constant_eq_singleton] using this
    intro f h0 hs x
    have hP : LocallyDelta0Pred fun x ↦ Eval ![x] f φ :=
      (LocallyDelta0.of_oRingExp_formula (PrenexHierarchy.zero_iff_bounded.mp hφ) f).of_iff
        fun v ↦ by rw [Matrix.fun_eq_vec_one v]; rfl
    exact hP.succ_induction h0 hs x

end EA

namespace ElementaryArithmeticExp

variable {V : Type*} [ExponentialStructure V] [V↓[ℒₑₓₚ] ⊧* 𝗘𝗔(exp)]

lemma succ_induction {φ : Semiformula ℒₑₓₚ ℕ 1} (hφ : ℬ[<, ℒₑₓₚ].Closure φ) (f : ℕ → V)
    (zero : Eval ![0] f φ) (succ : ∀ x, Eval ![x] f φ → Eval ![x + 1] f φ) (x : V) :
    Eval ![x] f φ := by
  have h : V↓[ℒₑₓₚ] ⊧ .univCl (succInd φ) :=
    Theory.models V 𝗘𝗔(exp) (Or.inr ⟨φ, PrenexHierarchy.zero_iff_bounded.mpr hφ, rfl⟩)
  replace h : ∀ f : ℕ → V, Eval ![0] f φ → (∀ x, Eval ![x] f φ → Eval ![x + 1] f φ) →
      ∀ x, Eval ![x] f φ := by
    simpa [models_iff, succInd, eval_substs, Matrix.constant_eq_singleton] using h
  exact h f zero succ x

instance models_ElementaryArithmetic : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := by
    apply Semantics.ModelsSet.union_iff.mpr
    constructor
    · apply Semantics.modelsSet_iff.mpr
      intro σ hσ
      have : V↓[ℒₑₓₚ] ⊧ σ.lMap Hom.oRingExp :=
        Theory.models V 𝗘𝗔(exp) (Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl⟩)))
      simpa [models_iff] using this
    · apply Semantics.modelsSet_iff.mpr
      rintro _ ⟨φ, hφ, rfl⟩
      have h := succ_induction (V := V)
        (EA.closure_lMap_oRingExp (PrenexHierarchy.zero_iff_bounded.mp hφ))
      simpa [models_iff, succInd, eval_substs, Matrix.constant_eq_singleton] using h
  apply Semantics.ModelsSet.union_iff.mpr
  use this
  apply Semantics.ModelsSet.singleton_iff.mpr
  apply models_expAxiom_iff.mpr
  intro x
  use Exp.exp x
  have h₀ : Exp.exp (0 : V) = 1 := by
    simpa [models_iff, expZeroAxiom] using
      Theory.models V 𝗘𝗔(exp) (Or.inl (Or.inr (Or.inl rfl)))
  have h₁ : ∀ x : V, Exp.exp (x + 1) = Exp.exp x + Exp.exp x := by
    simpa [models_iff, expSuccAxiom] using
      Theory.models V 𝗘𝗔(exp) (Or.inl (Or.inr (Or.inr rfl)))
  let φ : Semiformula ℒₑₓₚ ℕ 1 :=
    Rew.embSubsts ![#0, func ORingExp.Func.exp ![#0]] ▹ exponentialDef.val.lMap Hom.oRingExp
  have hφ (x : V) : Eval ![x] (fun _ ↦ 0) φ ↔ Exponential x (Exp.exp x) := by
    simp [φ]
  apply (hφ x).mp
  apply succ_induction
    ((EA.closure_lMap_oRingExp (Hierarchy.zero_iff_bounded.mp exponentialDef.sigma_prop)).rew _)
  · apply (hφ 0).mpr
    rw [h₀]
    exact Exponential.exponential_zero_one
  · intro x hx
    apply (hφ (x + 1)).mpr
    rw [h₁, ← two_mul]
    exact Exponential.exponential_succ_mul_two.mpr ((hφ x).mp hx)

end ElementaryArithmeticExp

open scoped EA in
/-- `𝗘𝗔(exp)` is conservative over `𝗘𝗔`. -/
theorem ElementaryArithmeticExp.provable_lMap_iff (σ : ArithmeticSentence) :
    𝗘𝗔(exp) ⊢ σ.lMap Hom.oRingExp ↔ 𝗘𝗔 ⊢ σ := by
  constructor
  · intro h
    apply complete 𝗘𝗔 σ
    intro (V : Type) _ _
    have : V↓[ℒₑₓₚ] ⊧ σ.lMap Hom.oRingExp := models_of_provable inferInstance h
    simpa [models_iff] using this
  · intro h
    apply complete_oRingExp 𝗘𝗔(exp)
    intro (V : Type) _ _
    have : V↓[ℒₒᵣ] ⊧ σ := models_of_provable inferInstance h
    simpa [models_iff] using this

end FFL.FirstOrder.Arithmetic
