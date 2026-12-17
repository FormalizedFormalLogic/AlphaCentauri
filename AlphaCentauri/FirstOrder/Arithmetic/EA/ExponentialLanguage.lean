module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.LocallyDelta0
public import AlphaCentauri.Syntax.Predicate.Language
public import Mathlib.Data.Fintype.Order

/-!
# Bounded formulas of `ℒₑₓₚ` in models of `𝗘𝗔`

Bounded formulas of `ℒₑₓₚ`, read in a model of `𝗘𝗔` with `exp` as `x ↦ 2 ^ x`, are `𝚫ᴬ₁` and
locally `𝚺ᴬ₀`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic
namespace EA

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Language Semiterm Semiformula Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] {n k : ℕ}

noncomputable scoped instance : Tarski.Structure ℒₑₓₚ V where
  func
    | _, .zero => fun _ ↦ 0
    | _, .one => fun _ ↦ 1
    | _, .add => fun v ↦ v 0 + v 1
    | _, .mul => fun v ↦ v 0 * v 1
    | _, .exp => fun v ↦ Exp.exp (v 0)
  rel
    | _, .eq => fun v ↦ v 0 = v 1
    | _, .lt => fun v ↦ v 0 < v 1

scoped instance : Tarski.Structure.Zero ℒₑₓₚ V := ⟨rfl⟩

scoped instance : Tarski.Structure.One ℒₑₓₚ V := ⟨rfl⟩

scoped instance : Tarski.Structure.Add ℒₑₓₚ V := ⟨fun _ _ ↦ rfl⟩

scoped instance : Tarski.Structure.Mul ℒₑₓₚ V := ⟨fun _ _ ↦ rfl⟩

scoped instance : Tarski.Structure.Exp ℒₑₓₚ V := ⟨fun _ ↦ rfl⟩

scoped instance : Tarski.Structure.Eq ℒₑₓₚ V := ⟨fun _ _ ↦ iff_of_eq rfl⟩

scoped instance : Tarski.Structure.LT ℒₑₓₚ V := ⟨fun _ _ ↦ iff_of_eq rfl⟩

lemma exp_nat (a : ℕ) : Exp.exp a = 2 ^ a := by
  induction a with
  | zero => exact exp_zero
  | succ a ih => rw [exp_succ, ih, pow_succ']; rfl

section

variable {ξ : Type*} {ε : ξ → V} {e : Fin n → V}

@[simp] lemma val_zero (v : Fin 0 → Semiterm ℒₑₓₚ ξ n) :
    (func ORingExp.Func.zero v).val e ε = (0 : V) := rfl

@[simp] lemma val_one (v : Fin 0 → Semiterm ℒₑₓₚ ξ n) :
    (func ORingExp.Func.one v).val e ε = (1 : V) := rfl

@[simp] lemma val_add (v : Fin 2 → Semiterm ℒₑₓₚ ξ n) :
    (func ORingExp.Func.add v).val e ε = (v 0).val e ε + (v 1).val e ε := rfl

@[simp] lemma val_mul (v : Fin 2 → Semiterm ℒₑₓₚ ξ n) :
    (func ORingExp.Func.mul v).val e ε = (v 0).val e ε * (v 1).val e ε := rfl

@[simp] lemma val_exp (v : Fin 1 → Semiterm ℒₑₓₚ ξ n) :
    (func ORingExp.Func.exp v).val e ε = Exp.exp ((v 0).val e ε) := rfl

@[simp] lemma eval_rel_eq (v : Fin 2 → Semiterm ℒₑₓₚ ξ n) :
    Eval e ε (.rel ORing.Rel.eq v) ↔ (v 0).val e ε = (v 1).val e ε := Iff.rfl

@[simp] lemma eval_rel_lt (v : Fin 2 → Semiterm ℒₑₓₚ ξ n) :
    Eval e ε (.rel ORing.Rel.lt v) ↔ (v 0).val e ε < (v 1).val e ε := Iff.rfl

@[simp] lemma eval_nrel_eq (v : Fin 2 → Semiterm ℒₑₓₚ ξ n) :
    Eval e ε (.nrel ORing.Rel.eq v) ↔ (v 0).val e ε ≠ (v 1).val e ε := Iff.rfl

@[simp] lemma eval_nrel_lt (v : Fin 2 → Semiterm ℒₑₓₚ ξ n) :
    Eval e ε (.nrel ORing.Rel.lt v) ↔ ¬(v 0).val e ε < (v 1).val e ε := Iff.rfl

@[simp] lemma eval_lMap_oRingExp (φ : Semiformula ℒₒᵣ ξ n) :
    Eval e ε (lMap Hom.oRingExp φ) ↔ Eval e ε φ := by
  have : (inferInstance : Tarski.Structure ℒₑₓₚ V).lMap Hom.oRingExp = standardModel V := by
    ext _ f
    · cases f <;> rfl
    · cases f <;> rfl
  rw [eval_lMap, this]

end

lemma lMap_oRingExp_lt {ξ : Type*} (t u : Semiterm ℒₒᵣ ξ n) :
    lMap Hom.oRingExp (Semiformula.Operator.LT.lt.operator ![t, u]) =
      Semiformula.Operator.LT.lt.operator ![t.lMap Hom.oRingExp, u.lMap Hom.oRingExp] := by
  rw [Semiformula.Operator.lt_def, Semiformula.Operator.lt_def, lMap_rel]
  congr
  funext i
  cases i using Fin.cases <;> simp

lemma closure_lMap_oRingExp {ξ : Type*} {φ : Semiformula ℒₒᵣ ξ n} (h : ℬ[<, ℒₒᵣ].Closure φ) :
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
def expIterate {ξ : Type*} (m : ℕ) (t : Semiterm ℒₑₓₚ ξ n) : Semiterm ℒₑₓₚ ξ n :=
  (fun u ↦ func ORingExp.Func.exp ![u])^[m] t

@[simp] lemma val_expIterate {ξ : Type*} {ε : ξ → V} {e : Fin n → V} (m : ℕ)
    (t : Semiterm ℒₑₓₚ ξ n) : (expIterate m t).val e ε = Exp.exp^[m] (t.val e ε) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [expIterate, Function.iterate_succ_apply', ← ih]

/-! ### Bounding -/

private lemma lt_mem_lt : (Semiformula.Operator.LT.lt : Semiformula.Operator ℒₒᵣ 2) ∈ ℬ[<, ℒₒᵣ] :=
  rfl

@[simp] private lemma closure_lt {ξ : Type*} (t u : Semiterm ℒₒᵣ ξ n) :
    ℬ[<, ℒₒᵣ].Closure (Semiformula.Operator.LT.lt.operator ![t, u]) := by
  simp [Semiformula.Operator.lt_def]

@[simp] private lemma closure_eq {ξ : Type*} (t u : Semiterm ℒₒᵣ ξ n) :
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
lemma eval_atomBound_iff {t u : Semiterm ℒₑₓₚ Empty n} {ρ : Semiformula ℒₒᵣ ℕ 2} {b : V}
    {e : Fin n → V} : Eval e (fun _ ↦ b) (atomBound t u ρ) ↔
      ∃ w < b, ∃ w' < b, Eval (w :> e) (fun _ ↦ b) (expGraph t) ∧
        Eval (w' :> e) (fun _ ↦ b) (expGraph u) ∧ Eval ![w, w'] (fun _ ↦ b) ρ := by
  simp [atomBound, Matrix.comp_vecCons, Function.comp_def, ← Matrix.vec_single_eq_const]

section

variable {b y : V} {e : Fin n → V}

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

end

lemma eq_of_eval_expGraph {t : Semiterm ℒₑₓₚ Empty n} {y b : V} {e : Fin n → V}
    (h : Eval (y :> e) (fun _ ↦ b) (expGraph t)) : y = t.val e Empty.elim := by
  induction t generalizing y with
  | bvar i => simpa [expGraph] using h
  | fvar x => exact x.elim
  | func f v ih =>
    cases f
    · simpa [expGraph] using h
    · simpa [expGraph] using h
    · obtain ⟨w, -, w', -, h₀, h₁, rfl⟩ := eval_expGraph_add.mp h
      rw [val_add, ← ih 0 h₀, ← ih 1 h₁]
    · obtain ⟨w, -, w', -, h₀, h₁, rfl⟩ := eval_expGraph_mul.mp h
      rw [val_mul, ← ih 0 h₀, ← ih 1 h₁]
    · obtain ⟨w, -, h₀, rfl⟩ := eval_expGraph_exp.mp h
      rw [val_exp, ← ih 0 h₀]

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
theorem eval_of_eval_expBound {φ : Semiformula ℒₑₓₚ Empty n} (hφ : ℬ[<, ℒₑₓₚ].Closure φ) {b : V}
    {e : Fin n → V} (h : Eval e (fun _ ↦ b) (expBound φ)) : V ⊧/e φ := by
  induction hφ with
  | verum => simp
  | falsum => simp [expBound] at h
  | rel r v =>
    cases r <;>
    · obtain ⟨w, -, w', -, h₀, h₁, hw⟩ := eval_atomBound_iff.mp h
      simpa [← eq_of_eval_expGraph h₀, ← eq_of_eval_expGraph h₁] using hw
  | nrel r v =>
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

/-- In models of `𝗘𝗔`, a bounded formula `φ` of `ℒₑₓₚ` implies its bounding `φ^b` for every `b`
large enough with respect to a bound of the arguments. -/
theorem exists_eval_expBound {φ : Semiformula ℒₑₓₚ Empty n} (hφ : ℬ[<, ℒₑₓₚ].Closure φ) (X : V) :
    ∃ Y, ∀ e : Fin n → V, (∀ i, e i ≤ X) → ∀ b, Y ≤ b → V ⊧/e φ →
      Eval e (fun _ ↦ b) (expBound φ) := by
  induction hφ generalizing X with
  | verum => simp [expBound]
  | falsum => simp
  | rel r v =>
    cases r <;>
    · obtain ⟨Y₀, h₀⟩ := exists_bound_expGraph (v 0) X
      obtain ⟨Y₁, h₁⟩ := exists_bound_expGraph (v 1) X
      use max Y₀ Y₁
      intro e he b hb h
      obtain ⟨hv₀, hb₀⟩ := h₀ e he
      obtain ⟨hv₁, hb₁⟩ := h₁ e he
      exact eval_atomBound_iff.mpr ⟨_, lt_of_lt_of_le hv₀ (le_of_max_le_left hb), _,
        lt_of_lt_of_le hv₁ (le_of_max_le_right hb), hb₀ b (le_of_max_le_left hb),
        hb₁ b (le_of_max_le_right hb), by simpa using h⟩
  | nrel r v =>
    cases r <;>
    · obtain ⟨Y₀, h₀⟩ := exists_bound_expGraph (v 0) X
      obtain ⟨Y₁, h₁⟩ := exists_bound_expGraph (v 1) X
      use max Y₀ Y₁
      intro e he b hb h
      obtain ⟨hv₀, hb₀⟩ := h₀ e he
      obtain ⟨hv₁, hb₁⟩ := h₁ e he
      exact eval_atomBound_iff.mpr ⟨_, lt_of_lt_of_le hv₀ (le_of_max_le_left hb), _,
        lt_of_lt_of_le hv₁ (le_of_max_le_right hb), hb₀ b (le_of_max_le_left hb),
        hb₁ b (le_of_max_le_right hb), by simpa using h⟩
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
    refine eval_expBound_ball.mpr ⟨_, lt_of_lt_of_le hv (le_of_max_le_left hb),
      hg b (le_of_max_le_left hb), ?_⟩
    intro y hy
    have hy' : y < t.val (y :> e) Empty.elim := by rwa [← val_subst_zero ht y e]
    apply h₁ (y :> e) _ b (le_of_max_le_right hb) (eval_ball.mp h y (by simpa using hy'))
    intro i
    cases i using Fin.cases
    · exact le_max_of_le_right (le_of_lt (lt_trans hy hv))
    · exact le_max_of_le_left (he _)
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
    refine eval_expBound_bexs.mpr ⟨_, lt_of_lt_of_le hv (le_of_max_le_left hb),
      hg b (le_of_max_le_left hb), y, hy', h₁ (y :> e) ?_ b (le_of_max_le_right hb) hφ⟩
    intro i
    cases i using Fin.cases
    · exact le_max_of_le_right (le_of_lt (lt_trans hy' hv))
    · exact le_max_of_le_left (he _)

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

end EA
end FFL.FirstOrder.Arithmetic
