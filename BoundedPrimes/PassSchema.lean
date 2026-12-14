import BoundedPrimes.PassFormula

/-!
A sentence of the original arithmetic language for the first design.
K is a standard parameter. All code and size variables belong to the
model, and all test formulas after the size hypotheses are bounded.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Relativized.Proof (firstThreshold firstScale firstBits firstAlphabet ceilingLog
  first_threshold first_design)

attribute [local instance] emptyDesignOracle emptyDesignInduction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def passSpec (K : ℕ) : ArithmeticFormula ℕ :=
  “∀ X, ∀ w, ∀ n, ∀ H, !logDef H X →
    ∀ v, !subDef v H 1 → ∀ J, !logDef J v →
    ∀ e, !divDef e (J+1) ↑(4 : ℕ) →
    ↑(firstThreshold K) < H+1 → J+1 < w+1 → w < ↑K*(J+1)+1 →
    1 < n+1 → n*n*n < H+1 →
    !(resultFormula (firstScale K)) X H (J+1) ↑(firstBits K) ↑(firstAlphabet K) w n e”

def passSentence (K : ℕ) : ArithmeticSentence := .univCl (passSpec K)

def PassStatement (K : ℕ) (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ X w n : M, (firstThreshold K : M) ≤ log X →
    ceilingLog (log X) ≤ w → w ≤ (K : M)*ceilingLog (log X) →
    1 ≤ n → n^3 ≤ log X →
    FirstResult X (ceilingLog (log X)) (firstBits K : M) (firstAlphabet K : M) w n
      (ceilingLog (log X)/4) (firstScale K)

theorem pass_statement (K : ℕ) : PassStatement K V := by
  intro X w n big base wide hn size
  obtain ⟨room, sz⟩ := first_design K big base wide hn size
  have pos : 0 < (firstBits K : V) := by
    simp only [firstBits, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact mul_pos (lt_of_lt_of_le zero_lt_two le_add_self) (mul_pos zero_lt_four zero_lt_two)
  exact first_result room pos (standard_power (firstBits K)) ((div_le _ _).trans base) sz

lemma eval_passSpec (K : ℕ) (env : ℕ → V) :
    (passSpec K).Eval ![] env ↔ PassStatement K V := by
  have cube (y : V) : y^3 = y*y*y := by rw [pow_succ, sq]
  simp [passSpec, Semiformula.eval_substs, Matrix.comp_vecCons'', numeral_eq_natCast,
    PassStatement, ceilingLog, cube, ← le_iff_lt_succ]
  refine forall_congr' (fun X => forall_congr' (fun w => forall_congr' (fun n => ?_)))
  apply forall_congr'
  intro big
  have room := (first_threshold K big).2.1
  simp only [eval_resultFormula room, pos_iff_one_le]

theorem models_passSentence_iff (K : ℕ) :
    V↓[ℒₒᵣ] ⊧ passSentence K ↔ PassStatement K V := by
  simp [models_iff, passSentence, Semiformula.eval_univCl, eval_passSpec]

/-- Keep the sentence abstract during the completeness step. -/
private theorem derive (σ : ArithmeticSentence)
    (P : ∀ M : Type, [ORingStructure M] → [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] → Prop)
    (ev : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], M↓[ℒₒᵣ] ⊧ σ ↔ P M)
    (pr : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], P M) : 𝗜𝚫₀ ⊢ σ := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro M _ _
  exact (ev M).mpr (pr M)

theorem first_design_idelta0 (K : ℕ) : 𝗜𝚫₀ ⊢ passSentence K :=
  derive (passSentence K) (PassStatement K) (fun M _ _ => models_passSentence_iff (V := M) K)
    (fun M _ _ => pass_statement (V := M) K)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
