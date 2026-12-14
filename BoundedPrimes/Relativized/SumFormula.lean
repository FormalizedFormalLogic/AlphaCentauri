import BoundedPrimes.Relativized.IterationSchema
import BoundedPrimes.SumFormula

/-!
Explicit bounded sum graph in the expanded language. The column index,
prefix length and size parameters are arguments. Every occurrence of
the original summand formula has the original environment after the
reserved positions for intermediate values.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private theorem bounded_builtin {n : ℕ} (φ : 𝚺ᴬ₀.Semisentence n) :
    ℬ[<, lang].Hierarchy 𝚺 0 (Semiformula.lMap embed (Rewriting.emb φ.val : ArithmeticSemiformula ℕ n)) :=
  lift_bounded (by simp)

attribute [local simp] bounded_builtin eval_embed

/-- Turn the first free variable into the first argument of a formula. -/
def expose {n : ℕ} (φ : Semiformula lang ℕ n) : Semiformula lang ℕ (n + 1) :=
  Rew.rewrite (fun i : ℕ => Nat.casesOn i (#0) (fun j => &j)) ▹ (Rew.bShift ▹ φ)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma eval_expose {n : ℕ} (φ : Semiformula lang ℕ n) (v : Fin n → V)
    (a : V) (e : ℕ → V) :
    (expose φ).Eval (a :> v) e ↔ φ.Eval v (a :>ₙ e) := by
  rw [expose, Semiformula.eval_rewrite, Semiformula.eval_bShift]
  apply iff_of_eq
  congr 2
  funext i
  cases i <;> simp

@[simp] theorem expose_bounded {n : ℕ} {φ : Semiformula lang ℕ n} :
    ℬ[<, lang].Hierarchy 𝚺 0 (expose φ) ↔ ℬ[<, lang].Hierarchy 𝚺 0 φ := by
  simp [expose]

/-- Reserve the first six free positions for j, k, S, K, h, B. -/
def liftSix {n : ℕ} (φ : Semiformula lang ℕ n) : Semiformula lang ℕ n :=
  Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ φ)))))

def columnStepFormula (φ : Semiformula lang ℕ 2) : Semiformula lang ℕ 3 :=
  “t x y. ((∃ v < &5, !(liftSix φ) t v ∧ !(Semiformula.lMap embed digitDef.val) 1 &0 v) ∧ x + 1 < &2 ∧ y = x + 1) ∨
    (¬((∃ v < &5, !(liftSix φ) t v ∧ !(Semiformula.lMap embed digitDef.val) 1 &0 v) ∧ x + 1 < &2) ∧ y = x)”

def columnFormula (φ : Semiformula lang ℕ 2) (d : ℕ) : Semiformula lang ℕ 3 :=
  expose (n := 2) “m y. y < &2 ∧
    !(iterationFormula (columnStepFormula φ) d) &1 &2 &3 &4 0 m 0 y”

theorem column_bounded {φ : Semiformula lang ℕ 2}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (columnFormula φ d) := by
  have hs : ℬ[<, lang].Hierarchy 𝚺 0 (columnStepFormula φ) := by
    simp [columnStepFormula, liftSix, Bounding.Hierarchy.pi_zero_iff_sigma_zero, hφ]
  simp [columnFormula, iteration_bounded hs]

theorem eval_columnFormula (φ : Semiformula lang ℕ 2) (d : ℕ)
    (k S K h B j m y : V) (e : ℕ → V) :
    (columnFormula φ d).Eval ![j, m, y] (sumEnv k S K h B e) ↔
      Column (fun t v => φ.Eval ![t,v] e) k S K h B d j m y := by
  rw [columnFormula, eval_expose]
  simp [sumEnv, eval_iterationFormula, Matrix.comp_vecCons'', columnStepFormula,
    liftSix, Column, BitCount, eq_comm (a := (1 : V))]
  intro _
  suffices (fun t x y => ((∃ v < B, φ.Eval ![t,v] e ∧ digit j v = 1) ∧ x + 1 < S ∧ y = x + 1) ∨
    (((∀ v < B, φ.Eval ![t,v] e → ¬digit j v = 1) ∨ S ≤ x + 1) ∧ y = x)) =
      CountStep (OnBit (fun t v => φ.Eval ![t,v] e) B j) S by rw [this]
  funext t x y
  rw [CountStep, Classical.not_and_iff_not_or_not]
  simp [OnBit]

theorem column_uniform {φ : Semiformula lang ℕ 2}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ)
    (k S K h B : V) (e : ℕ → V) :
    level.DefinableRel₃ (Column (fun t v => φ.Eval ![t,v] e) k S K h B d) := by
  apply (Bounding.definable_of_hierarchy (column_bounded hφ d) (sumEnv k S K h B e)).of_iff
  intro v
  simpa [← Matrix.fun_eq_vec_three] using
    (eval_columnFormula φ d k S K h B (v 0) (v 1) (v 2) e).symm

def carryStepFormula (φ : Semiformula lang ℕ 2) (d : ℕ) :
    Semiformula lang ℕ 3 :=
  “j x y. ∃ z < &2, !(Rew.shift ▹ columnFormula φ d) j &0 z ∧ !(Semiformula.lMap embed divDef.val) y (x + z) 2”

def carryFormula (φ : Semiformula lang ℕ 2) (d : ℕ) :
    Semiformula lang ℕ 3 :=
  expose (n := 2) “j x. x < &2 ∧
    !(iterationFormula (carryStepFormula φ d) d) &1 &2 &3 &4 0 j 0 x”

def sumCore (φ : Semiformula lang ℕ 2) (d : ℕ) :
    Semiformula lang ℕ 3 :=
  “b m y. ∃ l < &4,
    (∀ j < b, ∀ x < &1, !(carryFormula φ d) m j x →
      ∀ z < &1, !(columnFormula φ d) j m z →
        ∃ a < 2, !(Semiformula.lMap embed digitDef.val) a j l ∧ !(Semiformula.lMap embed remDef.val) a (x + z) 2) ∧
    ∃ c < &1, !(carryFormula φ d) m b c ∧ y = l + &4 * c”

def withSizes (f : Semiformula lang ℕ 3) : Semiformula lang ℕ 8 :=
  “k S K h B b m y.
    !(expose (expose (expose (expose (expose f))))) B h K S k b m y”

def sumFormula (φ : Semiformula lang ℕ 2) (d : ℕ) : Semiformula lang ℕ 8 :=
  withSizes (sumCore φ d)

variable {φ : Semiformula lang ℕ 2}

theorem carry_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (carryFormula φ d) := by
  have ht : ℬ[<, lang].Hierarchy 𝚺 0 (carryStepFormula φ d) := by
    simp [carryStepFormula, column_bounded hφ]
  simp [carryFormula, iteration_bounded ht]

theorem sumCore_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (sumCore φ d) := by
  simp [sumCore, Bounding.Hierarchy.pi_zero_iff_sigma_zero, column_bounded hφ, carry_bounded hφ]

/-- Every fixed depth and bounded summand formula give a bounded sum formula. -/
theorem sum_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (sumFormula φ d) := by
  simp [sumFormula, withSizes, sumCore_bounded hφ]

variable (φ) (d : ℕ) (k S K h B b m j x y : V) (e : ℕ → V)

lemma eval_carryStepFormula :
    (carryStepFormula φ d).Eval ![j,x,y] (m :>ₙ sumEnv k S K h B e) ↔
      CarryStep (fun i => Column (fun t v => φ.Eval ![t,v] e) k S K h B d i m) S j x y := by
  have env : sumEnv k S K h B e 1 = S := rfl
  simp [carryStepFormula, CarryStep, env, eval_columnFormula]

theorem eval_carryFormula :
    (carryFormula φ d).Eval ![m,j,x] (sumEnv k S K h B e) ↔
      Carry (fun i => Column (fun t v => φ.Eval ![t,v] e) k S K h B d i m)
        k S K h d j x := by
  rw [carryFormula, eval_expose]
  have env₀ : sumEnv k S K h B e 0 = k := rfl
  have env₁ : sumEnv k S K h B e 1 = S := rfl
  have env₂ : sumEnv k S K h B e 2 = K := rfl
  have env₃ : sumEnv k S K h B e 3 = h := rfl
  simp [env₀, env₁, env₂, env₃, eval_iterationFormula, Matrix.comp_vecCons'',
    eval_carryStepFormula, Carry]

lemma eval_sumCore :
    (sumCore φ d).Eval ![b,m,y] (sumEnv k S K h B e) ↔
      SumGraph (fun t v => φ.Eval ![t,v] e) k S K h d b B m y := by
  have env₁ : sumEnv k S K h B e 1 = S := rfl
  have env₄ : sumEnv k S K h B e 4 = B := rfl
  have bit : ∀ i l x : V, digit i l = x % 2 ↔ x % 2 = digit i l := fun _ _ _ => eq_comm
  simp [sumCore, env₁, env₄, eval_carryFormula, eval_columnFormula, SumGraph,
    Readout, LowWord, bit]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma eval_withSizes (f : Semiformula lang ℕ 3) (v : Fin 8 → V) :
    (withSizes f).Eval v e ↔
      f.Eval ![v 5,v 6,v 7] (sumEnv (v 0) (v 1) (v 2) (v 3) (v 4) e) := by
  simp [withSizes, Matrix.comp_vecCons'', eval_expose, sumEnv]

theorem eval_sumFormula (v : Fin 8 → V) :
    (sumFormula φ d).Eval v e ↔
      SumGraph (fun t z => φ.Eval ![t,z] e)
        (v 0) (v 1) (v 2) (v 3) d (v 5) (v 4) (v 6) (v 7) := by
  rw [sumFormula, eval_withSizes, eval_sumCore]

/-- Boundedness in the prefix length and output with all other arguments fixed. -/
theorem sum_uniform {ψ : Semiformula lang ℕ 2}
    (hψ : ℬ[<, lang].Hierarchy 𝚺 0 ψ) :
    level.DefinableRel (SumGraph (fun t z => ψ.Eval ![t,z] e) k S K h d b B) := by
  let f : Semiformula lang ℕ 2 := “m y. !(Rew.shift ▹ sumCore ψ d) &0 m y”
  have hf : ℬ[<, lang].Hierarchy 𝚺 0 f := by simp [f, sumCore_bounded hψ]
  apply (Bounding.definableRel_of_hierarchy hf (b :>ₙ sumEnv k S K h B e)).of_iff
  intro v
  simp [f, eval_sumCore]

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
