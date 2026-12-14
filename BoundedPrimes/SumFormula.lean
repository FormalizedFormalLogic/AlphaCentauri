import BoundedPrimes.Sum

/-!
Bounded formula for the sum in §1.1. In the intermediate formulas the
environment reserves positions for k,S,K,h,B and, inside the carry,
the prefix length m. The final formula exposes all six positions.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def carryStepFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) :
    ArithmeticSemiformula ℕ 3 :=
  “j x y. ∃ z < &2, !(Rew.shift ▹ columnFormula φ d) j &0 z ∧ !divDef y (x + z) 2”

def carryFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) :
    ArithmeticSemiformula ℕ 3 :=
  expose (n := 2) “j x. x < &2 ∧
    !(iterationFormula (carryStepFormula φ d) d) &1 &2 &3 &4 0 j 0 x”

def sumCore (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) :
    ArithmeticSemiformula ℕ 3 :=
  “b m y. ∃ l < &4,
    (∀ j < b, ∀ x < &1, !(carryFormula φ d) m j x →
      ∀ z < &1, !(columnFormula φ d) j m z →
        ∃ a < 2, !digitDef a j l ∧ !remDef a (x + z) 2) ∧
    ∃ c < &1, !(carryFormula φ d) m b c ∧ y = l + &4 * c”

def withSizes (f : ArithmeticSemiformula ℕ 3) : ArithmeticSemiformula ℕ 8 :=
  “k S K h B b m y.
    !(expose (expose (expose (expose (expose f))))) B h K S k b m y”

def sumFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) : ArithmeticSemiformula ℕ 8 :=
  withSizes (sumCore φ d)

variable {φ : ArithmeticSemiformula ℕ 2}

theorem carry_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (carryFormula φ d) := by
  have ht : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (carryStepFormula φ d) := by
    simp [carryStepFormula, column_bounded hφ]
  simp [carryFormula, iteration_bounded ht]

theorem sumCore_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (sumCore φ d) := by
  simp [sumCore, Bounding.Hierarchy.pi_zero_iff_sigma_zero, column_bounded hφ, carry_bounded hφ]

/-- Every fixed depth and bounded summand formula give a bounded sum formula. -/
theorem sum_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (sumFormula φ d) := by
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
lemma eval_withSizes (f : ArithmeticSemiformula ℕ 3) (v : Fin 8 → V) :
    (withSizes f).Eval v e ↔
      f.Eval ![v 5,v 6,v 7] (sumEnv (v 0) (v 1) (v 2) (v 3) (v 4) e) := by
  simp [withSizes, Matrix.comp_vecCons'', eval_expose, sumEnv]

theorem eval_sumFormula (v : Fin 8 → V) :
    (sumFormula φ d).Eval v e ↔
      SumGraph (fun t z => φ.Eval ![t,z] e)
        (v 0) (v 1) (v 2) (v 3) d (v 5) (v 4) (v 6) (v 7) := by
  rw [sumFormula, eval_withSizes, eval_sumCore]

/-- Boundedness in the prefix length and output with all other arguments fixed. -/
theorem sum_uniform {ψ : ArithmeticSemiformula ℕ 2}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ) :
    𝚺ᴬ₀.DefinableRel (SumGraph (fun t z => ψ.Eval ![t,z] e) k S K h d b B) := by
  let f : ArithmeticSemiformula ℕ 2 := “m y. !(Rew.shift ▹ sumCore ψ d) &0 m y”
  have hf : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 f := by simp [f, sumCore_bounded hψ]
  apply (Bounding.definableRel_of_hierarchy hf (b :>ₙ sumEnv k S K h B e)).of_iff
  intro v
  simp [f, eval_sumCore]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
