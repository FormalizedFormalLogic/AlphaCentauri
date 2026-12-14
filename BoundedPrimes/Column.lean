import BoundedPrimes.BitCount
import BoundedPrimes.IterationSchema

/-!
Each column of the sum is counted by the same bounded formula. The bit
position is an argument, so the carry machine can vary it at every step.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- Turn the first free variable into the first argument of a formula. -/
def expose {n : ℕ} (φ : ArithmeticSemiformula ℕ n) : ArithmeticSemiformula ℕ (n + 1) :=
  Rew.rewrite (fun i : ℕ => Nat.casesOn i (#0) (fun j => &j)) ▹ (Rew.bShift ▹ φ)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma eval_expose {n : ℕ} (φ : ArithmeticSemiformula ℕ n) (v : Fin n → V)
    (a : V) (e : ℕ → V) :
    (expose φ).Eval (a :> v) e ↔ φ.Eval v (a :>ₙ e) := by
  rw [expose, Semiformula.eval_rewrite, Semiformula.eval_bShift]
  apply iff_of_eq
  congr 2
  funext i
  cases i <;> simp

@[simp] theorem expose_bounded {n : ℕ} {φ : ArithmeticSemiformula ℕ n} :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (expose φ) ↔ ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ := by
  simp [expose]

/-- Graph convention for the summands. Only values in the rectangle matter. -/
def Entries (F : V → V → Prop) (N B : V) : Prop :=
  ∀ t < N, ∃! v, v < B ∧ F t v

def OnBit (F : V → V → Prop) (B j t : V) : Prop :=
  ∃ v < B, F t v ∧ digit j v = 1

/-- Count the ones in column j of the first m terms. -/
def Column (F : V → V → Prop) (k S K h B : V) (d : ℕ) (j m y : V) : Prop :=
  BitCount (OnBit F B j) k S K h d m y

variable {F : V → V → Prop} {k S K h B N j m x y : V} {d : ℕ}

instance onBit_definable [𝚺ᴬ₀.DefinableRel F] (B j : V) :
    𝚺ᴬ₀.DefinablePred (OnBit F B j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold OnBit
  definability

theorem column_total [𝚺ᴬ₀.DefinableRel F] (s : Short k S K h d N)
    (hm : m ≤ N) (j : V) : ∃! y, Column F k S K h B d j m y :=
  count_total s hm

theorem column_next [𝚺ᴬ₀.DefinableRel F] (s : Short k S K h d N)
    (rows : Entries F N B) (hm : m < N) (hx : x < B) (hf : F m x)
    (hy : Column F k S K h B d j m y) :
    Column F k S K h B d j (m + 1) (y + digit j x) := by
  have next := count_recurrence s hm hy
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j x) with e | e
  · have off : ¬ OnBit F B j m := by
      rintro ⟨v, hv, hfv, he⟩
      rw [(rows m hm).unique ⟨hv, hfv⟩ ⟨hx, hf⟩, e] at he
      exact zero_ne_one he
    rw [e, add_zero]
    exact next.2 off
  · rw [e]
    exact next.1 ⟨x, hx, hf, e⟩

/-- Reserve the first six free positions for j, k, S, K, h, B. -/
def liftSix {n : ℕ} (φ : ArithmeticSemiformula ℕ n) : ArithmeticSemiformula ℕ n :=
  Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ φ)))))

def columnStepFormula (φ : ArithmeticSemiformula ℕ 2) : ArithmeticSemiformula ℕ 3 :=
  “t x y. ((∃ v < &5, !(liftSix φ) t v ∧ !digitDef 1 &0 v) ∧ x + 1 < &2 ∧ y = x + 1) ∨
    (¬((∃ v < &5, !(liftSix φ) t v ∧ !digitDef 1 &0 v) ∧ x + 1 < &2) ∧ y = x)”

def columnFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) : ArithmeticSemiformula ℕ 3 :=
  expose (n := 2) “m y. y < &2 ∧
    !(iterationFormula (columnStepFormula φ) d) &1 &2 &3 &4 0 m 0 y”

theorem column_bounded {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (columnFormula φ d) := by
  have hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (columnStepFormula φ) := by
    simp [columnStepFormula, liftSix, Bounding.Hierarchy.pi_zero_iff_sigma_zero, hφ]
  simp [columnFormula, iteration_bounded hs]

def sumEnv (k S K h B : V) (e : ℕ → V) : ℕ → V :=
  k :>ₙ S :>ₙ K :>ₙ h :>ₙ B :>ₙ e

theorem eval_columnFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ)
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

theorem column_uniform {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ)
    (k S K h B : V) (e : ℕ → V) :
    𝚺ᴬ₀.DefinableRel₃ (Column (fun t v => φ.Eval ![t,v] e) k S K h B d) := by
  apply (Bounding.definable_of_hierarchy (column_bounded hφ d) (sumEnv k S K h B e)).of_iff
  intro v
  simpa [← Matrix.fun_eq_vec_three] using
    (eval_columnFormula φ d k S K h B (v 0) (v 1) (v 2) e).symm

end FFL.FirstOrder.Arithmetic.BoundedPrimes
