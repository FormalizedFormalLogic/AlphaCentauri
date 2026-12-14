import BoundedPrimes.Relativized.Schedules
import BoundedPrimes.Relativized.Interpretation
import BoundedPrimes.ShortIntervals

/-! The original arithmetic formulas for the first design. The selection
and counting arguments are shared with the proof for arbitrary predicates. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Relativized.Proof (Agrees truthBit CountOf ListOK Chosen FirstSizes choose_design
  firstThreshold firstScale firstBits firstAlphabet ceilingLog first_threshold first_design)

-- This sentence has no oracle. Interpret the predicate by the empty relation
-- to reuse the design and counting results for the expanded language.
local instance emptyDesignOracle {M : Type*} : Relativized.Oracle M := ⟨fun _ _ => False⟩

local instance emptyDesignInduction {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
    M↓[Relativized.lang] ⊧* Relativized.scheme := by
  apply Relativized.scheme_of_definable
  change 𝚺ᴬ₀.Definable (fun _ : Fin 2 → M => False)
  infer_instance

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def dropFormula : ArithmeticSemiformula ℕ 3 :=
  “y z i. (∃ u <⁺ z, !exponentialDef i u ∧ !divDef y z u) ∨
    ((¬∃ u <⁺ z, !exponentialDef i u) ∧ y = 0)”

def symbolFormula : ArithmeticSemiformula ℕ 5 :=
  “y k Q z i. ∃ v <⁺ z, !dropFormula v z (k*i) ∧ !remDef y v Q”

def equalSymbol : ArithmeticSemiformula ℕ 5 :=
  “k Q x y i. ∃ v <⁺ x, !symbolFormula v k Q x i ∧ !symbolFormula v k Q y i”

def agreeBit : ArithmeticSemiformula ℕ 2 :=
  “i v. (v = 1 ∧ !equalSymbol &0 &1 &2 &3 i) ∨
    (v = 0 ∧ ¬!equalSymbol &0 &1 &2 &3 i)”

theorem symbol_bounded : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 symbolFormula := by
  simp [symbolFormula, dropFormula, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem agreeBit_bounded : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 agreeBit := by
  simp [agreeBit, equalSymbol, symbol_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

lemma drop_le (z i : V) : dropBits z i ≤ z := by
  rcases (drop_graph z i _).mp rfl with ⟨_, _, _, eq⟩ | ⟨_, eq⟩ <;> simp [eq]

lemma slot_le (k Q z i : V) : slot k Q z i ≤ z :=
  (mod_le _ _).trans (drop_le z (k*i))

lemma eval_dropFormula (v : Fin 3 → V) (env : ℕ → V) :
    dropFormula.Eval v env ↔ v 0 = dropBits (v 1) (v 2) := by
  simp [dropFormula, Semiformula.eval_substs, drop_graph, ShiftValue]

theorem eval_symbolFormula (v : Fin 5 → V) (env : ℕ → V) :
    symbolFormula.Eval v env ↔ v 0 = slot (v 1) (v 2) (v 3) (v 4) := by
  simp [symbolFormula, Semiformula.eval_substs, eval_dropFormula, slot, drop_le]

lemma eval_equalSymbol (v : Fin 5 → V) (env : ℕ → V) :
    equalSymbol.Eval v env ↔ Agrees (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [equalSymbol, Semiformula.eval_substs, eval_symbolFormula, Agrees]
  intro h
  rw [h]
  exact slot_le _ _ _ _

theorem eval_agreeBit (k Q x y i v : V) (env : ℕ → V) :
    agreeBit.Eval ![i,v] (k :>ₙ Q :>ₙ x :>ₙ y :>ₙ env) ↔
      v = truthBit (Agrees k Q x y i) := by
  by_cases h : Agrees k Q x y i <;>
    simp [agreeBit, eval_equalSymbol, Semiformula.eval_substs, truthBit, h]

variable {a : ℕ} {X w : V} {P : V → Prop}

theorem counted_iff [𝚺ᴬ₀.DefinablePred P]
    {φ : ArithmeticSemiformula ℕ 2} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ)
    (env : ℕ → V) (eq : ∀ i v, φ.Eval ![i,v] env ↔ v = truthBit (P i))
    (h : Relativized.Proof.CountRoom X a) (short : w ≤ (log X)^a) (u : V) :
    PolySum (fun i v => φ.Eval ![i,v] env) a 0 X w u ↔ CountOf w P u := by
  simpa only [Relativized.eval_embed] using
    Relativized.Proof.counted_iff (P := P) (Relativized.lift_bounded hφ) env
      (fun i v => (Relativized.eval_embed _ _ _).trans (eq i v)) h short u

def agreementFormula (a : ℕ) : ArithmeticSemiformula ℕ 7 :=
  “k Q x y X w u. !(expose (expose (expose (expose (polyFormula agreeBit a 0)))))
    y x Q k X w u”

theorem agreement_bounded (a : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (agreementFormula a) := by
  simp [agreementFormula, poly_bounded agreeBit_bounded]

theorem eval_agreementFormula (h : Relativized.Proof.CountRoom X a) (short : w ≤ (log X)^a)
    (k Q x y u : V) (env : ℕ → V) :
    (agreementFormula a).Eval ![k,Q,x,y,X,w,u] env ↔ CountOf w (Agrees k Q x y) u := by
  have : 𝚺ᴬ₀.DefinablePred (Agrees k Q x y) := by
    unfold Agrees
    definability
  simp only [agreementFormula, Semiformula.eval_substs]
  simpa [eval_expose, eval_polyFormula, Matrix.comp_vecCons''] using
    counted_iff (P := Agrees k Q x y) agreeBit_bounded
      (k :>ₙ Q :>ₙ x :>ₙ y :>ₙ env) (fun i v => eval_agreeBit k Q x y i v env) h short u

def listFormula (a : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “X k Q w n B e z. ∀ j < n, ∀ l < j, ∃ u < e,
    ∃ x <⁺ z, !symbolFormula x (k*w) B z l ∧
    ∃ y <⁺ z, !symbolFormula y (k*w) B z j ∧
    !(agreementFormula a) k Q x y X w u”

theorem list_bounded (a : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (listFormula a) := by
  simp [listFormula, symbol_bounded, agreement_bounded]

theorem eval_listFormula (h : Relativized.Proof.CountRoom X a) (short : w ≤ (log X)^a)
    (k Q n B e z : V) (env : ℕ → V) :
    (listFormula a).Eval ![X,k,Q,w,n,B,e,z] env ↔ ListOK k Q w n B e z := by
  simp [listFormula, Semiformula.eval_substs, Matrix.comp_vecCons'', eval_symbolFormula, slot_le,
    eval_agreementFormula h short, ListOK]

def chosenFormula (a : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “X k Q w n e B z. B < X + 1 ∧ !exponentialDef (k*w) B ∧
    (∃ T <⁺ X, !exponentialDef (k*w*n) T ∧ z < T) ∧
    !(listFormula a) X k Q w n B e z ∧
    ∀ y < z, ¬!(listFormula a) X k Q w n B e y”

theorem chosen_bounded (a : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (chosenFormula a) := by
  simp [chosenFormula, list_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem eval_chosenFormula (h : Relativized.Proof.CountRoom X a) (short : w ≤ (log X)^a)
    (k Q n e B z : V) (env : ℕ → V) :
    (chosenFormula a).Eval ![X,k,Q,w,n,e,B,z] env ↔ Chosen X k Q w n e B z := by
  simp [chosenFormula, Semiformula.eval_substs, Matrix.comp_vecCons'',
    eval_listFormula h short, Chosen, le_iff_lt_succ]

variable {p : ℕ} {k Q n L e : V}

def FirstResult (X L k Q w n e : V) (p : ℕ) : Prop :=
  w ≤ (log X)^(2*p) ∧ w*Q ≤ L*(p : V) ∧
  (∃ S ≤ (log X)^(2*p), Exponential (w*Q) S) ∧
  (∃ E ≤ X, Exponential e E ∧ (n*E)^3 ≤ (log X)^2) ∧
  ∃ B ≤ X, ∃ z < X, Chosen X k Q w n e B z ∧
    ∀ C ≤ X, ∀ y < X, Chosen X k Q w n e C y → C = B ∧ y = z

theorem first_result (room : Relativized.Proof.CountRoom X (2*p)) (kp : 0 < k) (hq : Exponential k Q)
    (ew : e ≤ w) (sz : FirstSizes X L n w k Q e p) : FirstResult X L k Q w n e p := by
  obtain ⟨short, B, l, z, hz, ok, unique⟩ := choose_design room kp hq sz
  obtain ⟨E, pe, b⟩ := sz.table
  obtain ⟨S, ps, ls⟩ := sz.seeds
  have le : E ≤ X := (pe.monotone_le ok.2.1 (ew.trans (le_mul_self_of_pos_left kp))).trans l
  exact ⟨short, sz.length, ⟨S, ls, ps⟩, ⟨E, le, pe, b⟩, B, l, z, hz, ok, unique⟩

def resultFormula (p : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “X H L k Q w n e.
    w < (!(powerTerm (2*p)) H) + 1 ∧ w*Q < L*↑p + 1 ∧
    (∃ S <⁺ (!(powerTerm (2*p)) H), !exponentialDef (w*Q) S) ∧
    (∃ E <⁺ X, !exponentialDef e E ∧ (n*E)*(n*E)*(n*E) < H*H+1) ∧
    ∃ B <⁺ X, ∃ z < X, !(chosenFormula (2*p)) X k Q w n e B z ∧
      ∀ C <⁺ X, ∀ y < X, !(chosenFormula (2*p)) X k Q w n e C y → C = B ∧ y = z”

theorem result_bounded (p : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (resultFormula p) := by
  simp [resultFormula, chosen_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem eval_resultFormula (room : Relativized.Proof.CountRoom X (2*p))
    (L k Q w n e : V) (env : ℕ → V) :
    (resultFormula p).Eval ![X,log X,L,k,Q,w,n,e] env ↔ FirstResult X L k Q w n e p := by
  have cube (y : V) : y^3 = y*y*y := by rw [pow_succ, sq]
  by_cases short : w ≤ (log X)^(2*p)
  · simp [resultFormula, Semiformula.eval_substs, Matrix.comp_vecCons'', Semiterm.val_substs,
      val_powerTerm, numeral_eq_natCast, eval_chosenFormula room short, FirstResult,
      cube, sq, le_iff_lt_succ]
  · have ne := mt le_iff_lt_succ.mpr short
    simp [resultFormula, Semiformula.eval_substs, Semiterm.val_substs, val_powerTerm,
      FirstResult, ne, short]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
