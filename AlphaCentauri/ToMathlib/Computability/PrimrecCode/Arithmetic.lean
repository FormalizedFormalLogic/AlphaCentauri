module

public import AlphaCentauri.ToMathlib.Computability.PrimrecCode.Basic
public import AlphaCentauri.ToMathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Dist

/-!
# Codes of primitive recursive operations

Arithmetical operations, definition by cases, the pairing function, lists, course-of-values
recursion and bounded sums, with their values in `ℕ`.
-/

@[expose] public section

namespace PrimrecCode

open Encodable

variable {k : ℕ}

/-! ## Arithmetical operations -/

/-- The constant function with value `n`. -/
def const (k : ℕ) : ℕ → PrimrecCode k
  | 0 => comp zero ![]
  | n + 1 => comp succ ![const k n]

@[simp, grind =]
lemma eval_const (n : ℕ) (v : Fin k → ℕ) : (const k n).eval v = n := by
  induction n <;> simp_all [const]

/-- Addition, by recursion on the second argument: `x + 0 = x` and `x + (y + 1) = (x + y) + 1`. -/
def add : PrimrecCode 2 := comp (prec (proj 0) (comp succ ![proj 1])) ![proj 1, proj 0]

@[simp, grind =]
lemma eval_add (v : Fin 2 → ℕ) : add.eval v = v 0 + v 1 :=
  eval_prec_eq (f := fun v ↦ v 1 + v 0) (by simp) (by simp [Nat.add_assoc]) _

/-- Multiplication, by recursion on the second argument: `x * 0 = 0` and
`x * (y + 1) = x * y + x`. -/
def mul : PrimrecCode 2 :=
    comp (prec (comp zero ![]) (comp add ![proj 1, proj 2])) ![proj 1, proj 0]

@[simp, grind =]
lemma eval_mul (v : Fin 2 → ℕ) : mul.eval v = v 0 * v 1 :=
  eval_prec_eq (f := fun v ↦ v 1 * v 0) (by simp) (by simp [Nat.mul_succ]) _

/-- The predecessor: `pred 0 = 0` and `pred (x + 1) = x`. -/
def pred : PrimrecCode 1 := prec zero (proj 0)

@[simp, grind =]
lemma eval_pred (v : Fin 1 → ℕ) : pred.eval v = v 0 - 1 :=
  eval_prec_eq (f := fun v ↦ v 0 - 1) (by simp) (by simp) _

/-- Truncated subtraction, by recursion on the second argument: `x ∸ 0 = x` and
`x ∸ (y + 1) = pred (x ∸ y)`. -/
def tsub : PrimrecCode 2 := comp (prec (proj 0) (comp pred ![proj 1])) ![proj 1, proj 0]

@[simp, grind =]
lemma eval_tsub (v : Fin 2 → ℕ) : tsub.eval v = v 0 - v 1 :=
  eval_prec_eq (f := fun v ↦ v 1 - v 0) (by simp) (by simp [Nat.sub_sub]) _

/-- The distance `(x ∸ y) + (y ∸ x)`, which is zero if and only if `x = y`. -/
def dist : PrimrecCode 2 := comp add ![tsub, comp tsub ![proj 1, proj 0]]

@[simp, grind =]
lemma eval_dist (v : Fin 2 → ℕ) : dist.eval v = Nat.dist (v 0) (v 1) := by
  simp [dist, Nat.dist]

/-! ## Definition by cases -/

/-- Definition by cases on zero: `ifZero 0 a b = a` and `ifZero (c + 1) a b = b`. -/
def ifZero : PrimrecCode 3 := prec (proj 0) (proj 3)

@[simp, grind =]
lemma eval_ifZero (v : Fin 3 → ℕ) : ifZero.eval v = if v 0 = 0 then v 1 else v 2 :=
  eval_prec_eq (f := fun v ↦ if v 0 = 0 then v 1 else v 2) (by simp) (by simp) _

/-- Definition by cases on equality: `ifEq x y a b` is `a` if `x = y`, and `b` otherwise. -/
def ifEq : PrimrecCode 4 := comp ifZero ![comp dist ![proj 0, proj 1], proj 2, proj 3]

@[simp, grind =]
lemma eval_ifEq (v : Fin 4 → ℕ) : ifEq.eval v = if v 0 = v 1 then v 2 else v 3 := by
  have h : Nat.dist (v 0) (v 1) = 0 ↔ v 0 = v 1 := ⟨Nat.eq_of_dist_eq_zero, Nat.dist_eq_zero⟩
  simp [ifEq, h]

/-- Definition by cases on the order: `ifLT x y a b` is `a` if `x < y`, and `b` otherwise. -/
def ifLT : PrimrecCode 4 :=
  comp ifZero ![comp tsub ![comp succ ![proj 0], proj 1], proj 2, proj 3]

@[simp, grind =]
lemma eval_ifLT (v : Fin 4 → ℕ) : ifLT.eval v = if v 0 < v 1 then v 2 else v 3 := by
  simp [ifLT, Nat.sub_eq_zero_iff_le, Nat.succ_le_iff]

/-- The bounded search for a zero of `e`: `boundedSearch e (u, x)` is the least `z < u` with
`e (z, x) = 0`, and `u` if there is none. -/
def boundedSearch {k} (e : PrimrecCode (k + 1)) : PrimrecCode (k + 1) :=
  prec (comp zero ![])
    (comp ifZero ![comp e (Matrix.vecCons (proj 1) fun i ↦ proj i.succ.succ), proj 1,
      comp succ ![proj 0]])

/-! ## The pairing function -/

/-- The integer square root. -/
def sqrt : PrimrecCode 1 :=
  prec zero (comp ifLT ![comp succ ![proj 0], comp mul ![comp succ ![proj 1], comp succ ![proj 1]],
    proj 1, comp succ ![proj 1]])

@[simp, grind =]
lemma eval_sqrt (v : Fin 1 → ℕ) : sqrt.eval v = Nat.sqrt (v 0) :=
  eval_prec_eq (f := fun v ↦ Nat.sqrt (v 0)) (by simp) (by simp [Nat.sqrt_add_one]) _

/-- The pairing function `Nat.pair`. -/
def pair : PrimrecCode 2 :=
  comp ifLT ![proj 0, proj 1, comp add ![comp mul ![proj 1, proj 1], proj 0],
    comp add ![comp add ![comp mul ![proj 0, proj 0], proj 0], proj 1]]

@[simp, grind =]
lemma eval_pair (v : Fin 2 → ℕ) : pair.eval v = Nat.pair (v 0) (v 1) := by
  simp [pair, Nat.pair]

/-- The first projection of the pairing function. -/
def unpairFst : PrimrecCode 1 :=
  let r := comp tsub ![proj 0, comp mul ![sqrt, sqrt]]
  comp ifLT ![r, sqrt, r, sqrt]

@[simp, grind =]
lemma eval_unpairFst (v : Fin 1 → ℕ) : unpairFst.eval v = (Nat.unpair (v 0)).1 := by
  simp [unpairFst, Nat.unpair, apply_ite Prod.fst]

/-- The second projection of the pairing function. -/
def unpairSnd : PrimrecCode 1 :=
  let r := comp tsub ![proj 0, comp mul ![sqrt, sqrt]]
  comp ifLT ![r, sqrt, sqrt, comp tsub ![r, sqrt]]

@[simp, grind =]
lemma eval_unpairSnd (v : Fin 1 → ℕ) : unpairSnd.eval v = (Nat.unpair (v 0)).2 := by
  simp [unpairSnd, Nat.unpair, apply_ite Prod.snd]

/-! ## Lists -/

/-- `drop (n, l)` is the code of the list coded by `l` without its first `n` entries. -/
def drop : PrimrecCode 2 := prec (proj 0) (comp unpairSnd ![comp pred ![proj 1]])

@[simp, grind =]
lemma eval_drop (n : ℕ) (l : List ℕ) : drop.eval ![n, encode l] = encode (l.drop n) := by
  induction n with
  | zero => simp [drop]
  | succ n ih =>
    rw [drop, eval_prec_succ, ← drop, ih, ← List.tail_drop]
    cases l.drop n <;> simp

/-- `getD (l, n)` is the entry `n` of the list coded by `l`, and `0` if there is none. -/
def getD : PrimrecCode 2 := comp unpairFst ![comp pred ![comp drop ![proj 1, proj 0]]]

@[simp, grind =]
lemma eval_getD (l : List ℕ) (n : ℕ) : getD.eval ![encode l, n] = l.getD n 0 := by
  rw [getD, eval_comp₁, eval_comp₁, eval_comp₂, List.getD_eq_getElem?_getD, ← List.head?_drop]
  change unpairFst.eval ![pred.eval ![drop.eval ![n, encode l]]] = _
  rw [eval_drop]
  cases l.drop n <;> simp

/-! ## Course-of-values recursion -/

/-- `strongRecTable e (n, x)` is the code of the list of the values of `strongRec e` at
`(n - 1, x), …, (0, x)`. -/
def strongRecTable (e : PrimrecCode (k + 2)) : PrimrecCode (k + 1) :=
  prec (comp zero ![]) (comp succ ![comp pair ![e, proj 1]])

/-- The function defined by course-of-values recursion with the step `e`, which takes the recursion
variable and the code of the list of the previous values, latest first, before the parameters. -/
def strongRec (e : PrimrecCode (k + 2)) : PrimrecCode (k + 1) :=
  comp e (proj 0 :> strongRecTable e :> fun i ↦ proj i.succ)

section strongRec

variable (e : PrimrecCode (k + 2)) (n : ℕ) (v : Fin k → ℕ)

lemma eval_strongRec_eq_eval_strongRecTable :
    (strongRec e).eval (n :> v) = e.eval (n :> (strongRecTable e).eval (n :> v) :> v) := by
  simp [strongRec, eval_vecCons]

lemma eval_strongRecTable :
    (strongRecTable e).eval (n :> v) =
      encode ((List.range n).map fun m ↦ (strongRec e).eval (m :> v)).reverse := by
  induction n with
  | zero => simp [strongRecTable]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, strongRecTable, eval_prec_succ,
      ← strongRecTable, ih]
    simp [eval_strongRec_eq_eval_strongRecTable, ih]

/-- The recursion equation of `strongRec e`. -/
lemma eval_strongRec :
    (strongRec e).eval (n :> v) = e.eval
      (n :> encode ((List.range n).map fun m ↦ (strongRec e).eval (m :> v)).reverse :> v) := by
  rw [eval_strongRec_eq_eval_strongRecTable, eval_strongRecTable]

end strongRec

/-- `lookup (l, n, m)` is the value at `m < n` in the list coded by `l` of the values at
`n - 1, …, 0`. -/
def lookup : PrimrecCode 3 := comp getD ![proj 0, comp tsub ![comp pred ![proj 1], proj 2]]

lemma eval_lookup (f : ℕ → ℕ) {n m : ℕ} (h : m < n) :
    lookup.eval ![encode ((List.range n).map f).reverse, n, m] = f m := by
  rw [lookup, eval_comp₂, eval_comp₂, eval_comp₁]
  have h₁ : n - 1 - (n - 1 - m) = m := by omega
  have h₂ : n - 1 - m < n := by omega
  simp [h₁, h₂]

/-! ## Bounded sums -/

/-- The sum of the values of `e` at `(0, x), …, (n - 1, x)`. -/
def boundedSum (e : PrimrecCode (k + 1)) : PrimrecCode (k + 1) :=
  prec (comp zero ![]) (comp add ![proj 1, comp e (proj 0 :> fun i ↦ proj i.succ.succ)])

@[simp, grind =]
lemma eval_boundedSum (e : PrimrecCode (k + 1)) (n : ℕ) (v : Fin k → ℕ) :
    (boundedSum e).eval (n :> v) = ∑ m ∈ Finset.range n, e.eval (m :> v) := by
  induction n with
  | zero => simp [boundedSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [boundedSum, eval_vecCons]

end PrimrecCode
