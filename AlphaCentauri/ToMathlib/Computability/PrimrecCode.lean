module

public import Mathlib.Data.Fin.VecNotation

/-!
# Codes of primitive recursive functions
-/

@[expose] public section

/-- Codes of primitive recursive functions of `k` arguments, built from zero, successor and
projections by composition and primitive recursion. The first argument of `prec g h` is the
recursion variable, and `h` takes the recursion variable and the previous value before the
parameters. -/
inductive PrimrecCode : ℕ → Type
  | zero : PrimrecCode 0
  | succ : PrimrecCode 1
  | proj {k} (i : Fin k) : PrimrecCode k
  | comp {m k} (g : PrimrecCode m) (h : Fin m → PrimrecCode k) : PrimrecCode k
  | prec {k} (g : PrimrecCode k) (h : PrimrecCode (k + 2)) : PrimrecCode (k + 1)

namespace PrimrecCode

/-- Addition, by recursion on the second argument: `x + 0 = x` and `x + (y + 1) = (x + y) + 1`. -/
def add : PrimrecCode 2 := comp (prec (proj 0) (comp succ ![proj 1])) ![proj 1, proj 0]

/-- Multiplication, by recursion on the second argument: `x * 0 = 0` and
`x * (y + 1) = x * y + x`. -/
def mul : PrimrecCode 2 :=
    comp (prec (comp zero ![]) (comp add ![proj 1, proj 2])) ![proj 1, proj 0]

/-- The predecessor: `pred 0 = 0` and `pred (x + 1) = x`. -/
def pred : PrimrecCode 1 := prec zero (proj 0)

/-- Truncated subtraction, by recursion on the second argument: `x ∸ 0 = x` and
`x ∸ (y + 1) = pred (x ∸ y)`. -/
def tsub : PrimrecCode 2 := comp (prec (proj 0) (comp pred ![proj 1])) ![proj 1, proj 0]

/-- Definition by cases on zero: `ifZero 0 a b = a` and `ifZero (c + 1) a b = b`. -/
def ifZero : PrimrecCode 3 := prec (proj 0) (proj 3)

/-- The bounded search for a zero of `e`: `boundedSearch e (u, x)` is the least `z < u` with
`e (z, x) = 0`, and `u` if there is none. -/
def boundedSearch {k} (e : PrimrecCode (k + 1)) : PrimrecCode (k + 1) :=
  prec (comp zero ![])
    (comp ifZero ![comp e (Matrix.vecCons (proj 1) fun i ↦ proj i.succ.succ), proj 1,
      comp succ ![proj 0]])

end PrimrecCode
