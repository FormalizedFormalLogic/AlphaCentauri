module

public import Mathlib.Data.Nat.Notation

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
