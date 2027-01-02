module

public import AlphaCentauri.ToMathlib.Computability.Primrec.List
public import Foundation.Vorspiel.Matrix

/-!
# Codes of primitive recursive functions

The codes have decidable equality, and their values in `ℕ` are exactly the primitive recursive
functions of Mathlib.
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

/-! ## Decidable equality -/

def hasDecEq : {k : ℕ} → (c d : PrimrecCode k) → Decidable (c = d)
  | _, zero, zero => isTrue rfl
  | _, succ, succ => isTrue rfl
  | _, proj i, proj j => decidable_of_iff (i = j) (by simp)
  | _, comp (m := m₁) g₁ h₁, comp (m := m₂) g₂ h₂ =>
    if e : m₁ = m₂ then by
      subst e
      exact match hasDecEq g₁ g₂, Matrix.decVec h₁ h₂ fun i ↦ hasDecEq (h₁ i) (h₂ i) with
        | isTrue e₁, isTrue e₂ => isTrue (e₁ ▸ e₂ ▸ rfl)
        | isFalse e₁, _ => isFalse (by simp [e₁])
        | _, isFalse e₂ => isFalse (by simp [e₂])
    else isFalse (by simp [e])
  | _, prec g₁ h₁, prec g₂ h₂ =>
    match hasDecEq g₁ g₂, hasDecEq h₁ h₂ with
    | isTrue e₁, isTrue e₂ => isTrue (e₁ ▸ e₂ ▸ rfl)
    | isFalse e₁, _ => isFalse (by simp [e₁])
    | _, isFalse e₂ => isFalse (by simp [e₂])
  | _, zero, proj _ | _, zero, comp _ _
  | _, succ, proj _ | _, succ, comp _ _ | _, succ, prec _ _
  | _, proj _, zero | _, proj _, succ | _, proj _, comp _ _ | _, proj _, prec _ _
  | _, comp _ _, zero | _, comp _ _, succ | _, comp _ _, proj _ | _, comp _ _, prec _ _
  | _, prec _ _, succ | _, prec _ _, proj _ | _, prec _ _, comp _ _ =>
    isFalse (by simp)

instance (k : ℕ) : DecidableEq (PrimrecCode k) := hasDecEq

/-! ## Values in `ℕ` -/

/-- The function on `ℕ` coded by a code. -/
def eval : {k : ℕ} → PrimrecCode k → (Fin k → ℕ) → ℕ
  | _, zero, _ => 0
  | _, succ, v => v 0 + 1
  | _, proj i, v => v i
  | _, comp g h, v => eval g fun i ↦ eval (h i) v
  | _, prec g h, v =>
    Nat.rec (motive := fun _ ↦ ℕ) (eval g (Matrix.vecTail v))
      (fun n r ↦ eval h (n :> r :> Matrix.vecTail v)) (Matrix.vecHead v)

section eval

variable {m k : ℕ}

@[simp, grind =]
lemma eval_zero (v : Fin 0 → ℕ) : zero.eval v = 0 := rfl

@[simp, grind =]
lemma eval_succ (v : Fin 1 → ℕ) : succ.eval v = v 0 + 1 := rfl

@[simp, grind =]
lemma eval_proj (i : Fin k) (v : Fin k → ℕ) : (proj i).eval v = v i := rfl

@[simp, grind =]
lemma eval_comp (g : PrimrecCode m) (h : Fin m → PrimrecCode k) (v : Fin k → ℕ) :
    (comp g h).eval v = g.eval fun i ↦ (h i).eval v := rfl

lemma eval_vecCons (c : PrimrecCode k) (h : Fin m → PrimrecCode k) (v : Fin k → ℕ) :
    (fun i ↦ ((c :> h) i).eval v) = c.eval v :> fun i ↦ (h i).eval v :=
  Matrix.comp_vecCons' (eval · v) c h

lemma eval_vecEmpty (v : Fin k → ℕ) :
    (fun i ↦ ((![] : Fin 0 → PrimrecCode k) i).eval v) = ![] :=
  Matrix.empty_eq _

lemma eval_comp₁ (g : PrimrecCode 1) (c : PrimrecCode k) (v : Fin k → ℕ) :
    (comp g ![c]).eval v = g.eval ![c.eval v] := by
  simp only [eval_comp, eval_vecCons, eval_vecEmpty]

lemma eval_comp₂ (g : PrimrecCode 2) (c₁ c₂ : PrimrecCode k) (v : Fin k → ℕ) :
    (comp g ![c₁, c₂]).eval v = g.eval ![c₁.eval v, c₂.eval v] := by
  simp only [eval_comp, eval_vecCons, eval_vecEmpty]

lemma eval_comp₃ (g : PrimrecCode 3) (c₁ c₂ c₃ : PrimrecCode k) (v : Fin k → ℕ) :
    (comp g ![c₁, c₂, c₃]).eval v = g.eval ![c₁.eval v, c₂.eval v, c₃.eval v] := by
  simp only [eval_comp, eval_vecCons, eval_vecEmpty]

variable (g : PrimrecCode k) (h : PrimrecCode (k + 2)) (v : Fin k → ℕ)

@[simp, grind =]
lemma eval_prec_zero : (prec g h).eval (0 :> v) = g.eval v := rfl

@[simp, grind =]
lemma eval_prec_succ (n : ℕ) :
    (prec g h).eval ((n + 1) :> v) = h.eval (n :> (prec g h).eval (n :> v) :> v) := rfl

variable {g h} in
/-- A function satisfying the recursion equations of `prec g h` is its value. -/
lemma eval_prec_eq {f : (Fin (k + 1) → ℕ) → ℕ} (zero : ∀ v, f (0 :> v) = g.eval v)
    (succ : ∀ v n, f ((n + 1) :> v) = h.eval (n :> f (n :> v) :> v)) (v : Fin (k + 1) → ℕ) :
    (prec g h).eval v = f v := by
  rw [← Matrix.cons_head_tail v]
  induction Matrix.vecHead v <;> simp_all

end eval

/-! ## The values are the primitive recursive functions -/

lemma primrec'_eval : {k : ℕ} → (c : PrimrecCode k) → Nat.Primrec' fun v ↦ c.eval v.get
  | _, zero => .zero
  | _, succ => Nat.Primrec'.succ.of_eq fun v ↦ by simp [List.Vector.get_zero]
  | _, proj i => .get i
  | _, comp g h => .comp_get (primrec'_eval g) fun i ↦ primrec'_eval (h i)
  | _, prec g h => (Nat.Primrec'.prec (primrec'_eval g) (primrec'_eval h)).of_eq fun v ↦ by
    obtain ⟨n, v, rfl⟩ := v.exists_eq_cons
    simp only [List.Vector.head_cons, List.Vector.tail_cons, List.Vector.get_cons]
    rfl

lemma exists_eval_eq_of_primrec' {k : ℕ} {f : List.Vector ℕ k → ℕ} (hf : Nat.Primrec' f) :
    ∃ c : PrimrecCode k, ∀ v, c.eval v.get = f v := by
  induction hf with
  | zero => exact ⟨zero, fun _ ↦ rfl⟩
  | succ => exact ⟨succ, fun v ↦ by simp [List.Vector.get_zero]⟩
  | get i => exact ⟨proj i, fun _ ↦ rfl⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    choose d hd using ihg
    exact ⟨comp c d, fun v ↦ by simp [hd, ← hc]⟩
  | prec _ _ ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    obtain ⟨d, hd⟩ := ihg
    use prec c d
    intro v
    obtain ⟨n, v, rfl⟩ := v.exists_eq_cons
    simp only [List.Vector.head_cons, List.Vector.tail_cons, List.Vector.get_cons, ← hc, ← hd]
    rfl

/-- The functions coded by a `PrimrecCode` are exactly the primitive recursive functions. -/
theorem exists_eval_eq_iff_primrec' {k : ℕ} {f : (Fin k → ℕ) → ℕ} :
    (∃ c : PrimrecCode k, c.eval = f) ↔ Nat.Primrec' fun v ↦ f v.get := by
  constructor
  · rintro ⟨c, rfl⟩
    exact primrec'_eval c
  · intro hf
    obtain ⟨c, hc⟩ := exists_eval_eq_of_primrec' hf
    use c
    funext v
    simpa using hc (List.Vector.ofFn v)

end PrimrecCode
