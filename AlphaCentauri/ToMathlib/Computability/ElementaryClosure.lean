module

public import Foundation.Vorspiel.Matrix
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The elementary closure of a family of functions

The closure of a family of functions under composition and bounded primitive recursion.

- [Bek99, §6]
-/

@[expose] public section

namespace Nat

/-- `ElementaryClosure K f` holds when `f` is built from `K` and the basic functions `0`,
successor, projections, addition, truncated subtraction, multiplication, and `2 ^ ·`, by
composition and bounded primitive recursion.
- [Bek99, §6] -/
inductive ElementaryClosure (K : ∀ k, Set ((Fin k → ℕ) → ℕ)) : ∀ {k}, ((Fin k → ℕ) → ℕ) → Prop
  | base {k} {f : (Fin k → ℕ) → ℕ} (hf : f ∈ K k) : ElementaryClosure K f
  | zero : ElementaryClosure K (fun _ : Fin 0 → ℕ ↦ 0)
  | succ : ElementaryClosure K (fun v : Fin 1 → ℕ ↦ v 0 + 1)
  | proj {k} (i : Fin k) : ElementaryClosure K (fun v : Fin k → ℕ ↦ v i)
  | add : ElementaryClosure K (fun v : Fin 2 → ℕ ↦ v 0 + v 1)
  | sub : ElementaryClosure K (fun v : Fin 2 → ℕ ↦ v 0 - v 1)
  | mul : ElementaryClosure K (fun v : Fin 2 → ℕ ↦ v 0 * v 1)
  | exp : ElementaryClosure K (fun v : Fin 1 → ℕ ↦ 2 ^ v 0)
  | comp {k l} {g : (Fin l → ℕ) → ℕ} {h : Fin l → (Fin k → ℕ) → ℕ}
      (hg : ElementaryClosure K g) (hh : ∀ i, ElementaryClosure K (h i)) :
      ElementaryClosure K (fun v : Fin k → ℕ ↦ g fun i ↦ h i v)
  | boundedRec {n} {f : (Fin n → ℕ) → ℕ} {g : (Fin (n + 2) → ℕ) → ℕ} {b : (Fin (n + 1) → ℕ) → ℕ}
      (hf : ElementaryClosure K f) (hg : ElementaryClosure K g) (hb : ElementaryClosure K b)
      (hbound : ∀ v : Fin (n + 1) → ℕ,
        (v 0).rec (f (v ·.succ)) (fun y ih ↦ g (y :> ih :> (v ·.succ))) ≤ b v) :
      ElementaryClosure K
        (fun v : Fin (n + 1) → ℕ ↦ (v 0).rec (f (v ·.succ)) (fun y ih ↦ g (y :> ih :> (v ·.succ))))

/-- The elementary closure of `K`: the family of function classes, one per arity, of the
functions reachable from `K` by `Nat.ElementaryClosure`.
- [Bek99, §6] -/
def elementaryClosure (K : ∀ k, Set ((Fin k → ℕ) → ℕ)) (k : ℕ) : Set ((Fin k → ℕ) → ℕ) :=
  {f | ElementaryClosure K f}


lemma ElementaryClosure.mono {K K' : ∀ k, Set ((Fin k → ℕ) → ℕ)} (h : ∀ k, K k ⊆ K' k) {k : ℕ}
    {f : (Fin k → ℕ) → ℕ} (hf : ElementaryClosure K f) : ElementaryClosure K' f := by
  induction hf with
  | base hf => exact .base (h _ hf)
  | zero => exact .zero
  | succ => exact .succ
  | proj i => exact .proj i
  | add => exact .add
  | sub => exact .sub
  | mul => exact .mul
  | exp => exact .exp
  | comp _ _ ihg ihh => exact .comp ihg ihh
  | boundedRec _ _ _ hbound ihf ihg ihb => exact .boundedRec ihf ihg ihb hbound


lemma elementaryClosure_mono {K K' : ∀ k, Set ((Fin k → ℕ) → ℕ)} (h : ∀ k, K k ⊆ K' k) (k : ℕ) :
    elementaryClosure K k ⊆ elementaryClosure K' k := fun _ hf ↦ hf.mono h

namespace ElementaryClosure

variable {K : ∀ k, Set ((Fin k → ℕ) → ℕ)} {k l : ℕ} {f g B : (Fin k → ℕ) → ℕ}
  {χ : (Fin (k + 1) → ℕ) → ℕ} {p q : (Fin k → ℕ) → Prop} [DecidablePred p] [DecidablePred q]

lemma const (c : ℕ) : ElementaryClosure K (fun _ : Fin k → ℕ ↦ c) := by
  induction c with
  | zero => exact comp zero (h := Fin.elim0) fun i ↦ i.elim0
  | succ c ih => exact comp succ (h := fun _ _ ↦ c) fun _ ↦ ih

lemma comp₁ {op : ℕ → ℕ} (hop : ElementaryClosure K (fun v : Fin 1 → ℕ ↦ op (v 0)))
    (hf : ElementaryClosure K f) : ElementaryClosure K (fun v ↦ op (f v)) :=
  comp hop (h := fun _ ↦ f) fun _ ↦ hf

lemma comp₂ {op : ℕ → ℕ → ℕ} (hop : ElementaryClosure K (fun v : Fin 2 → ℕ ↦ op (v 0) (v 1)))
    (hf : ElementaryClosure K f) (hg : ElementaryClosure K g) :
    ElementaryClosure K (fun v ↦ op (f v) (g v)) :=
  comp hop (h := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)

lemma comp_vecCons {g : (Fin (l + 1) → ℕ) → ℕ} {h : Fin l → (Fin k → ℕ) → ℕ}
    (hg : ElementaryClosure K g) (hf : ElementaryClosure K f)
    (hh : ∀ i, ElementaryClosure K (h i)) :
    ElementaryClosure K (fun v ↦ g (f v :> fun i ↦ h i v)) := by
  convert comp hg (h := f :> h) (Fin.cases hf hh) using 3 with v
  funext i
  cases i using Fin.cases <;> rfl

lemma fun_add (hf : ElementaryClosure K f) (hg : ElementaryClosure K g) :
    ElementaryClosure K (fun v ↦ f v + g v) :=
  comp₂ (op := (· + ·)) add hf hg

lemma fun_sub (hf : ElementaryClosure K f) (hg : ElementaryClosure K g) :
    ElementaryClosure K (fun v ↦ f v - g v) :=
  comp₂ (op := (· - ·)) sub hf hg

lemma fun_mul (hf : ElementaryClosure K f) (hg : ElementaryClosure K g) :
    ElementaryClosure K (fun v ↦ f v * g v) :=
  comp₂ (op := (· * ·)) mul hf hg

lemma fun_two_pow (hf : ElementaryClosure K f) : ElementaryClosure K (fun v ↦ 2 ^ f v) :=
  comp₁ (op := (2 ^ ·)) exp hf

lemma ite_of_iff (hp : ElementaryClosure K (fun v ↦ if p v then 1 else 0)) (h : ∀ v, p v ↔ q v) :
    ElementaryClosure K (fun v ↦ if q v then 1 else 0) := by
  convert hp using 2 with v
  simp [h v]

lemma ite_eq (hf : ElementaryClosure K f) (hg : ElementaryClosure K g) :
    ElementaryClosure K (fun v ↦ if f v = g v then 1 else 0) := by
  convert fun_sub (const 1) (fun_add (fun_sub hf hg) (fun_sub hg hf)) using 2 with v
  split_ifs <;> omega

lemma ite_lt (hf : ElementaryClosure K f) (hg : ElementaryClosure K g) :
    ElementaryClosure K (fun v ↦ if f v < g v then 1 else 0) := by
  convert fun_sub (const 1) (fun_sub (const 1) (fun_sub hg hf)) using 2 with v
  split_ifs <;> omega

lemma ite_not (hp : ElementaryClosure K (fun v ↦ if p v then 1 else 0)) :
    ElementaryClosure K (fun v ↦ if ¬p v then 1 else 0) := by
  convert fun_sub (const 1) hp using 2 with v
  split_ifs <;> simp_all

lemma ite_and (hp : ElementaryClosure K (fun v ↦ if p v then 1 else 0))
    (hq : ElementaryClosure K (fun v ↦ if q v then 1 else 0)) :
    ElementaryClosure K (fun v ↦ if p v ∧ q v then 1 else 0) := by
  convert fun_mul hp hq using 2 with v
  split_ifs <;> simp_all

lemma ite_or (hp : ElementaryClosure K (fun v ↦ if p v then 1 else 0))
    (hq : ElementaryClosure K (fun v ↦ if q v then 1 else 0)) :
    ElementaryClosure K (fun v ↦ if p v ∨ q v then 1 else 0) := by
  convert fun_sub (const 1) (fun_sub (const 1) (fun_add hp hq)) using 2 with v
  split_ifs <;> simp_all

lemma sum_univ : ElementaryClosure K (fun v : Fin k → ℕ ↦ ∑ i, v i) := by
  induction k with
  | zero => simpa using const (K := K) (k := 0) 0
  | succ k ih =>
    simpa only [Fin.sum_univ_succ] using
      fun_add (proj 0) (comp ih (h := fun i v ↦ v i.succ) fun i ↦ proj i.succ)

lemma sum_range (hB : ElementaryClosure K B) (hχ : ElementaryClosure K χ) (hle : ∀ v, χ v ≤ 1) :
    ElementaryClosure K (fun v ↦ ∑ y ∈ Finset.range (B v), χ (y :> v)) := by
  have hrec (v : Fin k → ℕ) (n : ℕ) :
      n.rec 0 (fun y s ↦ s + χ (y :> v)) = ∑ y ∈ Finset.range n, χ (y :> v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih]
  have hg : ElementaryClosure K (fun w : Fin (k + 2) → ℕ ↦ w 1 + χ (w 0 :> (w ·.succ.succ))) :=
    fun_add (proj 1) (comp_vecCons hχ (proj 0) fun i ↦ proj i.succ.succ)
  have h := boundedRec (const 0) hg (proj 0) fun w ↦ by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_succ, hrec]
    calc ∑ y ∈ Finset.range (w 0), χ (y :> (w ·.succ))
      _ ≤ ∑ _ ∈ Finset.range (w 0), 1 := Finset.sum_le_sum fun _ _ ↦ hle _
      _ = w 0 := by simp
  convert comp_vecCons h hB proj using 2 with v
  simp [hrec]

lemma ite_exists_lt (hB : ElementaryClosure K B) (hχ : ElementaryClosure K χ) :
    ElementaryClosure K (fun v ↦ if ∃ w < B v, χ (w :> v) ≠ 0 then 1 else 0) := by
  have h := sum_range hB (fun_sub (const 1) (fun_sub (const 1) hχ)) fun _ ↦ Nat.sub_le _ _
  convert fun_sub (const 1) (fun_sub (const 1) h) using 2 with v
  split_ifs with hv
  · obtain ⟨w, hw, hχw⟩ := hv
    have := Finset.single_le_sum (f := fun y ↦ 1 - (1 - χ (y :> v))) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr hw)
    omega
  · have : ∀ y ∈ Finset.range (B v), 1 - (1 - χ (y :> v)) = 0 := by
      intro y hy
      simp_all
    simp [Finset.sum_eq_zero this]

lemma of_graph (hB : ElementaryClosure K B) (hχ : ElementaryClosure K χ)
    (hgraph : ∀ v y, χ (y :> v) ≠ 0 ↔ y = f v) (hlt : ∀ v, f v < B v) : ElementaryClosure K f := by
  have hE := ite_exists_lt (fun_add (proj 0) (const 1))
    (comp_vecCons hχ (proj 0) fun i ↦ proj i.succ.succ)
  convert sum_range hB (fun_sub (const 1) hE) (fun _ ↦ Nat.sub_le _ _) using 1
  funext v
  have h (x : ℕ) : (1 - if ∃ i < x + 1, χ (i :> v) ≠ 0 then 1 else 0) =
      if x < f v then 1 else 0 := by
    simp only [hgraph, exists_eq_right]
    split_ifs <;> omega
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, h, Finset.sum_boole, Nat.cast_id]
  rw [Finset.range_eq_Ico, Finset.Ico_filter_lt, min_eq_right (hlt v).le]
  simp

end ElementaryClosure

end Nat
