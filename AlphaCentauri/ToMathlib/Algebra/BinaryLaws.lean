module

public import Mathlib.Data.Prod.Basic
public import Mathlib.Tactic.Use

/-!
# Fields of characteristic two without a root of `x * x + x = c`

The quadratic extension of such a field by a root of `x * x + x = c` is again such a field.
-/

@[expose] public section

/-- `A`, `M`, `o`, `i` form a field of characteristic `2` in which `x * x + x = c` has no
solution. -/
structure BinaryLaws {α : Type*} (A M : α → α → α) (o i c : α) : Prop where
  one_ne_zero : i ≠ o
  add_zero : ∀ a, A a o = a
  add_self : ∀ a, A a a = o
  add_comm : ∀ a b, A a b = A b a
  add_assoc : ∀ a b c, A (A a b) c = A a (A b c)
  mul_zero : ∀ a, M a o = o
  mul_one : ∀ a, M a i = a
  mul_comm : ∀ a b, M a b = M b a
  mul_assoc : ∀ a b c, M (M a b) c = M a (M b c)
  mul_add : ∀ a b c, M a (A b c) = A (M a b) (M a c)
  exists_mul_eq_one : ∀ a, a ≠ o → ∃ b, M a b = i
  mul_add_self_ne : ∀ a, A (M a a) a ≠ c

namespace BinaryLaws

variable {α : Type*} {A M : α → α → α} {o i c : α}

/-- Addition of the quadratic extension by a root of `x * x + x = c`, on pairs. -/
def extAdd (A : α → α → α) (x y : α × α) : α × α := (A x.fst y.fst, A x.snd y.snd)

/-- Multiplication of the quadratic extension, with the root `ω` satisfying `ω * ω = ω + c`. -/
def extMul (A M : α → α → α) (c : α) (x y : α × α) : α × α :=
  (A (M x.fst y.fst) (M c (M x.snd y.snd)), A (A (M x.fst y.snd) (M x.snd y.fst)) (M x.snd y.snd))

variable (h : BinaryLaws A M o i c)
include h

lemma add_mul (a b d : α) : M (A a b) d = A (M a d) (M b d) := by
  rw [h.mul_comm, h.mul_add, h.mul_comm d a, h.mul_comm d b]

lemma mul_left_cancel {a b d : α} (ha : a ≠ o) (eq : M a b = M a d) : b = d := by
  obtain ⟨v, e⟩ := h.exists_mul_eq_one a ha
  have g := congrArg (M v) eq
  rwa [← h.mul_assoc, ← h.mul_assoc, h.mul_comm v a, e, h.mul_comm i b, h.mul_one,
    h.mul_comm i d, h.mul_one] at g

lemma add_add_cancel_left (a b : α) : A a (A a b) = b := by
  rw [← h.add_assoc, h.add_self, h.add_comm, h.add_zero]

lemma add_left_cancel {a b d : α} (e : A a b = A a d) : b = d := by
  have eq := congrArg (A a) e
  rwa [h.add_add_cancel_left, h.add_add_cancel_left] at eq

lemma add_ne_zero {a b : α} (ne : a ≠ b) : A a b ≠ o := by
  intro e
  exact ne (h.add_left_cancel ((h.add_self a).trans e.symm))

lemma division_step (a x t v r : α) :
    A a (M x (A v (M (A x t) r))) = A (A a (M t v)) (M (A x t) (A v (M x r))) := by
  rw [h.mul_add, h.mul_add (A x t), h.add_mul x t v, h.add_assoc, ← h.add_assoc (M t v),
    h.add_comm (M x v) (M t v), h.add_add_cancel_left, ← h.mul_assoc, ← h.mul_assoc,
    h.mul_comm x (A x t)]

lemma division_cancel {x t v r s : α} (ne : x ≠ t)
    (e : A v (M (A x t) r) = A v (M (A x t) s)) : r = s :=
  h.mul_left_cancel (h.add_ne_zero ne) (h.add_left_cancel e)

lemma norm_ne (a b : α) (ne : (a, b) ≠ (o, o)) : A (M a (A a b)) (M c (M b b)) ≠ o := by
  intro eq
  by_cases z : b = o
  · subst b
    rw [h.add_zero, h.mul_zero, h.mul_zero, h.add_zero] at eq
    have na : a ≠ o := fun e ↦ ne (by rw [e])
    exact na (h.mul_left_cancel na (eq.trans (h.mul_zero a).symm))
  obtain ⟨v, inv⟩ := h.exists_mul_eq_one b z
  have g := congrArg (M (M v v)) eq
  have am : Std.Associative M := ⟨h.mul_assoc⟩
  have cm : Std.Commutative M := ⟨h.mul_comm⟩
  have x : M (M v v) (M a a) = M (M v a) (M v a) := by ac_rfl
  have y : M (M v v) (M a b) = M (M v a) (M b v) := by ac_rfl
  have w : M (M v v) (M c (M b b)) = M c (M (M b v) (M b v)) := by ac_rfl
  rw [h.mul_add, h.mul_add a, h.mul_add, x, y, w, inv, h.mul_one, h.mul_one, h.mul_one,
    h.mul_zero] at g
  have m := congrArg (fun u ↦ A u c) g
  simp only [h.add_assoc, h.add_self, h.add_zero, h.add_comm o c] at m
  exact h.mul_add_self_ne _ m

/-- Pull all the laws back along a bijective coordinate map. -/
lemma of_bijective {β : Type*} {A' M' : β → β → β} {o' i' c' : β} (f : β → α)
    (inj : Function.Injective f) (sur : Function.Surjective f) (zero : f o' = o) (one : f i' = i)
    (top : f c' = c) (add : ∀ a b, f (A' a b) = A (f a) (f b))
    (mul : ∀ a b, f (M' a b) = M (f a) (f b)) : BinaryLaws A' M' o' i' c' := by
  constructor
  · intro eq
    exact h.one_ne_zero (one.symm.trans ((congrArg f eq).trans zero))
  · intro a; apply inj; rw [add, zero, h.add_zero]
  · intro a; apply inj; rw [add, zero, h.add_self]
  · intro a b; apply inj; rw [add, add, h.add_comm]
  · intro a b d; apply inj; rw [add, add, add, add, h.add_assoc]
  · intro a; apply inj; rw [mul, zero, h.mul_zero]
  · intro a; apply inj; rw [mul, one, h.mul_one]
  · intro a b; apply inj; rw [mul, mul, h.mul_comm]
  · intro a b d; apply inj; rw [mul, mul, mul, mul, h.mul_assoc]
  · intro a b d; apply inj; simp only [add, mul, h.mul_add]
  · intro a ha
    obtain ⟨b, hb⟩ := h.exists_mul_eq_one (f a) (fun e ↦ ha (inj (e.trans zero.symm)))
    obtain ⟨v, rfl⟩ := sur b
    use v
    exact inj (by rw [mul, one, hb])
  · intro a eq
    have e := congrArg f eq
    rw [add, mul, top] at e
    exact h.mul_add_self_ne _ e

lemma quadratic : BinaryLaws (extAdd A) (extMul A M c) (o, o) (i, o) (o, c) := by
  have am : Std.Associative M := ⟨h.mul_assoc⟩
  have cm : Std.Commutative M := ⟨h.mul_comm⟩
  have ap : Std.Associative A := ⟨h.add_assoc⟩
  have cp : Std.Commutative A := ⟨h.add_comm⟩
  constructor
  · intro eq
    exact h.one_ne_zero (congrArg Prod.fst eq)
  · rintro ⟨a, b⟩
    simp only [extAdd, h.add_zero]
  · intro x
    simp only [extAdd, h.add_self]
  · intro x y
    apply Prod.ext <;> simp only [extAdd] <;> ac_rfl
  · intro x y z
    apply Prod.ext <;> simp only [extAdd, h.add_assoc]
  · intro x
    simp only [extMul, h.mul_zero, h.add_zero]
  · rintro ⟨a, b⟩
    simp only [extMul, h.mul_one, h.mul_zero, h.add_zero, h.add_comm o b]
  · intro x y
    apply Prod.ext <;> simp only [extMul] <;> ac_rfl
  · intro x y z
    apply Prod.ext <;> simp only [extMul, h.mul_add, h.add_mul] <;> ac_rfl
  · intro x y z
    apply Prod.ext <;> simp only [extAdd, extMul, h.mul_add] <;> ac_rfl
  · rintro ⟨a, b⟩ ne
    obtain ⟨v, e⟩ := h.exists_mul_eq_one _ (h.norm_ne a b ne)
    use (M (A a b) v, M b v)
    apply Prod.ext
    · simp only [extMul]
      rw [← h.mul_assoc a, ← h.mul_assoc b, ← h.mul_assoc c, ← h.add_mul, e]
    · simp only [extMul, h.add_mul]
      have l : M b (M a v) = M a (M b v) := by ac_rfl
      rw [h.mul_add b (M a v), l, ← h.add_assoc, h.add_self, h.add_comm o, h.add_zero, h.add_self]
  · rintro ⟨a, b⟩ eq
    have e := congrArg Prod.snd eq
    simp only [extMul, extAdd, h.mul_comm b a, h.add_self, h.add_comm o, h.add_zero] at e
    exact h.mul_add_self_ne _ e

end BinaryLaws
