import BoundedPrimes.Target

/-! Algebraic part of §1.3. The distinguished element c is outside the
Artin–Schreier image. The carrier is arbitrary and can be externally infinite. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

structure BinaryLaws {α : Type*} (A M : α → α → α) (o i c : α) : Prop where
  ne : i ≠ o
  az : ∀ a, A a o = a
  aa : ∀ a, A a a = o
  ac : ∀ a b, A a b = A b a
  assocA : ∀ a b c, A (A a b) c = A a (A b c)
  mz : ∀ a, M a o = o
  mi : ∀ a, M a i = a
  mc : ∀ a b, M a b = M b a
  assocM : ∀ a b c, M (M a b) c = M a (M b c)
  dist : ∀ a b c, M a (A b c) = A (M a b) (M a c)
  inverse : ∀ a, a ≠ o → ∃ b, M a b = i
  missing : ∀ a, A (M a a) a ≠ c

variable {α : Type*} {A M : α → α → α} {o i c : α}

namespace BinaryLaws

theorem dist' (h : BinaryLaws A M o i c) (a b d : α) :
    M (A a b) d = A (M a d) (M b d) := by
  rw [h.mc, h.dist, h.mc d a, h.mc d b]

theorem cancel (h : BinaryLaws A M o i c) {a b d : α}
    (ha : a ≠ o) (eq : M a b = M a d) : b = d := by
  obtain ⟨v, e⟩ := h.inverse a ha
  have g := congrArg (M v) eq
  rwa [← h.assocM, ← h.assocM, h.mc v a, e, h.mc i b, h.mi, h.mc i d, h.mi] at g

theorem norm_ne (h : BinaryLaws A M o i c) (a b : α) (ne : (a,b) ≠ (o,o)) :
    A (M a (A a b)) (M c (M b b)) ≠ o := by
  intro eq
  by_cases z : b = o
  · subst b
    rw [h.az, h.mz, h.mz, h.az] at eq
    have na : a ≠ o := fun e => ne (by rw [e])
    exact na (h.cancel na (eq.trans (h.mz a).symm))
  obtain ⟨v, inv⟩ := h.inverse b z
  have g := congrArg (M (M v v)) eq
  have am : Std.Associative M := ⟨h.assocM⟩
  have cm : Std.Commutative M := ⟨h.mc⟩
  have x : M (M v v) (M a a) = M (M v a) (M v a) := by ac_rfl
  have y : M (M v v) (M a b) = M (M v a) (M b v) := by ac_rfl
  have w : M (M v v) (M c (M b b)) = M c (M (M b v) (M b v)) := by ac_rfl
  rw [h.dist, h.dist a, h.dist, x, y, w, inv, h.mi, h.mi, h.mi, h.mz] at g
  have m := congrArg (fun u => A u c) g
  simp only [h.assocA, h.aa, h.az, h.ac o c] at m
  exact h.missing _ m

end BinaryLaws

end FFL.FirstOrder.Arithmetic.BoundedPrimes
