import BoundedPrimes.BinaryLaws

/-! One step of synthetic division in characteristic two. The same cancellation
rules are also useful for reconstructing the random curve through two points. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

variable {α : Type*} {A M : α → α → α} {o i c : α}

namespace BinaryLaws

variable (h : BinaryLaws A M o i c)
include h

lemma remove_add (a b : α) : A a (A a b) = b := by
  rw [← h.assocA, h.aa, h.ac, h.az]

lemma add_cancel {a b d : α} (e : A a b = A a d) : b = d := by
  have eq := congrArg (A a) e
  rwa [h.remove_add, h.remove_add] at eq

lemma sum_ne {a b : α} (ne : a ≠ b) : A a b ≠ o := by
  intro e
  exact ne (h.add_cancel ((h.aa a).trans e.symm))

lemma division_step (a x t v r : α) :
    A a (M x (A v (M (A x t) r))) =
      A (A a (M t v)) (M (A x t) (A v (M x r))) := by
  rw [h.dist, h.dist (A x t), h.dist' x t v, h.assocA, ← h.assocA (M t v),
    h.ac (M x v) (M t v), h.remove_add, ← h.assocM, ← h.assocM, h.mc x (A x t)]

lemma division_cancel {x t v r s : α} (ne : x ≠ t)
    (e : A v (M (A x t) r) = A v (M (A x t) s)) : r = s :=
  h.cancel (h.sum_ne ne) (h.add_cancel e)

end BinaryLaws

end FFL.FirstOrder.Arithmetic.BoundedPrimes
