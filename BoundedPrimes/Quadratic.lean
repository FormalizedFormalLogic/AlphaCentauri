import BoundedPrimes.BinaryLaws

/-! Quadratic extension with T² = T+c. The next missing element is cT.
This eliminates the need to choose or store constants at the different levels. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

variable {α : Type*} {A M : α → α → α} {o i c : α}

def extAdd (A : α → α → α) (x y : α × α) := (A x.1 y.1, A x.2 y.2)

def extMul (A M : α → α → α) (c : α) (x y : α × α) :=
  (A (M x.1 y.1) (M c (M x.2 y.2)),
    A (A (M x.1 y.2) (M x.2 y.1)) (M x.2 y.2))

theorem BinaryLaws.quadratic (h : BinaryLaws A M o i c) :
    BinaryLaws (extAdd A) (extMul A M c) (o,o) (i,o) (o,c) := by
  have am : Std.Associative M := ⟨h.assocM⟩
  have cm : Std.Commutative M := ⟨h.mc⟩
  have ap : Std.Associative A := ⟨h.assocA⟩
  have cp : Std.Commutative A := ⟨h.ac⟩
  constructor
  · exact fun eq => h.ne (congrArg Prod.fst eq)
  · rintro ⟨a,b⟩
    simp only [extAdd, h.az]
  · intro x
    simp only [extAdd, h.aa]
  · intro x y
    apply Prod.ext <;> simp only [extAdd] <;> ac_rfl
  · intro x y z
    apply Prod.ext <;> simp only [extAdd, h.assocA]
  · intro x
    simp only [extMul, h.mz, h.az]
  · rintro ⟨a,b⟩
    simp only [extMul, h.mi, h.mz, h.az, h.ac o b]
  · intro x y
    apply Prod.ext <;> simp only [extMul] <;> ac_rfl
  · intro x y z
    apply Prod.ext <;> simp only [extMul, h.dist, h.dist'] <;> ac_rfl
  · intro x y z
    apply Prod.ext <;> simp only [extAdd, extMul, h.dist] <;> ac_rfl
  · rintro ⟨a,b⟩ ne
    obtain ⟨v, e⟩ := h.inverse _ (h.norm_ne a b ne)
    refine ⟨(M (A a b) v, M b v), ?_⟩
    apply Prod.ext
    · simp only [extMul]
      rw [← h.assocM a, ← h.assocM b, ← h.assocM c, ← h.dist', e]
    · simp only [extMul, h.dist']
      have l : M b (M a v) = M a (M b v) := by ac_rfl
      rw [h.dist b (M a v), l, ← h.assocA, h.aa, h.ac o, h.az, h.aa]
  · rintro ⟨a,b⟩ eq
    have e := congrArg Prod.snd eq
    simp only [extMul, extAdd, h.mc b a, h.aa, h.ac o, h.az] at e
    exact h.missing _ e

/-- Pull all the laws back along a bijective coordinate map. -/
theorem binary_transport {β : Type*} {A' M' : β → β → β} {o' i' c' : β}
    (h : BinaryLaws A M o i c) (f : β → α) (inj : Function.Injective f)
    (sur : Function.Surjective f) (zero : f o' = o) (one : f i' = i)
    (top : f c' = c) (add : ∀ a b, f (A' a b) = A (f a) (f b))
    (mul : ∀ a b, f (M' a b) = M (f a) (f b)) : BinaryLaws A' M' o' i' c' := by
  constructor
  · intro eq
    exact h.ne (one.symm.trans ((congrArg f eq).trans zero))
  · intro a; apply inj; rw [add, zero, h.az]
  · intro a; apply inj; rw [add, zero, h.aa]
  · intro a b; apply inj; rw [add, add, h.ac]
  · intro a b d; apply inj; rw [add, add, add, add, h.assocA]
  · intro a; apply inj; rw [mul, zero, h.mz]
  · intro a; apply inj; rw [mul, one, h.mi]
  · intro a b; apply inj; rw [mul, mul, h.mc]
  · intro a b d; apply inj; rw [mul, mul, mul, mul, h.assocM]
  · intro a b d; apply inj; simp only [add, mul, h.dist]
  · intro a ha
    obtain ⟨b, hb⟩ := h.inverse (f a) (fun e => ha (inj (e.trans zero.symm)))
    obtain ⟨v, rfl⟩ := sur b
    exact ⟨v, inj (by rw [mul, one, hb])⟩
  · intro a eq
    have e := congrArg f eq
    rw [add, mul, top] at e
    exact h.missing _ e

end FFL.FirstOrder.Arithmetic.BoundedPrimes
