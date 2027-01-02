module

public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
/-! # Iterated exponentiation in models of `𝗜𝚺₀` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- `iteratedExponentialDef k x y` says that `y` is the `k`-th iterate of `x ↦ 2 ^ x` at `x`. -/
def iteratedExponentialDef : ℕ → 𝚺ᴬ₀.Semisentence 2
  | 0 => .mkSigma “x y. y = x”
  | k + 1 => .mkSigma “x y. ∃ z <⁺ y, !(iteratedExponentialDef k) x z ∧ !exponentialDef z y”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- `IteratedExponential k x y` says that `y` is the `k`-th iterate of `x ↦ 2 ^ x` at `x`. -/
def IteratedExponential : ℕ → V → V → Prop
  | 0, x, y => y = x
  | k + 1, x, y => ∃ z ≤ y, IteratedExponential k x z ∧ Exponential z y

instance IteratedExponential.defined (k : ℕ) :
    𝚺ᴬ₀-Relation[V] IteratedExponential k via iteratedExponentialDef k := by
  induction k with
  | zero => exact .mk fun v ↦ by simp [iteratedExponentialDef, IteratedExponential]
  | succ k ih =>
    exact .mk fun v ↦ by simp [iteratedExponentialDef, IteratedExponential, ih.iff]

namespace IteratedExponential

variable {k l : ℕ} {x x' y y' : V}

@[simp]
lemma zero_iff : IteratedExponential 0 x y ↔ y = x := Iff.rfl

lemma succ_iff :
    IteratedExponential (k + 1) x y ↔ ∃ z, IteratedExponential k x z ∧ Exponential z y := by
  constructor
  · rintro ⟨z, -, h⟩
    use z
  · rintro ⟨z, h, hz⟩
    use z, hz.lt.le

lemma le (h : IteratedExponential k x y) : x ≤ y := by
  induction k generalizing y with
  | zero => exact h.symm.le
  | succ k ih =>
    obtain ⟨z, hz, hy⟩ := succ_iff.mp h
    exact (ih hz).trans hy.lt.le

protected lemma uniq (h : IteratedExponential k x y) (h' : IteratedExponential k x y') :
    y = y' := by
  induction k generalizing y y' with
  | zero => exact h.trans h'.symm
  | succ k ih =>
    obtain ⟨z, hz, hy⟩ := succ_iff.mp h
    obtain ⟨z', hz', hy'⟩ := succ_iff.mp h'
    obtain rfl := ih hz hz'
    exact hy.uniq hy'

/-- The iterate exists, and does not grow, at every smaller argument. -/
lemma of_le (h : IteratedExponential k x y) (hx : x' ≤ x) :
    ∃ y' ≤ y, IteratedExponential k x' y' := by
  induction k generalizing y with
  | zero =>
    use x'
    simp_all
  | succ k ih =>
    obtain ⟨z, hz, hy⟩ := succ_iff.mp h
    obtain ⟨z', hz'z, hz'⟩ := ih hz
    obtain ⟨y', hy'⟩ := (brange_exists_unique y z' (by
      simpa [hy.length_eq] using lt_succ_iff_le.mpr hz'z)).exists
    use y', hy'.monotone_le hy hz'z
    apply succ_iff.mpr
    use z'

/-- The iterate exists, and does not grow, at every smaller height. -/
lemma of_height_le (h : IteratedExponential k x y) (hl : l ≤ k) :
    ∃ y' ≤ y, IteratedExponential l x y' := by
  induction hl generalizing y with
  | refl => use y
  | step _ ih =>
    obtain ⟨z, hz, hy⟩ := succ_iff.mp h
    obtain ⟨y', hy'z, hy'⟩ := ih hz
    use y', hy'z.trans hy.lt.le

end IteratedExponential

lemma Exponential.two_mul_le {x y : V} (h : Exponential x y) : 2 * x ≤ y := by
  rcases zero_or_succ x with rfl | ⟨x, rfl⟩
  · simp
  obtain ⟨z, rfl, hz⟩ := exponential_succ.mp h
  have := succ_le_iff_lt.mpr hz.lt
  simpa [two_mul] using add_le_add this this

end FFL.FirstOrder.Arithmetic
