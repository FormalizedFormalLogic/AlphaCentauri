import Foundation.FirstOrder.Arithmetic.Exponential.Exp

/-!
Binary paths for §4. All indices are model elements. The digit function checks
only powers bounded by the input word. The graph of exponentiation is partial.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- A known power bounds every earlier power, also for nonstandard heights. -/
theorem power_initial_segment {b B j : V} (hB : Exponential b B) (hj : j ≤ b) :
    ∃! w, w ≤ B ∧ Exponential j w := by
  suffices ∃ w ≤ B, Exponential j w by
    obtain ⟨w, hw, h⟩ := this
    exact ⟨w, ⟨hw, h⟩, fun _ h' => h'.2.uniq h⟩
  revert hj
  induction j using ISigma0.succ_induction
  · definability
  case zero =>
    exact fun h => ⟨1, Exponential.monotone_le Exponential.exponential_zero_one hB h, by simp⟩
  case succ j ih =>
    intro h
    obtain ⟨w, _, hw⟩ := ih (succ_le_iff_lt.mp h).le
    exact ⟨2 * w, hw.succ.monotone_le hB h, hw.succ⟩

/-- Zero-based digit with the least significant digit at position zero. -/
noncomputable def digit (i x : V) : V := by
  classical
  exact if ∃ w ≤ x, Exponential i w ∧ LenBit w x then 1 else 0

def digitDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “d i x. ((∃ w <⁺ x, !exponentialDef i w ∧ !lenbitDef w x) ∧ d = 1) ∨
    ((¬∃ w <⁺ x, !exponentialDef i w ∧ !lenbitDef w x) ∧ d = 0)”

instance digit_defined : 𝚺ᴬ₀-Function₂ (digit : V → V → V) via digitDef := .mk fun v ↦ by
  simp [digitDef, Semiformula.eval_substs, digit]
  split <;> simp_all

instance digit_definable : 𝚺ᴬ₀-Function₂ (digit : V → V → V) :=
  digit_defined.to_definable

theorem digit_le_one (i x : V) : digit i x ≤ 1 := by
  unfold digit
  split <;> simp

instance digit_bounded : Bounded₂ (digit : V → V → V) :=
  ⟨&(1 : V), fun v => by simpa using digit_le_one (v 0) (v 1)⟩

theorem digit_eq {i w : V} (hw : Exponential i w) (x : V) :
    digit i x = (x / w) % 2 := by
  unfold digit
  split
  next h =>
    obtain ⟨w', _, hw', hx⟩ := h
    rw [hw'.uniq hw] at hx
    exact (LenBit.iff_rem.mp hx).symm
  next h =>
    exact (not_lenbit_iff_rem.mp (fun h' : LenBit w x => h ⟨w, h'.le, hw, h'⟩)).symm

/-- Read the bottom j digits of x, most significant first. -/
noncomputable def path (j x t : V) : V := digit (j - (t + 1)) x

instance path_definable (j x : V) : 𝚺ᴬ₀.DefinableFunction₁ (path j x) := by
  unfold path
  definability

instance path_bounded (j x : V) : Bounded₁ (path j x) :=
  ⟨&(1 : V), fun v => by simpa [path] using digit_le_one (j - (v 0 + 1)) x⟩

theorem path_head {j w : V} (hw : Exponential j w) (x : V) :
    path (j + 1) x 0 = (x / w) % 2 := by
  simpa [path] using digit_eq hw x

theorem path_shift (j x t : V) :
    path (j + 1) x (t + 1) = path j x t := by
  unfold path
  rw [add_comm (t + 1) 1, ← Arithmetic.sub_sub, add_sub_self]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
