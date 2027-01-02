module

public import Foundation.Vorspiel.Matrix
public import Mathlib.Data.Vector.Basic

/-!
# Vectors and functions on `Fin`

Companion of Mathlib's `Fin.append_right`.
-/

@[expose] public section

namespace Fin

lemma append_addCast {α : Type*} {k : ℕ} (s u : Fin k → α) (i : Fin k) :
    Fin.append s u (Fin.addCast k i) = s i := by
  simp [Fin.addCast]

lemma append_addNat {α : Type*} {k : ℕ} (s u : Fin k → α) (i : Fin k) :
    Fin.append s u (i.addNat k) = u i := by
  have : i.addNat k = Fin.natAdd k i := Fin.ext (Nat.add_comm _ _)
  rw [this, Fin.append_right]

end Fin

namespace List.Vector

variable {α : Type*} {n : ℕ}

@[simp, grind =]
lemma get_ofFn' (f : Fin n → α) : (ofFn f).get = f := funext <| get_ofFn f

lemma get_cons (a : α) (v : List.Vector α n) : (a ::ᵥ v).get = a :> v.get := by
  funext i
  cases i using Fin.cases <;> simp

end List.Vector
