module

public import AlphaCentauri.FirstOrder.Arithmetic.ProvablyTotal.FastGrowing
public import AlphaCentauri.ToMathlib.Computability.Ackermann
public import Foundation.FirstOrder.Arithmetic.ISigma1.Function

/-!
# Provable totality of the Ackermann function

The Ackermann function is provably total in `𝗜𝚺₂`, and hence in `𝗣𝗔`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

/-- The Ackermann function is `𝗜𝚺₂`-provably total.
- [Kay91, Exercise 5.11] -/
theorem isProvablyTotalFunction_ackermann : 𝗜𝚺₂.IsProvablyTotalFunction₂ _root_.ack := by
  have hle : 𝗜𝚺₁ ⪯ 𝗜𝚺₂ := InductionOnPrenexHierarchy_weakerThan_of_le (by omega)
  have hF : 𝗜𝚺₂.IsProvablyTotalFunction₁ (ONote.fastGrowing ONote.omega) :=
    isProvablyTotalFunction₁_fastGrowing_ISigma (by omega) (by decide)
      (ONote.oadd_lt_oadd_1 (by decide) (ONote.oadd_lt_oadd_1 (by decide) (ONote.oadd_pos _ _ _)))
  have hB : 𝗜𝚺₂.IsProvablyTotalFunction₂ fun m n ↦
      ONote.fastGrowing ONote.omega (m + n + 2) :=
    hF.comp (h := fun _ v ↦ v 0 + v 1 + 2) fun _ ↦
      (isProvablyTotalFunction₂_of_primrec (f := fun m n ↦ m + n + 2) (by primrec)).mono hle
  have hP : 𝗜𝚺₂.IsProvablyTotalFunction fun v : Fin 3 → ℕ ↦
      (ackRow (v 0) (v 1)).getD (v 2) 0 := by
    apply ArithmeticTheory.IsProvablyTotalFunction.mono hle
    simpa using isProvablyTotalFunction_of_primrec (k := 3)
      (f := fun v ↦ (ackRow (v.get 0) (v.get 1)).getD (v.get 2) 0)
      ((Primrec.list_getD 0).comp (primrec₂_ackRow.comp (by primrec) (by primrec)) (by primrec))
  have hp : ∀ i : Fin 2, 𝗜𝚺₂.IsProvablyTotalFunction fun v : Fin 2 → ℕ ↦ v i := fun i ↦ by
    apply ArithmeticTheory.IsProvablyTotalFunction.mono hle
    simpa using isProvablyTotalFunction_of_primrec (k := 2) (f := fun v ↦ v.get i) (by primrec)
  have := hP.comp (k := 2)
    (h := ![fun v ↦ ONote.fastGrowing ONote.omega (v 0 + v 1 + 2), (· 0), (· 1)])
    (by simpa [Fin.forall_fin_succ] using ⟨hB, hp 0, hp 1⟩)
  convert this using 2 with v
  exact (ackRow_getD (ONote.ack_lt_fastGrowing_omega _ _)).symm

/-- The Ackermann function is `𝗣𝗔`-provably total.
- [Kay91, Exercise 5.11] -/
theorem Peano.isProvablyTotalFunction_ackermann : 𝗣𝗔.IsProvablyTotalFunction₂ _root_.ack :=
  Arithmetic.isProvablyTotalFunction_ackermann.mono inferInstance

end FFL.FirstOrder.Arithmetic
