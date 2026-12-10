module

public import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-!
# Concatenation of coded lists in models of $\mathsf{I}\Sigma_1$
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace VecAppend

def blueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “y r. y = r”
  adjoin := .mkSigma “y x xs ih r. !adjoinDef y x ih”

noncomputable def construction : VecRec.Construction V blueprint where
  nil param := param 0
  adjoin _ x _ ih := x ∷ ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end VecAppend

/-- The concatenation of the lists `v` and `r`, with the entries of `v` first. -/
noncomputable def vecAppend (v r : V) : V := VecAppend.construction.result ![r] v

@[simp]
lemma vecAppend_nil (r : V) : vecAppend 0 r = r := by
  simp [vecAppend, VecAppend.construction]

@[simp]
lemma vecAppend_adjoin (x v r : V) : vecAppend (x ∷ v) r = x ∷ vecAppend v r := by
  simp [vecAppend, VecAppend.construction]

def _root_.FFL.FirstOrder.Arithmetic.vecAppendDef : 𝚺ᴬ₁.Semisentence 3 :=
  VecAppend.blueprint.resultDef

instance vecAppend_defined : 𝚺ᴬ₁-Function₂ (vecAppend : V → V → V) via vecAppendDef :=
  VecAppend.construction.result_defined

instance vecAppend_definable : 𝚺ᴬ₁-Function₂ (vecAppend : V → V → V) :=
  vecAppend_defined.to_definable

@[simp]
lemma vecAppend_singleton (x r : V) : vecAppend ?[x] r = x ∷ r := by
  simp [vecAppend_adjoin]

lemma vecAppend_eq_zero_iff {v r : V} : vecAppend v r = 0 ↔ v = 0 ∧ r = 0 := by
  rcases nil_or_adjoin v with (rfl | ⟨x, v, rfl⟩) <;> simp

end FFL.FirstOrder.Arithmetic
