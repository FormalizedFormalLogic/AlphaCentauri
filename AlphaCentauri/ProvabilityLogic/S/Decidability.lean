module

public import AlphaCentauri.ProvabilityLogic.GL.Decidability
public import Foundation.ProvabilityLogic.S.Arithmetic

/-!
# Decidability of `𝐒`

- [AB05]
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Logic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {A : Formula α}

lemma S.iff_provable_GL_boxedSubfmls :
    𝐒 ⊢ A ↔ 𝐆𝐋 ⊢ ⋀(A.boxedSubfmls.map fun B ↦ □B 🡒 B) 🡒 A := by
  classical
  apply S.iff_provable_GL.trans
  apply GL.provable_congr
  intro _ _ M _ x
  simp [forces_imp, forces_conj₂, rflSubfmls]

/-- `𝐒` is decidable.

- [AB05] -/
theorem S.computablePred_provable [Denumerable α] : ComputablePred ((𝐒 : Logic α) ⊢ ·) := by
  apply GL.computablePred_provable_of_iff _ fun _ ↦ S.iff_provable_GL_boxedSubfmls
  exact primrec_imp (primrec_conj₂.comp <| Primrec.list_map primrec_boxedSubfmls <|
    primrec_imp (primrec_box .snd) .snd) .id

instance [Denumerable α] : Entailment.Decidable (𝐒 : Logic α) := ⟨S.computablePred_provable⟩

section

open FirstOrder

variable [Denumerable α] (T : ArithmeticTheory) [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T]

/-- The truth provability logic of a sound theory is decidable.

- [AB05] -/
theorem S.computablePred_provabilityLogicRelativeTo_TA [ℕ↓[ℒₒᵣ] ⊧* T] :
    ComputablePred (T.provabilityLogicRelativeTo 𝗧𝗔 (α := α) ⊢ ·) :=
  eq_provabilityLogicRelativeTo_TA (T := T) ▸ computablePred_provable

end

end FFL.ProvabilityLogic.Logic

end
