module

public import AlphaCentauri.ProvabilityLogic.GL.Decidability
public import Foundation.ProvabilityLogic.GLPlusBoxBot.Arithmetic

/-!
# Decidability of `GLPlusBoxBot n`

- [AB05]
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Logic

open Entailment Formula

variable {α : Type*}

/-- `GLPlusBoxBot n` is decidable. -/
theorem GLPlusBoxBot.computablePred_provable [Denumerable α] :
    ∀ n : ℕ∞, ComputablePred ((GLPlusBoxBot n : Logic α) ⊢ ·)
  | .some _ => GL.computablePred_provable_of_iff (primrec_imp (.const _) .id)
      fun _ ↦ iff_provable_GL
  | .none => GL.computablePred_provable

instance [Denumerable α] (n : ℕ∞) : Entailment.Decidable (GLPlusBoxBot n : Logic α) :=
  ⟨GLPlusBoxBot.computablePred_provable n⟩

section

open FirstOrder

variable [Denumerable α] (T : ArithmeticTheory) [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T]

/-- The provability logic of a theory is decidable.

- [AB05] -/
theorem GLPlusBoxBot.computablePred_provabilityLogic :
    ComputablePred (T.provabilityLogic (α := α) ⊢ ·) :=
  eq_provabilityLogic (T := T) ▸ computablePred_provable _

end

end FFL.ProvabilityLogic.Logic

end
