module

public import AlphaCentauri.InterpretabilityLogic.Logic.ILRW.Basic
import AlphaCentauri.OpenProblem

/-!
# Open problems on the completeness of interpretability logics

Open problems on the completeness of `𝐈𝐋𝐑` and `𝐈𝐋𝐑𝐖`.

- [MV20, §2.5]
- [JMMV20, §6.5]
-/

@[expose] public section

namespace FFL.InterpretabilityLogic

/-- Is `𝐈𝐋𝐑` complete with respect to Veltman semantics?
- [MV20, §2.5] -/
open_problem Logic.ILR.complete_veltman :=
  ∀ A : Formula ℕ,
    (∀ (κ : Type) [Nonempty κ] (M : Veltman.Model κ ℕ) [M.IsILR], M ⊧ A) → 𝐈𝐋𝐑 ⊢ A

/-- Is `𝐈𝐋𝐑𝐖` complete with respect to Veltman semantics?
- [JMMV20, §6.5] -/
open_problem Logic.ILRW.complete_veltman :=
  ∀ A : Formula ℕ,
    (∀ (κ : Type) [Nonempty κ] (M : Veltman.Model κ ℕ) [M.IsILRW], M ⊧ A) →
      𝐈𝐋𝐑𝐖 ⊢ A

/-- Is `𝐈𝐋𝐑𝐖` complete with respect to Verbrugge semantics?
- [JMMV20, §6.5] -/
open_problem Logic.ILRW.complete_verbrugge :=
  ∀ A : Formula ℕ,
    (∀ (κ : Type) [Nonempty κ] (M : Verbrugge.Model κ ℕ) [M.IsILRW], M ⊧ A) →
      𝐈𝐋𝐑𝐖 ⊢ A

end FFL.InterpretabilityLogic
