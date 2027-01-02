module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Sigma1Preservativity.Weakening
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Arithmetic
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCp.Basic

/-!
# Arithmetical soundness of `𝐢𝐆𝐋𝐂𝐩`

Every theorem of `𝐢𝐆𝐋𝐂𝐩` is provable in `𝗛𝗔` under every realization that sends the parameters to
`𝚺ᴬ₁` sentences.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic.iGLCp

open Entailment FirstOrder FirstOrder.Arithmetic.HeytingArithmetic

variable {ν π : Type*} {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] [𝗛𝗔 ⪯ T]
  {f : Realization (ν ⊕ π) ℒₒᵣ} {A : Formula (ν ⊕ π)}

/-- - [Moj22] -/
theorem arithmetical_soundness (hf : ∀ a, IsSigma1 (f.val (.inr a))) (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ A) :
    𝗛𝗔 ⊢ A.interpret f T.standardProvability := by
  apply normalOf.arithmetical_soundness _ h
  rintro _ (hB | ⟨a, rfl⟩)
  · exact iGL.arithmetical_soundness <| normalOf.axm hB
  · exact (hf a).provable_imp_standardProvability

end FFL.IntuitionisticProvabilityLogic.Logic.iGLCp

end
