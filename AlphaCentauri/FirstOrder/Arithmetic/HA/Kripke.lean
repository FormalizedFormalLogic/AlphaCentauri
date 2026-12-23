module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Basic
public import AlphaCentauri.FirstOrder.LJ.Induction.Kripke

@[expose] public section
/-!
# Kripke completeness of Heyting arithmetic
-/

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

/-- A sentence holding in every Kripke model of `𝗛𝗔` is provable in `𝗛𝗔`. -/
theorem kripke_complete {σ : Sentenceᵢ ℒₒᵣ}
    (h : ∀ 𝓚 : Kripke.Structure.{0, 0} ℒₒᵣ, 𝗛𝗔.IsKripkeModel 𝓚 → 𝓚 ⊧ σ) : 𝗛𝗔 ⊢ σ :=
  LJI.kripke_complete 𝗛𝗔 h

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
