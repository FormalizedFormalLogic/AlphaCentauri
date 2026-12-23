module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Conservativity
public import AlphaCentauri.FirstOrder.Kripke.Soundness
public import AlphaCentauri.FirstOrder.Kripke.Truth

@[expose] public section
/-!
# Kripke models of `𝗛𝗔`

The classical structure on the domain of any world of a Kripke model of `𝗛𝗔` satisfies every `Π₂`
theorem of `𝗣𝗔`.
-/

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

/-- In a Kripke model of `𝗛𝗔`, the classical structure on the domain of every world satisfies every
`Π₂` sentence provable in `𝗣𝗔`.

- [Kha22]
- [Weh96] -/
theorem domainStructure_models_of_peano_pi2 {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗛𝗔) (w : K)
    {k : ℕ} {ψ : ArithmeticSemisentence k} (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : 𝗣𝗔 ⊢ ∀¹* ψ) : (K.domainStructure w).toStruc ⊧ ∀¹* ψ := by
  apply Kripke.Structure.domainStructure_models_of_models_toIntuitionistic
  rw [Semiformula.toIntuitionistic_allClosure]
  exact Kripke.Structure.sound_theory (provable_of_peano_pi2 hψ h) hK

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
