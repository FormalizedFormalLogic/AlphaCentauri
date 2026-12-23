module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Conservativity
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Decidable
public import AlphaCentauri.FirstOrder.Kripke.Soundness
public import AlphaCentauri.FirstOrder.Kripke.Truth

@[expose] public section
/-!
# Kripke models of `𝗛𝗔`

The classical structure on the domain of any world of a Kripke model of `𝗛𝗔` satisfies every `Π₂`
theorem of `𝗣𝗔`, and a world forces a bounded formula exactly when the formula is true in the
classical structure on its domain.
-/

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.KripkeStructure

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

/-- In a Kripke model of `𝗛𝗔`, a world forces a bounded formula if and only if the formula is true
in the classical structure on the domain of the world.

- [Kha22]
- [Mar93]
- [vDMKV86] -/
theorem forces_toIntuitionistic_iff_eval {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗛𝗔) {w : K}
    {Γ : Polarity} {n : ℕ} {δ : ArithmeticSemisentence n} (hδ : ℬ[<, ℒₒᵣ].Hierarchy Γ 0 δ)
    {bv : Fin n → K.Domain w} :
    w ⊩[fun i ↦ bv i|Empty.elim] δⁱ ↔ δ.Eval (s := K.domainStructure w) bv Empty.elim := by
  have e : (fun x ↦ ((Empty.elim x : K.Domain w) : K.Carrier)) = Empty.elim :=
    Subsingleton.elim _ _
  constructor
  · intro h
    exact Kripke.Structure.Forces.eval_of_toIntuitionistic (by rwa [e])
  · intro h
    rcases Kripke.Structure.Forces.of_allClosure
      (K.sound_theory (provable_toIntuitionistic_or_neg hδ) hK w)
      (bv := fun i ↦ bv i) (fun i ↦ (bv i).property) with h' | h'
    · exact h'
    · have h₁ := Kripke.Structure.Forces.eval_of_toIntuitionistic (φ := ∼δ) (bv := bv)
        (fv := Empty.elim) (by rwa [e])
      rw [LogicalConnective.HomClass.map_neg] at h₁
      exact (h₁ h).elim

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
