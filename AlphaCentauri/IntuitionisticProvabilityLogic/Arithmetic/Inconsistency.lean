module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.OfPropositional
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.Completeness

/-!
# De Jongh property of `𝗛𝗔` with its own inconsistency

The propositional formulas that `𝗛𝗔` with the sentence `𝗛𝗔.standardProvability ⊥` proves under every
realization, or under every `𝚺ᴬ₁`-realization, are the theorems of `𝐈𝐧𝐭`.

- [AM18]
-/

@[expose] public section

namespace FFL

@[simp, grind =]
lemma Propositional.Formula.tnnilBoxApprox_toModal {α : Type*} [DecidableEq α]
    {A : Propositional.Formula α} : A.toModal.tnnilBoxApprox = A.toModal := by
  induction A <;> simp_all

namespace IntuitionisticProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- - [AM18] -/
theorem provable_interpret_of_inconsistency_tfae {α : Type*} {A : Propositional.Formula α} : [
    𝐈𝐧𝐭 ⊢ A,
    ∀ f : Propositional.Realization α ℒₒᵣ,
      (insert (𝗛𝗔.standardProvability ⊥) 𝗛𝗔 : ArithmeticTheoryᵢ) ⊢ A.interpret f,
    ∀ f : Sigma1Realization α,
      (insert (𝗛𝗔.standardProvability ⊥) 𝗛𝗔 : ArithmeticTheoryᵢ) ⊢ A.interpret ⟨f.val⟩].TFAE := by
  classical
  tfae_have 1 → 2 := fun h f ↦
    Deduction.inv <| C_of_conseq <| HeytingArithmetic.forall_provable_interpret_iff.mpr h f
  tfae_have 2 → 3 := fun h f ↦ h ⟨f.val⟩
  tfae_have 3 → 1 := by
    intro h
    apply Logic.iGLC.provable_boxBot_imp_toModal_iff.mp
    have h₁ : 𝐢𝐆𝐋𝐂 ⊢ (□⊥ 🡒 A.toModal).tnnilApprox := by
      apply Logic.iHσ.sigma1_arithmetical_completeness_tfae.out 1 2 |>.mp
      intro f
      simpa using deduction (h f)
    simpa using Logic.normalOf.provable_tnnilApprox_imp_tnnilBoxApprox ⨀ h₁
  tfae_finish

end IntuitionisticProvabilityLogic

end FFL

end
