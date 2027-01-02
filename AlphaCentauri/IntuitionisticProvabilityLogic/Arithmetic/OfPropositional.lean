module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Propositional
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.Interpret
public import AlphaCentauri.IntuitionisticProvabilityLogic.OfPropositional

/-!
# Box-free fragment of the provability logic of `𝗛𝗔`

The formulas without `□` in the provability logic of `𝗛𝗔` are the theorems of intuitionistic
propositional logic.
-/

@[expose] public section

namespace FFL

open FirstOrder FirstOrder.ProvabilityAbstraction

@[simp, grind =]
lemma Propositional.Formula.interpret_toModal {α : Type*} {L : Language} [L.ReferenceableByᵢ L]
    {T₀ T : Theoryᵢ L} {𝔅 : Provabilityᵢ T₀ T}
    {f : IntuitionisticProvabilityLogic.Realization α L} {A : Propositional.Formula α} :
    A.toModal.interpret f 𝔅 = A.interpret ⟨f.val⟩ := by
  induction A <;> simp_all

/-- A propositional formula belongs to the provability logic of a theory relative to `𝗛𝗔`, and in
particular to that of `𝗛𝗔`, if and only if it is a theorem of `𝐈𝐧𝐭`.

- [AB05]
-/
theorem FirstOrder.Arithmetic.HeytingArithmetic.provable_provabilityLogicRelativeTo_toModal_iff
    {α : Type*} {T₀ T : ArithmeticTheoryᵢ} {𝔅 : Provabilityᵢ T₀ T} {A : Propositional.Formula α} :
    T.provabilityLogicRelativeTo 𝔅 𝗛𝗔 ⊢ A.toModal ↔ 𝐈𝐧𝐭 ⊢ A := by
  rw [← forall_provable_interpret_iff]
  constructor
  · intro h f
    simpa using h ⟨f.val⟩
  · intro h f
    simpa using h ⟨f.val⟩

end FFL

end
