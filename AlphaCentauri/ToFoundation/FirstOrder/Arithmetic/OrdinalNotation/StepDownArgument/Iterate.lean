module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Definability
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation.StepDownArgument.Exponentiation

/-!
# Iterated step-down arguments

Step-down arguments repeating `fund m`, and those descending from `ω · b + j` to the successor of a
smaller `ω · a + c`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

namespace StepDownArgument

variable {m α β i : V}

section fundIterate

def fundIterateBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “s m α. ∃ f, !stepDownArgumentFundDef f 0 0 ∧ !stepDownArgumentAddDef s α f”
  succ := .mkSigma “s t i m α. ∃ γ, !stepDownIterateDef γ m α i ∧
    ∃ f, !stepDownArgumentFundDef f m γ ∧ !stepDownArgumentCompositionDef s f t”

noncomputable def fundIterateConstruction : PR.Construction V fundIterateBlueprint where
  zero v := identity (v 1)
  succ v i t := composition (fund (v 0) (stepDownIterate (v 0) (v 1) i)) t
  zero_defined := .mk fun v ↦ by
    simp only [fundIterateBlueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp [identity, fund_defined.iff, add_defined.iff]
  succ_defined := .mk fun v ↦ by
    simp only [fundIterateBlueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp [stepDownIterate_defined.iff, fund_defined.iff, composition_defined.iff]

/-- `fundIterate m α i` is `fund m` applied `i` times from `α`, the step-down argument from `α` to
`stepDownIterate m α i`.
- [Fre15, Definition 2.1] -/
noncomputable def fundIterate (m α i : V) : V := fundIterateConstruction.result ![m, α] i

@[simp]
lemma fundIterate_zero (m α : V) : fundIterate m α 0 = identity α := by
  simp [fundIterate, fundIterateConstruction]

@[simp]
lemma fundIterate_succ (m α i : V) :
    fundIterate m α (i + 1) = composition (fund m (stepDownIterate m α i)) (fundIterate m α i) := by
  simp [fundIterate, fundIterateConstruction]

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentFundIterateDef : 𝚺ᴬ₁.Semisentence 4 :=
  fundIterateBlueprint.resultDef.rew (Rew.subst ![#0, #3, #1, #2])

instance fundIterate_defined :
    𝚺ᴬ₁-Function₃ (fundIterate : V → V → V → V) via stepDownArgumentFundIterateDef :=
  .mk fun v ↦ by
    simp [stepDownArgumentFundIterateDef, fundIterate,
      fundIterateConstruction.result_defined_iff, Matrix.fun_eq_vec_two]

instance fundIterate_definable : 𝚺ᴬ₁-Function₃ (fundIterate : V → V → V → V) :=
  fundIterate_defined.to_definable

end fundIterate

section descend

open Classical in
/-- The step-down argument from `β = ω · b + j` to `α + 1` for `α = ω · a + c` below `β`: `j`
step-downs to `ω · b`, then `fund 0` down to `ω · (a + 1)` and `fund c` to `ω · a + c + 1`, or
`j - c - 1` step-downs when `a = b`.
- [Fre15, Definition 2.1] -/
noncomputable def descend (α β : V) : V :=
  if omegaCoefficient α = omegaCoefficient β then
    fundIterate 0 β (finitePart β - finitePart α - 1)
  else
    composition
      (fund (finitePart α) (stepDownIterate 0 β
        (finitePart β + 2 * (omegaCoefficient β - omegaCoefficient α - 1))))
      (fundIterate 0 β (finitePart β + 2 * (omegaCoefficient β - omegaCoefficient α - 1)))

open Classical in
instance descend_definable : 𝚺ᴬ₁-Function₂ (descend : V → V → V) := by
  unfold descend
  apply definableFunction_ite (by definability) (by definability)
  definability

end descend

end StepDownArgument

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
