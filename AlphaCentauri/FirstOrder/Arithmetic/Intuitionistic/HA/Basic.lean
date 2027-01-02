module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.iPeanoMinus.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Schemata

@[expose] public section
/-!
# Heyting arithmetic

Heyting arithmetic `𝗛𝗔` is the theory `𝗶𝗣𝗔⁻` together with the induction scheme for every formula.
-/

namespace FFL.FirstOrder.Arithmetic

/-- Heyting arithmetic: `𝗶𝗣𝗔⁻` together with the induction scheme for every formula. -/
def HeytingArithmetic : ArithmeticTheoryᵢ := 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ fun _ ↦ True

@[inherit_doc]
notation "𝗛𝗔" => HeytingArithmetic

instance : 𝗶𝗣𝗔⁻ ⪯ 𝗛𝗔 := Entailment.WeakerThan.ofSubset Set.subset_union_left

end FFL.FirstOrder.Arithmetic
