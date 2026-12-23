module

public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Schema

@[expose] public section
/-!
# Heyting arithmetic

Heyting arithmetic `𝗛𝗔` is the theory `𝗶𝗣𝗔⁻` together with the induction scheme for every formula.
It proves the same sentences as the system `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]`, that is, as `𝗶𝗣𝗔⁻` with the
induction rule for every formula.
-/

namespace FFL.FirstOrder.Arithmetic

/-- Heyting arithmetic: `𝗶𝗣𝗔⁻` together with the induction scheme for every formula. -/
def HeytingArithmetic : ArithmeticTheoryᵢ := 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ fun _ ↦ True

@[inherit_doc]
notation "𝗛𝗔" => HeytingArithmetic

namespace HeytingArithmetic

/-- `𝗛𝗔` proves the same sentences as `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]`. -/
@[grind =]
lemma provable_iff {σ : Sentenceᵢ ℒₒᵣ} : 𝗛𝗔 ⊢ σ ↔ 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True] ⊢ σ :=
  (InductionCalculus.provable_iff_inductionScheme 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]).symm

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
