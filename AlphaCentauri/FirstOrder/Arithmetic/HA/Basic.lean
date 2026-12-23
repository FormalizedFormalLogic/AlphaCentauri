module

public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Rewrite
public import AlphaCentauri.FirstOrder.LJ.Derivable

@[expose] public section
/-!
# Heyting arithmetic

Heyting arithmetic `𝗛𝗔` is the theory of the sentences provable in the system
`𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]`, that is, over `𝗶𝗣𝗔⁻` with the induction rule for every formula.
-/

namespace FFL.FirstOrder.Arithmetic

/-- Heyting arithmetic: the sentences provable in `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]`. -/
def HeytingArithmetic : ArithmeticTheoryᵢ := Entailment.theory 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]

@[inherit_doc]
notation "𝗛𝗔" => HeytingArithmetic

namespace HeytingArithmetic

/-- `𝗛𝗔` proves the same sentences as `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]`. -/
@[grind =]
lemma provable_iff {σ : Sentenceᵢ ℒₒᵣ} : 𝗛𝗔 ⊢ σ ↔ 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True] ⊢ σ := by
  constructor
  · rintro ⟨⟨_, hΔ, d⟩⟩
    exact InductionCalculus.Derivable.cut_provable hΔ ⟨.ofLJ d⟩
  · intro h
    exact Entailment.by_axm (show σ ∈ 𝗛𝗔 from h)

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
