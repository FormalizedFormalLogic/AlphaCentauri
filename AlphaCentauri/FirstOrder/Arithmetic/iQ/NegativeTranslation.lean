module

public import AlphaCentauri.FirstOrder.Arithmetic.iQ.Basic
public import AlphaCentauri.FirstOrder.LJ.GödelGentzen
public import AlphaCentauri.FirstOrder.Tarski.Intuitionistic.Eq

@[expose] public section
/-! # Negative translation of Robinson's `𝗤` -/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ

@[grind .]
lemma IntuitionisticRobinsonQ.hasCoherentAntecedents :
    ∀ π ∈ 𝗶𝗤, π.HasCoherentAntecedents := by
  intro π hπ
  cases hπ with
  | equal π hπ => exact Theoryᵢ.equality_hasCoherentAntecedents π hπ
  | _ => simp [LogicalConnective.iff, Semiformulaᵢ.neg_def]

namespace RobinsonQ

variable {M : Type} [Nonempty M] [Tarski.Structure ℒₒᵣ M]

@[grind =]
lemma models_iff_toClassical :
    M↓[ℒₒᵣ] ⊧* 𝗤 ↔ M↓[ℒₒᵣ] ⊧* 𝗶𝗤.toClassical := by
  rw [Theoryᵢ.models_toClassical_iff]
  constructor
  · intro h π hπ
    cases hπ with
    | equal π hπ =>
      exact Theoryᵢ.models_toClassical_iff.mp (Theoryᵢ.models_toClassical_equality_iff.mpr <|
        models_theory_iff.mpr fun σ hσ ↦ models_theory_iff.mp h σ (.equal σ hσ)) π hπ
    | succNeZero => simpa [models_iff] using models_theory_iff.mp h _ IsRobinsonQAxiom.succNeZero
    | succInj => simpa [models_iff] using models_theory_iff.mp h _ IsRobinsonQAxiom.succInj
    | zeroOrSucc => simpa [models_iff] using models_theory_iff.mp h _ IsRobinsonQAxiom.zeroOrSucc
    | addZero => simpa [models_iff] using models_theory_iff.mp h _ IsRobinsonQAxiom.addZero
    | addSucc => simpa [models_iff] using models_theory_iff.mp h _ IsRobinsonQAxiom.addSucc
    | mulZero => simpa [models_iff] using models_theory_iff.mp h _ IsRobinsonQAxiom.mulZero
    | mulSucc => simpa [models_iff] using models_theory_iff.mp h _ IsRobinsonQAxiom.mulSucc
    | ltDef => simpa [models_iff] using models_theory_iff.mp h _ IsRobinsonQAxiom.ltDef
  · intro h
    apply models_theory_iff.mpr
    intro σ hσ
    cases hσ with
    | equal σ hσ =>
      exact models_theory_iff.mp
        (Theoryᵢ.models_toClassical_equality_iff.mp <|
          Theoryᵢ.models_toClassical_iff.mpr fun π hπ ↦ h π (.equal π hπ)) σ hσ
    | succNeZero => simpa [models_iff] using h _ IsIntuitionisticRobinsonQAxiom.succNeZero
    | succInj => simpa [models_iff] using h _ IsIntuitionisticRobinsonQAxiom.succInj
    | zeroOrSucc => simpa [models_iff] using h _ IsIntuitionisticRobinsonQAxiom.zeroOrSucc
    | addZero => simpa [models_iff] using h _ IsIntuitionisticRobinsonQAxiom.addZero
    | addSucc => simpa [models_iff] using h _ IsIntuitionisticRobinsonQAxiom.addSucc
    | mulZero => simpa [models_iff] using h _ IsIntuitionisticRobinsonQAxiom.mulZero
    | mulSucc => simpa [models_iff] using h _ IsIntuitionisticRobinsonQAxiom.mulSucc
    | ltDef => simpa [models_iff] using h _ IsIntuitionisticRobinsonQAxiom.ltDef

variable {σ : Sentence ℒₒᵣ}

@[grind =]
theorem provable_iff_doubleNegation : 𝗤 ⊢ σ ↔ 𝗶𝗤 ⊢ σᴺ :=
  provable_iff_doubleNegation_of_hasCoherentAntecedents
    IntuitionisticRobinsonQ.hasCoherentAntecedents fun _ _ _ ↦ models_iff_toClassical

@[grind .]
theorem unprovable_falsum_iff : 𝗤 ⊬ ⊥ ↔ 𝗶𝗤 ⊬ ⊥ :=
  unprovable_falsum_iff_of_hasCoherentAntecedents
    IntuitionisticRobinsonQ.hasCoherentAntecedents fun _ _ _ ↦ models_iff_toClassical

end RobinsonQ

end FFL.FirstOrder.Arithmetic
