module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Sigma1
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.Interpret

/-!
# Interpretations under `𝚺ᴬ₁`-realizations

Under a `𝚺ᴬ₁`-realization and the standard provability predicate, a formula whose implications are
all inside boxes is interpreted as the intuitionistic reading of a `𝚺ᴬ₁` sentence, and `𝗛𝗔` proves
that it implies its own provability.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FirstOrder FirstOrder.ProvabilityAbstraction FirstOrder.Arithmetic.Bootstrapping
  FirstOrder.Arithmetic.HeytingArithmetic Formula
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {α : Type*} {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] {A : Formula α}

namespace Formula

/-- - [AM18] -/
theorem exists_sigma1_interpret_eq (f : Sigma1Realization α) (hA : A.ImpModalized) :
    ∃ σ, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ ∧
      A.interpret f.toRealization T.standardProvability = σⁱ := by
  induction A with
  | atom a => exact f.mem a
  | falsum => exact ⟨⊥, by simp, by simp⟩
  | and A B ihA ihB =>
    obtain ⟨σ, hσ, eσ⟩ := ihA hA.1
    obtain ⟨π, hπ, eπ⟩ := ihB hA.2
    exact ⟨σ ⋏ π, by simp [hσ, hπ], by simp [eσ, eπ]⟩
  | or A B ihA ihB =>
    obtain ⟨σ, hσ, eσ⟩ := ihA hA.1
    obtain ⟨π, hπ, eπ⟩ := ihB hA.2
    exact ⟨σ ⋎ π, by simp [hσ, hπ], by simp [eσ, eπ]⟩
  | imp => exact (not_impModalized_imp hA).elim
  | box A => exact ⟨_, hierarchy_fefermanProvabilityPredᵢ T _, fefermanProvability_apply _⟩

@[simp, grind .]
lemma isSigma1_interpret (f : Sigma1Realization α) (hA : A.ImpModalized) :
    IsSigma1 (A.interpret f.toRealization T.standardProvability) := by
  obtain ⟨σ, hσ, e⟩ := exists_sigma1_interpret_eq (T := T) f hA
  exact e ▸ isSigma1_toIntuitionistic hσ

/-- - [AM18] -/
theorem provable_interpret_imp_standardProvability [𝗛𝗔 ⪯ T] (f : Sigma1Realization α)
    (hA : A.ImpModalized) :
    𝗛𝗔 ⊢ A.interpret f.toRealization T.standardProvability 🡒
      T.standardProvability (A.interpret f.toRealization T.standardProvability) := by
  obtain ⟨σ, hσ, e⟩ := exists_sigma1_interpret_eq (T := T) f hA
  rw [e]
  exact provable_imp_fefermanProvability _ hσ

end Formula

/-- - [AM18] -/
theorem provabilityLogicOn_sigma1_provable_atom_imp_box [𝗛𝗔 ⪯ T] {a : α} :
    T.provabilityLogicOn T.standardProvability (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) ⊢ #a 🡒 □#a :=
  fun f ↦ WeakerThan.pbl (provable_interpret_imp_standardProvability f impModalized_atom)

end FFL.IntuitionisticProvabilityLogic

end
