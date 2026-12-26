module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Eq
public import AlphaCentauri.FirstOrder.Tarski.Intuitionistic
public import Foundation.FirstOrder.Tarski.Eq

@[expose] public section
/-! # Equality axioms of intuitionistic logic in Tarski structures -/

namespace FFL.FirstOrder

variable {L : Language} [L.Eq]

@[grind .]
lemma Theoryᵢ.equality_isCoherentImplication :
    ∀ σ ∈ 𝗘𝗤ᵢ L, σ.IsCoherentImplication := by
  rintro _ (_ | _ | _ | _ | _) <;>
    simp [Theoryᵢ.Eq.refl, Theoryᵢ.Eq.symm, Theoryᵢ.Eq.trans, Theoryᵢ.Eq.funcExt,
      Theoryᵢ.Eq.relExt]

@[grind .]
lemma Theoryᵢ.equality_hasCoherentAntecedents :
    ∀ σ ∈ 𝗘𝗤ᵢ L, σ.HasCoherentAntecedents :=
  fun σ hσ ↦ (equality_isCoherentImplication σ hσ).hasCoherentAntecedents

@[simp]
lemma Theoryᵢ.models_toClassical_equality_iff {M : Type*} [Nonempty M] [Tarski.Structure L M] :
    M↓[L] ⊧* (𝗘𝗤ᵢ L).toClassical ↔ M↓[L] ⊧* 𝗘𝗤 L := by
  rw [models_toClassical_iff, models_theory_iff]
  constructor
  · intro h σ hσ
    cases hσ with
    | refl => simpa [models_iff, Theoryᵢ.Eq.refl] using h _ (IsEqAxiomᵢ.refl)
    | symm => simpa [models_iff, Theoryᵢ.Eq.symm] using h _ (IsEqAxiomᵢ.symm)
    | trans => simpa [models_iff, Theoryᵢ.Eq.trans] using h _ (IsEqAxiomᵢ.trans)
    | funcExt f =>
      simpa [models_iff, Theoryᵢ.Eq.funcExt, Function.comp_def, Matrix.fun_eq_vec_two]
        using h _ (IsEqAxiomᵢ.funcExt f)
    | relExt r =>
      simpa [models_iff, Theoryᵢ.Eq.relExt, -Semiformula.eval_rel, Semiformula.eval_rel']
        using h _ (IsEqAxiomᵢ.relExt r)
  · intro h σ hσ
    cases hσ with
    | refl => simpa [models_iff, Theoryᵢ.Eq.refl] using h _ (Theory.IsEqAxiom.refl)
    | symm => simpa [models_iff, Theoryᵢ.Eq.symm] using h _ (Theory.IsEqAxiom.symm)
    | trans => simpa [models_iff, Theoryᵢ.Eq.trans] using h _ (Theory.IsEqAxiom.trans)
    | funcExt f =>
      simpa [models_iff, Theoryᵢ.Eq.funcExt, Function.comp_def, Matrix.fun_eq_vec_two]
        using h _ (Theory.IsEqAxiom.funcExt f)
    | relExt r =>
      simpa [models_iff, Theoryᵢ.Eq.relExt, -Semiformula.eval_rel, Semiformula.eval_rel']
        using h _ (Theory.IsEqAxiom.relExt r)

end FFL.FirstOrder
