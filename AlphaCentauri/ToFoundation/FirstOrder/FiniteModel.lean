module

public import Foundation.FirstOrder.LK.Completeness.CounterModel

/-!
# Finite models and finite parts of theories
-/

@[expose] public section

namespace FFL.FirstOrder

open _root_.FFL.Entailment

namespace Theory

variable {L : Language} {T U : Theory L}

/-- `T` has a finite model. -/
def HasFiniteModel (T : Theory L) : Prop :=
  ∃ (V : Type) (_ : Nonempty V) (_ : Finite V) (_ : Tarski.Structure L V), V↓[L] ⊧* T

/-- A finite model can be taken to interpret the equality symbol as equality. -/
lemma HasFiniteModel.exists_eq [L.Eq] [𝗘𝗤 L ⪯ T] (h : T.HasFiniteModel) :
    ∃ (V : Type) (_ : Nonempty V) (_ : Finite V) (_ : Tarski.Structure L V)
      (_ : Tarski.Structure.Eq L V), V↓[L] ⊧* T := by
  obtain ⟨V, hV, hf, s, hT⟩ := h
  have : V↓[L] ⊧* 𝗘𝗤 L := models_of_subtheory hT
  use Tarski.Structure.Eq.QuotEq L V
  have : Finite (Tarski.Structure.Eq.QuotEq L V) :=
    inferInstanceAs (Finite (Quotient (Tarski.Structure.Eq.eqvSetoid L V)))
  use inferInstance, inferInstance, inferInstance, inferInstance
  exact (Tarski.Structure.Eq.QuotEq.elementaryEquiv L V).modelsTheory.mpr hT

/-- Finitely many theorems of `T` follow from finitely many axioms of `T`. -/
lemma exists_finite_subset_weakerThan (hU : U.Finite) (h : U ⪯ T) :
    ∃ F ⊆ T, F.Finite ∧ U ⪯ F := by
  have (σ : U) : ∃ F : Theory L, F ⊆ T ∧ F.Finite ∧ F ⊢ σ.val := by
    obtain ⟨F, hF, hfin, hσ⟩ := Compact.finite_provable (h.pbl <| by_axm σ.prop)
    use F
    and_intros
    · exact hF
    · simpa using hfin
    · exact hσ
  choose F hF hfin hσ using this
  have := hU.to_subtype
  use ⋃ σ, F σ
  and_intros
  · exact Set.iUnion_subset hF
  · exact Set.finite_iUnion hfin
  · apply WeakerThan.ofAxm!
    intro σ hσU
    exact Axiomatized.weakening (Set.subset_iUnion F ⟨σ, hσU⟩) (hσ ⟨σ, hσU⟩)

end Theory

end FFL.FirstOrder
