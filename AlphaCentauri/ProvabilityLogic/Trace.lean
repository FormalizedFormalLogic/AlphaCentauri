module

public import Foundation.ProvabilityLogic.Trace

/-!
# Traces of formulas and logics
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Logic

variable {α : Type*} {L L₁ L₂ : Logic α}

lemma trace_mono (h : L₁ ⪯ L₂) : L₁.trace ⊆ L₂.trace := Set.biUnion_subset_biUnion_left h.subset

lemma trace_eq_univ_of_A_weakerThan (h : 𝐀 ⪯ L) : L.trace = .univ :=
  Set.eq_univ_of_univ_subset <| GLAlpha.trace_eq.symm.trans_subset <| trace_mono h

end FFL.ProvabilityLogic.Logic
