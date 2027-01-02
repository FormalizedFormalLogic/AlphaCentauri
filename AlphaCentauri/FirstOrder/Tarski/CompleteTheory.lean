module

public import Foundation.FirstOrder.LK.Soundness

/-!
# Complete theories and their models
-/

@[expose] public section

namespace FFL.FirstOrder

open _root_.FFL.Entailment

variable {L : Language} {T : Theory L}

instance Tarski.Struc.complete_theory (N : Tarski.Struc L) :
    Entailment.Complete (Semantics.theory N : Theory L) := by
  apply complete_def.mpr
  intro σ
  by_cases h : N ⊧ σ
  · exact .inl <| by_axm h
  · exact .inr <| by_axm <| by simpa [Semantics.theory] using h

/-- A complete theory proves exactly the sentences true in any one of its models. -/
lemma Theory.provable_iff_models [Entailment.Complete T] {N : Tarski.Struc L} (hN : N ⊧* T)
    {σ : Sentence L} : T ⊢ σ ↔ N ⊧ σ := by
  constructor
  · exact fun h ↦ Theory.Proof.sound h hN
  · intro h
    apply (Complete.con σ).resolve_right
    intro h'
    exact absurd h <| by simpa using Theory.Proof.sound h' hN

end FFL.FirstOrder
