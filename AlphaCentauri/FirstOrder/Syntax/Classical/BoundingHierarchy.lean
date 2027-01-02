module

public import Foundation.FirstOrder.Syntax.Classical.BoundingHierarchy
public import Foundation.FirstOrder.Tarski.Basic

/-!
# True sentences of a prenex hierarchy
-/

@[expose] public section

namespace FFL.FirstOrder.Bounding

variable {L : Language}

/-- The prenex sentences, those in `ℬ.PrenexHierarchy Γ s`, that are true in `M`. -/
def trueSentencesOn (ℬ : Bounding L) (Γ : Polarity) (s : ℕ) (M : Type*) [Nonempty M]
    [Tarski.Structure L M] : Set (Sentence L) :=
  {σ | ℬ.PrenexHierarchy Γ s σ ∧ M↓[L] ⊧ σ}

instance models_trueSentencesOn {ℬ : Bounding L} {Γ : Polarity} {s : ℕ} {M : Type*} [Nonempty M]
    [Tarski.Structure L M] : M↓[L] ⊧* ℬ.trueSentencesOn Γ s M :=
  ⟨fun _ h ↦ h.2⟩

end FFL.FirstOrder.Bounding
