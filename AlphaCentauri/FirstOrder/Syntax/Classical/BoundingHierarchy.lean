module

public import Foundation.FirstOrder.Syntax.Classical.BoundingHierarchy
public import Foundation.FirstOrder.Tarski.Basic

/-!
# Levels of formulas and true sentences of a prenex hierarchy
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

/-- Every formula belongs to some level of the hierarchy. -/
lemma Hierarchy.exists_level {ℬ : Bounding L} {ξ : Type*} {n : ℕ} (φ : Semiformula L ξ n) :
    ∃ s, ∀ Γ, ℬ.Hierarchy Γ s φ := by
  induction φ using Semiformula.rec' with
  | hverum | hfalsum | hrel | hnrel => exact ⟨0, by simp⟩
  | hand φ ψ ihφ ihψ =>
    obtain ⟨s₁, h₁⟩ := ihφ
    obtain ⟨s₂, h₂⟩ := ihψ
    exact ⟨max s₁ s₂, fun Γ ↦ .and ((h₁ Γ).mono (by simp)) ((h₂ Γ).mono (by simp))⟩
  | hor φ ψ ihφ ihψ =>
    obtain ⟨s₁, h₁⟩ := ihφ
    obtain ⟨s₂, h₂⟩ := ihψ
    exact ⟨max s₁ s₂, fun Γ ↦ .or ((h₁ Γ).mono (by simp)) ((h₂ Γ).mono (by simp))⟩
  | hall φ ih =>
    obtain ⟨s, h⟩ := ih
    exact ⟨s + 2, (Hierarchy.pi (h 𝚺)).accum⟩
  | hexs φ ih =>
    obtain ⟨s, h⟩ := ih
    exact ⟨s + 2, (Hierarchy.sigma (h 𝚷)).accum⟩

end FFL.FirstOrder.Bounding
