module

public import Foundation.FirstOrder.LK.Basic

/-!
# Proofs in the sequent calculus

Auxiliary lemmas for `Foundation.FirstOrder.LK.Basic`.
-/

@[expose] public section

namespace FFL.FirstOrder.Theory.Proof

variable {L₁ L₂ : Language} {T : Theory L₁} {σ : Sentence L₁}

lemma lMap (Φ : L₁ →ᵥ L₂) (h : T ⊢ σ) : T.lMap Φ ⊢ σ.lMap Φ := by
  obtain ⟨Γ, hΓ, ⟨d⟩⟩ := provable_iff.mp h
  apply provable_iff.mpr
  use Γ.map (.lMap Φ)
  and_intros
  · simpa [Theory.lMap] using fun ψ hψ ↦ ⟨ψ, hΓ ψ hψ, rfl⟩
  · exact ⟨(d.lMap Φ).cast (by simp [LK.Sequent.embed, Multiset.tilde_def, Semiformula.lMap_emb])⟩

end FFL.FirstOrder.Theory.Proof
