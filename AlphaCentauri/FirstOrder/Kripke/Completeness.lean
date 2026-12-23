module

public import AlphaCentauri.FirstOrder.Kripke.Completeness.CanonicalModel
public import AlphaCentauri.FirstOrder.Kripke.Soundness

@[expose] public section
/-!
# Completeness of intuitionistic first-order logic for Kripke models
-/

namespace FFL.FirstOrder

open scoped FFL.FirstOrder.KripkeStructure

universe u

open Kripke.Canonical

/-- Strong completeness of intuitionistic first-order logic over a countable language for Kripke
models.
- [TvD88]
-/
theorem Theoryᵢ.complete {L : Language.{u}} [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)]
    {T : Theoryᵢ L} {σ : Sentenceᵢ L} :
    (∀ K : Kripke.Structure.{u, u} L, K ⊧* T → K ⊧ σ) → T ⊢ σ := by
  intro h
  by_contra hσ
  rw [Theoryᵢ.provable_iff_derivable] at hσ
  have hfv : ∀ τ : Sentenceᵢ L, ∀ x ∈ (τ : Propositionᵢ L).freeVariables, x ∈ (∅ : Set ℕ) := by
    simp
  obtain ⟨w₀, -, -, hw₀⟩ := exists_world (T := T) (C := ∅)
    (by simpa using Set.infinite_univ) (Γ := Rewriting.emb '' T)
    (by rintro _ ⟨τ, -, rfl⟩; exact hfv τ) (fun τ hτ ↦ Set.mem_image_of_mem _ hτ) (hfv σ) hσ
  have : Nonempty (World T) := ⟨w₀⟩
  have key : ∀ (w : (model T).World) (τ : Sentenceᵢ L),
      w ⊩[![]|Empty.elim] τ ↔ (τ : Propositionᵢ L) ∈ w.theory := fun w τ ↦
    Kripke.Structure.Forces.emb.symm.trans <| truth w fun x hx ↦ (hfv τ x hx).elim
  have hT : model T ⊧* T := ⟨fun τ hτ w ↦ (key w τ).mpr (w.subset τ hτ)⟩
  exact hw₀ <| (key w₀ σ).mp <| h (model T) hT w₀

/-- A theory over a countable language proves a sentence if and only if every Kripke model of the
theory satisfies it. -/
@[grind =]
lemma Theoryᵢ.provable_iff_kripke {L : Language.{u}} [∀ k, Countable (L.Func k)]
    [∀ k, Countable (L.Rel k)] {T : Theoryᵢ L} {σ : Sentenceᵢ L} :
    T ⊢ σ ↔ ∀ K : Kripke.Structure.{u, u} L, K ⊧* T → K ⊧ σ :=
  ⟨fun b K h ↦ K.sound_theory b h, Theoryᵢ.complete⟩

end FFL.FirstOrder
