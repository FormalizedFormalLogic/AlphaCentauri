module

public import AlphaCentauri.FirstOrder.LJ.Theory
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
  have hfv : ∀ τ : Sentenceᵢ L, ∀ i ∈ (τ : Propositionᵢ L).freeVariables, i ∈ (∅ : Set ℕ) := by
    simp
  obtain ⟨x₀, -, -, hx₀⟩ := exists_world (T := T) (C := ∅)
    (by simpa using Set.infinite_univ) (Γ := Rewriting.emb '' T)
    (by rintro _ ⟨τ, -, rfl⟩; exact hfv τ) (fun τ hτ ↦ Set.mem_image_of_mem _ hτ) (hfv σ) hσ
  have : Nonempty (World T) := ⟨x₀⟩
  have key : ∀ (x : (model T).World) (τ : Sentenceᵢ L),
      x ⊩ τ ↔ (τ : Propositionᵢ L) ∈ x.theory := fun x τ ↦
    Kripke.Structure.Forces.emb.symm.trans <| truth x fun i hi ↦ (hfv τ i hi).elim
  have hT : model T ⊧* T := ⟨fun τ hτ x ↦ (key x τ).mpr (x.subset τ hτ)⟩
  exact hx₀ <| (key x₀ σ).mp <| h (model T) hT x₀

/-- A theory over a countable language proves a sentence if and only if every Kripke model of the
theory satisfies it. -/
@[grind =]
lemma Theoryᵢ.provable_iff_kripke {L : Language.{u}} [∀ k, Countable (L.Func k)]
    [∀ k, Countable (L.Rel k)] {T : Theoryᵢ L} {σ : Sentenceᵢ L} :
    T ⊢ σ ↔ ∀ K : Kripke.Structure.{u, u} L, K ⊧* T → K ⊧ σ :=
  ⟨fun b K h ↦ K.sound_theory b h, Theoryᵢ.complete⟩

/-! ## Rules under universal closures -/

namespace Theoryᵢ

open Kripke.Structure

variable {L : Language.{u}} [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)]
    {T : Theoryᵢ L} {n : ℕ}

lemma provable_allClosure_and {φ ψ : Semisentenceᵢ L n} (h₁ : T ⊢ ∀¹* φ) (h₂ : T ⊢ ∀¹* ψ) :
    T ⊢ ∀¹* (φ ⋏ ψ) := by
  apply Theoryᵢ.complete
  intro K hK x
  apply Forces.allClosure
  intro y _ bv hbv
  exact ⟨(K.sound_theory h₁ hK y).of_allClosure hbv, (K.sound_theory h₂ hK y).of_allClosure hbv⟩

lemma provable_allClosure_imp_imp {φ ψ χ : Semisentenceᵢ L n} (h : T ⊢ ∀¹* (φ ⋏ ψ 🡒 χ)) :
    T ⊢ ∀¹* (φ 🡒 ψ 🡒 χ) := by
  apply Theoryᵢ.complete
  intro K hK x
  apply Forces.allClosure
  intro y _ bv hbv z hz h₁ w hw h₂
  have hbv' (i) : bv i ∈ K.Domain w := K.domain_monotone (K.rel_trans hz hw) (hbv i)
  exact (K.sound_theory h hK w).of_allClosure hbv' w (K.rel_refl w)
    ⟨Forces.monotone (fun i ↦ K.domain_monotone hz (hbv i)) (fun i ↦ i.elim) h₁ hw, h₂⟩

lemma provable_allClosure_imp_all {φ : Semisentenceᵢ L n} {ψ : Semisentenceᵢ L (n + 1)}
    (h : T ⊢ ∀¹* ((φ ⇜ fun i ↦ #i.succ) 🡒 ψ)) : T ⊢ ∀¹* (φ 🡒 ∀¹ ψ) := by
  apply Theoryᵢ.complete
  intro K hK x
  apply Forces.allClosure
  intro y _ bv hbv z hz h₁ w hw a ha
  have hbv' : ∀ i, (a :> bv) i ∈ K.Domain w :=
    Fin.cases (by simpa using ha) fun i ↦ by
      simpa using K.domain_monotone (K.rel_trans hz hw) (hbv i)
  apply (K.sound_theory h hK w).of_allClosure hbv' w (K.rel_refl w)
  apply (Forces.rew (by simp) fun i ↦ i.elim).mpr
  exact Forces.monotone (fun i ↦ K.domain_monotone hz (hbv i)) (fun i ↦ i.elim) h₁ hw

end Theoryᵢ

end FFL.FirstOrder
