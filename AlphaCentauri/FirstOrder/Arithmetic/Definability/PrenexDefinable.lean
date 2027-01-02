module

public import Foundation.FirstOrder.Arithmetic.Definability.PrenexDefinable
public import Foundation.FirstOrder.Arithmetic.Definability.Hierarchy

/-!
# Quantifiers and negation of prenex definable relations
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.PrenexDefinable

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bounding

variable {V : Type*} [ORingStructure V] {k s : ℕ} {Γ : Polarity} {P : (Fin k → V) → Prop}

lemma zero_iff : PrenexDefinable Γ 0 P ↔ 𝚺ᴬ₀.Definable P := by
  constructor
  · intro h
    exact h.definable.of_zero
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.val, PrenexHierarchy.zero_iff.mpr φ.sigma_prop, fun v ↦ hφ.iff⟩

lemma neg (h : PrenexDefinable Γ s P) : PrenexDefinable Γ.alt s fun v ↦ ¬P v := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨∼φ, hφ.neg, fun v ↦ by simp [← hP v]⟩

lemma sigma_succ_iff : PrenexDefinable 𝚺 (s + 1) P ↔
    ∃ Q : (Fin (k + 1) → V) → Prop, PrenexDefinable 𝚷 s Q ∧ ∀ v, P v ↔ ∃ x, Q (x :> v) := by
  constructor
  · rintro ⟨φ, hφ, hP⟩
    obtain ⟨ψ, hψ, rfl⟩ := PrenexHierarchy.sigma_succ_iff.mp hφ
    exact ⟨fun v ↦ ψ.Eval v id, ⟨ψ, hψ, fun _ ↦ Iff.rfl⟩, fun v ↦ by simp [← hP v]⟩
  · rintro ⟨Q, ⟨ψ, hψ, hQ⟩, hP⟩
    exact ⟨∃¹ ψ, hψ.exs, fun v ↦ by simp [hP v, ← hQ _]⟩

lemma pi_succ_iff : PrenexDefinable 𝚷 (s + 1) P ↔
    ∃ Q : (Fin (k + 1) → V) → Prop, PrenexDefinable 𝚺 s Q ∧ ∀ v, P v ↔ ∀ x, Q (x :> v) := by
  constructor
  · rintro ⟨φ, hφ, hP⟩
    obtain ⟨ψ, hψ, rfl⟩ := PrenexHierarchy.pi_succ_iff.mp hφ
    exact ⟨fun v ↦ ψ.Eval v id, ⟨ψ, hψ, fun _ ↦ Iff.rfl⟩, fun v ↦ by simp [← hP v]⟩
  · rintro ⟨Q, ⟨ψ, hψ, hQ⟩, hP⟩
    exact ⟨∀¹ ψ, hψ.all, fun v ↦ by simp [hP v, ← hQ _]⟩

end FFL.FirstOrder.Arithmetic.PrenexDefinable
