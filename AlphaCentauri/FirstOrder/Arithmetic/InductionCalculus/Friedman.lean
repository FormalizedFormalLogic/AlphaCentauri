module

public import AlphaCentauri.FirstOrder.LJ.Friedman
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Basic

@[expose] public section
/-!
# Friedman's translation of `InductionCalculus` derivations
-/

namespace FFL.FirstOrder.Arithmetic

open Rewriting LawfulSyntacticRewriting

namespace InductionCalculus

variable {𝓢 : InductionCalculus}

namespace Derivation

/-- The Friedman translation of a derivation in `𝓢`, where an empty succedent becomes `A`, if the
Friedman translation of every axiom of the base theory is provable and the induction class is
closed under the translation. -/
noncomputable def friedmanTranslation
    (hT : ∀ (A : Propositionᵢ ℒₒᵣ), ∀ σ ∈ 𝓢.theory,
      0 ⊢ᴵ[𝓢] some ((σ : Propositionᵢ ℒₒᵣ)^[A]))
    (hD : ∀ (A : Semipropositionᵢ ℒₒᵣ 1) φ, 𝓢.inductionClass φ → 𝓢.inductionClass (φ^[A]))
    {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ} :
    Γ ⊢ᴵ[𝓢]! Ξ → ∀ A : Propositionᵢ ℒₒᵣ, Γ.map (·^[A]) ⊢ᴵ[𝓢]! some (Ξ.elim A (·^[A]))
  | axm (σ := σ) h, A => (hT A σ h).some.cast (by simp) rfl
  | ind (Γ := Γ) φ hφ t d₀ d, A =>
    (ind (Γ := Γ.map (·^[A])) (φ^[Rew.bShift ▹ A]) (hD _ φ hφ) t
      ((friedmanTranslation hT hD d₀ A).cast rfl
        (by simp [Semiformulaᵢ.subst_friedmanTranslation]))
      ((friedmanTranslation hT hD d (shift A)).cast
        (by simp [Rewriting.shifts, Multiset.map_map, Semiformulaᵢ.shift_friedmanTranslation,
          Semiformulaᵢ.free_friedmanTranslation])
        (by simp [Semiformulaᵢ.shift_bShift_friedmanTranslation]))).cast rfl
      (by simp [Semiformulaᵢ.subst_friedmanTranslation])
  | identity R v, A => ofLJ (LJ.Derivation.eta (.rel R v ⋎ A)) |>.cast (by simp)
  | cut (φ := φ) (Γ := Γ) (Δ := Δ) (Ξ := Ξ) dφ d, A =>
    (cut (φ := φ^[A]) (Γ := Γ.map (·^[A])) (Δ := Δ.map (·^[A]))
      (Ξ := some (Ξ.elim A (·^[A]))) (friedmanTranslation hT hD dφ A)
      ((friedmanTranslation hT hD d A).cast (by simp))).cast (by simp)
  | contraction (Γ := Γ) (φ := φ) d, A =>
    (contraction (Γ := Γ.map (·^[A])) (φ := φ^[A])
      ((friedmanTranslation hT hD d A).cast (by simp) rfl)).cast (by simp) rfl
  | weakening (Γ := Γ) (φ := φ) d, A =>
    (weakening (Γ := Γ.map (·^[A])) (φ := φ^[A]) (friedmanTranslation hT hD d A)).cast (by simp) rfl
  | weakeningRight (φ := φ) d, A =>
    cutOne (φ := A) (Ξ := some (φ^[A])) (friedmanTranslation hT hD d A)
      (ofLJ (LJ.Derivation.friedmanTranslationIntro A φ))
  | verum, A =>
    (positiveImply (Γ := 0) (φ := A) (ψ := A)
      ((ofLJ (LJ.Derivation.eta A)).cast (by simp))).cast (by simp) rfl
  | falsum, A => (ofLJ (LJ.Derivation.eta A)).cast (by simp)
  | positiveImply (Γ := Γ) (φ := φ) (ψ := ψ) d, A =>
    (positiveImply (Γ := Γ.map (·^[A])) (φ := φ^[A]) (ψ := ψ^[A])
      ((friedmanTranslation hT hD d A).cast (by simp))).cast (by simp)
  | negativeImply (Γ := Γ) (Δ := Δ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ, A =>
    (negativeImply (Γ := Γ.map (·^[A])) (Δ := Δ.map (·^[A]))
      (Ξ := some (Ξ.elim A (·^[A]))) (φ := φ^[A]) (ψ := ψ^[A])
      (friedmanTranslation hT hD dφ A)
      ((friedmanTranslation hT hD dψ A).cast (by simp))).cast (by simp)
  | positiveAnd dφ dψ, A =>
    positiveAnd (friedmanTranslation hT hD dφ A) (friedmanTranslation hT hD dψ A)
  | negativeAnd (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) d, A =>
    (negativeAnd (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[A]) (ψ := ψ^[A]) ((friedmanTranslation hT hD d A).cast (by simp))).cast (by simp)
  | positiveOrLeft d, A => positiveOrLeft (friedmanTranslation hT hD d A)
  | positiveOrRight d, A => positiveOrRight (friedmanTranslation hT hD d A)
  | negativeOr (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ, A =>
    (negativeOr (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[A]) (ψ := ψ^[A])
      ((friedmanTranslation hT hD dφ A).cast (by simp))
      ((friedmanTranslation hT hD dψ A).cast (by simp))).cast
      (by simp)
  | positiveForall (Γ := Γ) (φ := φ) d, A =>
    (positiveForall (Γ := Γ.map (·^[A])) (φ := φ^[Rew.bShift ▹ A])
      ((friedmanTranslation hT hD d (shift A)).cast
        (by simp [Rewriting.shifts, Multiset.map_map, Semiformulaᵢ.shift_friedmanTranslation])
        (by simp [Semiformulaᵢ.free_friedmanTranslation]))).cast
  | negativeForall (Γ := Γ) (Ξ := Ξ) (φ := φ) (t := t) d, A =>
    (negativeForall (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[Rew.bShift ▹ A]) (t := t)
      ((friedmanTranslation hT hD d A).cast
        (by simp [Semiformulaᵢ.subst_friedmanTranslation]))).cast (by simp)
  | positiveExists (Γ := Γ) (φ := φ) (t := t) d, A =>
    (positiveExists (Γ := Γ.map (·^[A])) (φ := φ^[Rew.bShift ▹ A]) (t := t)
      ((friedmanTranslation hT hD d A).cast (by simp)
        (by simp [Semiformulaᵢ.subst_friedmanTranslation]))).cast
      (by simp)
  | negativeExists (Γ := Γ) (Ξ := Ξ) (φ := φ) d, A =>
    (negativeExists (Γ := Γ.map (·^[A])) (Ξ := some (Ξ.elim A (·^[A])))
      (φ := φ^[Rew.bShift ▹ A])
      ((friedmanTranslation hT hD d (shift A)).cast
        (by simp [Rewriting.shifts, Multiset.map_map,
          Semiformulaᵢ.shift_friedmanTranslation, Semiformulaᵢ.free_friedmanTranslation])
        (by cases Ξ <;> simp [LJ.Head.shift, Semiformulaᵢ.shift_friedmanTranslation]))).cast
      (by simp)

end Derivation

/-- If the Friedman translation of every axiom of the base theory is provable and the induction
class is closed under the translation, then the Friedman translation of a derivable sequent is
derivable, where an empty succedent becomes `A`. -/
lemma Derivable.friedmanTranslation
    (hT : ∀ (A : Propositionᵢ ℒₒᵣ), ∀ σ ∈ 𝓢.theory,
      0 ⊢ᴵ[𝓢] some ((σ : Propositionᵢ ℒₒᵣ)^[A]))
    (hD : ∀ (A : Semipropositionᵢ ℒₒᵣ 1) φ, 𝓢.inductionClass φ → 𝓢.inductionClass (φ^[A]))
    {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ} (h : Γ ⊢ᴵ[𝓢] Ξ) (A : Propositionᵢ ℒₒᵣ) :
    Γ.map (·^[A]) ⊢ᴵ[𝓢] some (Ξ.elim A (·^[A])) :=
  h.map fun d ↦ d.friedmanTranslation hT hD A

end InductionCalculus

end FFL.FirstOrder.Arithmetic
