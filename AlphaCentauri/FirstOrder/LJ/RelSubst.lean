module

public import AlphaCentauri.FirstOrder.LJ.Theory
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.RelSubst

@[expose] public section
/-!
# Substitution of formulas for relation symbols in `LJ` derivations
-/

namespace FFL.FirstOrder

variable {L₁ L₂ : Language}

open Rewriting LawfulSyntacticRewriting Semiformulaᵢ

namespace LJ.Derivation

variable (s : L₁.RelSubst L₂)

lemma map_substRel_shifts (Γ : LJ.Sequent L₁) :
    (Γ⁺).map (substRel s ·) = (Γ.map (substRel s ·))⁺ := by
  simp [Rewriting.shifts, Multiset.map_map]

def substRel {Γ : LJ.Sequent L₁} {Ξ : LJ.Head L₁} :
    Γ ⊢ᴸᴶ¹ Ξ → Γ.map (Semiformulaᵢ.substRel s ·) ⊢ᴸᴶ¹ Ξ.map (Semiformulaᵢ.substRel s ·)
  | identity R v => (eta (Semiformulaᵢ.substRel s (.rel R v))).cast (by simp)
  | cut (φ := φ) (Γ := Γ) (Δ := Δ) (Ξ := Ξ) dφ d =>
    (cut (φ := Semiformulaᵢ.substRel s φ) (Γ := Γ.map (Semiformulaᵢ.substRel s ·))
      (Δ := Δ.map (Semiformulaᵢ.substRel s ·)) (Ξ := Ξ.map (Semiformulaᵢ.substRel s ·))
      (dφ.substRel) (d.substRel.cast (by simp))).cast (by simp)
  | contraction (Γ := Γ) (φ := φ) d =>
    (contraction (Γ := Γ.map (Semiformulaᵢ.substRel s ·)) (φ := Semiformulaᵢ.substRel s φ)
      (d.substRel.cast (by simp) rfl)).cast (by simp) rfl
  | weakening (Γ := Γ) (φ := φ) d =>
    (weakening (Γ := Γ.map (Semiformulaᵢ.substRel s ·)) (φ := Semiformulaᵢ.substRel s φ)
      d.substRel).cast (by simp) rfl
  | weakeningRight d => weakeningRight d.substRel
  | verum => verum.cast (by simp) (by simp)
  | falsum => falsum.cast (by simp) (by simp)
  | positiveImply (Γ := Γ) (φ := φ) (ψ := ψ) d =>
    (positiveImply (Γ := Γ.map (Semiformulaᵢ.substRel s ·)) (φ := Semiformulaᵢ.substRel s φ)
      (ψ := Semiformulaᵢ.substRel s ψ) (d.substRel.cast (by simp))).cast rfl (by simp)
  | negativeImply (Γ := Γ) (Δ := Δ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ =>
    (negativeImply (Γ := Γ.map (Semiformulaᵢ.substRel s ·))
      (Δ := Δ.map (Semiformulaᵢ.substRel s ·)) (Ξ := Ξ.map (Semiformulaᵢ.substRel s ·))
      (φ := Semiformulaᵢ.substRel s φ) (ψ := Semiformulaᵢ.substRel s ψ)
      dφ.substRel (dψ.substRel.cast (by simp))).cast (by simp)
  | positiveAnd dφ dψ =>
    (positiveAnd dφ.substRel dψ.substRel).cast rfl (by simp)
  | negativeAnd (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) d =>
    (negativeAnd (Γ := Γ.map (Semiformulaᵢ.substRel s ·))
      (Ξ := Ξ.map (Semiformulaᵢ.substRel s ·)) (φ := Semiformulaᵢ.substRel s φ)
      (ψ := Semiformulaᵢ.substRel s ψ) (d.substRel.cast (by simp))).cast (by simp)
  | positiveOrLeft (ψ := ψ) d =>
    (positiveOrLeft (ψ := Semiformulaᵢ.substRel s ψ) d.substRel).cast rfl (by simp)
  | positiveOrRight (φ := φ) d =>
    (positiveOrRight (φ := Semiformulaᵢ.substRel s φ) d.substRel).cast rfl (by simp)
  | negativeOr (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ =>
    (negativeOr (Γ := Γ.map (Semiformulaᵢ.substRel s ·))
      (Ξ := Ξ.map (Semiformulaᵢ.substRel s ·)) (φ := Semiformulaᵢ.substRel s φ)
      (ψ := Semiformulaᵢ.substRel s ψ) (dφ.substRel.cast (by simp))
      (dψ.substRel.cast (by simp))).cast (by simp)
  | positiveForall (Γ := Γ) (φ := φ) d =>
    (positiveForall (Γ := Γ.map (Semiformulaᵢ.substRel s ·)) (φ := Semiformulaᵢ.substRel s φ)
      (d.substRel.cast (map_substRel_shifts s Γ) (by simp))).cast rfl (by simp)
  | negativeForall (Γ := Γ) (Ξ := Ξ) (φ := φ) (t := t) d =>
    (negativeForall (Γ := Γ.map (Semiformulaᵢ.substRel s ·))
      (Ξ := Ξ.map (Semiformulaᵢ.substRel s ·)) (φ := Semiformulaᵢ.substRel s φ)
      (t := t.mapFunc s.func) (d.substRel.cast (by simp [-substRel_subst]))).cast (by simp)
  | positiveExists (Γ := Γ) (φ := φ) (t := t) d =>
    (positiveExists (Γ := Γ.map (Semiformulaᵢ.substRel s ·)) (φ := Semiformulaᵢ.substRel s φ)
      (t := t.mapFunc s.func) (d.substRel.cast rfl (by simp [-substRel_subst]))).cast rfl (by simp)
  | negativeExists (Γ := Γ) (Ξ := Ξ) (φ := φ) d =>
    (negativeExists (Γ := Γ.map (Semiformulaᵢ.substRel s ·))
      (Ξ := Ξ.map (Semiformulaᵢ.substRel s ·)) (φ := Semiformulaᵢ.substRel s φ)
      (d.substRel.cast (by simp [map_substRel_shifts])
        (by cases Ξ <;> simp [LJ.Head.shift]))).cast (by simp)

end LJ.Derivation

/-- If `U` proves the substitution of every axiom of `T`, then it proves the substitution of every
theorem of `T`. -/
lemma Theoryᵢ.provable_substRel {T : Theoryᵢ L₁} {U : Theoryᵢ L₂} (s : L₁.RelSubst L₂)
    (h : ∀ σ ∈ T, U ⊢ substRel s σ) {σ : Sentenceᵢ L₁} : T ⊢ σ → U ⊢ substRel s σ := by
  rintro ⟨⟨Γ, hΓ, d⟩⟩
  have d' : (Γ.map fun τ ↦ (emb (substRel s τ) : Propositionᵢ L₂)) ⊢ᴸᴶ¹
      some (emb (substRel s σ) : Propositionᵢ L₂) :=
    (d.substRel s).cast (by simp [Multiset.map_map]) (by simp)
  rw [Theoryᵢ.provable_iff_derivable]
  apply LJ.Derivable.trans
    (Γ' := {ψ | ψ ∈ Γ.map fun τ ↦ (emb (substRel s τ) : Propositionᵢ L₂)})
    ⟨_, fun _ h ↦ h, ⟨d'⟩⟩
  intro ψ hψ
  obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hψ
  exact Theoryᵢ.provable_iff_derivable.mp <| h τ <| hΓ τ hτ

end FFL.FirstOrder
