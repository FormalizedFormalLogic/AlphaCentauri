module

public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Basic

@[expose] public section
/-!
# Rewriting free variables in derivations of `InductionCalculus`

Derivations of `𝐋𝐉𝐈[T, D]` are closed under rewriting of free variables if `D` is. If a sequent is
derivable and the instances of its antecedent at closed terms are provable, then so is the instance
of its succedent.
-/

namespace FFL.FirstOrder

/-- Embedding the instance of a proposition at closed terms is rewriting its free variables by
these terms. -/
@[simp, grind =]
lemma emb_bind_eq_rewrite {L : Language} (f : ℕ → ClosedSemiterm L 0) (φ : Propositionᵢ L) :
    (Rewriting.emb (Rew.bind ![] f ▹ φ) : Propositionᵢ L) = Rew.rewrite (Rew.emb ∘ f) ▹ φ := by
  unfold Rewriting.emb
  rw [← TransitiveRewriting.comp_app]
  congr 2
  ext x
  · exact x.elim0
  · simp [Rew.comp_app]

namespace Arithmetic

open Rewriting LawfulSyntacticRewriting

/-- A class of formulas closed under rewriting of free variables. -/
class RewriteClosedᵢ {n : ℕ} (C : Semiformulaᵢ ℒₒᵣ ℕ n → Prop) : Prop where
  rewrite (f : ℕ → ArithmeticSemiterm ℕ n) {φ : Semiformulaᵢ ℒₒᵣ ℕ n} : C φ → C (Rew.rewrite f ▹ φ)

instance {n : ℕ} : RewriteClosedᵢ (n := n) fun _ ↦ True := ⟨fun _ _ _ ↦ trivial⟩

namespace InductionCalculus

variable {𝓢 : InductionCalculus} {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ} {φ : Propositionᵢ ℒₒᵣ}

namespace Derivation

/-- Rewriting the free variables of a derivation. -/
def rewrite [RewriteClosedᵢ 𝓢.inductionClass] (f : ℕ → SyntacticTerm ℒₒᵣ) {Γ Ξ} :
    Γ ⊢ᴵ[𝓢]! Ξ → Γ.map (Rew.rewrite f ▹ ·) ⊢ᴵ[𝓢]! LJ.Head.rewrite f Ξ
  | axm (σ := σ) h => (axm h).cast (by simp) (by simp [LJ.Head.rewrite])
  | ind (Γ := Γ) φ hφ t d₀ d =>
    let g : ℕ → SyntacticTerm ℒₒᵣ := &0 :>ₙ fun x ↦ Rew.shift (f x)
    have hs : Rew.rewrite (Rew.bShift ∘ g) ▹ shift φ =
        shift (Rew.rewrite (Rew.bShift ∘ f) ▹ φ) := by
      simp only [← TransitiveRewriting.comp_app]
      congr 2
      ext x
      · simp [Rew.comp_app]
      · have : (Rew.bShift.comp Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 1) = Rew.shift.comp Rew.bShift := by
          ext y <;> simp [Rew.comp_app]
        simpa [g, Rew.comp_app] using congrArg (· (f x)) this
    (ind (Γ := Γ.map (Rew.rewrite f ▹ ·)) (Rew.rewrite (Rew.bShift ∘ f) ▹ φ)
      (RewriteClosedᵢ.rewrite _ hφ) (Rew.rewrite f t)
      ((rewrite f d₀).cast rfl (by simp [LJ.Head.rewrite, rewrite_subst_eq])) <|
      (rewrite g d).cast
        (by simp [g, Rewriting.shifts, free_rewrite_eq, shift_rewrite_eq, Function.comp_def])
        (by simp [rewrite_subst_eq, hs, g])).cast rfl
      (by simp [LJ.Head.rewrite, rewrite_subst_eq])
  | identity R v => identity R (Rew.rewrite f ∘ v)
  | cut (φ := φ) (Γ := Γ) (Δ := Δ) (Ξ := Ξ) dφ d =>
    (cut (φ := Rew.rewrite f ▹ φ)
      (Γ := Γ.map (Rew.rewrite f ▹ ·)) (Δ := Δ.map (Rew.rewrite f ▹ ·))
      (Ξ := LJ.Head.rewrite f Ξ)
      ((rewrite f dφ).cast) ((rewrite f d).cast (by simp))).cast (by simp)
  | contraction (Γ := Γ) (φ := φ) (Ξ := Ξ) d =>
    (contraction (Γ := Γ.map (Rew.rewrite f ▹ ·)) (φ := Rew.rewrite f ▹ φ)
      (Ξ := LJ.Head.rewrite f Ξ)
      ((rewrite f d).cast (by simp) (by cases Ξ <;> rfl))).cast (by simp) (by cases Ξ <;> rfl)
  | weakening (Γ := Γ) (φ := φ) (Ξ := Ξ) d =>
    (weakening (Γ := Γ.map (Rew.rewrite f ▹ ·)) (φ := Rew.rewrite f ▹ φ)
      (Ξ := LJ.Head.rewrite f Ξ) (rewrite f d)).cast (by simp) (by cases Ξ <;> rfl)
  | weakeningRight (φ := φ) d =>
    ((rewrite f d).weakeningRight (φ := Rew.rewrite f ▹ φ)).cast (by simp)
  | verum => verum
  | falsum => falsum
  | positiveImply (Γ := Γ) (φ := φ) (ψ := ψ) d =>
    (positiveImply (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (φ := Rew.rewrite f ▹ φ) (ψ := Rew.rewrite f ▹ ψ)
      ((rewrite f d).cast (by simp))).cast (by simp)
  | negativeImply (Γ := Γ) (Δ := Δ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ =>
    (negativeImply (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (Δ := Δ.map (Rew.rewrite f ▹ ·)) (Ξ := LJ.Head.rewrite f Ξ)
      (φ := Rew.rewrite f ▹ φ) (ψ := Rew.rewrite f ▹ ψ)
      (rewrite f dφ).cast ((rewrite f dψ).cast (by simp))).cast (by simp)
  | positiveAnd dφ dψ => positiveAnd (rewrite f dφ) (rewrite f dψ)
  | negativeAnd (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) d =>
    (negativeAnd (Γ := Γ.map (Rew.rewrite f ▹ ·)) (Ξ := LJ.Head.rewrite f Ξ)
      (φ := Rew.rewrite f ▹ φ) (ψ := Rew.rewrite f ▹ ψ)
      ((rewrite f d).cast (by simp))).cast (by simp)
  | positiveOrLeft d => positiveOrLeft (rewrite f d)
  | positiveOrRight d => positiveOrRight (rewrite f d)
  | negativeOr (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ =>
    (negativeOr (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (Ξ := LJ.Head.rewrite f Ξ) (φ := Rew.rewrite f ▹ φ) (ψ := Rew.rewrite f ▹ ψ)
      ((rewrite f dφ).cast (by simp)) ((rewrite f dψ).cast (by simp))).cast (by simp)
  | positiveForall (Γ := Γ) (φ := φ) d =>
    let g : ℕ → SyntacticTerm ℒₒᵣ := &0 :>ₙ fun x ↦ Rew.shift (f x)
    (positiveForall (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (φ := Rew.rewrite (Rew.bShift ∘ f) ▹ φ) <|
      (rewrite g d).cast
        (by simp [g, Rewriting.shifts, shift_rewrite_eq])
        (by simp [g, LJ.Head.rewrite, free_rewrite_eq, Function.comp_def]))
      |>.cast (by simp) (by simp [LJ.Head.rewrite, Rew.q_rewrite])
  | negativeForall (Γ := Γ) (Ξ := Ξ) (φ := φ) (t := t) d =>
    (negativeForall (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (Ξ := LJ.Head.rewrite f Ξ) (φ := Rew.rewrite (Rew.bShift ∘ f) ▹ φ)
      (t := Rew.rewrite f t)
      ((rewrite f d).cast (by simp [rewrite_subst_eq]))).cast (by simp [Rew.q_rewrite])
  | positiveExists (φ := φ) (t := t) d =>
    (positiveExists (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (φ := Rew.rewrite (Rew.bShift ∘ f) ▹ φ) (t := Rew.rewrite f t)
      ((rewrite f d).cast (heq := by simp [rewrite_subst_eq]))).cast
        (heq := by simp [LJ.Head.rewrite, Rew.q_rewrite])
  | negativeExists (Γ := Γ) (Ξ := Ξ) (φ := φ) d =>
    let g : ℕ → SyntacticTerm ℒₒᵣ := &0 :>ₙ fun x ↦ Rew.shift (f x)
    (negativeExists (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (Ξ := LJ.Head.rewrite f Ξ) (φ := Rew.rewrite (Rew.bShift ∘ f) ▹ φ) <|
      (rewrite g d).cast
        (by simp [g, Rewriting.shifts, free_rewrite_eq, shift_rewrite_eq, Function.comp_def])
        (by cases Ξ <;> simp [g, LJ.Head.rewrite, LJ.Head.shift, shift_rewrite_eq]))
      |>.cast (by simp [Rew.q_rewrite])

end Derivation

@[grind .]
lemma Derivable.rewrite [RewriteClosedᵢ 𝓢.inductionClass] (f : ℕ → SyntacticTerm ℒₒᵣ)
    (h : Γ ⊢ᴵ[𝓢] Ξ) : Γ.map (Rew.rewrite f ▹ ·) ⊢ᴵ[𝓢] LJ.Head.rewrite f Ξ :=
  h.map (Derivation.rewrite f)

/-- Provable sentences may be removed from the antecedent. -/
lemma Derivable.cut_provable {Δ : Multiset (Sentenceᵢ ℒₒᵣ)} (hΔ : ∀ σ ∈ Δ, 𝓢 ⊢ σ)
    (h : Δ.map (emb (ξ := ℕ)) ⊢ᴵ[𝓢] Ξ) : 0 ⊢ᴵ[𝓢] Ξ := by
  induction Δ using Multiset.induction_on with
  | empty => exact h
  | cons σ Δ ih =>
    obtain ⟨d⟩ := h
    obtain ⟨e⟩ := hΔ σ (by simp)
    exact ih (fun τ hτ ↦ hΔ τ (by simp [hτ]))
      ⟨(Derivation.cut (Γ := 0) (Δ := Δ.map emb) e
        (d.cast (by simp [← Multiset.add_atom_eq_cons]) rfl)).cast (by simp) rfl⟩

/-- If a sequent is derivable and the instances of its antecedent at closed terms are provable, then
so is the instance of its succedent. -/
@[grind .]
lemma provable_of_derivable [RewriteClosedᵢ 𝓢.inductionClass] (f : ℕ → ClosedSemiterm ℒₒᵣ 0)
    (h : Γ ⊢ᴵ[𝓢] some φ) (hΓ : ∀ γ ∈ Γ, 𝓢 ⊢ Rew.bind ![] f ▹ γ) : 𝓢 ⊢ Rew.bind ![] f ▹ φ := by
  apply Derivable.cut_provable (Δ := Γ.map (Rew.bind ![] f ▹ ·))
  · simpa using hΓ
  · simpa [LJ.Head.rewrite, Multiset.map_map, Function.comp_def]
      using h.rewrite (Rew.emb ∘ f)

end InductionCalculus

end Arithmetic

end FFL.FirstOrder
