module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.BinderNotation
public import AlphaCentauri.FirstOrder.LJ.Theory

@[expose] public section
/-!
# Induction axioms of intuitionistic arithmetic
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting Theoryᵢ

variable {L : Language} [L.ORing]

/-- The induction axiom of `φ`, the free variables of `φ` being parameters. -/
def succIndᵢ {ξ} (φ : Semiformulaᵢ L ξ 1) : Formulaᵢ L ξ :=
  ᵢ“!φ 0 ∧ (∀ x, !φ x → !φ (x + 1)) → ∀ x, !φ x”

@[grind =]
lemma succIndᵢ_eq {ξ} (φ : Semiformulaᵢ L ξ 1) :
    succIndᵢ φ = (φ/[‘0’] ⋏ (∀¹ (φ 🡒 φ/[‘#0 + 1’]))) 🡒 ∀¹ φ := by
  simp [succIndᵢ]

@[simp, grind =]
lemma rew_succIndᵢ {ξ₁ ξ₂} (ω : Rew L ξ₁ 0 ξ₂ 0) (φ : Semiformulaᵢ L ξ₁ 1) :
    ω ▹ succIndᵢ φ = succIndᵢ (ω.q ▹ φ) := by
  have h₀ : ω ▹ (φ/[‘0’]) = (ω.q ▹ φ)/[‘0’] := by
    simp only [Rewriting.subst, ← TransitiveRewriting.comp_app]
    congr 2
    ext x <;> simp [Rew.comp_app]
  have h₁ : ω.q ▹ (φ/[‘#0 + 1’]) = (ω.q ▹ φ)/[‘#0 + 1’] := by
    simp only [Rewriting.subst, ← TransitiveRewriting.comp_app]
    congr 2
    ext x
    · simp [Rew.comp_app]
    · have e : (Rew.subst ![(‘#0 + 1’ : Semiterm L ξ₂ 1)]).comp Rew.bShift =
          (Rew.bShift : Rew L ξ₂ 0 ξ₂ 1) := by
        ext y
        · exact y.elim0
        · simp [Rew.comp_app]
      simp [Rew.comp_app, ← Rew.comp_app _ Rew.bShift, e]
  simp [succIndᵢ_eq, h₀, h₁]

variable (L)

/-- The universal closures of the induction axioms of the formulas in `Γ`. -/
def InductionSchemeᵢ (Γ : Semiformulaᵢ L ℕ 1 → Prop) : Theoryᵢ L :=
  { ψ | ∃ φ : Semiformulaᵢ L ℕ 1, Γ φ ∧ ψ = (succIndᵢ φ).univCl }

variable {L} {T : Theoryᵢ L} {D : Semiformulaᵢ L ℕ 1 → Prop} {φ : Semiformulaᵢ L ℕ 1}
  {Γ : LJ.Sequent L}

/-- The induction axiom of a formula of the induction class is derivable. -/
@[grind .]
lemma derivable_succInd (hT : InductionSchemeᵢ L D ⊆ T) (hφ : D φ) :
    0 ⊢ᴵ[T] some (succIndᵢ φ) :=
  univCl_iff.mp <| .axm <| hT ⟨φ, hφ, rfl⟩

private lemma free_subst_succ (φ : Semipropositionᵢ L 1) :
    (free (φ/[(‘#0 + 1’ : SyntacticSemiterm L 1)]) : Propositionᵢ L) =
      (shift φ)/[(‘&0 + 1’ : SyntacticTerm L)] := by
  simp only [Rewriting.subst, Rewriting.shift, Rewriting.free, ← TransitiveRewriting.comp_app]
  congr 2
  ext x <;> simp [Rew.comp_app]

/-- The induction rule. -/
lemma derivable_subst_of_induction (hT : InductionSchemeᵢ L D ⊆ T) (hφ : D φ)
    (t : SyntacticTerm L) (h₀ : Γ ⊢ᴵ[T] some (φ/[‘0’]))
    (h₁ : Γ⁺ + ⦃free φ⦄ ⊢ᴵ[T] some ((shift φ)/[‘&0 + 1’])) : Γ ⊢ᴵ[T] some (φ/[t]) := by
  have step : Γ ⊢ᴵ[T] some (∀¹ (φ 🡒 φ/[‘#0 + 1’])) := by
    apply Derivable.all_intro
    rw [LogicalConnective.HomClass.map_imply, free_subst_succ]
    exact h₁.imply_intro
  have h := (derivable_succInd hT hφ).of_empty Γ
  rw [succIndᵢ_eq] at h
  exact (h.mp (h₀.and_intro step)).all_elim t

end FFL.FirstOrder.Arithmetic
