module

public import Foundation.FirstOrder.Syntax.Intuitionistic.Rew

@[expose] public section
/-!
# Friedman's translation of intuitionistic formulas

`φ^[A]` replaces `⊥` in `φ` by `A` and each atom `P` by `P ⋎ A`, and keeps the other
constructors. Under a binder `A` is shifted.
-/

namespace FFL.FirstOrder

variable {L : Language} {ξ ξ₁ ξ₂ : Type*}

namespace Semiformulaᵢ

open Rewriting

/-- The Friedman translation `φ^A`.

- [Fri78]
- [TvD88]
- [Vis82] -/
def friedmanTranslation : {n : ℕ} → Semiformulaᵢ L ξ n → Semiformulaᵢ L ξ n → Semiformulaᵢ L ξ n
  | _, A, .falsum => A
  | _, A, .rel R v => .rel R v ⋎ A
  | _, A, .and φ ψ => friedmanTranslation A φ ⋏ friedmanTranslation A ψ
  | _, A, .or φ ψ => friedmanTranslation A φ ⋎ friedmanTranslation A ψ
  | _, A, .imp φ ψ => friedmanTranslation A φ 🡒 friedmanTranslation A ψ
  | _, A, .all φ => ∀¹ friedmanTranslation (Rew.bShift ▹ A) φ
  | _, A, .exs φ => ∃¹ friedmanTranslation (Rew.bShift ▹ A) φ

@[inherit_doc]
scoped[FFL.FirstOrder] notation:max φ:max "^[" A "]" => Semiformulaᵢ.friedmanTranslation A φ

variable {n : ℕ} (A : Semiformulaᵢ L ξ n)

@[simp] lemma friedmanTranslation_falsum : (⊥ : Semiformulaᵢ L ξ n)^[A] = A := rfl

@[simp] lemma friedmanTranslation_rel {k} (R : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    (.rel R v)^[A] = .rel R v ⋎ A := rfl

@[simp] lemma friedmanTranslation_and (φ ψ : Semiformulaᵢ L ξ n) :
    (φ ⋏ ψ)^[A] = φ^[A] ⋏ ψ^[A] := rfl

@[simp] lemma friedmanTranslation_or (φ ψ : Semiformulaᵢ L ξ n) :
    (φ ⋎ ψ)^[A] = φ^[A] ⋎ ψ^[A] := rfl

@[simp] lemma friedmanTranslation_imp (φ ψ : Semiformulaᵢ L ξ n) :
    (φ 🡒 ψ)^[A] = φ^[A] 🡒 ψ^[A] := rfl

@[simp] lemma friedmanTranslation_all (φ : Semiformulaᵢ L ξ (n + 1)) :
    (∀¹ φ)^[A] = ∀¹ φ^[Rew.bShift ▹ A] := rfl

@[simp] lemma friedmanTranslation_exs (φ : Semiformulaᵢ L ξ (n + 1)) :
    (∃¹ φ)^[A] = ∃¹ φ^[Rew.bShift ▹ A] := rfl

private lemma rew_q_bShift {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂) (A : Semiformulaᵢ L ξ₁ n₁) :
    ω.q ▹ (Rew.bShift ▹ A) = Rew.bShift ▹ (ω ▹ A) := by
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, Rew.q_comp_bShift]

lemma rew_friedmanTranslation {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂) (A φ : Semiformulaᵢ L ξ₁ n₁) :
    ω ▹ φ^[A] = (ω ▹ φ)^[ω ▹ A] := by
  induction φ using rec' generalizing n₂ <;> simp [rew_rel, rew_q_bShift, *]

@[simp, grind =]
lemma bShift_subst_nil (F : Semiformulaᵢ L ξ 0) :
    Rew.bShift ▹ (Rew.subst ![] ▹ F : Semiformulaᵢ L ξ n) = Rew.subst ![] ▹ F := by
  rw [← TransitiveRewriting.comp_app]
  congr 2
  ext x
  · exact x.elim0
  · simp [Rew.comp_app]

@[simp] lemma free_bShift (A : Propositionᵢ L) : free (Rew.bShift ▹ A) = shift A := by
  rw [free, ← TransitiveRewriting.comp_app, Rew.bShift_free_eq_shift]

lemma shift_friedmanTranslation {n : ℕ} (A φ : Semiformulaᵢ L ℕ n) :
    shift (φ^[A]) = (shift φ)^[shift A] := rew_friedmanTranslation _ _ _

lemma free_friedmanTranslation (A : Propositionᵢ L) (φ : Semipropositionᵢ L 1) :
    free (φ^[Rew.bShift ▹ A]) = (free φ)^[shift A] := by
  rw [free, rew_friedmanTranslation, ← TransitiveRewriting.comp_app, Rew.bShift_free_eq_shift]

lemma subst_friedmanTranslation (A : Propositionᵢ L) (φ : Semipropositionᵢ L 1) (t : Term L ℕ) :
    (φ^[Rew.bShift ▹ A])/[t] = (φ/[t])^[A] := by
  rw [Rewriting.subst, rew_friedmanTranslation, ← TransitiveRewriting.comp_app,
    Rew.subst_comp_bShift_eq_id]
  simp [Rewriting.subst]

lemma shift_bShift_friedmanTranslation (A : Propositionᵢ L) (φ : Semipropositionᵢ L 1)
    (t : Term L ℕ) :
    (shift (φ^[Rew.bShift ▹ A]))/[t] = ((shift φ)/[t])^[shift A] := by
  have : shift (Rew.bShift ▹ A) = Rew.bShift ▹ shift A := by
    simp only [shift, ← TransitiveRewriting.comp_app]
    congr 2
    ext y <;> simp [Rew.comp_app]
  rw [shift_friedmanTranslation, this, subst_friedmanTranslation]

end Semiformulaᵢ

end FFL.FirstOrder
