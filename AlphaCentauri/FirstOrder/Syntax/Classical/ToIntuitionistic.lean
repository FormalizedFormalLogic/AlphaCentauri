module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Open
public import Foundation.FirstOrder.Syntax.Classical.Rew

@[expose] public section
/-!
# Intuitionistic reading of classical formulas

`φⁱ` reads a classical formula `φ` in negation normal form as an intuitionistic one: a negated
atom is read as the intuitionistic negation of the atom, and every other constructor is kept.
-/

namespace FFL.FirstOrder

variable {L : Language} {ξ : Type*}

namespace Semiformula

/-- The intuitionistic reading `φⁱ` of a classical formula `φ`.

- [TvD88] -/
def toIntuitionistic : {n : ℕ} → Semiformula L ξ n → Semiformulaᵢ L ξ n
  | _, ⊤ => ⊤
  | _, ⊥ => ⊥
  | _, .rel r v => .rel r v
  | _, .nrel r v => ∼(.rel r v)
  | _, φ ⋏ ψ => φ.toIntuitionistic ⋏ ψ.toIntuitionistic
  | _, φ ⋎ ψ => φ.toIntuitionistic ⋎ ψ.toIntuitionistic
  | _, ∀¹ φ => ∀¹ φ.toIntuitionistic
  | _, ∃¹ φ => ∃¹ φ.toIntuitionistic

@[inherit_doc]
scoped[FFL.FirstOrder] postfix:max "ⁱ" => Semiformula.toIntuitionistic

section toIntuitionistic

variable {n : ℕ} {φ ψ : Semiformula L ξ n}

@[simp, grind =]
lemma toIntuitionistic_verum : (⊤ : Semiformula L ξ n)ⁱ = ⊤ := rfl

@[simp, grind =]
lemma toIntuitionistic_falsum : (⊥ : Semiformula L ξ n)ⁱ = ⊥ := rfl

@[simp, grind =]
lemma toIntuitionistic_rel {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    (rel r v)ⁱ = .rel r v := rfl

@[simp, grind =]
lemma toIntuitionistic_nrel {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    (nrel r v)ⁱ = ∼(.rel r v) := rfl

@[simp, grind =]
lemma toIntuitionistic_and : (φ ⋏ ψ)ⁱ = φⁱ ⋏ ψⁱ := rfl

@[simp, grind =]
lemma toIntuitionistic_or : (φ ⋎ ψ)ⁱ = φⁱ ⋎ ψⁱ := rfl

@[simp, grind =]
lemma toIntuitionistic_disj' {ι : Type*} (s : Finset ι) (φ : ι → Semiformula L ξ n) :
    (⩖ i ∈ s, φ i)ⁱ = ⩖ i ∈ s, (φ i)ⁱ := by
  have h (l : List ι) : (l.disj' φ)ⁱ = l.disj' fun i ↦ (φ i)ⁱ := by
    induction l with
    | nil => simp
    | cons i l ih => cases l <;> simp_all
  exact h _

@[simp, grind =]
lemma toIntuitionistic_all (φ : Semiformula L ξ (n + 1)) : (∀¹ φ)ⁱ = ∀¹ φⁱ := rfl

@[simp, grind =]
lemma toIntuitionistic_exs (φ : Semiformula L ξ (n + 1)) : (∃¹ φ)ⁱ = ∃¹ φⁱ := rfl

@[simp, grind =]
lemma toIntuitionistic_allClosure {k : ℕ} (φ : Semiformula L ξ k) : (∀¹* φ)ⁱ = ∀¹* φⁱ := by
  induction k with
  | zero => simp
  | succ k ih => simp [allClosure_succ, ih]

lemma toIntuitionistic_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂)
    (φ : Semiformula L ξ₁ n₁) : (ω ▹ φ)ⁱ = ω ▹ φⁱ := by
  induction φ using rec' generalizing n₂ <;>
    simp [Semiformulaᵢ.rew_rel, Function.comp_def, *]

@[simp, grind =]
lemma toIntuitionistic_free (φ : Semiproposition L (n + 1)) :
    (Rewriting.free φ)ⁱ = Rewriting.free φⁱ := toIntuitionistic_rew _ _

@[simp, grind =]
lemma toIntuitionistic_shift (φ : Semiproposition L n) :
    (Rewriting.shift φ)ⁱ = Rewriting.shift φⁱ := toIntuitionistic_rew _ _

@[simp, grind =]
lemma toIntuitionistic_emb (φ : Semisentence L n) :
    (Rewriting.emb φ : Semiproposition L n)ⁱ = Rewriting.emb φⁱ :=
  toIntuitionistic_rew _ _

@[simp, grind =]
lemma open_toIntuitionistic : φⁱ.Open ↔ φ.Open := by
  induction φ using rec' <;> simp [*]

end toIntuitionistic

end Semiformula

end FFL.FirstOrder
