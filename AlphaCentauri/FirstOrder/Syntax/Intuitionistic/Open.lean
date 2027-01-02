module

public import Foundation.FirstOrder.Syntax.Intuitionistic.Rew

@[expose] public section
/-!
# Quantifier-free intuitionistic formulas
-/

namespace FFL.FirstOrder.Semiformulaᵢ

variable {L : Language} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ}

/-- A formula is open if it has no quantifier. -/
def Open : {n : ℕ} → Semiformulaᵢ L ξ n → Prop
  | _, .falsum => True
  | _, .rel _ _ => True
  | _, .and φ ψ => Open φ ∧ Open ψ
  | _, .or φ ψ => Open φ ∧ Open ψ
  | _, .imp φ ψ => Open φ ∧ Open ψ
  | _, .all _ => False
  | _, .exs _ => False

@[simp, grind .]
lemma open_falsum : (⊥ : Semiformulaᵢ L ξ n).Open := trivial

@[simp, grind .]
lemma open_verum : (⊤ : Semiformulaᵢ L ξ n).Open := ⟨trivial, trivial⟩

@[simp, grind .]
lemma open_rel {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : (rel r v).Open := trivial

@[simp, grind =]
lemma open_and {φ ψ : Semiformulaᵢ L ξ n} : (φ ⋏ ψ).Open ↔ φ.Open ∧ ψ.Open := Iff.rfl

@[simp, grind =]
lemma open_or {φ ψ : Semiformulaᵢ L ξ n} : (φ ⋎ ψ).Open ↔ φ.Open ∧ ψ.Open := Iff.rfl

@[simp, grind =]
lemma open_imply {φ ψ : Semiformulaᵢ L ξ n} : (φ 🡒 ψ).Open ↔ φ.Open ∧ ψ.Open := Iff.rfl

@[simp, grind =]
lemma open_neg {φ : Semiformulaᵢ L ξ n} : (∼φ).Open ↔ φ.Open := by
  simp [neg_def]

@[simp, grind =]
lemma open_iff {φ ψ : Semiformulaᵢ L ξ n} : (φ 🡘 ψ).Open ↔ φ.Open ∧ ψ.Open := by
  simp only [LogicalConnective.iff, open_and, open_imply]
  grind

@[simp, grind .]
lemma not_open_all {φ : Semiformulaᵢ L ξ (n + 1)} : ¬(∀¹ φ).Open := id

@[simp, grind .]
lemma not_open_exs {φ : Semiformulaᵢ L ξ (n + 1)} : ¬(∃¹ φ).Open := id

@[simp, grind =]
lemma open_conj {k : ℕ} {φ : Fin k → Semiformulaᵢ L ξ n} :
    (Matrix.conj φ).Open ↔ ∀ i, (φ i).Open := by
  induction k with
  | zero => simp [Matrix.conj]
  | succ k ih => simp [Matrix.conj, ih, Fin.forall_fin_succ, Matrix.vecTail]

@[simp, grind =]
lemma open_rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformulaᵢ L ξ₁ n₁) : (ω ▹ φ).Open ↔ φ.Open := by
  induction φ using rec' generalizing n₂ with
  | hRel => simp [rew_rel]
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hOr φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hImp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hAll => simp
  | hExs => simp

end FFL.FirstOrder.Semiformulaᵢ
