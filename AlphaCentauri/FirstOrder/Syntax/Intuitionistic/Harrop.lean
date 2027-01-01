module

public import Foundation.FirstOrder.Syntax.Intuitionistic.Rew

@[expose] public section
/-!
# Harrop formulas
-/

namespace FFL.FirstOrder.Semiformulaᵢ

variable {L : Language} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ}

/-- The Harrop formulas are generated from atomic formulas and `⊥` by `⋏`, `∀¹` and `φ 🡒 ψ`, where
`ψ` is a Harrop formula and `φ` is arbitrary.
- [TvD88] -/
inductive IsHarrop : {n : ℕ} → Semiformulaᵢ L ξ n → Prop
  | falsum {m : ℕ} : IsHarrop (⊥ : Semiformulaᵢ L ξ m)
  | rel {m k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ m) : IsHarrop (Semiformulaᵢ.rel r v)
  | and {m : ℕ} {φ ψ : Semiformulaᵢ L ξ m} : IsHarrop φ → IsHarrop ψ → IsHarrop (φ ⋏ ψ)
  | imply {m : ℕ} (φ : Semiformulaᵢ L ξ m) {ψ : Semiformulaᵢ L ξ m} :
      IsHarrop ψ → IsHarrop (φ 🡒 ψ)
  | all {m : ℕ} {φ : Semiformulaᵢ L ξ (m + 1)} : IsHarrop φ → IsHarrop (∀¹ φ)

attribute [simp, grind .] IsHarrop.falsum IsHarrop.rel

@[simp, grind =]
lemma isHarrop_and {φ ψ : Semiformulaᵢ L ξ n} : (φ ⋏ ψ).IsHarrop ↔ φ.IsHarrop ∧ ψ.IsHarrop := by
  constructor
  · intro h
    cases h with
    | and hφ hψ => exact ⟨hφ, hψ⟩
  · exact fun h ↦ .and h.1 h.2

@[simp, grind .]
lemma not_isHarrop_or {φ ψ : Semiformulaᵢ L ξ n} : ¬(φ ⋎ ψ).IsHarrop := nofun

@[simp, grind =]
lemma isHarrop_imply {φ ψ : Semiformulaᵢ L ξ n} : (φ 🡒 ψ).IsHarrop ↔ ψ.IsHarrop := by
  constructor
  · intro h
    cases h with
    | imply _ hψ => exact hψ
  · exact .imply φ

@[simp, grind =]
lemma isHarrop_all {φ : Semiformulaᵢ L ξ (n + 1)} : (∀¹ φ).IsHarrop ↔ φ.IsHarrop := by
  constructor
  · intro h
    cases h with
    | all hφ => exact hφ
  · exact .all

@[simp, grind .]
lemma not_isHarrop_exs {φ : Semiformulaᵢ L ξ (n + 1)} : ¬(∃¹ φ).IsHarrop := nofun

@[simp, grind .]
lemma isHarrop_verum : (⊤ : Semiformulaᵢ L ξ n).IsHarrop := .imply _ .falsum

@[simp, grind .]
lemma isHarrop_neg (φ : Semiformulaᵢ L ξ n) : (∼φ).IsHarrop := .imply _ .falsum

@[simp, grind =]
lemma isHarrop_rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformulaᵢ L ξ₁ n₁) :
    (ω ▹ φ).IsHarrop ↔ φ.IsHarrop := by
  induction φ using rec' generalizing n₂ with
  | hRel => simp [rew_rel]
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hOr => simp
  | hImp φ ψ _ ihψ => simp [ihψ]
  | hAll φ ih => simp [ih]
  | hExs => simp

end FFL.FirstOrder.Semiformulaᵢ
