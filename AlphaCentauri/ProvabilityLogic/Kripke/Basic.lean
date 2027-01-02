module

public import AlphaCentauri.ProvabilityLogic.Formula
public import AlphaCentauri.ProvabilityLogic.Logic
public import Foundation.ProvabilityLogic.Kripke.Basic

/-!
# Kripke models
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Formula Kripke Kripke.Model.World

variable {κ α : Type*} [Nonempty κ] {M : Model κ α} {x : M.World} {A : Formula α}

lemma Kripke.Model.World.forces_congr_of_atoms_of_box [DecidableEq α] {κ' : Type*} [Nonempty κ']
    {N : Model κ' α} {y : N.World} (ha : ∀ a ∈ A.atoms, M x a ↔ N y a)
    (hb : ∀ B, □B ∈ A.subfmls → (x ⊩ □B ↔ y ⊩ □B)) : x ⊩ A ↔ y ⊩ A := by
  induction A <;> simp_all [subfmls, forces_imp]

lemma Logic.sumMdp.forces {L X : Logic α} (h₁ : ∀ B, L ⊢ B → x ⊩ B) (h₂ : ∀ B ∈ X, x ⊩ B)
    (h : L.sumMdp X ⊢ A) : x ⊩ A :=
  have : ModusPonens ({A | x ⊩ A} : Logic α) := ⟨fun h₁ h₂ ↦ h₁ h₂⟩
  (sumMdp.weakerThan_iff.mpr ⟨⟨h₁⟩, h₂⟩ : L.sumMdp X ⪯ ({A | x ⊩ A} : Logic α)).pbl h

namespace Kripke

namespace Model

variable {x y : M.World}

/-- `y` is reachable from `x` by `≺`. -/
abbrev ReflTransRel {M : Model κ α} : M.World → M.World → Prop := Relation.ReflTransGen M.Rel
scoped infix:60 " ≺^* " => ReflTransRel

/-- `y` is reachable from `x` by `≺` in at least one step. -/
abbrev TransRel {M : Model κ α} : M.World → M.World → Prop := Relation.TransGen M.Rel
scoped infix:60 " ≺^+ " => TransRel

lemma transRel_iff [IsTrans _ M.Rel] : x ≺^+ y ↔ x ≺ y := by
  rw [TransRel, Relation.transGen_eq_self]

lemma reflTransRel_iff [IsTrans _ M.Rel] : x ≺^* y ↔ y = x ∨ x ≺ y :=
  Relation.reflTransGen_iff_eq_or_transGen.trans <| or_congr_right transRel_iff

end Model

variable {v w : α → Prop} {Γ : Polarity}

/-- The pointwise order of valuations for `𝚺`, and the reverse order for `𝚷`. -/
def PolarizedLE : Polarity → (α → Prop) → (α → Prop) → Prop
  | 𝚺, v, w => v ≤ w
  | 𝚷, v, w => w ≤ v

namespace PolarizedLE

@[simp]
lemma sigma_iff : PolarizedLE 𝚺 v w ↔ v ≤ w := Iff.rfl

@[simp]
lemma pi_iff : PolarizedLE 𝚷 v w ↔ w ≤ v := Iff.rfl

@[simp]
lemma alt_iff : PolarizedLE Γ.alt v w ↔ PolarizedLE Γ w v := by cases Γ <;> rfl

lemma antisymm (h₁ : PolarizedLE Γ v w) (h₂ : PolarizedLE Γ w v) : v = w := by
  cases Γ
  exacts [le_antisymm h₁ h₂, le_antisymm h₂ h₁]

lemma exists_of_subsingleton [Subsingleton α] (v : Polarity → α → Prop) (w : α → Prop) :
    ∃ Γ, PolarizedLE Γ w (v Γ) := by
  by_contra! h
  obtain ⟨a, _, _⟩ : ∃ a, w a ∧ ¬v 𝚺 a := by simpa [Pi.le_def] using h 𝚺
  obtain ⟨b, _, _⟩ : ∃ b, v 𝚷 b ∧ ¬w b := by simpa [Pi.le_def] using h 𝚷
  simp_all [Subsingleton.elim a b]

end PolarizedLE

lemma Model.World.forces_of_polarized [DecidableEq α] {κ' : Type*} [Nonempty κ'] {N : Model κ' α}
    {y : N.World} (hv : PolarizedLE Γ (M x) (N y)) (hb : ∀ B, □B ∈ A.subfmls → (x ⊩ □B ↔ y ⊩ □B))
    (hA : A.Polarized Γ) (hx : x ⊩ A) : y ⊩ A := by
  suffices ∀ Γ, A.Polarized Γ → (PolarizedLE Γ (M x) (N y) → x ⊩ A → y ⊩ A) ∧
    (PolarizedLE Γ (N y) (M x) → y ⊩ A → x ⊩ A) from (this Γ hA).1 hv hx
  clear hA hv hx
  induction A <;> simp_all [subfmls, Pi.le_def, forces_imp]
  grind [PolarizedLE.alt_iff]

end Kripke

end FFL.ProvabilityLogic
