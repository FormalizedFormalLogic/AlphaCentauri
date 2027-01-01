module

public import AlphaCentauri.FirstOrder.Incompleteness.ProvabilityAbstraction.Intuitionistic.Basic

@[expose] public section
/-!
# Abstract preservativity

Preservativity operators alongside an abstract provability predicate, and the principles of the
provability logic of intuitionistic systems they yield.
-/

namespace FFL.FirstOrder.ProvabilityAbstraction

open FFL.Entailment Diagonalizationᵢ Provabilityᵢ

variable {L : Language} [L.ReferenceableByᵢ L] {T₀ T : Theoryᵢ L}

/-- A binary operator on sentences, read as preservativity alongside the provability `𝔅`. -/
structure Preservativityᵢ (𝔅 : Provabilityᵢ T₀ T) where
  rhd : Sentenceᵢ L → Sentenceᵢ L → Sentenceᵢ L

namespace Preservativityᵢ

variable {𝔅 : Provabilityᵢ T₀ T}

instance : CoeFun (Preservativityᵢ 𝔅) (fun _ ↦ Sentenceᵢ L → Sentenceᵢ L → Sentenceᵢ L) := ⟨rhd⟩

variable (𝔓 : Preservativityᵢ 𝔅)

/-- The basic principles of preservativity. -/
class Basic where
  of_box_imp {σ τ : Sentenceᵢ L} : T₀ ⊢ 𝔅 (σ 🡒 τ) 🡒 𝔓 σ τ
  cut {σ τ χ : Sentenceᵢ L} : T₀ ⊢ 𝔓 σ τ ⋏ 𝔓 τ χ 🡒 𝔓 σ χ
  conj {σ τ χ : Sentenceᵢ L} : T₀ ⊢ 𝔓 χ σ ⋏ 𝔓 χ τ 🡒 𝔓 χ (σ ⋏ τ)
  box_imp {σ τ : Sentenceᵢ L} : T₀ ⊢ 𝔓 σ τ 🡒 𝔅 σ 🡒 𝔅 τ
export Basic (of_box_imp cut conj box_imp)

/-- The disjunction principle of preservativity. -/
class Disjunctive where
  disj {σ τ χ : Sentenceᵢ L} : T₀ ⊢ 𝔓 σ χ ⋏ 𝔓 τ χ 🡒 𝔓 (σ ⋎ τ) χ
export Disjunctive (disj)

/-- Every sentence preservably implies its provability. -/
class PreservesBox where
  preserves_box {σ : Sentenceᵢ L} : T₀ ⊢ 𝔓 σ (𝔅 σ)
export PreservesBox (preserves_box)
attribute [simp, grind .] preserves_box

/-- Montagna's principle of preservativity. -/
class Montagna where
  montagna {σ τ χ : Sentenceᵢ L} : T₀ ⊢ 𝔓 σ τ 🡒 𝔓 (𝔅 χ 🡒 σ) (𝔅 χ 🡒 τ)
export Montagna (montagna)

variable {𝔓} {σ τ χ : Sentenceᵢ L}

section Basic

variable [𝔓.Basic]

@[grind <=]
lemma of_provable_imp [𝔅.HBL1] (h : T ⊢ σ 🡒 τ) : T₀ ⊢ 𝔓 σ τ := of_box_imp ⨀ 𝔅.D1 h

@[simp, grind .]
lemma refl [𝔅.HBL1] : T₀ ⊢ 𝔓 σ σ := of_provable_imp C_id

lemma cut' (h₁ : T₀ ⊢ 𝔓 σ τ) (h₂ : T₀ ⊢ 𝔓 τ χ) : T₀ ⊢ 𝔓 σ χ := cut ⨀ K_intro h₁ h₂

@[grind <=]
lemma conj' (h₁ : T₀ ⊢ 𝔓 χ σ) (h₂ : T₀ ⊢ 𝔓 χ τ) : T₀ ⊢ 𝔓 χ (σ ⋏ τ) :=
  conj ⨀ K_intro h₁ h₂

/-- Provability is preservation by `⊤`.

- [Iem01A]
-/
@[simp]
theorem top_left_iff [𝔅.HBL1] [𝔅.HBL2] : T₀ ⊢ 𝔓 ⊤ σ 🡘 𝔅 σ := by
  apply E_intro
  · exact mdp₁ box_imp <| C_of_conseq <| 𝔅.D1 verum
  · exact C_trans (𝔅.mono implyK) of_box_imp

end Basic

@[grind <=]
lemma disj' [𝔓.Disjunctive] (h₁ : T₀ ⊢ 𝔓 σ χ) (h₂ : T₀ ⊢ 𝔓 τ χ) : T₀ ⊢ 𝔓 (σ ⋎ τ) χ :=
  disj ⨀ K_intro h₁ h₂

/-- The Löb preservativity principle.

- [Iem01A]
- [Moj22]
-/
theorem löb [𝔅.HBL] [Diagonalizationᵢ T₀] [T₀ ⪯ T] [𝔓.Basic] [𝔓.PreservesBox] :
    T₀ ⊢ 𝔓 (𝔅 σ 🡒 σ) σ := by
  have h₁ : T₀ ⊢ 𝔓 (𝔅 σ 🡒 σ) (𝔅 σ) :=
    cut' preserves_box <| of_provable_imp <| WeakerThan.pbl formalized_löb_theorem
  have h₂ : T₀ ⊢ 𝔓 (𝔅 σ 🡒 σ) (𝔅 σ ⋏ (𝔅 σ 🡒 σ)) := conj' h₁ refl
  exact cut' h₂ <| of_provable_imp inner_mdp

/-- Leivant's principle.

- [Iem01A]
-/
theorem leivant [𝔅.HBL1] [𝔓.Basic] [𝔓.Disjunctive] [𝔓.PreservesBox] :
    T₀ ⊢ 𝔅 (σ ⋎ τ) 🡒 𝔅 (σ ⋎ 𝔅 τ) := by
  have h₁ : T₀ ⊢ 𝔓 σ (σ ⋎ 𝔅 τ) := of_provable_imp or₁
  have h₂ : T₀ ⊢ 𝔓 τ (σ ⋎ 𝔅 τ) := cut' preserves_box <| of_provable_imp or₂
  exact box_imp ⨀ disj' h₁ h₂

theorem and_box_left [𝔅.HBL1] [𝔓.Basic] [𝔓.Montagna] :
    T₀ ⊢ 𝔓 (σ ⋏ 𝔅 χ) τ 🡒 𝔓 σ (𝔅 χ 🡒 τ) := by
  have h₁ : T₀ ⊢ 𝔓 σ (𝔅 χ 🡒 σ ⋏ 𝔅 χ) := of_provable_imp and₃
  have h₂ : T₀ ⊢ 𝔓 σ (𝔅 χ 🡒 σ ⋏ 𝔅 χ) ⋏ 𝔓 (𝔅 χ 🡒 σ ⋏ 𝔅 χ) (𝔅 χ 🡒 τ) 🡒
      𝔓 σ (𝔅 χ 🡒 τ) := cut
  have h₃ : T₀ ⊢ 𝔓 (σ ⋏ 𝔅 χ) τ 🡒 𝔓 (𝔅 χ 🡒 σ ⋏ 𝔅 χ) (𝔅 χ 🡒 τ) := montagna
  exact C_trans h₃ <| C_trans (CK_of_C_of_C (C_of_conseq h₁) C_id) h₂

/-- A boxed sentence preserves `τ` exactly when its provability provably implies `τ`.

- [Iem01A]
-/
theorem box_left_iff [𝔅.HBL1] [𝔓.Basic] [𝔓.Montagna] :
    T₀ ⊢ 𝔓 (𝔅 χ) τ 🡘 𝔅 (𝔅 χ 🡒 τ) := by
  apply E_intro
  · have h₁ : T₀ ⊢ 𝔓 (⊤ ⋏ 𝔅 χ) (𝔅 χ) := of_provable_imp and₂
    have h₂ : T₀ ⊢ 𝔓 (⊤ ⋏ 𝔅 χ) (𝔅 χ) ⋏ 𝔓 (𝔅 χ) τ 🡒 𝔓 (⊤ ⋏ 𝔅 χ) τ := cut
    have h₃ : T₀ ⊢ 𝔓 (⊤ ⋏ 𝔅 χ) τ 🡒 𝔓 ⊤ (𝔅 χ 🡒 τ) := and_box_left
    have h₄ : T₀ ⊢ 𝔓 ⊤ (𝔅 χ 🡒 τ) 🡒 𝔅 ⊤ 🡒 𝔅 (𝔅 χ 🡒 τ) := box_imp
    have h₅ : T₀ ⊢ 𝔅 (⊤ : Sentenceᵢ L) := 𝔅.D1 verum
    have h₆ := C_trans (CK_of_C_of_C (C_of_conseq h₁) C_id) h₂
    exact mdp₁ (C_trans (C_trans h₆ h₃) h₄) (C_of_conseq h₅)
  · exact of_box_imp

/-- Provability of a disjunction of reflection principles implies provability of the disjunction
of their conclusions.

- [Iem01A]
-/
theorem box_or_reflection [𝔅.HBL] [Diagonalizationᵢ T₀] [T₀ ⪯ T] [𝔓.Basic] [𝔓.Disjunctive]
    [𝔓.PreservesBox] : T₀ ⊢ 𝔅 ((𝔅 σ 🡒 σ) ⋎ (𝔅 τ 🡒 τ)) 🡒 𝔅 (σ ⋎ τ) := by
  have h₁ : T₀ ⊢ 𝔓 (𝔅 σ 🡒 σ) (σ ⋎ τ) := cut' löb <| of_provable_imp or₁
  have h₂ : T₀ ⊢ 𝔓 (𝔅 τ 🡒 τ) (σ ⋎ τ) := cut' löb <| of_provable_imp or₂
  exact box_imp ⨀ disj' h₁ h₂

end Preservativityᵢ

end FFL.FirstOrder.ProvabilityAbstraction

end
