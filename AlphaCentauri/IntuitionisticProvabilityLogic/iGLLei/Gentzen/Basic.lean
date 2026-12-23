module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Sequent

/-!
# The sequent calculus of `iGL + Lei`

A multi-succedent sequent calculus on sequents of level `0` (free) and level `1` (gathered).
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

namespace iGLLei

variable {α : Type*} [DecidableEq α]

/-- The cut-free multi-succedent sequent calculus of `iGL + Lei`, on sequents of level `0` (free)
and level `1` (gathered). -/
inductive Gentzen : LayeredSequent 2 α → Prop
  | axm (ℓ) (A) : Gentzen ({A} ⟹[ℓ] {A})
  | botL (ℓ) : Gentzen ({⊥} ⟹[ℓ] ∅)
  | wkL {ℓ Γ Γ' Δ} : Gentzen (Γ ⟹[ℓ] Δ) → (_ : Γ ⊆ Γ' := by grind) → Gentzen (Γ' ⟹[ℓ] Δ)
  | wkR {ℓ Γ Δ Δ'} : Gentzen (Γ ⟹[ℓ] Δ) → (_ : Δ ⊆ Δ' := by grind) → Gentzen (Γ ⟹[ℓ] Δ')
  | andL {ℓ Γ Δ A B} :
    Gentzen (insert A (insert B Γ) ⟹[ℓ] Δ) → Gentzen (insert (A ⋏ B) Γ ⟹[ℓ] Δ)
  | andR {ℓ Γ Δ A B} :
    Gentzen (Γ ⟹[ℓ] insert A Δ) → Gentzen (Γ ⟹[ℓ] insert B Δ) →
      Gentzen (Γ ⟹[ℓ] insert (A ⋏ B) Δ)
  | orL {ℓ Γ Δ A B} :
    Gentzen (insert A Γ ⟹[ℓ] Δ) → Gentzen (insert B Γ ⟹[ℓ] Δ) →
      Gentzen (insert (A ⋎ B) Γ ⟹[ℓ] Δ)
  | orR {ℓ Γ Δ A B} :
    Gentzen (Γ ⟹[ℓ] insert A (insert B Δ)) → Gentzen (Γ ⟹[ℓ] insert (A ⋎ B) Δ)
  | impL {ℓ Γ Δ A B} :
    Gentzen (Γ ⟹[ℓ] insert A Δ) → Gentzen (insert B Γ ⟹[ℓ] Δ) →
      Gentzen (insert (A 🡒 B) Γ ⟹[ℓ] Δ)
  | impR {ℓ Γ A B} : Gentzen (insert A Γ ⟹[0] {B}) → Gentzen (Γ ⟹[ℓ] {A 🡒 B})
  | boxGL {ℓ Γ A} : Gentzen (insert (□A) (Γ ∪ Γ.box) ⟹[1] {A}) → Gentzen (Γ.box ⟹[ℓ] {□A})
  | gather {Γ Δ B} : B ∈ Γ → Gentzen (insert (□B) Γ ⟹[1] Δ) → Gentzen (Γ ⟹[1] Δ)

@[inherit_doc] notation:45 "⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] " S:50 => Gentzen S

notation:45 "⊬ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] " S:50 => ¬Gentzen S

namespace Gentzen

variable {ℓ : Fin 2} {Γ Γ' Δ Δ' : FormulaFinset α}

lemma union (A) (hΓ : A ∈ Γ := by grind) (hΔ : A ∈ Δ := by grind) : ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] Γ ⟹[ℓ] Δ :=
  wkR (wkL (axm ℓ A) (by simpa)) (by simpa)

lemma botL_mem (h : ⊥ ∈ Γ := by grind) : ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] Γ ⟹[ℓ] Δ :=
  wkR (wkL (botL ℓ) (by simpa)) (by simp)

lemma wk (h : ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] Γ ⟹[ℓ] Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] Γ' ⟹[ℓ] Δ' :=
  wkR (wkL h hΓ) hΔ

lemma isPropClosed (ℓ : Fin 2) :
    Sequent.IsPropClosed fun S : Sequent α ↦ ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] S.ant ⟹[ℓ] S.suc where
  union hΓ hΔ := union _ hΓ hΔ
  wkL h hΓ := wkL h hΓ
  wkR h hΔ := wkR h hΔ
  andL := andL
  andR := andR
  orL := orL
  orR := orR
  impL := impL

end Gentzen

end iGLLei

end FFL.IntuitionisticProvabilityLogic

end
