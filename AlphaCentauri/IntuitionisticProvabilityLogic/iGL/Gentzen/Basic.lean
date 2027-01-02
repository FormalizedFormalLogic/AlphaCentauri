module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Sequent

/-!
# The sequent calculus of `𝐢𝐆𝐋`
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

namespace iGL

variable {α : Type*} [DecidableEq α]

/-- The cut-free multi-succedent sequent calculus of `𝐢𝐆𝐋`. -/
inductive Gentzen : Sequent α → Prop
  | axm (A) : Gentzen ({A} ⟹ {A})
  | botL : Gentzen ({⊥} ⟹ ∅)
  | wkL {Γ Γ' Δ} : Gentzen (Γ ⟹ Δ) → (_ : Γ ⊆ Γ' := by grind) → Gentzen (Γ' ⟹ Δ)
  | wkR {Γ Δ Δ'} : Gentzen (Γ ⟹ Δ) → (_ : Δ ⊆ Δ' := by grind) → Gentzen (Γ ⟹ Δ')
  | andL {Γ Δ A B} : Gentzen (insert A (insert B Γ) ⟹ Δ) → Gentzen (insert (A ⋏ B) Γ ⟹ Δ)
  | andR {Γ Δ A B} :
    Gentzen (Γ ⟹ insert A Δ) → Gentzen (Γ ⟹ insert B Δ) → Gentzen (Γ ⟹ insert (A ⋏ B) Δ)
  | orL {Γ Δ A B} :
    Gentzen (insert A Γ ⟹ Δ) → Gentzen (insert B Γ ⟹ Δ) → Gentzen (insert (A ⋎ B) Γ ⟹ Δ)
  | orR {Γ Δ A B} : Gentzen (Γ ⟹ insert A (insert B Δ)) → Gentzen (Γ ⟹ insert (A ⋎ B) Δ)
  | impL {Γ Δ A B} :
    Gentzen (Γ ⟹ insert A Δ) → Gentzen (insert B Γ ⟹ Δ) → Gentzen (insert (A 🡒 B) Γ ⟹ Δ)
  | impR {Γ A B} : Gentzen (insert A Γ ⟹ {B}) → Gentzen (Γ ⟹ {A 🡒 B})
  | boxGL {Γ A} : Gentzen (insert (□A) (Γ ∪ Γ.box) ⟹ {A}) → Gentzen (Γ.box ⟹ {□A})

@[inherit_doc] notation:45 "⊢ᴳ[𝐢𝐆𝐋] " S:50 => Gentzen S

notation:45 "⊬ᴳ[𝐢𝐆𝐋] " S:50 => ¬Gentzen S

namespace Gentzen

variable {Γ Γ' Δ Δ' : FormulaFinset α}

lemma union (A) (hΓ : A ∈ Γ := by grind) (hΔ : A ∈ Δ := by grind) : ⊢ᴳ[𝐢𝐆𝐋] Γ ⟹ Δ :=
  wkR (wkL (axm A) (by simpa)) (by simpa)

lemma botL_mem (h : ⊥ ∈ Γ := by grind) : ⊢ᴳ[𝐢𝐆𝐋] Γ ⟹ Δ := wkR (wkL botL (by simpa)) (by simp)

lemma wk (h : ⊢ᴳ[𝐢𝐆𝐋] Γ ⟹ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : ⊢ᴳ[𝐢𝐆𝐋] Γ' ⟹ Δ' :=
  wkR (wkL h hΓ) hΔ

end Gentzen

end iGL

end FFL.IntuitionisticProvabilityLogic

end
