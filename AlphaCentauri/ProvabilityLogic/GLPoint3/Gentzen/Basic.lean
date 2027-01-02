module

public import Foundation.ProvabilityLogic.GL.Gentzen.Basic

/-!
# The sequent calculus of `𝐆𝐋.𝟑`

## References

- [VS83]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

namespace GLPoint3

variable {α : Type*} [DecidableEq α]

/-- The cut-free sequent calculus of `𝐆𝐋.𝟑`, called `LS` in the source.

- [VS83]
-/
inductive Gentzen : Sequent α → Prop
  | axm (A) : Gentzen ({A} ⟹ {A})
  | botL : Gentzen ({⊥} ⟹ ∅)
  | wkL {Γ Γ' Δ} : Gentzen (Γ ⟹ Δ) → (_ : Γ ⊆ Γ' := by grind) → Gentzen (Γ' ⟹ Δ)
  | wkR {Γ Δ Δ'} : Gentzen (Γ ⟹ Δ) → (_ : Δ ⊆ Δ' := by grind) → Gentzen (Γ ⟹ Δ')
  | impL {Γ Δ A B} :
    Gentzen (Γ ⟹ insert A Δ) → Gentzen (insert B Γ ⟹ Δ) → Gentzen (insert (A 🡒 B) Γ ⟹ Δ)
  | impR {Γ Δ A B} : Gentzen (insert A Γ ⟹ insert B Δ) → Gentzen (Γ ⟹ insert (A 🡒 B) Δ)
  | boxGLPoint3 {Γ Δ} : Δ.Nonempty →
    (∀ Δ' ⊆ Δ, Δ'.Nonempty → Gentzen (Γ ∪ Γ.box ∪ Δ'.box ⟹ Δ' ∪ (Δ \ Δ').box)) →
    Gentzen (Γ.box ⟹ Δ.box)

@[inherit_doc] notation:45 "⊢ᴳ[𝐆𝐋.𝟑] " S:50 => Gentzen S

notation:45 "⊬ᴳ[𝐆𝐋.𝟑] " S:50 => ¬Gentzen S

namespace Gentzen

variable {Γ Γ' Δ Δ' : FormulaFinset α} {S : Sequent α}

lemma union (A) (hΓ : A ∈ Γ := by grind) (hΔ : A ∈ Δ := by grind) : ⊢ᴳ[𝐆𝐋.𝟑] Γ ⟹ Δ :=
  wkR (wkL (axm A) (by simpa)) (by simpa)

lemma botL_mem (h : ⊥ ∈ Γ := by grind) : ⊢ᴳ[𝐆𝐋.𝟑] Γ ⟹ Δ := wkR (wkL botL (by simpa)) (by simp)

lemma wk (h : ⊢ᴳ[𝐆𝐋.𝟑] Γ ⟹ Δ) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : ⊢ᴳ[𝐆𝐋.𝟑] Γ' ⟹ Δ' :=
  wkR (wkL h hΓ) hΔ

lemma of_GL (h : ⊢ᴳ[𝐆𝐋] S) : ⊢ᴳ[𝐆𝐋.𝟑] S := by
  induction h with
  | axm A => exact axm A
  | botL => exact botL
  | wkL _ hΓ ih => exact wkL ih hΓ
  | wkR _ hΔ ih => exact wkR ih hΔ
  | impL _ _ ih₁ ih₂ => exact impL ih₁ ih₂
  | impR _ ih => exact impR ih
  | @boxGL Γ A _ ih =>
    rw [← Finset.image_singleton]
    apply boxGLPoint3 (Finset.singleton_nonempty A)
    intro Δ' hΔ' hne
    obtain rfl : Δ' = {A} := (Finset.Nonempty.subset_singleton_iff hne).mp hΔ'
    exact wk ih (by grind) (by simp)

end Gentzen

end GLPoint3

end FFL.ProvabilityLogic

end
