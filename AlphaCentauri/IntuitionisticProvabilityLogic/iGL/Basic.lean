module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Gentzen.Kripke

/-!
# The logic `iGL`

The logic `iGL`, its Kripke soundness, its consistency, and its equivalence with the sequent
calculus and with validity in (finite) Kripke models.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula iGL Kripke Kripke.Model Kripke.Model.World

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A` and `□(□A 🡒 A) 🡒 □A`.

- [Urs79]
-/
abbrev Logic.iGL {α : Type*} : Logic α := normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A})

notation "𝐢𝐆𝐋" => Logic.iGL

namespace Logic.iGL

open normalOf

variable {α : Type*} {A : Formula α}

@[simp, grind .] lemma axiom4 : 𝐢𝐆𝐋 ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .] lemma axiomL : 𝐢𝐆𝐋 ⊢ □(□A 🡒 A) 🡒 □A := axm (by simp)

/-! ### Kripke soundness -/

section

variable {κ : Type*} {M : Model κ α}

lemma forces_axiomL [M.IsGL] {x : M.World} : x ⊩ □(□A 🡒 A) 🡒 □A := by
  intro x' _ hx
  by_contra hA
  obtain ⟨y, Rxy, hy⟩ := not_forces_box.mp hA
  obtain ⟨t, ⟨Rxt, ht⟩, tmax⟩ := M.terminalOf {y | x' ⊏ y ∧ y ⊮ A} ⟨y, Rxy, hy⟩
  exact ht <| hx t Rxt t (M.iRel_refl t) fun z Rtz ↦
    by_contra fun hz ↦ tmax z ⟨IsTrans.trans _ _ _ Rxt Rtz, hz⟩ Rtz

theorem sound (M : Model κ α) [M.IsGL] (h : 𝐢𝐆𝐋 ⊢ A) : M ⊧ A := by
  apply normalOf.sound _ h
  rintro _ (⟨B, rfl⟩ | ⟨B, rfl⟩) x
  · exact fun y _ h z Ryz w Rzw ↦ h w (IsTrans.trans _ _ _ Ryz Rzw)
  · exact forces_axiomL

end

instance : Consistent (𝐢𝐆𝐋 : Logic α) :=
  .of_unprovable (φ := ⊥) fun h ↦ sound (pointModel fun _ ↦ False) h 0

/-! ### Löb's rule under a boxed context -/

lemma boxGL [DecidableEq α] {Γ : FormulaFinset α}
    (h : 𝐢𝐆𝐋 ⊢ (insert (□A) (Γ ∪ Γ.box)).conj 🡒 A) : 𝐢𝐆𝐋 ⊢ Γ.box.conj 🡒 □A := by
  have h₁ : 𝐢𝐆𝐋 ⊢ □A ⋏ (Γ ∪ Γ.box).conj 🡒 (insert (□A) (Γ ∪ Γ.box)).conj := CKFConjinsertFConj
  have h₂ : 𝐢𝐆𝐋 ⊢ □(Γ ∪ Γ.box).conj 🡒 □(□A 🡒 A) :=
    box_mono <| C_swap <| CK_iff_CC.mp <| C_trans h₁ h
  have h₃ : 𝐢𝐆𝐋 ⊢ Γ.box.conj 🡒 Γ.box.box.conj :=
    right_Fconj_intro _ _ fun B hB ↦ by
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hC
      exact C_trans (left_Fconj_intro hC) axiom4
  have h₄ : 𝐢𝐆𝐋 ⊢ □Γ.conj ⋏ □Γ.box.conj 🡒 □(Γ ∪ Γ.box).conj :=
    C_trans box_and (box_mono CKFconjFconjUnion)
  have h₅ : 𝐢𝐆𝐋 ⊢ Γ.box.conj 🡒 □Γ.conj := box_conj
  have h₆ : 𝐢𝐆𝐋 ⊢ Γ.box.box.conj 🡒 □Γ.box.conj := box_conj
  exact C_trans (CK_of_C_of_C h₅ (C_trans h₃ h₆)) <| C_trans h₄ <| C_trans h₂ axiomL

/-! ### From the sequent calculus -/

lemma of_gentzen [DecidableEq α] {S : Sequent α} (h : ⊢ᴳ[𝐢𝐆𝐋] S) :
    𝐢𝐆𝐋 ⊢ S.ant.conj 🡒 S.suc.disj := by
  induction h with
  | axm A => simp
  | botL => simp
  | wkL _ hΓ ih => exact C_trans (CFConjFConj_of_subset hΓ) ih
  | wkR _ hΔ ih => exact C_trans ih <| CFDisjFDisj_of_subset hΔ
  | andL _ ih => exact conj_imp_disj_andL ih
  | andR _ _ ih₁ ih₂ => exact conj_imp_disj_andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact conj_imp_disj_orL ih₁ ih₂
  | orR _ ih => exact conj_imp_disj_orR ih
  | impL _ _ ih₁ ih₂ => exact conj_imp_disj_impL ih₁ ih₂
  | impR _ ih =>
    simp only [Finset.disj_singleton] at ih ⊢
    exact conj_imp_disj_impR ih
  | boxGL _ ih =>
    simp only [Finset.disj_singleton] at ih ⊢
    exact boxGL ih

/-! ### Completeness -/

universe u

variable {α : Type u} [DecidableEq α] {A : Formula α}

/-- - [Urs79] -/
theorem provability_TFAE : [
    𝐢𝐆𝐋 ⊢ A,
    ⊢ᴳ[𝐢𝐆𝐋] ∅ ⟹ {A},
    ∀ {κ : Type u} (M : Model κ α), [M.IsGL] → M ⊧ A,
    ∀ {κ : Type u} (M : Model κ α), [M.IsFiniteGL] → M ⊧ A
  ].TFAE := by
  tfae_have 1 → 3 := fun h _ M _ ↦ sound M h
  tfae_have 3 → 4 := fun h _ M _ ↦ h M
  tfae_have 4 → 2 := fun h ↦ Gentzen.complete fun M _ x _ ↦ ⟨A, by simp, h M x⟩
  tfae_have 2 → 1 := fun h ↦ by simpa using of_gentzen h ⨀ (by simp [Finset.conj])
  tfae_finish

lemma iff_provable_gentzen : 𝐢𝐆𝐋 ⊢ A ↔ ⊢ᴳ[𝐢𝐆𝐋] ∅ ⟹ {A} := provability_TFAE.out 1 2

omit [DecidableEq α] in
theorem iff_valid : 𝐢𝐆𝐋 ⊢ A ↔ ∀ {κ : Type u} (M : Model κ α), [M.IsGL] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 3

omit [DecidableEq α] in
theorem iff_valid_finite :
    𝐢𝐆𝐋 ⊢ A ↔ ∀ {κ : Type u} (M : Model κ α), [M.IsFiniteGL] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 4

lemma subst {α : Type*} {β : Type u} {A : Formula α} (h : 𝐢𝐆𝐋 ⊢ A) (s : Substitution α β) :
    𝐢𝐆𝐋 ⊢ A⟦s⟧ :=
  iff_valid.mpr fun M _ _ ↦ forces_subst.mp <| sound (M.subst s) h _

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic

end
