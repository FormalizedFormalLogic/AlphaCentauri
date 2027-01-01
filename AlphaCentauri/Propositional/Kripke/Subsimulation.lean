module

public import AlphaCentauri.Propositional.Finiteness
public import AlphaCentauri.Propositional.Kripke.Completeness
public import AlphaCentauri.Propositional.Kripke.Pointed

/-!
# Subsimulations of Kripke models

The `NNIL` formulas in finitely many atoms are exactly what is preserved along subsimulations with
respect to these atoms.

- [Moj25v3]
-/

@[expose] public section

namespace FFL.Propositional.Kripke.PointedModel

open Entailment Formula Model World

universe w w'

variable {α : Type*} {X : Finset α} {A : Formula α} {P : PointedModel.{w} α}
  {P' : PointedModel.{w'} α}

/-- `P'` is subsimulated by `P` with respect to the atoms in `X`: some relation between worlds which
force the same atoms in `X` relates the point of `P'` to a world above the point of `P`, and
whenever it relates `x'` to `x`, it relates every world above `x'` to one above `x`.

- [Moj25v3] -/
def SubsimulatedBy (X : Finset α) (P' : PointedModel.{w'} α) (P : PointedModel.{w} α) : Prop :=
  ∃ R : P'.model.World → P.model.World → Prop,
    (∃ x, P.point ≼ x ∧ R P'.point x) ∧
    (∀ x' x, R x' x → ∀ a ∈ X, x' ⊩ #a ↔ x ⊩ #a) ∧
    ∀ x' x y', R x' x → x' ≼ y' → ∃ y, x ≼ y ∧ R y' y

/-- Among the `NNIL` formulas in finitely many atoms which are not forced there is a weakest one. -/
private lemma exists_weakest_not_models (X : Finset α) (P : PointedModel.{w} α) :
    ∃ B : Formula.NNIL α, (∀ a ∈ B.val.atoms, a ∈ X) ∧ ¬P ⊧ B.val ∧
      ∀ A : Formula.NNIL α, (∀ a ∈ A.val.atoms, a ∈ X) → ¬P ⊧ A.val → 𝐈𝐧𝐭 ⊢ A.val 🡒 B.val := by
  classical
  obtain ⟨Δ, hΔ, h⟩ := Logic.Int.exists_finset_nnil X
  let Γ := (Δ.filter (¬P ⊧ ·.val)).image Subtype.val
  have h₁ : Γ.disj.IsNNIL := by simp +contextual [Finset.disj, Γ]
  have h₂ : ∀ a ∈ Γ.disj.atoms, a ∈ X := by
    simpa [Finset.disj, Γ] using fun a A _ hA _ ↦ hΔ _ hA a
  use ⟨Γ.disj, h₁⟩, h₂
  and_intros
  · intro h₃
    obtain ⟨B, hB, h₄⟩ := forces_finset_disj.mp h₃
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    exact (Finset.mem_filter.mp hC).right h₄
  · intro A hAX h₃
    obtain ⟨B, hB, hAB⟩ := h A hAX
    have h₄ : B.val ∈ Γ := Finset.mem_image_of_mem _ <|
      Finset.mem_filter.mpr ⟨hB, fun h₄ ↦ h₃ <| models_of_provable_imp (K_right hAB) h₄⟩
    exact C_trans (K_left hAB) (right_Fdisj_intro _ h₄)

/-- If `x'` forces the `NNIL` formulas in `X` which `x` forces, then it does so for a world above
`x` which forces the same atoms in `X`. -/
private lemma exists_rel_of_forces_nnil {κ κ' : Type*} {M : Model κ α} {M' : Model κ' α}
    {x : M.World} {x' : M'.World}
    (h : ∀ A : Formula.NNIL α, (∀ a ∈ A.val.atoms, a ∈ X) → x ⊩ A.val → x' ⊩ A.val) :
    ∃ y, x ≼ y ∧ (∀ a ∈ X, x' ⊩ #a ↔ y ⊩ #a) ∧
      ∀ A : Formula.NNIL α, (∀ a ∈ A.val.atoms, a ∈ X) → y ⊩ A.val → x' ⊩ A.val := by
  classical
  suffices h₁ : ∀ V ⊆ X, (∀ a ∈ V, x' ⊩ #a) → ∃ y, x ≼ y ∧ (∀ a ∈ V, y ⊩ #a) ∧
      ∀ A : Formula.NNIL α, (∀ a ∈ A.val.atoms, a ∈ X) → y ⊩ A.val → x' ⊩ A.val by
    obtain ⟨y, Rxy, hy, hA⟩ := h₁ (X.filter (x' ⊩ #·)) (X.filter_subset _) (by simp)
    use y, Rxy
    constructor
    · intro a ha
      exact ⟨fun h ↦ hy a <| Finset.mem_filter.mpr ⟨ha, h⟩, hA ⟨#a, by simp⟩ (by simpa using ha)⟩
    · exact hA
  intro V hVX hV
  induction V using Finset.induction with
  | empty => exact ⟨x, M.rel_refl x, by simp, h⟩
  | insert a V _ ih =>
    obtain ⟨y, Rxy, hy, hA⟩ := ih (by grind) (by grind)
    obtain ⟨B, hBX, hx'B, h₁⟩ := exists_weakest_not_models X ⟨M', x'⟩
    have haX : a ∈ X := hVX (by simp)
    by_contra! h₂
    apply hx'B
    apply hA ⟨#a 🡒 B.val, by simp [B.prop]⟩ (by simpa [haX] using hBX) _ x' (M'.rel_refl x')
      (hV a (by simp))
    intro z Ryz ha
    obtain ⟨A, hAX, hzA, hx'A⟩ := h₂ z (M.rel_trans Rxy Ryz) (by grind)
    exact models_of_provable_imp (P := ⟨M, z⟩) (h₁ A hAX hx'A) hzA

lemma models_iff_of_impFree (hA : A.ImpFree) (h : ∀ a ∈ A.atoms, P' ⊧ #a ↔ P ⊧ #a) :
    P' ⊧ A ↔ P ⊧ A := by
  induction A with
  | atom a => exact h a (by simp)
  | falsum => rfl
  | and A B ihA ihB => exact and_congr (ihA hA.left (by grind)) (ihB hA.right (by grind))
  | or A B ihA ihB => exact or_congr (ihA hA.left (by grind)) (ihB hA.right (by grind))
  | imp => simp at hA

/-- `P'` is subsimulated by `P` with respect to the atoms in `X` iff it forces the `NNIL` formulas
in these atoms which `P` forces.

- [Moj25v3] -/
theorem subsimulatedBy_iff : P'.SubsimulatedBy X P ↔
    ∀ A : Formula.NNIL α, (∀ a ∈ A.val.atoms, a ∈ X) → P ⊧ A.val → P' ⊧ A.val := by
  constructor
  · rintro ⟨R, ⟨x, Rx, hx⟩, hR, hR'⟩ ⟨A, hA⟩ hX h
    suffices h₁ : ∀ {x' x}, R x' x → x ⊩ A → x' ⊩ A from h₁ hx <| Forces.mono Rx h
    clear h
    induction A with
    | atom a => exact fun hx ↦ (hR _ _ hx a (by simpa using hX)).mpr
    | falsum => exact fun _ ↦ id
    | and B C ihB ihC => grind
    | or B C ihB ihC => grind
    | imp B C _ ihC =>
      intro x' x hx h y' Rxy hB
      obtain ⟨y, Rxy, hy⟩ := hR' _ _ _ hx Rxy
      have h₁ : y' ⊩ B ↔ y ⊩ B := models_iff_of_impFree (P := ⟨_, y⟩) (P' := ⟨_, y'⟩) hA.left
        fun a ha ↦ hR _ _ hy a (by grind)
      exact ihC (by grind) (by grind) hy <| h y Rxy <| h₁.mp hB
  · intro h
    use fun x' x ↦ (∀ a ∈ X, x' ⊩ #a ↔ x ⊩ #a) ∧
      ∀ A : Formula.NNIL α, (∀ a ∈ A.val.atoms, a ∈ X) → x ⊩ A.val → x' ⊩ A.val
    and_intros
    · exact exists_rel_of_forces_nnil h
    · exact fun _ _ h ↦ h.left
    · intro x' x y' hx Rxy
      exact exists_rel_of_forces_nnil fun A hX h ↦ (hx.right A hX h).mono Rxy

namespace SubsimulatedBy

@[simp, grind .]
lemma refl (X : Finset α) (P : PointedModel α) : P.SubsimulatedBy X P :=
  subsimulatedBy_iff.mpr fun _ _ ↦ id

@[grind →]
lemma trans {P'' : PointedModel α} (h : P''.SubsimulatedBy X P') (h' : P'.SubsimulatedBy X P) :
    P''.SubsimulatedBy X P := by
  grind [subsimulatedBy_iff]

lemma models_atom {a : α} (h : P'.SubsimulatedBy X P) (ha : a ∈ X) (hP : P ⊧ #a) : P' ⊧ #a :=
  subsimulatedBy_iff.mp h ⟨#a, by simp⟩ (by simpa using ha) hP

/-- The point of the subsimulating model can be moved so that the atoms in `X` agree. -/
lemma exists_rel (h : P'.SubsimulatedBy X P) :
    ∃ x : P.model.World, P.point ≼ x ∧ (∀ a ∈ X, P' ⊧ #a ↔ x ⊩ #a) ∧
      P'.SubsimulatedBy X ⟨P.model, x⟩ := by
  obtain ⟨R, ⟨x, Rx, hx⟩, hR, hR'⟩ := h
  exact ⟨x, Rx, hR _ _ hx, R, ⟨x, P.model.rel_refl x, hx⟩, hR, hR'⟩

end SubsimulatedBy

lemma subsimulatedBy_subst_iff {ν μ π : Type*} {X : Finset π} {P : PointedModel (μ ⊕ π)}
    {P' : PointedModel (μ ⊕ π)} {s : Substitution (ν ⊕ π) (μ ⊕ π)}
    (hs : ∀ a ∈ X, s (.inr a) = #(.inr a)) :
    (P'.subst s).SubsimulatedBy (X.map .inr) (P.subst s) ↔ P'.SubsimulatedBy (X.map .inr) P := by
  apply exists_congr
  intro R
  apply and_congr_right'
  apply and_congr_left'
  apply forall₃_congr
  intro x' x _
  simp only [Finset.forall_mem_map]
  apply forall₂_congr
  intro a ha
  change (x' ⊩[P'.model] s (.inr a) ↔ x ⊩[P.model] s (.inr a)) ↔ _
  rw [hs a ha]
  rfl

/-- An extension of a family of models which are subsimulated by `P` is subsimulated by `P` if its
point forces the same atoms in `X`. -/
lemma Extends.subsimulatedBy {ι : Type*} {Q : ι → PointedModel α} (h : P'.Extends Q)
    (hQ : ∀ i, (Q i).SubsimulatedBy X P) (hX : ∀ a ∈ X, P' ⊧ #a ↔ P ⊧ #a) :
    P'.SubsimulatedBy X P := by
  apply subsimulatedBy_iff.mpr
  intro ⟨A, hA⟩ hAX hP
  induction A with
  | atom a => exact (hX a (by simpa using hAX)).mpr hP
  | falsum => exact hP
  | and A B ihA ihB =>
    exact ⟨ihA (by grind) (by grind) hP.left, ihB (by grind) (by grind) hP.right⟩
  | or A B ihA ihB => exact hP.imp (ihA (by grind) (by grind)) (ihB (by grind) (by grind))
  | imp A B _ ihB =>
    apply h.models_imp_iff.mpr
    constructor
    · intro hP'
      have hPA : P ⊧ A := (models_iff_of_impFree hA.left fun a ha ↦ hX a (by grind)).mp hP'
      exact ihB (by grind) (by grind) <| hP _ (P.model.rel_refl _) hPA
    · exact fun i ↦ subsimulatedBy_iff.mp (hQ i) ⟨_, hA⟩ hAX hP

/-- The models subsimulated by finite models of `A` are those of an `NNIL` formula. -/
lemma exists_nnil_models_iff (X : Finset α) (A : Formula α) :
    ∃ B : Formula.NNIL α, (∀ a ∈ B.val.atoms, a ∈ X) ∧ 𝐈𝐧𝐭 ⊢ A 🡒 B.val ∧
      ∀ P' : PointedModel.{w'} α, P' ⊧ B.val ↔
        ∃ P : PointedModel.{w} α, P.IsFinite ∧ P ⊧ A ∧ P'.SubsimulatedBy X P := by
  classical
  obtain ⟨Δ, hΔ, h⟩ := Logic.Int.exists_finset_nnil X
  let Γ := (Δ.filter (𝐈𝐧𝐭 ⊢ A 🡒 ·.val)).image Subtype.val
  have h₁ : Γ.conj.IsNNIL := by simp +contextual [Finset.conj, Γ]
  have h₂ : ∀ a ∈ Γ.conj.atoms, a ∈ X := by
    simpa [Finset.conj, Γ] using fun a B _ hB _ ↦ hΔ _ hB a
  have h₃ : 𝐈𝐧𝐭 ⊢ A 🡒 Γ.conj := by
    apply right_Fconj_intro
    intro B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    exact (Finset.mem_filter.mp hC).right
  use ⟨Γ.conj, h₁⟩, h₂, h₃
  intro P'
  constructor
  · intro hP'
    obtain ⟨B, hBX, hP'B, h₄⟩ := exists_weakest_not_models X P'
    by_contra! h₅
    have hAB : 𝐈𝐧𝐭 ⊢ A 🡒 B.val := by
      apply provable_imp_iff_forall_isFinite.{w}.mpr
      intro P hP hA
      have h₆ := h₅ P hP hA
      rw [subsimulatedBy_iff] at h₆
      push Not at h₆
      obtain ⟨C, hCX, hPC, hP'C⟩ := h₆
      exact models_of_provable_imp (h₄ C hCX hP'C) hPC
    obtain ⟨C, hC, hBC⟩ := h B hBX
    have hCΓ : C.val ∈ Γ := Finset.mem_image_of_mem _ <|
      Finset.mem_filter.mpr ⟨hC, C_trans hAB (K_left hBC)⟩
    exact hP'B <| models_of_provable_imp (K_right hBC) <| forces_finset_conj.mp hP' C.val hCΓ
  · rintro ⟨P, -, hA, hP⟩
    exact subsimulatedBy_iff.mp hP ⟨_, h₁⟩ h₂ <| models_of_provable_imp h₃ hA

end FFL.Propositional.Kripke.PointedModel

end
