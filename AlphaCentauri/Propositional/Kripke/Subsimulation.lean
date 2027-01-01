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
    ∃ B : Formula α, B.IsNNIL ∧ (∀ a ∈ B.atoms, a ∈ X) ∧ ¬P ⊧ B ∧
      ∀ A : Formula α, A.IsNNIL → (∀ a ∈ A.atoms, a ∈ X) → ¬P ⊧ A → 𝐈𝐧𝐭 ⊢ A 🡒 B := by
  classical
  obtain ⟨Δ, hΔ, h⟩ := Logic.Int.exists_finset_nnil X
  use (Δ.filter (¬P ⊧ ·)).disj
  and_intros
  · simp +contextual [Finset.disj, hΔ]
  · simpa [Finset.disj] using fun a A hA _ ↦ (hΔ A hA).right a
  · intro h₁
    obtain ⟨B, hB, h₂⟩ := forces_finset_disj.mp h₁
    exact (Finset.mem_filter.mp hB).right h₂
  · intro A hA hAX h₁
    obtain ⟨B, hB, hAB⟩ := h A hA hAX
    have h₂ : B ∈ Δ.filter (¬P ⊧ ·) :=
      Finset.mem_filter.mpr ⟨hB, fun h₂ ↦ h₁ <| models_of_provable_imp (K_right hAB) h₂⟩
    exact C_trans (K_left hAB) (right_Fdisj_intro _ h₂)

/-- If `x'` forces the `NNIL` formulas in `X` which `x` forces, then it does so for a world above
`x` which forces the same atoms in `X`. -/
private lemma exists_rel_of_forces_nnil {κ κ' : Type*} {M : Model κ α} {M' : Model κ' α}
    {x : M.World} {x' : M'.World}
    (h : ∀ A : Formula α, A.IsNNIL → (∀ a ∈ A.atoms, a ∈ X) → x ⊩ A → x' ⊩ A) :
    ∃ y, x ≼ y ∧ (∀ a ∈ X, x' ⊩ #a ↔ y ⊩ #a) ∧
      ∀ A : Formula α, A.IsNNIL → (∀ a ∈ A.atoms, a ∈ X) → y ⊩ A → x' ⊩ A := by
  classical
  suffices h₁ : ∀ V ⊆ X, (∀ a ∈ V, x' ⊩ #a) → ∃ y, x ≼ y ∧ (∀ a ∈ V, y ⊩ #a) ∧
      ∀ A : Formula α, A.IsNNIL → (∀ a ∈ A.atoms, a ∈ X) → y ⊩ A → x' ⊩ A by
    obtain ⟨y, Rxy, hy, hA⟩ := h₁ (X.filter (x' ⊩ #·)) (X.filter_subset _) (by simp)
    use y, Rxy
    constructor
    · intro a ha
      exact ⟨fun h ↦ hy a <| Finset.mem_filter.mpr ⟨ha, h⟩, hA #a (by simp) (by simpa using ha)⟩
    · exact hA
  intro V hVX hV
  induction V using Finset.induction with
  | empty => exact ⟨x, M.rel_refl x, by simp, h⟩
  | insert a V _ ih =>
    obtain ⟨y, Rxy, hy, hA⟩ := ih (by grind) (by grind)
    obtain ⟨B, hB, hBX, hx'B, h₁⟩ := exists_weakest_not_models X ⟨M', x'⟩
    have haX : a ∈ X := hVX (by simp)
    by_contra! h₂
    apply hx'B
    apply hA (#a 🡒 B) (by simp [hB]) (by simpa [haX] using hBX) _ x' (M'.rel_refl x')
      (hV a (by simp))
    intro z Ryz ha
    obtain ⟨A, hA, hAX, hzA, hx'A⟩ := h₂ z (M.rel_trans Rxy Ryz) (by grind)
    exact models_of_provable_imp (P := ⟨M, z⟩) (h₁ A hA hAX hx'A) hzA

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
    ∀ A : Formula α, A.IsNNIL → (∀ a ∈ A.atoms, a ∈ X) → P ⊧ A → P' ⊧ A := by
  constructor
  · rintro ⟨R, ⟨x, Rx, hx⟩, hR, hR'⟩ A hA hX h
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
      ∀ A : Formula α, A.IsNNIL → (∀ a ∈ A.atoms, a ∈ X) → x ⊩ A → x' ⊩ A
    and_intros
    · exact exists_rel_of_forces_nnil h
    · exact fun _ _ h ↦ h.left
    · intro x' x y' hx Rxy
      exact exists_rel_of_forces_nnil fun A hA hX h ↦ (hx.right A hA hX h).mono Rxy

namespace SubsimulatedBy

@[simp, grind .]
lemma refl (X : Finset α) (P : PointedModel α) : P.SubsimulatedBy X P :=
  subsimulatedBy_iff.mpr fun _ _ _ ↦ id

lemma models_atom {a : α} (h : P'.SubsimulatedBy X P) (ha : a ∈ X) (hP : P ⊧ #a) : P' ⊧ #a :=
  subsimulatedBy_iff.mp h #a (by simp) (by simpa using ha) hP

/-- The point of the subsimulating model can be moved so that the atoms in `X` agree. -/
lemma exists_rel (h : P'.SubsimulatedBy X P) :
    ∃ x : P.model.World, P.point ≼ x ∧ (∀ a ∈ X, P' ⊧ #a ↔ x ⊩ #a) ∧
      P'.SubsimulatedBy X ⟨P.model, x⟩ := by
  obtain ⟨R, ⟨x, Rx, hx⟩, hR, hR'⟩ := h
  exact ⟨x, Rx, hR _ _ hx, R, ⟨x, P.model.rel_refl x, hx⟩, hR, hR'⟩

end SubsimulatedBy

/-- An extension of a family of models which are subsimulated by `P` is subsimulated by `P` if its
point forces the same atoms in `X`. -/
lemma Extends.subsimulatedBy {ι : Type*} {Q : ι → PointedModel α} (h : P'.Extends Q)
    (hQ : ∀ i, (Q i).SubsimulatedBy X P) (hX : ∀ a ∈ X, P' ⊧ #a ↔ P ⊧ #a) :
    P'.SubsimulatedBy X P := by
  apply subsimulatedBy_iff.mpr
  intro A hA hAX hP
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
    · exact fun i ↦ subsimulatedBy_iff.mp (hQ i) _ hA hAX hP

/-- The models subsimulated by finite models of `A` are those of an `NNIL` formula. -/
lemma exists_nnil_models_iff (X : Finset α) (A : Formula α) :
    ∃ B : Formula α, B.IsNNIL ∧ (∀ a ∈ B.atoms, a ∈ X) ∧ 𝐈𝐧𝐭 ⊢ A 🡒 B ∧
      ∀ P' : PointedModel.{w'} α, P' ⊧ B ↔
        ∃ P : PointedModel.{w} α, P.IsFinite ∧ P ⊧ A ∧ P'.SubsimulatedBy X P := by
  classical
  obtain ⟨Δ, hΔ, h⟩ := Logic.Int.exists_finset_nnil X
  let Γ := Δ.filter (𝐈𝐧𝐭 ⊢ A 🡒 ·)
  have h₁ : Γ.conj.IsNNIL := by simp +contextual [Finset.conj, Γ, hΔ]
  have h₂ : ∀ a ∈ Γ.conj.atoms, a ∈ X := by
    simpa [Finset.conj, Γ] using fun a B hB _ ↦ (hΔ B hB).right a
  have h₃ : 𝐈𝐧𝐭 ⊢ A 🡒 Γ.conj :=
    right_Fconj_intro _ _ fun B hB ↦ (Finset.mem_filter.mp hB).right
  use Γ.conj, h₁, h₂, h₃
  intro P'
  constructor
  · intro hP'
    obtain ⟨B, hB, hBX, hP'B, h₄⟩ := exists_weakest_not_models X P'
    by_contra! h₅
    have hAB : 𝐈𝐧𝐭 ⊢ A 🡒 B := by
      apply Logic.Int.provable_iff_forall_finite_kripke.{_, w}.mpr
      intro κ M _ _ x y _ hA
      have h₆ := h₅ ⟨M, y⟩ (Set.toFinite _) hA
      rw [subsimulatedBy_iff] at h₆
      push Not at h₆
      obtain ⟨C, hC, hCX, hyC, hP'C⟩ := h₆
      exact models_of_provable_imp (P := ⟨M, y⟩) (h₄ C hC hCX hP'C) hyC
    obtain ⟨C, hC, hBC⟩ := h B hB hBX
    have hCΓ : C ∈ Γ := Finset.mem_filter.mpr ⟨hC, C_trans hAB (K_left hBC)⟩
    exact hP'B <| models_of_provable_imp (K_right hBC) <| forces_finset_conj.mp hP' C hCΓ
  · rintro ⟨P, -, hA, hP⟩
    exact subsimulatedBy_iff.mp hP _ h₁ h₂ <| models_of_provable_imp h₃ hA

end FFL.Propositional.Kripke.PointedModel

end
