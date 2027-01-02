module

public import AlphaCentauri.IntuitionisticProvabilityLogic.LayeredGentzen.Kripke
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Unprovable

/-!
# The logic `𝐢𝐆𝐋𝐋𝐞𝐢`

The extension of `𝐢𝐆𝐋` by Leivant's principle `□(A ⋎ B) 🡒 □(A ⋎ □B)`, its Kripke soundness, its
strict inclusion of `𝐢𝐆𝐋`, and the interpretation of the sequent calculus in it.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Kripke Kripke.Model Kripke.Model.World

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A`, `□(□A 🡒 A) 🡒 □A` and
`□(A ⋎ B) 🡒 □(A ⋎ □B)`. -/
abbrev Logic.iGLLei {α : Type*} : Logic α :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {□(A ⋎ B) 🡒 □(A ⋎ □B) | (A) (B)})

notation "𝐢𝐆𝐋𝐋𝐞𝐢" => Logic.iGLLei

/-- The layered sequent calculus of `𝐢𝐆𝐋𝐋𝐞𝐢`. -/
protected abbrev LayeredGentzen.iGLLei {α : Type*} : LayeredGentzen α := {.ruleGL}

@[inherit_doc] notation "ℒ𝒢𝐢𝐆𝐋𝐋𝐞𝐢" => LayeredGentzen.iGLLei

/-! ### The sequent calculus -/

namespace LayeredGentzen.iGLLei

universe u

variable {α : Type u} [DecidableEq α] {Γ Δ : FormulaFinset α}

theorem sound {κ : Type*} (M : Model κ α) [M.IsGL] [M.IsGathering]
    (h : ℒ𝒢𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ ⟹[0] Δ) : M ⊧ (Γ ⟹ Δ) :=
  LayeredGentzen.sound M (by simp) (fun _ ↦ inferInstance) h

theorem complete
    (h : ∀ {κ : Type u} (M : Model κ α), [M.IsFiniteGL] → [M.IsGathering] → M ⊧ (Γ ⟹ Δ)) :
    ℒ𝒢𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ ⟹[0] Δ := by
  apply LayeredGentzen.complete
  intro _ _ M _ _ hGL
  have := hGL (by simp)
  have := IsGL.isFiniteGL (M := M)
  exact h M

lemma iff_valid : ℒ𝒢𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ ⟹[0] Δ ↔
    ∀ {κ : Type u} (M : Model κ α), [M.IsFiniteGL] → [M.IsGathering] → M ⊧ (Γ ⟹ Δ) :=
  ⟨fun h _ M _ _ ↦ sound M h, complete⟩

end LayeredGentzen.iGLLei

namespace Logic.iGLLei

open normalOf

variable {α : Type*} {A B : Formula α}

@[simp, grind .] lemma axiom4 : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .] lemma axiomL : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □(□A 🡒 A) 🡒 □A := axm (by simp)

@[simp, grind .] lemma axiomLei : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □(A ⋎ B) 🡒 □(A ⋎ □B) := axm (by simp)

lemma of_iGL (h : 𝐢𝐆𝐋 ⊢ A) : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ A := of_subset Set.subset_union_left h

/-! ### Kripke soundness -/

section

variable {κ : Type*} {M : Model κ α}

lemma forces_axiomLei [M.IsGathering] {x : M.World} : x ⊩ □(A ⋎ B) 🡒 □(A ⋎ □B) :=
  fun _ _ h y Rxy ↦ (h y Rxy).imp_right fun hB _ Ryz ↦ hB.mono (IsGathering.gathering Rxy Ryz)

theorem sound (M : Model κ α) [M.IsGL] [M.IsGathering] (h : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ A) : M ⊧ A := by
  apply normalOf.sound _ h
  rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨B, C, rfl⟩) x
  · exact fun y _ h z Ryz w Rzw ↦ h w (IsTrans.trans _ _ _ Ryz Rzw)
  · exact iGL.forces_axiomL
  · exact forces_axiomLei

end

/-! ### From the sequent calculus -/

section

universe u

variable {α : Type u} [DecidableEq α] {A C D E : Formula α} {Γ Γ' Δ Δ' : FormulaFinset α}
  {ℓ : Fin 2}

omit [DecidableEq α] in
private lemma of_forces
    (h : ∀ {κ : Type u} (M : Model κ α), [M.IsGL] → ∀ x : M.World, x ⊩ A) :
    𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ A :=
  of_iGL <| iGL.iff_valid.mpr fun M _ x ↦ h M x

omit [DecidableEq α] in
private lemma box_or_mono (h : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ C 🡒 D) : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □(E ⋎ C) 🡒 □(E ⋎ D) :=
  box_mono <| left_A_intro or₁ (C_trans h or₂)

omit [DecidableEq α] in
private lemma aux_of_provable (h : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ.conj 🡒 Δ.disj) :
    (ℓ = 0 → 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ.conj 🡒 Δ.disj) ∧
      (ℓ = 1 → ∀ E, 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □(E ⋎ Γ.conj) 🡒 □(E ⋎ Δ.disj)) :=
  ⟨fun _ ↦ h, fun _ _ ↦ box_or_mono h⟩

omit [DecidableEq α] in
private lemma aux_mono (hΓ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ'.conj 🡒 Γ.conj) (hΔ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Δ.disj 🡒 Δ'.disj)
    (h : (ℓ = 0 → 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ.conj 🡒 Δ.disj) ∧
      (ℓ = 1 → ∀ E, 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □(E ⋎ Γ.conj) 🡒 □(E ⋎ Δ.disj))) :
    (ℓ = 0 → 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ'.conj 🡒 Δ'.disj) ∧
      (ℓ = 1 → ∀ E, 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □(E ⋎ Γ'.conj) 🡒 □(E ⋎ Δ'.disj)) :=
  ⟨fun hℓ ↦ C_trans hΓ <| C_trans (h.1 hℓ) hΔ,
    fun hℓ E ↦ C_trans (box_or_mono hΓ) <| C_trans (h.2 hℓ E) (box_or_mono hΔ)⟩

private lemma aux_of_gentzen {S : LayeredSequent 2 α} (h : ℒ𝒢𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ S) :
    (S.level = 0 → 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ S.ant.conj 🡒 S.suc.disj) ∧
      (S.level = 1 → ∀ E, 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □(E ⋎ S.ant.conj) 🡒 □(E ⋎ S.suc.disj)) := by
  induction (h : LayeredGentzen.Derivable _ S) with
  | axm => exact aux_of_provable (by simp)
  | botL => exact aux_of_provable (by simp)
  | wkL _ hΓ ih => exact aux_mono (CFConjFConj_of_subset hΓ) C_id ih
  | wkR _ hΔ ih => exact aux_mono C_id (CFDisjFDisj_of_subset hΔ) ih
  | @andL _ Γ Δ A B _ ih =>
    have h : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ (insert (A ⋏ B) Γ).conj 🡒 (insert A (insert B Γ)).conj := by
      simpa using conj_imp_disj_andL (A := A) (B := B) (Γ := Γ)
        (Δ := {(insert A (insert B Γ)).conj}) (by simp)
    exact aux_mono h C_id ih
  | @andR ℓ Γ Δ A B _ _ ih₁ ih₂ =>
    obtain rfl | rfl : ℓ = 0 ∨ ℓ = 1 := by omega
    · exact ⟨fun _ ↦ conj_imp_disj_andR (ih₁.1 rfl) (ih₂.1 rfl), by simp⟩
    · constructor
      · simp
      · intro _ E
        have h : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ (E ⋎ (insert A Δ).disj) ⋏ (E ⋎ (insert B Δ).disj) 🡒
            E ⋎ (insert (A ⋏ B) Δ).disj :=
          of_forces fun M _ x y _ h ↦ by
            simp only [forces_and, forces_or, forces_disj, Finset.exists_mem_insert] at h ⊢
            grind
        exact C_trans (CK_of_C_of_C (ih₁.2 rfl E) (ih₂.2 rfl E)) <| C_trans box_and (box_mono h)
  | @orL ℓ Γ Δ A B _ _ ih₁ ih₂ =>
    obtain rfl | rfl : ℓ = 0 ∨ ℓ = 1 := by omega
    · exact ⟨fun _ ↦ conj_imp_disj_orL (ih₁.1 rfl) (ih₂.1 rfl), by simp⟩
    · constructor
      · simp
      · intro _ E
        have h₁ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ E ⋎ (insert (A ⋎ B) Γ).conj 🡒
            (E ⋎ (insert B Γ).conj) ⋎ (insert A Γ).conj :=
          of_forces fun M _ x y _ h ↦ by
            simp only [forces_or, forces_conj, Finset.forall_mem_insert] at h ⊢
            grind
        have h₂ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ (E ⋎ (insert B Γ).conj) ⋎ Δ.disj 🡒
            (E ⋎ Δ.disj) ⋎ (insert B Γ).conj :=
          of_forces fun M _ x y _ h ↦ by
            simp only [forces_or] at h ⊢
            grind
        have h₃ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ (E ⋎ Δ.disj) ⋎ Δ.disj 🡒 E ⋎ Δ.disj := left_A_intro C_id or₂
        exact C_trans (box_mono h₁) <| C_trans (ih₁.2 rfl _) <| C_trans (box_mono h₂) <|
          C_trans (ih₂.2 rfl _) (box_mono h₃)
  | @orR _ Γ Δ A B _ ih =>
    have h : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ (insert A (insert B Δ)).disj 🡒 (insert (A ⋎ B) Δ).disj := by
      simpa using conj_imp_disj_orR (A := A) (B := B) (Δ := Δ)
        (Γ := {(insert A (insert B Δ)).disj}) (by simp)
    exact aux_mono C_id h ih
  | @impL ℓ Γ Δ A B _ _ ih₁ ih₂ =>
    obtain rfl | rfl : ℓ = 0 ∨ ℓ = 1 := by omega
    · exact ⟨fun _ ↦ conj_imp_disj_impL (ih₁.1 rfl) (ih₂.1 rfl), by simp⟩
    · constructor
      · simp
      · intro _ E
        have h₁ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ (insert (A 🡒 B) Γ).conj 🡒 Γ.conj :=
          CFConjFConj_of_subset <| Finset.subset_insert _ _
        have h₂ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ (E ⋎ (insert (A 🡒 B) Γ).conj) ⋏ (E ⋎ (insert A Δ).disj) 🡒
            (E ⋎ Δ.disj) ⋎ (insert B Γ).conj :=
          of_forces fun M _ x y _ h ↦ by
            simp only [forces_and, forces_or, forces_conj, forces_disj, Finset.forall_mem_insert,
              Finset.exists_mem_insert] at h ⊢
            obtain ⟨hE | ⟨hAB, hΓ⟩, hE' | hA | hΔ⟩ := h
            · exact .inl <| .inl hE
            · exact .inl <| .inl hE
            · exact .inl <| .inl hE
            · exact .inl <| .inl hE'
            · exact .inr ⟨hAB y (M.iRel_refl y) hA, hΓ⟩
            · exact .inl <| .inr hΔ
        have h₃ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ (E ⋎ Δ.disj) ⋎ Δ.disj 🡒 E ⋎ Δ.disj := left_A_intro C_id or₂
        exact C_trans (CK_of_C_of_C C_id <| C_trans (box_or_mono h₁) (ih₁.2 rfl E)) <|
          C_trans box_and <| C_trans (box_mono h₂) <| C_trans (ih₂.2 rfl _) (box_mono h₃)
  | impR _ ih =>
    apply aux_of_provable
    simpa using conj_imp_disj_impR (by simpa using ih.1 rfl)
  | @boxK _ Γ A _ ih =>
    apply aux_of_provable
    rw [Finset.disj_singleton]
    have h := ih.2 rfl A
    rw [Finset.disj_singleton] at h
    exact C_trans (C_trans box_conj <| box_mono or₂) <| C_trans h <|
      box_mono <| left_A_intro C_id C_id
  | boxK4 h => simp at h
  | @boxGL _ Γ A _ _ ih =>
    apply aux_of_provable
    rw [Finset.disj_singleton]
    let F := A ⋎ (insert (□A) (Γ ∪ Γ.box)).conj
    have h₁ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □F 🡒 □A := by
      have := ih.2 rfl A
      rw [Finset.disj_singleton] at this
      exact C_trans this <| box_mono <| left_A_intro C_id C_id
    have h₂ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ.box.conj 🡒 □(□A 🡒 F) :=
      of_forces fun M _ x x' _ hΓ y Rxy z Ryz hA ↦ by
        simp only [forces_conj, Finset.forall_mem_image] at hΓ
        right
        apply forces_conj.mpr
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        rintro C (rfl | hC | ⟨C, hC, rfl⟩)
        · exact hA
        · exact (hΓ hC y Rxy).mono Ryz
        · exact fun w Rzw ↦ hΓ hC w <| IsTrans.trans _ _ _ Rxy <| M.mRel_of_iRel_mRel Ryz Rzw
    have h₃ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □(□F 🡒 □A) 🡒 □(□A 🡒 F) 🡒 □(□F 🡒 F) :=
      of_forces fun M _ x x' _ h x'' R h' y Rxy z Ryz hF ↦
        h' y Rxy z Ryz <| h y (M.mRel_of_iRel_mRel R Rxy) z Ryz hF
    exact C_trans (C_trans h₂ <| h₃ ⨀ nec h₁) <| C_trans axiomL h₁
  | @gather Γ Δ B hB _ ih =>
    constructor
    · simp
    · intro _ E
      have h₁ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ.conj 🡒 B := left_Fconj_intro hB
      have h₂ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □(E ⋎ Γ.conj) 🡒 □(E ⋎ □B) := C_trans axiomLei <| box_or_mono <| box_mono h₁
      have h₃ : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ (E ⋎ Γ.conj) ⋏ (E ⋎ □B) 🡒 E ⋎ (insert (□B) Γ).conj :=
        of_forces fun M _ x y _ h ↦ by
          simp only [forces_and, forces_or, forces_conj, Finset.forall_mem_insert] at h ⊢
          grind
      exact C_trans (CK_of_C_of_C C_id h₂) <| C_trans box_and <| C_trans (box_mono h₃) (ih.2 rfl E)

/-- A derivable sequent of level `0` is provable as an implication. -/
lemma of_gentzen (h : ℒ𝒢𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ ⟹[0] Δ) : 𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ.conj 🡒 Δ.disj :=
  (aux_of_gentzen h).1 rfl

lemma of_gentzen_gathered (h : ℒ𝒢𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ Γ ⟹[1] Δ) (E : Formula α) :
    𝐢𝐆𝐋𝐋𝐞𝐢 ⊢ □(E ⋎ Γ.conj) 🡒 □(E ⋎ Δ.disj) :=
  (aux_of_gentzen h).2 rfl E

end

end Logic.iGLLei

theorem Logic.iGL.ssubset_iGLLei {α : Type*} [Nontrivial α] : 𝐢𝐆𝐋 ⊂ (𝐢𝐆𝐋𝐋𝐞𝐢 : Logic α) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact Set.ssubset_iff_of_subset (fun _ ↦ iGLLei.of_iGL) |>.mpr
    ⟨_, iGLLei.axiomLei (A := #a) (B := #b), unprovable_leivant hab⟩

end FFL.IntuitionisticProvabilityLogic

end
