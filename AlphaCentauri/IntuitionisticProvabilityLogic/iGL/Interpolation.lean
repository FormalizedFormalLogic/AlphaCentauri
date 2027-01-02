module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Basic

/-!
# Interpolation of `𝐢𝐆𝐋`

Maehara's method on the cut-free multi-succedent sequent calculus of `𝐢𝐆𝐋`.

- [vdGI21]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Formula Kripke Kripke.Model Kripke.Model.World

universe u

namespace Gentzen.iGL

variable {α : Type u} [DecidableEq α] {Γ Γ₁ Γ₂ Δ₁ Δ₂ : FormulaFinset α} {A B C D K : Formula α}
  {S : Sequent α}

/-- `C` is an interpolant of `Γ₁ ∪ Γ₂ ⟹ Δ₁ ∪ Δ₂` along the split into `Γ₁ ⟹ Δ₁` and `Γ₂ ⟹ Δ₂`,
relative to a formula `K` that the formulas of `Δ₁` are assumed to imply. Without `K`, that is, with
`Γ₁ ⟹ insert C Δ₁` and `insert C Γ₂ ⟹ Δ₂`, the sequent `{#a} ⟹ {#a}` has no interpolant along the
split into `∅ ⟹ {#a}` and `{#a} ⟹ ∅`. -/
structure IsInterpolant (Γ₁ Γ₂ Δ₁ Δ₂ : FormulaFinset α) (K C : Formula α) : Prop where
  left : 𝒢𝐢𝐆𝐋 ⊢ Γ₁ ∪ Δ₁.image (· 🡒 K) ⟹ {C}
  right : 𝒢𝐢𝐆𝐋 ⊢ insert C Γ₂ ⟹ insert K Δ₂
  atoms : C.atoms ⊆ K.atoms ∪ (Γ₁ ∪ Δ₁).atoms ∩ (Γ₂ ∪ Δ₂).atoms

open Derivable

namespace IsInterpolant

lemma of_forces
    (left : ∀ {κ : Type u} (M : Model κ α) [M.IsFiniteGL] (x : M.World),
      (∀ B ∈ Γ₁, x ⊩ B) → (∀ B ∈ Δ₁, x ⊩ B 🡒 K) → x ⊩ C)
    (right : ∀ {κ : Type u} (M : Model κ α) [M.IsFiniteGL] (x : M.World),
      x ⊩ C → (∀ B ∈ Γ₂, x ⊩ B) → x ⊩ K ∨ ∃ B ∈ Δ₂, x ⊩ B)
    (atoms : C.atoms ⊆ K.atoms ∪ (Γ₁ ∪ Δ₁).atoms ∩ (Γ₂ ∪ Δ₂).atoms) :
    IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ K C where
  left := complete fun M _ ↦ validateSequent_singleton_iff.mpr fun x hx ↦
    left M x (by grind) (by grind)
  right := complete fun M _ x hx ↦ by simpa using right M x (by grind) (by grind)
  atoms := atoms

lemma left_of_empty (hC : IsInterpolant Γ₁ Γ₂ ∅ Δ₂ K C) : 𝒢𝐢𝐆𝐋 ⊢ Γ₁ ⟹ {C} := by
  simpa using hC.left

variable {κ : Type*} {M : Model κ α} [M.IsGL] {x : M.World}

lemma forces_left (hC : IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ K C) (h₁ : ∀ B ∈ Γ₁, x ⊩ B)
    (h₂ : ∀ B ∈ Δ₁, x ⊩ B 🡒 K) : x ⊩ C :=
  validateSequent_singleton_iff.mp (sound M hC.left) x (by grind)

lemma forces_right (hC : IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ K C) (h₁ : x ⊩ C) (h₂ : ∀ B ∈ Γ₂, x ⊩ B) :
    x ⊩ K ∨ ∃ B ∈ Δ₂, x ⊩ B := by
  simpa using sound M hC.right x (by grind)

lemma right_of_bot (hC : IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ ⊥ C) : 𝒢𝐢𝐆𝐋 ⊢ insert C Γ₂ ⟹ Δ₂ :=
  complete fun M _ x hx ↦ (hC.forces_right (by grind) (by grind)).resolve_left id

lemma of_mem_right (h₁ : 𝒢𝐢𝐆𝐋 ⊢ Γ₁ ⟹ {C}) (h₂ : 𝒢𝐢𝐆𝐋 ⊢ insert C Γ₂ ⟹ {A}) (hA : A ∈ Δ₂)
    (atoms : C.atoms ⊆ (Γ₁ ∪ Δ₁).atoms ∩ (Γ₂ ∪ Δ₂).atoms) : IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ K C where
  left := wkL h₁
  right := wkR h₂
  atoms := by grind

lemma of_mem_left (h₁ : 𝒢𝐢𝐆𝐋 ⊢ Γ₂ ⟹ {C}) (h₂ : 𝒢𝐢𝐆𝐋 ⊢ insert C Γ₁ ⟹ {A}) (hA : A ∈ Δ₁)
    (atoms : C.atoms ⊆ (Γ₁ ∪ Δ₁).atoms ∩ (Γ₂ ∪ Δ₂).atoms) :
    IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ K (C 🡒 K) where
  left := by
    have h₃ : 𝒢𝐢𝐆𝐋 ⊢ insert (A 🡒 K) (insert C Γ₁) ⟹ {K} := impL (wkR h₂) (union K)
    exact impR (wkL h₃)
  right := impL (wkR h₁) (union K)
  atoms := by grind

lemma of_or (hC : IsInterpolant Γ₁ Γ₂ (insert A Δ₁) Δ₂ (D ⋎ K) C)
    (h₁ : 𝒢𝐢𝐆𝐋 ⊢ insert A (Γ₁ ∪ Δ₁.image (· 🡒 K)) ⟹ {D})
    (h₂ : 𝒢𝐢𝐆𝐋 ⊢ insert D Γ₂ ⟹ insert K Δ₂)
    (atoms : C.atoms ⊆ K.atoms ∪ (Γ₁ ∪ Δ₁).atoms ∩ (Γ₂ ∪ Δ₂).atoms) :
    IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ K C := by
  apply of_forces _ _ atoms
  · intro κ M _ x hx hK
    apply hC.forces_left hx
    intro B hB y Rxy hy
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact .inl <| validateSequent_singleton_iff.mp (sound M h₁) y (by grind)
    · exact .inr <| hK B hB y Rxy hy
  · intro κ M _ x h hx
    rcases hC.forces_right h hx with (h | h) | h
    · simpa using sound M h₂ x (by grind)
    · exact .inl h
    · exact .inr h

end IsInterpolant

open IsInterpolant

private lemma exists_interpolant_boxGL
    (ih : ∀ {Γ₁ Γ₂ Δ₁ Δ₂ : FormulaFinset α} (K), insert (□A) (Γ ∪ Γ.box) ⊆ Γ₁ ∪ Γ₂ →
      {A} ⊆ Δ₁ ∪ Δ₂ → ∃ C, IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ K C) (hΓ : Γ.box ⊆ Γ₁ ∪ Γ₂) :
    ∃ C, 𝒢𝐢𝐆𝐋 ⊢ Γ₁ ⟹ {□C} ∧ 𝒢𝐢𝐆𝐋 ⊢ insert (□C) Γ₂ ⟹ {□A} ∧
      C.atoms ⊆ Γ₁.atoms ∩ (A.atoms ∪ Γ₂.atoms) := by
  have h₁ : ∀ B ∈ Γ, □B ∈ Γ₁ ∪ Γ₂ := fun B hB ↦ hΓ <| Finset.mem_image_of_mem _ hB
  have h₂ : insert (□A) (Γ ∪ Γ.box) ⊆
      (Γ₁.prebox ∪ Γ₁.prebox.box) ∪ insert (□A) (Γ₂.prebox ∪ Γ₂.prebox.box) := by
    intro B
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    grind
  obtain ⟨C, hC⟩ := ih (Δ₁ := ∅) (Δ₂ := {A}) ⊥ h₂ (by simp)
  have h₃ : 𝒢𝐢𝐆𝐋 ⊢ Γ₁.prebox.box ⟹ {□C} := boxGL (by simp) (wkL hC.left_of_empty)
  have h₄ : 𝒢𝐢𝐆𝐋 ⊢ (insert C Γ₂.prebox).box ⟹ {□A} :=
    boxGL (by simp) (wkL hC.right_of_bot)
  rw [FormulaFinset.box_insert] at h₄
  have h₅ := hC.atoms
  have h₆ := FormulaFinset.atoms_prebox (Γ := Γ₁)
  have h₇ := FormulaFinset.atoms_prebox (Γ := Γ₂)
  exact ⟨C, wkL h₃ FormulaFinset.box_prebox_subset,
    wkL h₄ <| Finset.insert_subset_insert _ FormulaFinset.box_prebox_subset, by grind⟩

private lemma exists_interpolant_box
    (ih : ∀ {Γ₁ Γ₂ Δ₁ Δ₂ : FormulaFinset α} (K), insert (□A) (Γ ∪ Γ.box) ⊆ Γ₁ ∪ Γ₂ →
      {A} ⊆ Δ₁ ∪ Δ₂ → ∃ C, IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ K C) (K : Formula α)
    (hΓ : Γ.box ⊆ Γ₁ ∪ Γ₂) (hΔ : {□A} ⊆ Δ₁ ∪ Δ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ K C := by
  have h₁ : □A ∈ Δ₁ ∨ □A ∈ Δ₂ := by grind
  rcases h₁ with h₁ | h₁ <;>
    have h₂ := FormulaFinset.atoms_subset_of_mem h₁
  · obtain ⟨C, hC₁, hC₂, hC₃⟩ := exists_interpolant_boxGL ih (Γ₁ := Γ₂) (Γ₂ := Γ₁) (by grind)
    exact ⟨□C 🡒 K, of_mem_left hC₁ hC₂ h₁ (by grind)⟩
  · obtain ⟨C, hC₁, hC₂, hC₃⟩ := exists_interpolant_boxGL ih hΓ
    exact ⟨□C, of_mem_right hC₁ hC₂ h₁ (by grind)⟩

/-- Every split of a derivable sequent has an interpolant relative to every formula. -/
theorem exists_interpolant (h : 𝒢𝐢𝐆𝐋 ⊢ S) (K : Formula α) (hΓ : S.ant ⊆ Γ₁ ∪ Γ₂)
    (hΔ : S.suc ⊆ Δ₁ ∪ Δ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ Δ₁ Δ₂ K C := by
  induction (h : Derivable _ S) generalizing Γ₁ Γ₂ Δ₁ Δ₂ K with
  | axm A =>
    have h₁ : A ∈ Γ₁ ∨ A ∈ Γ₂ := by grind
    have h₂ : A ∈ Δ₁ ∨ A ∈ Δ₂ := by grind
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      have h₃ := FormulaFinset.atoms_subset_of_mem h₁ <;>
      have h₄ := FormulaFinset.atoms_subset_of_mem h₂
    · exact ⟨K, of_forces (by grind) (by grind) (by grind)⟩
    · exact ⟨A, of_forces (by grind) (by grind) (by grind)⟩
    · exact ⟨A 🡒 K, of_forces (by grind) (by grind) (by grind)⟩
    · exact ⟨⊤, of_forces (by grind) (by grind) (by grind)⟩
  | botL =>
    have h₁ : ⊥ ∈ Γ₁ ∨ ⊥ ∈ Γ₂ := by grind
    rcases h₁ with h₁ | h₁
    · exact ⟨⊥, of_forces (by grind) (by grind) (by grind)⟩
    · exact ⟨⊤, of_forces (by grind) (by grind) (by grind)⟩
  | wkL _ h ih => exact ih K (h.trans hΓ) hΔ
  | wkR _ h ih => exact ih K hΓ (h.trans hΔ)
  | @andL Γ Δ A B _ ih =>
    rcases Finset.mem_union.mp (hΓ <| Finset.mem_insert_self _ _) with h₁ | h₁ <;>
      have h₂ := FormulaFinset.atoms_subset_of_mem h₁
    · obtain ⟨C, hC⟩ := ih (Γ₁ := insert A (insert B Γ₁)) (Γ₂ := Γ₂) K (by grind) hΔ
      have h₃ := hC.atoms
      exact ⟨C, of_forces (fun M _ x hx hK ↦ hC.forces_left (by grind) (by grind))
        (fun M _ x h hx ↦ hC.forces_right h (by grind)) (by grind)⟩
    · obtain ⟨C, hC⟩ := ih (Γ₁ := Γ₁) (Γ₂ := insert A (insert B Γ₂)) K (by grind) hΔ
      have h₃ := hC.atoms
      exact ⟨C, of_forces (fun M _ x hx hK ↦ hC.forces_left (by grind) (by grind))
        (fun M _ x h hx ↦ hC.forces_right h (by grind)) (by grind)⟩
  | @andR Γ Δ A B _ _ ih₁ ih₂ =>
    rcases Finset.mem_union.mp (hΔ <| Finset.mem_insert_self _ _) with h₁ | h₁ <;>
      have h₂ := FormulaFinset.atoms_subset_of_mem h₁
    · obtain ⟨D, hD⟩ := ih₂ (Δ₁ := insert B Δ₁) (Δ₂ := Δ₂) K hΓ (by grind)
      obtain ⟨C, hC⟩ := ih₁ (Δ₁ := insert A Δ₁) (Δ₂ := Δ₂) (D ⋎ K) hΓ (by grind)
      have h₃ := hC.atoms
      have h₄ := hD.atoms
      have h₅ : 𝒢𝐢𝐆𝐋 ⊢ {A, A ⋏ B 🡒 K} ⟹ {B 🡒 K} := by
        have h₆ : 𝒢𝐢𝐆𝐋 ⊢ insert (A ⋏ B 🡒 K) {A, B} ⟹ {K} :=
          impL (andR (union A) (union B)) (union K)
        exact impR (wkL h₆)
      have h₆ : 𝒢𝐢𝐆𝐋 ⊢ insert A (Γ₁ ∪ Δ₁.image (· 🡒 K)) ⟹ {D} := by
        have h₇ := cut (Δ₁ := ∅) (Γ₂ := Γ₁ ∪ Δ₁.image (· 🡒 K)) h₅ (wkL hD.left)
        exact wk h₇ (by grind) (by simp)
      exact ⟨C, hC.of_or h₆ hD.right (by grind)⟩
    · obtain ⟨C, hC⟩ := ih₁ (Δ₁ := Δ₁) (Δ₂ := insert A Δ₂) K hΓ (by grind)
      obtain ⟨D, hD⟩ := ih₂ (Δ₁ := Δ₁) (Δ₂ := insert B Δ₂) K hΓ (by grind)
      have h₃ := hC.atoms
      have h₄ := hD.atoms
      exact ⟨C ⋏ D, of_forces
        (fun M _ x hx hK ↦ ⟨hC.forces_left hx hK, hD.forces_left hx hK⟩)
        (fun M _ x h hx ↦ by grind [hC.forces_right h.1 hx, hD.forces_right h.2 hx]) (by grind)⟩
  | @orL Γ Δ A B _ _ ih₁ ih₂ =>
    rcases Finset.mem_union.mp (hΓ <| Finset.mem_insert_self _ _) with h₁ | h₁ <;>
      have h₂ := FormulaFinset.atoms_subset_of_mem h₁
    · obtain ⟨C, hC⟩ := ih₁ (Γ₁ := insert A Γ₁) (Γ₂ := Γ₂) K (by grind) hΔ
      obtain ⟨D, hD⟩ := ih₂ (Γ₁ := insert B Γ₁) (Γ₂ := Γ₂) K (by grind) hΔ
      have h₃ := hC.atoms
      have h₄ := hD.atoms
      exact ⟨C ⋎ D, of_forces
        (fun M _ x hx hK ↦ (hx _ h₁).imp
          (fun h ↦ hC.forces_left (by grind) hK) (fun h ↦ hD.forces_left (by grind) hK))
        (fun M _ x h hx ↦ h.elim (hC.forces_right · hx) (hD.forces_right · hx)) (by grind)⟩
    · obtain ⟨C, hC⟩ := ih₁ (Γ₁ := Γ₁) (Γ₂ := insert A Γ₂) K (by grind) hΔ
      obtain ⟨D, hD⟩ := ih₂ (Γ₁ := Γ₁) (Γ₂ := insert B Γ₂) K (by grind) hΔ
      have h₃ := hC.atoms
      have h₄ := hD.atoms
      exact ⟨C ⋏ D, of_forces
        (fun M _ x hx hK ↦ ⟨hC.forces_left hx hK, hD.forces_left hx hK⟩)
        (fun M _ x h hx ↦ (hx _ h₁).elim
          (fun _ ↦ hC.forces_right h.1 (by grind)) (fun _ ↦ hD.forces_right h.2 (by grind)))
        (by grind)⟩
  | @orR Γ Δ A B _ ih =>
    rcases Finset.mem_union.mp (hΔ <| Finset.mem_insert_self _ _) with h₁ | h₁ <;>
      have h₂ := FormulaFinset.atoms_subset_of_mem h₁
    · obtain ⟨C, hC⟩ := ih (Δ₁ := insert A (insert B Δ₁)) (Δ₂ := Δ₂) K hΓ (by grind)
      have h₃ := hC.atoms
      exact ⟨C, of_forces (fun M _ x hx hK ↦ hC.forces_left hx (by grind))
        (fun M _ x h hx ↦ hC.forces_right h hx) (by grind)⟩
    · obtain ⟨C, hC⟩ := ih (Δ₁ := Δ₁) (Δ₂ := insert A (insert B Δ₂)) K hΓ (by grind)
      have h₃ := hC.atoms
      exact ⟨C, of_forces (fun M _ x hx hK ↦ hC.forces_left hx hK)
        (fun M _ x h hx ↦ by grind [hC.forces_right h hx]) (by grind)⟩
  | @impL Γ Δ A B _ _ ih₁ ih₂ =>
    rcases Finset.mem_union.mp (hΓ <| Finset.mem_insert_self _ _) with h₁ | h₁ <;>
      have h₂ := FormulaFinset.atoms_subset_of_mem h₁
    · obtain ⟨D, hD⟩ := ih₂ (Γ₁ := insert B Γ₁) (Γ₂ := Γ₂) K (by grind) hΔ
      obtain ⟨C, hC⟩ :=
        ih₁ (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ₁ := insert A Δ₁) (Δ₂ := Δ₂) (D ⋎ K) (by grind) (by grind)
      have h₃ := hC.atoms
      have h₄ := hD.atoms
      have h₅ : 𝒢𝐢𝐆𝐋 ⊢ insert (A 🡒 B) (insert A (Γ₁ ∪ Δ₁.image (· 🡒 K))) ⟹ {D} :=
        impL (union A) (wkL hD.left)
      exact ⟨C, hC.of_or (wkL h₅) hD.right (by grind)⟩
    · obtain ⟨C, hC⟩ :=
        ih₁ (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ₁ := Δ₁) (Δ₂ := insert A Δ₂) K (by grind) (by grind)
      obtain ⟨D, hD⟩ := ih₂ (Γ₁ := Γ₁) (Γ₂ := insert B Γ₂) K (by grind) hΔ
      have h₃ := hC.atoms
      have h₄ := hD.atoms
      exact ⟨C ⋏ D, of_forces
        (fun M _ x hx hK ↦ ⟨hC.forces_left hx hK, hD.forces_left hx hK⟩)
        (fun M _ x h hx ↦ by grind [hC.forces_right h.1 hx, hD.forces_right (x := x) h.2])
        (by grind)⟩
  | @impR Γ A B _ ih =>
    have h₁ : A 🡒 B ∈ Δ₁ ∨ A 🡒 B ∈ Δ₂ := by grind
    rcases h₁ with h₁ | h₁ <;>
      have h₂ := FormulaFinset.atoms_subset_of_mem h₁
    · obtain ⟨C, hC⟩ :=
        ih (Γ₁ := Γ₂) (Γ₂ := insert A Γ₁) (Δ₁ := ∅) (Δ₂ := {B}) ⊥ (by grind) (by simp)
      have h₃ := hC.atoms
      exact ⟨C 🡒 K, of_mem_left hC.left_of_empty (impR (wkL hC.right_of_bot)) h₁ (by grind)⟩
    · obtain ⟨C, hC⟩ :=
        ih (Γ₁ := Γ₁) (Γ₂ := insert A Γ₂) (Δ₁ := ∅) (Δ₂ := {B}) ⊥ (by grind) (by simp)
      have h₃ := hC.atoms
      exact ⟨C, of_mem_right hC.left_of_empty (impR (wkL hC.right_of_bot)) h₁ (by grind)⟩
  | boxK _ ih =>
    exact exists_interpolant_box (fun K hΓ ↦ ih K <| Finset.Subset.trans (by grind) hΓ) K hΓ hΔ
  | boxK4 h => simp at h
  | boxGL _ _ ih => exact exists_interpolant_box ih K hΓ hΔ
  | boxSL h => simp at h

end Gentzen.iGL

namespace Logic.iGL

variable {α : Type u} [DecidableEq α] {A B : Formula α}

lemma imp_iff_provable_gentzen : 𝐢𝐆𝐋 ⊢ A 🡒 B ↔ 𝒢𝐢𝐆𝐋 ⊢ {A} ⟹ {B} := by
  simp only [iff_valid_finite, Gentzen.iGL.iff_valid, validateSequent_singleton_iff, models_iff]
  constructor
  · exact fun h _ M _ x hx ↦ h M x x (M.iRel_refl x) <| hx A (by simp)
  · exact fun h _ M _ _ y _ hy ↦ h M y (by simpa)

/-- - [vdGI21] -/
theorem exists_interpolant (h : 𝐢𝐆𝐋 ⊢ A 🡒 B) :
    ∃ C, 𝐢𝐆𝐋 ⊢ A 🡒 C ∧ 𝐢𝐆𝐋 ⊢ C 🡒 B ∧ C.atoms ⊆ A.atoms ∩ B.atoms := by
  obtain ⟨C, hC⟩ := Gentzen.iGL.exists_interpolant (Γ₁ := {A}) (Γ₂ := ∅) (Δ₁ := ∅) (Δ₂ := {B})
    (imp_iff_provable_gentzen.mp h) ⊥ (by simp) (by simp)
  exact ⟨C, imp_iff_provable_gentzen.mpr hC.left_of_empty,
    imp_iff_provable_gentzen.mpr (by simpa using hC.right_of_bot), by simpa using hC.atoms⟩

/-- Craig's interpolation theorem. -/
alias craig_interpolation := exists_interpolant

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic

end
