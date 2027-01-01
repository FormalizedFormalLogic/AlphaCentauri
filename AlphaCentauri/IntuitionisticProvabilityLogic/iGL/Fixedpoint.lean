module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Interpolation

/-!
# The fixed-point theorem of `𝐢𝐆𝐋`

A formula in which an atom occurs only inside boxes has a fixed point for this atom in `𝐢𝐆𝐋`, and
finitely many formulas have simultaneous fixed points for finitely many such atoms.

- [IdJZ05]
- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

/-- Substitutions that differ only at `p`, and map it to fixed points of `A` above `x`, agree on `A`
at `x`. -/
lemma Kripke.Model.forces_subst_iff_of_fixpoint {κ α β : Type*} {M : Model κ α} [M.IsGL]
    {x : M.World} {A : Formula β} {p : β} {s t : Substitution β α} (hA : A.ModalizedIn p)
    (hst : ∀ b ≠ p, s b = t b) (hs : x ⊩ □(s p 🡘 A⟦s⟧)) (ht : x ⊩ □(t p 🡘 A⟦t⟧)) :
    x ⊩ A⟦s⟧ ↔ x ⊩ A⟦t⟧ := by
  have h₁ : ∀ {y : M.World}, (∀ z, y ⊏ z → z ⊩ s p 🡘 t p) → (y ⊩ A⟦s⟧ ↔ y ⊩ A⟦t⟧) := by
    intro y hy
    apply forces_subst_congr
    · intro b
      by_cases hb : b = p
      · exact .inl <| hb ▸ hA
      · exact .inr <| by grind
    · intro b z Ryz
      by_cases hb : b = p
      · exact hb ▸ hy z Ryz
      · grind
  apply h₁
  intro y
  induction y using (IsConverseWellFounded.cwf (rel := M.MRel)).induction with
  | _ y ih =>
    intro Rxy
    apply forces_iff.mpr
    intro z Ryz
    have h₂ : z ⊩ A⟦s⟧ ↔ z ⊩ A⟦t⟧ := h₁ fun w Rzw ↦
      have Ryw := M.mRel_of_iRel_mRel Ryz Rzw
      ih w Ryw <| IsTrans.trans _ _ _ Rxy Ryw
    grind

namespace Logic.iGL

universe u

variable {α : Type u} [DecidableEq α]

/-- Fixed-point theorem of `𝐢𝐆𝐋`: a formula in which `p` occurs only inside boxes has a fixed
point for `p`.

- [IdJZ05]
-/
theorem exists_fixpoint {A : Formula α} {p : α} (hA : A.ModalizedIn p) :
    ∃ D : Formula α, D.atoms ⊆ A.atoms.erase p ∧ 𝐢𝐆𝐋 ⊢ D 🡘 A⟦Function.update atom p D⟧ := by
  let s : Bool → Substitution α (α ⊕ Bool) :=
    fun i ↦ Function.update (fun a ↦ #(.inl a)) p #(.inr i)
  have h₁ : ∀ i, insert (.inr i) (A⟦s i⟧).atoms ⊆
      insert (.inr i) ((A.atoms.erase p).image .inl) := by
    intro i c
    simp only [atoms_subst, Finset.mem_insert, Finset.mem_biUnion]
    rintro (hc | ⟨a, ha, hc⟩)
    · exact .inl hc
    · by_cases h : a = p <;> simp_all [s]
  have h₂ : 𝐢𝐆𝐋 ⊢ A⟦s true⟧ ⋏ □(#(.inr true) 🡘 A⟦s true⟧) 🡒
      □(#(.inr false) 🡘 A⟦s false⟧) 🡒 A⟦s false⟧ := by
    apply iff_valid_finite.mpr
    intro κ M _ x y _ h z Ryz h₃
    have h₄ := h.mono Ryz
    exact (forces_subst_iff_of_fixpoint hA (by simp_all [s]) (by simpa [s] using h₄.2)
      (by simpa [s] using h₃)).mp h₄.1
  obtain ⟨C, h₃, h₄, hC⟩ := exists_interpolant h₂
  replace hC : C.atoms ⊆ (A.atoms.erase p).image .inl := by
    have h₅ : C.atoms ⊆ insert (.inr true) (A⟦s true⟧).atoms ∧
        C.atoms ⊆ insert (.inr false) (A⟦s false⟧).atoms := by
      simpa [-atoms_subst] using hC
    intro c hc
    have h₆ := h₁ true <| h₅.1 hc
    have h₇ := h₁ false <| h₅.2 hc
    rcases c with a | _ | _ <;> simp_all
  let D : Formula α := C⟦Sum.elim atom fun _ ↦ ⊥⟧
  let σ : Substitution (α ⊕ Bool) α := Sum.elim atom fun _ ↦ D
  have h₅ : C⟦σ⟧ = D := by
    apply subst_congr
    intro c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp <| hC hc
    rfl
  have h₆ : ∀ i, A⟦s i⟧⟦σ⟧ = A⟦Function.update atom p D⟧ := by
    intro i
    rw [subst_subst]
    congr 1
    funext a
    by_cases h : a = p <;> simp [s, σ, h]
  replace h₃ := subst h₃ σ
  replace h₄ := subst h₄ σ
  simp only [subst_imp, subst_and, subst_box, subst_iff, subst_atom, h₅, h₆] at h₃ h₄
  use D
  constructor
  · intro a ha
    rw [atoms_subst_sumElim_bot] at ha
    simpa using hC <| Finset.mem_toLeft.mp ha
  · have h₇ : 𝐢𝐆𝐋 ⊢ □(D 🡘 A⟦Function.update atom p D⟧) 🡒 (D 🡘 A⟦Function.update atom p D⟧) :=
      CK_of_C_of_C (C_swap h₄) <| C_swap <| CK_iff_CC.mp h₃
    exact h₇ ⨀ (axiomL ⨀ normalOf.nec h₇)

/-- Simultaneous fixed-point theorem of `𝐢𝐆𝐋`: finitely many formulas in which the designated atoms,
which form a separate sort, occur only inside boxes have simultaneous fixed points for them.

- [Moj22]
-/
theorem exists_simultaneous_fixpoint {ι : Type*} [DecidableEq ι] [Finite ι]
    {E : ι → Formula (α ⊕ ι)} (hE : ∀ i j, (E i).ModalizedIn (.inr j)) :
    ∃ D : ι → Formula α, (∀ i, ∀ a ∈ (D i).atoms, ∃ j, .inl a ∈ (E j).atoms) ∧
      ∀ i, 𝐢𝐆𝐋 ⊢ D i 🡘 (E i)⟦Sum.elim atom D⟧ := by
  have h₁ (s : Finset ι) : ∃ t : ι → Formula (α ⊕ ι), (∀ i ∉ s, t i = #(.inr i)) ∧
      (∀ i, ∀ a, .inl a ∈ (t i).atoms → ∃ j, .inl a ∈ (E j).atoms) ∧
        ∀ i ∈ s, 𝐢𝐆𝐋 ⊢ t i 🡘 (E i)⟦Sum.elim (fun a ↦ #(.inl a)) t⟧ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i ↦ #(.inr i), by simp⟩
    | insert k s hk ih =>
      obtain ⟨t, h₁, h₂, h₃⟩ := ih
      obtain ⟨D, hD, h₄⟩ := exists_fixpoint (A := (E k)⟦Sum.elim (fun a ↦ #(.inl a)) t⟧)
        (p := .inr k) <| modalizedIn_subst.mpr <| Sum.rec (by simp) fun j ↦ .inl <| hE k j
      let u := Function.update atom (.inr k) D
      have h₅ : (t k)⟦u⟧ = D := by simp [h₁ k hk, u]
      have h₆ (i) : (E i)⟦Sum.elim (fun a ↦ #(.inl a)) t⟧⟦u⟧ =
          (E i)⟦Sum.elim (fun a ↦ #(.inl a)) fun j ↦ (t j)⟦u⟧⟧ := by
        rw [subst_subst]
        congr 1
        funext a
        cases a <;> simp [u]
      use fun i ↦ (t i)⟦u⟧
      and_intros
      · grind
      · have h₇ : ∀ a, .inl a ∈ D.atoms → ∃ j, .inl a ∈ (E j).atoms := by
          intro a ha
          have h₇ := Finset.mem_of_mem_erase <| hD ha
          rw [atoms_subst] at h₇
          obtain ⟨b | j, hb, hab⟩ := Finset.mem_biUnion.mp h₇
          · exact ⟨k, by simp_all⟩
          · exact h₂ j a hab
        intro i a ha
        rw [atoms_subst] at ha
        obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp ha
        by_cases h : b = .inr k
        · simp_all [u]
        · exact h₂ i a <| by simp_all [u]
      · intro i hi
        simp only [← h₆]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rwa [h₅]
        · exact subst (h₃ i hi) u
  have := Fintype.ofFinite ι
  obtain ⟨t, -, h₂, h₃⟩ := h₁ .univ
  use fun i ↦ (t i)⟦Sum.elim atom fun _ ↦ ⊥⟧
  constructor
  · simpa using h₂
  · intro i
    have h₄ := subst (h₃ i <| Finset.mem_univ i) (Sum.elim atom fun _ ↦ ⊥)
    rw [subst_iff, subst_subst] at h₄
    convert h₄ using 3
    funext a
    cases a <;> simp

/-- Fixed-point theorem of `𝐢𝐆𝐋`, with the designated atom as a separate sort.

- [IdJZ05]
-/
theorem exists_fixpoint_sumElim {A : Formula (α ⊕ Unit)} (hA : A.ModalizedIn (.inr ())) :
    ∃ D : Formula α, D.atoms ⊆ A.atoms.toLeft ∧ 𝐢𝐆𝐋 ⊢ D 🡘 A⟦Sum.elim atom fun _ ↦ D⟧ := by
  obtain ⟨D, hD, h⟩ := exists_simultaneous_fixpoint (E := fun _ ↦ A) fun _ _ ↦ hA
  exact ⟨D (), fun a ha ↦ by simpa using hD () a ha, h ()⟩

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic

end
