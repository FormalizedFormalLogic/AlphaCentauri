module

public import AlphaCentauri.Propositional.Formula.Atoms
public import AlphaCentauri.Propositional.LJ.Basic

/-!
# Interpolation of intuitionistic propositional logic

Maehara's method on the cut-free calculus `𝐋𝐉⁰`.

- [TS00]
-/

@[expose] public section

namespace FFL.Propositional

variable {α : Type*}

namespace LJ

open Derivation

attribute [local grind =] Multiset.subset_iff Multiset.mem_add Multiset.mem_atom_iff
  Multiset.add_bind Multiset.atom_eq_singleton Multiset.singleton_bind

/-- `F` is an interpolant of the sequent `Γ + Δ ⊢ C` split into `Γ` and `Δ`, `C`. -/
structure IsInterpolant (Γ Δ : Sequent α) (C F : Formula α) : Prop where
  left : Γ ⊢ᴸᴶ⁰ F
  right : Δ + ⦃F⦄ ⊢ᴸᴶ⁰ C
  atoms_subset_left : ∀ s, F.polarAtoms s ⊆ Γ.bind (Formula.polarAtoms s)
  atoms_subset_right : ∀ s, F.polarAtoms s ⊆ Δ.bind (Formula.polarAtoms (!s)) + C.polarAtoms s

private def verum (Γ : Sequent α) : Γ ⊢ᴸᴶ⁰! ⊤ := positiveImply (A := ⊥) (B := ⊥) (eta ⊥)

private lemma exists_interpolant_of_derivation {Θ : Sequent α} {C : Formula α}
    (d : Θ ⊢ᴸᴶ⁰! C) {Γ Δ : Sequent α} (hs : Θ ⊆ Γ + Δ) : ∃ F, IsInterpolant Γ Δ C F := by
  induction d generalizing Γ Δ with
  | @identity Θ a h =>
    rcases Multiset.mem_add.mp (hs h) with h | h
    · exact ⟨#a, ⟨identity h⟩, ⟨identity (by grind)⟩,
        fun s ↦ Multiset.subset_of_le (Multiset.le_bind Γ h),
        fun s ↦ Multiset.subset_of_le (Multiset.le_add_left _ _)⟩
    · exact ⟨⊤, ⟨verum Γ⟩, ⟨identity (by grind)⟩, by simp, by simp⟩
  | falsum h =>
    rcases Multiset.mem_add.mp (hs h) with h | h
    · exact ⟨⊥, ⟨falsum h⟩, ⟨falsum (by simp)⟩, by simp, by simp⟩
    · exact ⟨⊤, ⟨verum Γ⟩, ⟨falsum (by grind)⟩, by simp, by simp⟩
  | @positiveImply Θ A B _ ih =>
    obtain ⟨F, ⟨l⟩, ⟨r⟩, hl, hr⟩ := ih (Γ := Γ) (Δ := Δ + ⦃A⦄) (by grind)
    exact ⟨F, ⟨l⟩, ⟨positiveImply r.weakening⟩, hl, fun s ↦ by grind⟩
  | @negativeImply Θ A B C h _ _ ih₁ ih₂ =>
    rcases Multiset.mem_add.mp (hs h) with h | h
    · obtain ⟨F₁, ⟨l₁⟩, ⟨r₁⟩, hl₁, hr₁⟩ := ih₁ (Γ := Δ) (Δ := Γ) (by rwa [add_comm])
      obtain ⟨F₂, ⟨l₂⟩, ⟨r₂⟩, hl₂, hr₂⟩ := ih₂ (Γ := Γ + ⦃B⦄) (Δ := Δ) (by grind)
      have hΓ (s) := Multiset.subset_of_le (Multiset.le_bind Γ (f := Formula.polarAtoms s) h)
      have left : Γ ⊢ᴸᴶ⁰! F₁ 🡒 F₂ := positiveImply <|
        negativeImply (A := A) (B := B) (by grind) r₁ l₂.weakening
      have right : Δ + ⦃F₁ 🡒 F₂⦄ ⊢ᴸᴶ⁰! C :=
        negativeImply (A := F₁) (B := F₂) (by grind) l₁.weakening r₂.weakening
      exact ⟨F₁ 🡒 F₂, ⟨left⟩, ⟨right⟩,
        fun s ↦ by grind, fun s ↦ by grind⟩
    · obtain ⟨F₁, ⟨l₁⟩, ⟨r₁⟩, hl₁, hr₁⟩ := ih₁ (Γ := Γ) (Δ := Δ) hs
      obtain ⟨F₂, ⟨l₂⟩, ⟨r₂⟩, hl₂, hr₂⟩ := ih₂ (Γ := Γ) (Δ := Δ + ⦃B⦄) (by grind)
      have hΔ (s) := Multiset.subset_of_le (Multiset.le_bind Δ (f := Formula.polarAtoms s) h)
      have right : Δ + ⦃F₁ ⋏ F₂⦄ ⊢ᴸᴶ⁰! C := negativeAnd (A := F₁) (B := F₂) (by grind) <|
        negativeImply (A := A) (B := B) (by grind) r₁.weakening r₂.weakening
      exact ⟨F₁ ⋏ F₂, ⟨positiveAnd l₁ l₂⟩, ⟨right⟩,
        fun s ↦ by grind, fun s ↦ by grind⟩
  | positiveAnd _ _ ih₁ ih₂ =>
    obtain ⟨F₁, ⟨l₁⟩, ⟨r₁⟩, hl₁, hr₁⟩ := ih₁ hs
    obtain ⟨F₂, ⟨l₂⟩, ⟨r₂⟩, hl₂, hr₂⟩ := ih₂ hs
    have right := positiveAnd
      (negativeAnd (Γ := Δ + ⦃F₁ ⋏ F₂⦄) (A := F₁) (B := F₂) (by grind) r₁.weakening)
      (negativeAnd (A := F₁) (B := F₂) (by grind) r₂.weakening)
    exact ⟨F₁ ⋏ F₂, ⟨positiveAnd l₁ l₂⟩, ⟨right⟩,
      fun s ↦ by grind, fun s ↦ by grind⟩
  | @negativeAnd Θ A B C h _ ih =>
    rcases Multiset.mem_add.mp (hs h) with h | h
    · obtain ⟨F, ⟨l⟩, ⟨r⟩, hl, hr⟩ := ih (Γ := Γ + ⦃A, B⦄) (Δ := Δ) (by grind)
      have hΓ (s) := Multiset.subset_of_le (Multiset.le_bind Γ (f := Formula.polarAtoms s) h)
      exact ⟨F, ⟨negativeAnd h l⟩, ⟨r⟩, fun s ↦ by grind, hr⟩
    · obtain ⟨F, ⟨l⟩, ⟨r⟩, hl, hr⟩ := ih (Γ := Γ) (Δ := Δ + ⦃A, B⦄) (by grind)
      have hΔ (s) := Multiset.subset_of_le (Multiset.le_bind Δ (f := Formula.polarAtoms s) h)
      exact ⟨F, ⟨l⟩, ⟨negativeAnd (A := A) (B := B) (by grind) r.weakening⟩, hl,
        fun s ↦ by grind⟩
  | positiveOrLeft _ ih =>
    obtain ⟨F, ⟨l⟩, ⟨r⟩, hl, hr⟩ := ih hs
    exact ⟨F, ⟨l⟩, ⟨positiveOrLeft r⟩, hl, fun s ↦ by grind⟩
  | positiveOrRight _ ih =>
    obtain ⟨F, ⟨l⟩, ⟨r⟩, hl, hr⟩ := ih hs
    exact ⟨F, ⟨l⟩, ⟨positiveOrRight r⟩, hl, fun s ↦ by grind⟩
  | @negativeOr Θ A B C h _ _ ih₁ ih₂ =>
    rcases Multiset.mem_add.mp (hs h) with h | h
    · obtain ⟨F₁, ⟨l₁⟩, ⟨r₁⟩, hl₁, hr₁⟩ := ih₁ (Γ := Γ + ⦃A⦄) (Δ := Δ) (by grind)
      obtain ⟨F₂, ⟨l₂⟩, ⟨r₂⟩, hl₂, hr₂⟩ := ih₂ (Γ := Γ + ⦃B⦄) (Δ := Δ) (by grind)
      have hΓ (s) := Multiset.subset_of_le (Multiset.le_bind Γ (f := Formula.polarAtoms s) h)
      have left : Γ ⊢ᴸᴶ⁰! F₁ ⋎ F₂ := negativeOr h (positiveOrLeft l₁) (positiveOrRight l₂)
      have right : Δ + ⦃F₁ ⋎ F₂⦄ ⊢ᴸᴶ⁰! C :=
        negativeOr (A := F₁) (B := F₂) (by grind) r₁.weakening r₂.weakening
      exact ⟨F₁ ⋎ F₂, ⟨left⟩, ⟨right⟩,
        fun s ↦ by grind, fun s ↦ by grind⟩
    · obtain ⟨F₁, ⟨l₁⟩, ⟨r₁⟩, hl₁, hr₁⟩ := ih₁ (Γ := Γ) (Δ := Δ + ⦃A⦄) (by grind)
      obtain ⟨F₂, ⟨l₂⟩, ⟨r₂⟩, hl₂, hr₂⟩ := ih₂ (Γ := Γ) (Δ := Δ + ⦃B⦄) (by grind)
      have hΔ (s) := Multiset.subset_of_le (Multiset.le_bind Δ (f := Formula.polarAtoms s) h)
      have right : Δ + ⦃F₁ ⋏ F₂⦄ ⊢ᴸᴶ⁰! C := negativeAnd (A := F₁) (B := F₂) (by grind) <|
        negativeOr (A := A) (B := B) (by grind) r₁.weakening r₂.weakening
      exact ⟨F₁ ⋏ F₂, ⟨positiveAnd l₁ l₂⟩, ⟨right⟩,
        fun s ↦ by grind, fun s ↦ by grind⟩

/-- Every split of a derivable sequent of `𝐋𝐉⁰` has an interpolant.

- [TS00] -/
theorem exists_interpolant {Γ Δ : Sequent α} {C : Formula α} (h : Γ + Δ ⊢ᴸᴶ⁰ C) :
    ∃ F, IsInterpolant Γ Δ C F :=
  h.elim fun d ↦ exists_interpolant_of_derivation d (Multiset.Subset.refl _)

end LJ

/-- Every provable implication has an interpolant whose variables occur in both sides with the
same polarity.

- [TS00] -/
theorem Logic.Int.exists_interpolant_polarAtoms_subset {A B : Formula α} (h : 𝐈𝐧𝐭 ⊢ A 🡒 B) :
    ∃ C : Formula α, 𝐈𝐧𝐭 ⊢ A 🡒 C ∧ 𝐈𝐧𝐭 ⊢ C 🡒 B ∧
      ∀ s, C.polarAtoms s ⊆ A.polarAtoms s ∧ C.polarAtoms s ⊆ B.polarAtoms s := by
  have h' : (⦃A⦄ : LJ.Sequent α) + 0 ⊢ᴸᴶ⁰ B :=
    (LJ.provable_iff_provable_int.mpr h).map fun d ↦ d.implyInversion.weakening (by simp)
  obtain ⟨C, ⟨l⟩, ⟨r⟩, hA, hB⟩ := LJ.exists_interpolant h'
  use C
  and_intros
  · exact LJ.provable_iff_provable_int.mp ⟨.positiveImply <| l.weakening (by simp)⟩
  · exact LJ.provable_iff_provable_int.mp ⟨.positiveImply r⟩
  · intro s
    and_intros
    · simpa [Multiset.atom_eq_singleton] using hA s
    · simpa [Multiset.atom_eq_singleton] using hB s

/-- Lyndon interpolation. -/
alias Logic.Int.lyndon_interpolation := Logic.Int.exists_interpolant_polarAtoms_subset

/-- Every provable implication has an interpolant whose variables occur in both sides.

- [TS00] -/
theorem Logic.Int.exists_interpolant {A B : Formula α} (h : 𝐈𝐧𝐭 ⊢ A 🡒 B) :
    ∃ C : Formula α, 𝐈𝐧𝐭 ⊢ A 🡒 C ∧ 𝐈𝐧𝐭 ⊢ C 🡒 B ∧ C.atoms ⊆ A.atoms ∧ C.atoms ⊆ B.atoms := by
  obtain ⟨C, hA, hB, hC⟩ := Logic.Int.exists_interpolant_polarAtoms_subset h
  use C
  simp only [← Formula.polarAtoms_true_add_false]
  grind [Multiset.subset_iff]

/-- Craig interpolation. -/
alias Logic.Int.craig_interpolation := Logic.Int.exists_interpolant

end FFL.Propositional

end
