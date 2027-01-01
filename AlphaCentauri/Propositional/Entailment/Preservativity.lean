module

public import AlphaCentauri.Propositional.Entailment.PrimeFactorization

/-!
# Preservativity and greatest lower bounds

Preservativity of an entailment system relative to a set of formulas, and the greatest lower bounds
and least upper bounds of a formula in such a set.

- [Moj22]
-/

@[expose] public section

namespace FFL.Entailment

variable {F S : Type*} [LogicalConnective F]

/-! ### Closure under disjunctions -/

/-- The membership predicate of `disjClosure`. -/
inductive DisjClosure (Γ : Set F) : F → Prop
  | of_mem {φ} : φ ∈ Γ → DisjClosure Γ φ
  | or {φ ψ} : DisjClosure Γ φ → DisjClosure Γ ψ → DisjClosure Γ (φ ⋎ ψ)

/-- The closure of `Γ` under disjunctions: the non-empty finite disjunctions, with any bracketing,
of formulas in `Γ`.

- [Moj22] -/
def disjClosure (Γ : Set F) : Set F := {φ | DisjClosure Γ φ}

section

variable {Γ : Set F} {φ ψ : F}

lemma subset_disjClosure : Γ ⊆ disjClosure Γ := fun _ ↦ .of_mem

@[grind ←]
lemma mem_disjClosure_of_mem (h : φ ∈ Γ) : φ ∈ disjClosure Γ := .of_mem h

@[grind ←]
lemma or_mem_disjClosure (hφ : φ ∈ disjClosure Γ) (hψ : ψ ∈ disjClosure Γ) :
    φ ⋎ ψ ∈ disjClosure Γ := .or hφ hψ

variable [LogicalNeutral F]

lemma disj₂_mem_disjClosure : ∀ {l : List F}, l ≠ [] → (∀ φ ∈ l, φ ∈ Γ) → ⋁l ∈ disjClosure Γ
  | [φ], _, h => .of_mem <| h φ (by simp)
  | φ :: ψ :: l, _, h =>
    .or (.of_mem <| h φ (by simp)) <| disj₂_mem_disjClosure (by simp) fun χ hχ ↦ h χ (.tail _ hχ)

lemma exists_provable_iff_disj₂_of_mem_disjClosure [Entailment S F] (𝓢 : S) [Entailment.Int 𝓢]
    (h : φ ∈ disjClosure Γ) : ∃ l ≠ [], (∀ ψ ∈ l, ψ ∈ Γ) ∧ 𝓢 ⊢ φ 🡘 ⋁l := by
  induction h with
  | @of_mem φ h => exact ⟨[φ], by simp, by simpa using h, E_id⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨l₁, hl₁, h₁, h₁'⟩ := ih₁
    obtain ⟨l₂, hl₂, h₂, h₂'⟩ := ih₂
    exact ⟨l₁ ++ l₂, by simp [hl₁], by grind,
      E_trans (EAA_of_E_of_E h₁' h₂') (E_symm EDisj₂AppendADisj₂Disj₂)⟩

end

/-! ### Closure under conjunctions -/

/-- The membership predicate of `conjClosure`. -/
inductive ConjClosure (Γ : Set F) : F → Prop
  | of_mem {φ} : φ ∈ Γ → ConjClosure Γ φ
  | and {φ ψ} : ConjClosure Γ φ → ConjClosure Γ ψ → ConjClosure Γ (φ ⋏ ψ)

/-- The closure of `Γ` under conjunctions: the non-empty finite conjunctions, with any bracketing,
of formulas in `Γ`. -/
def conjClosure (Γ : Set F) : Set F := {φ | ConjClosure Γ φ}

section

variable {Γ : Set F} {φ ψ : F}

lemma subset_conjClosure : Γ ⊆ conjClosure Γ := fun _ ↦ .of_mem

@[grind ←]
lemma mem_conjClosure_of_mem (h : φ ∈ Γ) : φ ∈ conjClosure Γ := .of_mem h

@[grind ←]
lemma and_mem_conjClosure (hφ : φ ∈ conjClosure Γ) (hψ : ψ ∈ conjClosure Γ) :
    φ ⋏ ψ ∈ conjClosure Γ := .and hφ hψ

end

variable [Entailment S F]

/-! ### Preservativity -/

/-- Every formula in `Γ` that implies `φ` in `𝓢` implies `ψ` in `𝓢`.

- [Moj22] -/
def Preserves (𝓢 : S) (Γ : Set F) (φ ψ : F) : Prop := ∀ χ ∈ Γ, 𝓢 ⊢ χ 🡒 φ → 𝓢 ⊢ χ 🡒 ψ

variable {𝓢 : S} {Γ Δ : Set F} {φ φ₁ φ₂ ψ ψ₁ ψ₂ χ : F}

namespace Preserves

@[refl, simp, grind .]
protected lemma refl (φ : F) : Preserves 𝓢 Γ φ φ := fun _ _ ↦ id

@[trans]
protected lemma trans (h₁ : Preserves 𝓢 Γ φ ψ) (h₂ : Preserves 𝓢 Γ ψ χ) : Preserves 𝓢 Γ φ χ :=
  fun _ hΓ ↦ h₂ _ hΓ ∘ h₁ _ hΓ

lemma mono (hΓ : Γ ⊆ Δ) (h : Preserves 𝓢 Δ φ ψ) : Preserves 𝓢 Γ φ ψ := fun χ hχ ↦ h χ (hΓ hχ)

variable [LogicalNeutral F] [Entailment.Minimal 𝓢]

@[grind ←]
lemma of_provable (h : 𝓢 ⊢ φ 🡒 ψ) : Preserves 𝓢 Γ φ ψ := fun _ _ hφ ↦ C_trans hφ h

lemma and_intro (h₁ : Preserves 𝓢 Γ χ φ) (h₂ : Preserves 𝓢 Γ χ ψ) : Preserves 𝓢 Γ χ (φ ⋏ ψ) :=
  fun _ hΓ h ↦ CK_of_C_of_C (h₁ _ hΓ h) (h₂ _ hΓ h)

lemma imp_imp (hΓ : ∀ ξ ∈ Γ, ∃ ζ ∈ Γ, 𝓢 ⊢ ζ 🡘 ξ ⋏ χ) (h : Preserves 𝓢 Γ φ ψ) :
    Preserves 𝓢 Γ (χ 🡒 φ) (χ 🡒 ψ) := by
  intro ξ hξ hφ
  obtain ⟨ζ, hζ, h₁⟩ := hΓ ξ hξ
  exact CK_iff_CC.mp <| C_trans (K_right h₁) <| h ζ hζ <| C_trans (K_left h₁) <| CK_iff_CC.mpr hφ

lemma or_elim {𝓢 : S} [Entailment.Int 𝓢] (hΓ : HasPrimeFactorization 𝓢 Γ)
    (h₁ : Preserves 𝓢 Γ φ χ) (h₂ : Preserves 𝓢 Γ ψ χ) : Preserves 𝓢 Γ (φ ⋎ ψ) χ := by
  intro ξ hξ h
  obtain ⟨l, hl, h₃⟩ := hΓ ξ hξ
  apply C_trans (K_left h₃) <| left_Disj₂_intro _ _
  intro ζ hζ
  obtain ⟨hζΓ, hp⟩ := hl ζ hζ
  exact (hp <| C_trans (right_Disj₂_intro _ hζ) <| C_trans (K_right h₃) h).elim
    (h₁ ζ hζΓ) (h₂ ζ hζΓ)

end Preserves

section

variable [LogicalNeutral F] [Entailment.Minimal 𝓢]

lemma preserves_iff_provable_imp_of_mem (hφ : φ ∈ Γ) : Preserves 𝓢 Γ φ ψ ↔ 𝓢 ⊢ φ 🡒 ψ :=
  ⟨fun h ↦ h φ hφ C_id, .of_provable⟩

/-- - [Moj22] -/
@[simp, grind =]
theorem preserves_disjClosure_iff : Preserves 𝓢 (disjClosure Γ) φ ψ ↔ Preserves 𝓢 Γ φ ψ := by
  constructor
  · exact .mono subset_disjClosure
  · intro h χ hχ hφ
    induction hχ with
    | of_mem hχ => exact h _ hχ hφ
    | or _ _ ih₁ ih₂ => exact left_A_intro (ih₁ <| C_trans or₁ hφ) (ih₂ <| C_trans or₂ hφ)

end

/-! ### Greatest lower bounds and least upper bounds -/

/-- `ψ` is a greatest lower bound of `φ` in `Γ` with respect to provable implication in `𝓢`.

- [Moj22] -/
structure IsGreatestLowerBound (𝓢 : S) (Γ : Set F) (φ ψ : F) : Prop where
  mem : ψ ∈ Γ
  provable_imp : 𝓢 ⊢ ψ 🡒 φ
  greatest : ∀ χ ∈ Γ, 𝓢 ⊢ χ 🡒 φ → 𝓢 ⊢ χ 🡒 ψ

/-- `ψ` is a least upper bound of `φ` in `Γ` with respect to provable implication in `𝓢`.

- [Moj22] -/
structure IsLeastUpperBound (𝓢 : S) (Γ : Set F) (φ ψ : F) : Prop where
  mem : ψ ∈ Γ
  provable_imp : 𝓢 ⊢ φ 🡒 ψ
  least : ∀ χ ∈ Γ, 𝓢 ⊢ φ 🡒 χ → 𝓢 ⊢ ψ 🡒 χ

lemma isGreatestLowerBound_iff :
    IsGreatestLowerBound 𝓢 Γ φ ψ ↔ ψ ∈ Γ ∧ 𝓢 ⊢ ψ 🡒 φ ∧ Preserves 𝓢 Γ φ ψ :=
  ⟨fun h ↦ ⟨h.mem, h.provable_imp, h.greatest⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

lemma IsGreatestLowerBound.preserves (h : IsGreatestLowerBound 𝓢 Γ φ ψ) : Preserves 𝓢 Γ φ ψ :=
  h.greatest

variable [LogicalNeutral F] [Entailment.Minimal 𝓢]

namespace IsGreatestLowerBound

protected lemma refl (hφ : φ ∈ Γ) : IsGreatestLowerBound 𝓢 Γ φ φ := ⟨hφ, C_id, fun _ _ ↦ id⟩

lemma provable_imp_iff_of_mem (h : IsGreatestLowerBound 𝓢 Γ φ ψ) (hχ : χ ∈ Γ) :
    𝓢 ⊢ χ 🡒 ψ ↔ 𝓢 ⊢ χ 🡒 φ := ⟨fun h' ↦ C_trans h' h.provable_imp, h.greatest χ hχ⟩

/-- - [Moj22] -/
theorem provable_imp_iff_preserves (h : IsGreatestLowerBound 𝓢 Γ φ ψ) :
    𝓢 ⊢ ψ 🡒 χ ↔ Preserves 𝓢 Γ φ χ :=
  ⟨fun h' ↦ h.preserves.trans <| .of_provable h', fun h' ↦ h' ψ h.mem h.provable_imp⟩

lemma mono (h₁ : IsGreatestLowerBound 𝓢 Γ φ₁ ψ₁) (h₂ : IsGreatestLowerBound 𝓢 Γ φ₂ ψ₂)
    (h : 𝓢 ⊢ φ₁ 🡒 φ₂) : 𝓢 ⊢ ψ₁ 🡒 ψ₂ := h₂.greatest ψ₁ h₁.mem <| C_trans h₁.provable_imp h

lemma unique (h₁ : IsGreatestLowerBound 𝓢 Γ φ ψ₁) (h₂ : IsGreatestLowerBound 𝓢 Γ φ ψ₂) :
    𝓢 ⊢ ψ₁ 🡘 ψ₂ := E_intro (h₁.mono h₂ C_id) (h₂.mono h₁ C_id)

/-- - [Moj22] -/
theorem and (h₁ : IsGreatestLowerBound 𝓢 Γ φ₁ ψ₁) (h₂ : IsGreatestLowerBound 𝓢 Γ φ₂ ψ₂)
    (hψ : ψ₁ ⋏ ψ₂ ∈ Γ) : IsGreatestLowerBound 𝓢 Γ (φ₁ ⋏ φ₂) (ψ₁ ⋏ ψ₂) where
  mem := hψ
  provable_imp := CKK_of_C_of_C h₁.provable_imp h₂.provable_imp
  greatest χ hχ h := CK_of_C_of_C (h₁.greatest χ hχ <| C_trans h and₁)
    (h₂.greatest χ hχ <| C_trans h and₂)

/-- - [Moj22] -/
theorem or (h₁ : IsGreatestLowerBound 𝓢 Γ φ₁ ψ₁) (h₂ : IsGreatestLowerBound 𝓢 Γ φ₂ ψ₂)
    (hψ : ψ₁ ⋎ ψ₂ ∈ Γ)
    (h : ∀ χ, Preserves 𝓢 Γ φ₁ χ → Preserves 𝓢 Γ φ₂ χ → Preserves 𝓢 Γ (φ₁ ⋎ φ₂) χ) :
    IsGreatestLowerBound 𝓢 Γ (φ₁ ⋎ φ₂) (ψ₁ ⋎ ψ₂) where
  mem := hψ
  provable_imp := CAA_of_C_of_C h₁.provable_imp h₂.provable_imp
  greatest := h _ (h₁.preserves.trans <| .of_provable or₁) (h₂.preserves.trans <| .of_provable or₂)

end IsGreatestLowerBound

namespace IsLeastUpperBound

protected lemma refl (hφ : φ ∈ Γ) : IsLeastUpperBound 𝓢 Γ φ φ := ⟨hφ, C_id, fun _ _ ↦ id⟩

lemma provable_imp_iff_of_mem (h : IsLeastUpperBound 𝓢 Γ φ ψ) (hχ : χ ∈ Γ) :
    𝓢 ⊢ ψ 🡒 χ ↔ 𝓢 ⊢ φ 🡒 χ := ⟨C_trans h.provable_imp, h.least χ hχ⟩

lemma mono (h₁ : IsLeastUpperBound 𝓢 Γ φ₁ ψ₁) (h₂ : IsLeastUpperBound 𝓢 Γ φ₂ ψ₂)
    (h : 𝓢 ⊢ φ₁ 🡒 φ₂) : 𝓢 ⊢ ψ₁ 🡒 ψ₂ := h₁.least ψ₂ h₂.mem <| C_trans h h₂.provable_imp

lemma unique (h₁ : IsLeastUpperBound 𝓢 Γ φ ψ₁) (h₂ : IsLeastUpperBound 𝓢 Γ φ ψ₂) :
    𝓢 ⊢ ψ₁ 🡘 ψ₂ := E_intro (h₁.mono h₂ C_id) (h₂.mono h₁ C_id)

end IsLeastUpperBound

end FFL.Entailment

end
