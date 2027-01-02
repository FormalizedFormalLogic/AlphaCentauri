module

public import AlphaCentauri.Propositional.Finiteness
public import AlphaCentauri.Propositional.Kripke.Pointed

/-!
# Bounded bisimulation of Kripke models

For `1 ≤ n`, the classes of pointed models of the formulas in finitely many atoms whose implication
depth is at most `n` are those closed under the `n`-th bounded simulation.

- [MP24v2]
- [Moj25v3]
-/

@[expose] public section

namespace FFL.Propositional.Kripke.PointedModel

open Entailment Model World

universe w w' w''

variable {α : Type*} {X : Finset α} {m n : ℕ} {A : Formula α} {P : PointedModel.{w} α}
  {P' : PointedModel.{w'} α} {P'' : PointedModel.{w''} α}

/-- `P'` and `P` are bisimilar up to `n` steps with respect to the atoms in `X`: for `n = 0` their
points force the same atoms in `X`, and for `n + 1` every world above the point of one of them is
bisimilar up to `n` steps to a world above the point of the other.

- [MP24v2]
- [Moj25v3] -/
def BoundedBisim (X : Finset α) : ℕ → PointedModel.{w'} α → PointedModel.{w} α → Prop
  | 0, P', P => ∀ a ∈ X, P' ⊧ #a ↔ P ⊧ #a
  | n + 1, P', P =>
    (∀ x : P'.model.World, P'.point ≼ x →
        ∃ y : P.model.World, P.point ≼ y ∧ BoundedBisim X n ⟨P'.model, x⟩ ⟨P.model, y⟩) ∧
      ∀ y : P.model.World, P.point ≼ y →
        ∃ x : P'.model.World, P'.point ≼ x ∧ BoundedBisim X n ⟨P'.model, x⟩ ⟨P.model, y⟩

/-- `P'` is simulated by `P` up to `n` steps with respect to the atoms in `X`: for `n = 0` its point
forces the atoms in `X` which that of `P` forces, and for `n + 1` every world above its point is
bisimilar up to `n` steps to a world above the point of `P`.

- [MP24v2]
- [Moj25v3] -/
def BoundedSim (X : Finset α) : ℕ → PointedModel.{w'} α → PointedModel.{w} α → Prop
  | 0, P', P => ∀ a ∈ X, P ⊧ #a → P' ⊧ #a
  | n + 1, P', P =>
    ∀ x : P'.model.World, P'.point ≼ x →
      ∃ y : P.model.World, P.point ≼ y ∧ BoundedBisim X n ⟨P'.model, x⟩ ⟨P.model, y⟩

@[simp, grind =]
lemma boundedBisim_zero : P'.BoundedBisim X 0 P ↔ ∀ a ∈ X, P' ⊧ #a ↔ P ⊧ #a := Iff.rfl

lemma boundedBisim_succ : P'.BoundedBisim X (n + 1) P ↔
    (∀ x : P'.model.World, P'.point ≼ x →
        ∃ y : P.model.World, P.point ≼ y ∧ BoundedBisim X n ⟨P'.model, x⟩ ⟨P.model, y⟩) ∧
      ∀ y : P.model.World, P.point ≼ y →
        ∃ x : P'.model.World, P'.point ≼ x ∧ BoundedBisim X n ⟨P'.model, x⟩ ⟨P.model, y⟩ :=
  Iff.rfl

@[simp, grind =]
lemma boundedSim_zero : P'.BoundedSim X 0 P ↔ ∀ a ∈ X, P ⊧ #a → P' ⊧ #a := Iff.rfl

lemma boundedSim_succ : P'.BoundedSim X (n + 1) P ↔
    ∀ x : P'.model.World, P'.point ≼ x →
      ∃ y : P.model.World, P.point ≼ y ∧ BoundedBisim X n ⟨P'.model, x⟩ ⟨P.model, y⟩ := Iff.rfl

/-! ### Formulas of bounded implication depth -/

private lemma forall_atom_iff : (∀ a ∈ X, P ⊧ #a → P' ⊧ #a) ↔
    ∀ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) → A.impDepth ≤ 0 → P ⊧ A → P' ⊧ A := by
  constructor
  · intro h A hX hA
    induction A with
    | atom a => exact h a (by simpa using hX)
    | falsum => exact id
    | and A B ihA ihB => exact And.imp (ihA (by grind) (by grind)) (ihB (by grind) (by grind))
    | or A B ihA ihB => exact Or.imp (ihA (by grind) (by grind)) (ihB (by grind) (by grind))
    | imp => simp at hA
  · exact fun h a ha ↦ h #a (by simpa using ha) (by simp)

private lemma forall_exists_rel_iff :
    (∀ x : P'.model.World, P'.point ≼ x → ∃ y : P.model.World, P.point ≼ y ∧
      ∀ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) → A.impDepth ≤ n → (x ⊩ A ↔ y ⊩ A)) ↔
    ∀ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) → A.impDepth ≤ n + 1 → P ⊧ A → P' ⊧ A := by
  classical
  constructor
  · intro h A hX hA
    induction A with
    | atom a =>
      obtain ⟨y, Ry, hy⟩ := h _ (P'.model.rel_refl _)
      exact fun ha ↦ (hy #a hX (by simp)).mpr <| Forces.mono Ry ha
    | falsum => exact id
    | and A B ihA ihB => exact And.imp (ihA (by grind) (by grind)) (ihB (by grind) (by grind))
    | or A B ihA ihB => exact Or.imp (ihA (by grind) (by grind)) (ihB (by grind) (by grind))
    | imp A B =>
      intro hAB x Rx hxA
      obtain ⟨y, Ry, hy⟩ := h x Rx
      exact (hy B (by grind) (by grind)).mpr <| hAB y Ry <| (hy A (by grind) (by grind)).mp hxA
  · intro h x Rx
    obtain ⟨Δ, hΔ, h₁⟩ := Logic.Int.exists_finset_impDepth_le X n
    obtain ⟨Γ, hΓ⟩ : ∃ Γ : List (Formula α), ∀ A, A ∈ Γ ↔ A ∈ Δ ∧ x ⊩ A :=
      ⟨Δ.toList.filter (x ⊩ ·), by simp⟩
    obtain ⟨Θ, hΘ⟩ : ∃ Θ : List (Formula α), ∀ A, A ∈ Θ ↔ A ∈ Δ ∧ x ⊮ A :=
      ⟨Δ.toList.filter (x ⊮ ·), by simp⟩
    have hxΘ : x ⊮ ⋁Θ := by grind
    obtain ⟨y, Ry, hyΓ, hyΘ⟩ : ∃ y : P.model.World, P.point ≼ y ∧ y ⊩ ⋀Γ ∧ y ⊮ ⋁Θ := by
      by_contra! h₂
      apply hxΘ
      by_cases hΓ₀ : Γ = []
      · exact Forces.mono Rx <| h (⋁Θ) (by grind) (by grind) <|
          h₂ _ (P.model.rel_refl _) (by simp [hΓ₀])
      · exact h (⋀Γ 🡒 ⋁Θ) (by grind) (by grind) h₂ x Rx (by grind)
    use y, Ry
    intro A hX hA
    obtain ⟨B, hB, hAB⟩ := h₁ A hX hA
    have h₂ : x ⊩ A ↔ x ⊩ B := models_congr_of_provable_iff (P := ⟨_, x⟩) hAB
    have h₃ : y ⊩ A ↔ y ⊩ B := models_congr_of_provable_iff (P := ⟨_, y⟩) hAB
    grind

/-- Two models are bisimilar up to `n` steps iff they force the same formulas of implication depth
at most `n`.

- [Moj25v3] -/
theorem boundedBisim_iff : P'.BoundedBisim X n P ↔
    ∀ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) → A.impDepth ≤ n → (P' ⊧ A ↔ P ⊧ A) := by
  have h₁ {p q : Formula α → Prop} {n : ℕ} :
      (∀ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) → A.impDepth ≤ n → (p A ↔ q A)) ↔
        (∀ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) → A.impDepth ≤ n → q A → p A) ∧
          ∀ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) → A.impDepth ≤ n → p A → q A := by grind
  induction n generalizing P' P with
  | zero =>
    rw [h₁, ← forall_atom_iff, ← forall_atom_iff]
    grind
  | succ n ih =>
    rw [h₁, ← forall_exists_rel_iff, ← forall_exists_rel_iff, boundedBisim_succ]
    simp only [ih, models_iff, iff_comm]

/-- `P'` is simulated by `P` up to `n` steps iff it forces the formulas of implication depth at most
`n` which `P` forces.

- [Moj25v3] -/
theorem boundedSim_iff : P'.BoundedSim X n P ↔
    ∀ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) → A.impDepth ≤ n → P ⊧ A → P' ⊧ A := by
  cases n with
  | zero => exact forall_atom_iff
  | succ n =>
    rw [← forall_exists_rel_iff, boundedSim_succ]
    simp only [boundedBisim_iff, models_iff]

lemma boundedBisim_iff_boundedSim :
    P'.BoundedBisim X n P ↔ P'.BoundedSim X n P ∧ P.BoundedSim X n P' := by
  grind [boundedBisim_iff, boundedSim_iff]

namespace BoundedSim

@[simp, grind .]
lemma refl (X : Finset α) (n : ℕ) (P : PointedModel α) : P.BoundedSim X n P :=
  boundedSim_iff.mpr fun _ _ _ ↦ id

@[grind →]
lemma trans (h : P''.BoundedSim X n P') (h' : P'.BoundedSim X n P) : P''.BoundedSim X n P := by
  grind [boundedSim_iff]

lemma mono (hmn : m ≤ n) (h : P'.BoundedSim X n P) : P'.BoundedSim X m P := by
  grind [boundedSim_iff]

end BoundedSim

namespace BoundedBisim

@[simp, grind .]
lemma refl (X : Finset α) (n : ℕ) (P : PointedModel α) : P.BoundedBisim X n P :=
  boundedBisim_iff.mpr fun _ _ _ ↦ Iff.rfl

@[grind →]
lemma symm (h : P'.BoundedBisim X n P) : P.BoundedBisim X n P' := by
  grind [boundedBisim_iff]

@[grind →]
lemma trans (h : P''.BoundedBisim X n P') (h' : P'.BoundedBisim X n P) :
    P''.BoundedBisim X n P := by
  grind [boundedBisim_iff]

lemma mono (hmn : m ≤ n) (h : P'.BoundedBisim X n P) : P'.BoundedBisim X m P := by
  grind [boundedBisim_iff]

@[grind →]
lemma boundedSim (h : P'.BoundedBisim X n P) : P'.BoundedSim X n P :=
  (boundedBisim_iff_boundedSim.mp h).left

end BoundedBisim

lemma Extends.boundedBisim {ι : Type*} {Q Q' : ι → PointedModel α}
    (h' : P'.Extends Q') (h : P.Extends Q) (hQ : ∀ i, (Q' i).BoundedBisim X n (Q i))
    (hX : ∀ a ∈ X, P' ⊧ #a ↔ P ⊧ #a) : P'.BoundedBisim X n P := by
  simp only [boundedBisim_iff] at hQ ⊢
  intro A hAX hA
  induction A with
  | atom a => exact hX a (by simpa using hAX)
  | falsum => rfl
  | and A B ihA ihB => exact and_congr (ihA (by grind) (by grind)) (ihB (by grind) (by grind))
  | or A B ihA ihB => exact or_congr (ihA (by grind) (by grind)) (ihB (by grind) (by grind))
  | imp A B ihA ihB =>
    rw [h'.models_imp_iff, h.models_imp_iff, ihA (by grind) (by grind), ihB (by grind) (by grind)]
    exact and_congr_right' <| forall_congr' fun i ↦ hQ i _ hAX hA

/-! ### Definable classes -/

/-- The models simulated up to `n` steps by a member of a given class are those of a formula of
implication depth at most `n`, if `1 ≤ n`.

- [Moj25v3] -/
theorem exists_models_iff_boundedSim (X : Finset α) (hn : 1 ≤ n) (𝒦 : Set (PointedModel.{w} α)) :
    ∃ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) ∧ A.impDepth ≤ n ∧
      ∀ P' : PointedModel.{w'} α, P' ⊧ A ↔ ∃ P ∈ 𝒦, P'.BoundedSim X n P := by
  classical
  obtain ⟨Δ, hΔ, h⟩ := Logic.Int.exists_finset_impDepth_le X n
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : List (Formula α), ∀ A, A ∈ Γ ↔ A ∈ Δ ∧ ∀ P ∈ 𝒦, P ⊧ A :=
    ⟨Δ.toList.filter (∀ P ∈ 𝒦, P ⊧ ·), by simp⟩
  have h₁ : (∀ a ∈ (⋀Γ).atoms, a ∈ X) ∧ (⋀Γ).impDepth ≤ n := by grind
  use ⋀Γ, h₁.left, h₁.right
  intro P'
  constructor
  · intro hP'
    obtain ⟨Θ, hΘ⟩ : ∃ Θ : List (Formula α), ∀ A, A ∈ Θ ↔ A ∈ Δ ∧ ¬P' ⊧ A :=
      ⟨Δ.toList.filter (¬P' ⊧ ·), by simp⟩
    have h₂ : (∀ a ∈ (⋁Θ).atoms, a ∈ X) ∧ (⋁Θ).impDepth ≤ n := by grind
    have h₃ : ¬P' ⊧ ⋁Θ := by grind
    obtain ⟨B, hB, hΘB⟩ := h _ h₂.left h₂.right
    by_contra! h₄
    have h₅ : ∀ P ∈ 𝒦, P ⊧ B := by
      intro P hP
      have h₆ := h₄ P hP
      rw [boundedSim_iff] at h₆
      push Not at h₆
      obtain ⟨C, hCX, hC, hPC, hP'C⟩ := h₆
      obtain ⟨D, hD, hCD⟩ := h C hCX hC
      rw [models_congr_of_provable_iff hCD] at hPC hP'C
      exact (models_congr_of_provable_iff hΘB).mp <|
        forces_disj₂.mpr ⟨D, (hΘ D).mpr ⟨hD, hP'C⟩, hPC⟩
    exact h₃ <| (models_congr_of_provable_iff hΘB).mpr <| forces_conj₂.mp hP' B (by grind)
  · rintro ⟨P, hP, hP'⟩
    exact boundedSim_iff.mp hP' _ h₁.left h₁.right <| forces_conj₂.mpr (by grind)

/-- For `1 ≤ n`, the members of a class `𝒦` of pointed models in a class `𝒞` are the models in `𝒞`
of a formula of implication depth at most `n` iff they are closed in `𝒞` under simulation up to `n`
steps. -/
theorem exists_mem_iff_models_iff (hn : 1 ≤ n) {𝒞 𝒦 : Set (PointedModel.{w} α)} :
    (∃ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) ∧ A.impDepth ≤ n ∧ ∀ P ∈ 𝒞, (P ∈ 𝒦 ↔ P ⊧ A)) ↔
    ∀ P' ∈ 𝒞, ∀ P ∈ 𝒞, P'.BoundedSim X n P → P ∈ 𝒦 → P' ∈ 𝒦 := by
  constructor
  · rintro ⟨A, hX, hA, h⟩ P' hP' P hP hPP'
    rw [h P' hP', h P hP]
    exact boundedSim_iff.mp hPP' A hX hA
  · intro h
    obtain ⟨A, hX, hA, h₁⟩ := exists_models_iff_boundedSim X hn {P ∈ 𝒦 | P ∈ 𝒞}
    use A, hX, hA
    intro P hP
    rw [h₁]
    constructor
    · exact fun h₂ ↦ ⟨P, ⟨h₂, hP⟩, .refl X n P⟩
    · rintro ⟨P', ⟨hP', h₂⟩, h₃⟩
      exact h P hP P' h₂ h₃ hP'

/-- For `1 ≤ n`, the finite members of a class of pointed models are the finite models of a formula
of implication depth at most `n` iff they are closed under simulation up to `n` steps.

- [MP24v2]
- [Moj25v3] -/
lemma exists_mem_iff_models_iff_of_isFinite (hn : 1 ≤ n) {𝒦 : Set (PointedModel.{w} α)} :
    (∃ A : Formula α, (∀ a ∈ A.atoms, a ∈ X) ∧ A.impDepth ≤ n ∧
      ∀ P : PointedModel.{w} α, P.IsFinite → (P ∈ 𝒦 ↔ P ⊧ A)) ↔
    ∀ P' P : PointedModel.{w} α, P'.IsFinite → P.IsFinite → P'.BoundedSim X n P → P ∈ 𝒦 →
      P' ∈ 𝒦 :=
  (exists_mem_iff_models_iff hn (𝒞 := {P | P.IsFinite})).trans <|
    forall_congr' fun _ ↦ forall_comm

end FFL.Propositional.Kripke.PointedModel

end
