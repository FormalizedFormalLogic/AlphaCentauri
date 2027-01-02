module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Formula
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-!
# Sequents

Multi-succedent sequents of intuitionistic modal formulas, possibly labelled with a level, and their
saturation.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

structure Sequent (α : Type*) where
  ant : FormulaFinset α
  suc : FormulaFinset α

infix:50 " ⟹ " => Sequent.mk

/-- A sequent labelled with one of `n` levels. -/
structure LayeredSequent (n : ℕ) (α : Type*) extends Sequent α where
  level : Fin n

notation:50 Γ:51 " ⟹[" ℓ "] " Δ:51 => LayeredSequent.mk (Sequent.mk Γ Δ) ℓ

namespace Sequent

variable {α : Type*} {S T : Sequent α} {A B C : Formula α}

structure Subset (S T : Sequent α) : Prop where
  ant : S.ant ⊆ T.ant
  suc : S.suc ⊆ T.suc

instance : HasSubset (Sequent α) := ⟨Subset⟩

@[simp, grind =]
lemma subset_iff : S ⊆ T ↔ S.ant ⊆ T.ant ∧ S.suc ⊆ T.suc :=
  ⟨fun h ↦ ⟨h.ant, h.suc⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable [DecidableEq α]

/-- `S` is closed under the propositional rules read backwards, except for `🡒` in the
succedent. -/
structure Saturated (S : Sequent α) : Prop where
  andL : ∀ {A B}, A ⋏ B ∈ S.ant → A ∈ S.ant ∧ B ∈ S.ant
  andR : ∀ {A B}, A ⋏ B ∈ S.suc → A ∈ S.suc ∨ B ∈ S.suc
  orL : ∀ {A B}, A ⋎ B ∈ S.ant → A ∈ S.ant ∨ B ∈ S.ant
  orR : ∀ {A B}, A ⋎ B ∈ S.suc → A ∈ S.suc ∧ B ∈ S.suc
  impL : ∀ {A B}, A 🡒 B ∈ S.ant → A ∈ S.suc ∨ B ∈ S.ant

@[grind]
def subfmls (S : Sequent α) : FormulaFinset α := S.ant.subfmls ∪ S.suc.subfmls

@[grind .]
lemma subset_subfmls : S.ant ∪ S.suc ⊆ S.subfmls :=
  Finset.union_subset_union FormulaFinset.subset_subfmls FormulaFinset.subset_subfmls

@[grind →]
lemma mem_subfmls_subfmls (hB : B ∈ S.subfmls) (hC : C ∈ B.subfmls) : C ∈ S.subfmls := by
  grind [FormulaFinset.mem_subfmls_subfmls]

/-! ### Saturation -/

/-- `D` holds of every sequent sharing a formula between its two sides and is closed under
weakening and the propositional rules other than the right rule of `🡒`; typically `D` is
derivability in a sequent calculus. -/
structure IsPropClosed (D : Sequent α → Prop) : Prop where
  union {S : Sequent α} {A : Formula α} : A ∈ S.ant → A ∈ S.suc → D S
  wkL {Γ Γ' Δ : FormulaFinset α} : D (Γ ⟹ Δ) → Γ ⊆ Γ' → D (Γ' ⟹ Δ)
  wkR {Γ Δ Δ' : FormulaFinset α} : D (Γ ⟹ Δ) → Δ ⊆ Δ' → D (Γ ⟹ Δ')
  andL {Γ Δ : FormulaFinset α} {A B : Formula α} :
    D (insert A (insert B Γ) ⟹ Δ) → D (insert (A ⋏ B) Γ ⟹ Δ)
  andR {Γ Δ : FormulaFinset α} {A B : Formula α} :
    D (Γ ⟹ insert A Δ) → D (Γ ⟹ insert B Δ) → D (Γ ⟹ insert (A ⋏ B) Δ)
  orL {Γ Δ : FormulaFinset α} {A B : Formula α} :
    D (insert A Γ ⟹ Δ) → D (insert B Γ ⟹ Δ) → D (insert (A ⋎ B) Γ ⟹ Δ)
  orR {Γ Δ : FormulaFinset α} {A B : Formula α} :
    D (Γ ⟹ insert A (insert B Δ)) → D (Γ ⟹ insert (A ⋎ B) Δ)
  impL {Γ Δ : FormulaFinset α} {A B : Formula α} :
    D (Γ ⟹ insert A Δ) → D (insert B Γ ⟹ Δ) → D (insert (A 🡒 B) Γ ⟹ Δ)

/-- For a finset `U` of formulas closed under subformulas, every sequent of formulas in `U` on which
`D` fails extends to a saturated one, whose antecedent cannot be enlarged by a formula of `U`. -/
theorem exists_saturated {D : Sequent α → Prop} (hD : IsPropClosed D) {U : FormulaFinset α}
    (hU : ∀ B ∈ U, ∀ C ∈ B.subfmls, C ∈ U) {S₀ : Sequent α} (h₀ : ¬D S₀)
    (hS₀ : S₀.ant ∪ S₀.suc ⊆ U) :
    ∃ S, S₀ ⊆ S ∧ ¬D S ∧ S.Saturated ∧ S.ant ∪ S.suc ⊆ U ∧
      ∀ A ∈ U, A ∉ S.ant → D (insert A S.ant ⟹ S.suc) := by
  classical
  obtain ⟨⟨Γ, Δ⟩, hmem, hmax⟩ := Finset.exists_max_image
    ((U.powerset ×ˢ U.powerset).filter fun p ↦ S₀ ⊆ (p.1 ⟹ p.2) ∧ ¬D (p.1 ⟹ p.2))
    (fun p ↦ p.1.card + p.2.card)
    ⟨(S₀.ant, S₀.suc), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr <| Finset.subset_union_left.trans hS₀,
          Finset.mem_powerset.mpr <| Finset.subset_union_right.trans hS₀⟩,
        ⟨subset_rfl, subset_rfl⟩, h₀⟩⟩
  obtain ⟨⟨hΓ, hΔ⟩, hS₀S, hS⟩ : (Γ ⊆ U ∧ Δ ⊆ U) ∧ S₀ ⊆ (Γ ⟹ Δ) ∧ ¬D (Γ ⟹ Δ) := by
    simpa only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] using hmem
  have hant : ∀ A ∈ U, A ∉ Γ → D (insert A Γ ⟹ Δ) := by
    intro A hA hAΓ
    by_contra h
    have := hmax (insert A Γ, Δ) <| Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr <| Finset.insert_subset hA hΓ, Finset.mem_powerset.mpr hΔ⟩,
        ⟨hS₀S.ant.trans <| Finset.subset_insert _ _, hS₀S.suc⟩, h⟩
    simp only [Finset.card_insert_of_notMem hAΓ] at this
    omega
  have hsuc : ∀ A ∈ U, A ∉ Δ → D (Γ ⟹ insert A Δ) := by
    intro A hA hAΔ
    by_contra h
    have := hmax (Γ, insert A Δ) <| Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hΓ, Finset.mem_powerset.mpr <| Finset.insert_subset hA hΔ⟩,
        ⟨hS₀S.ant, hS₀S.suc.trans <| Finset.subset_insert _ _⟩, h⟩
    simp only [Finset.card_insert_of_notMem hAΔ] at this
    omega
  have hsub {B C} (hB : B ∈ U) (hC : C ∈ B.subfmls) : C ∈ U := hU B hB C hC
  have saturated : (Γ ⟹ Δ).Saturated := by
    constructor
    · intro A B h
      constructor
      · by_contra hA
        have h₁ := hant A (hsub (hΓ h) Formula.mem_subfmls_and_left) hA
        have h₂ := hD.andL (B := B) <| hD.wkL (Γ' := insert A (insert B Γ)) h₁ (by grind)
        exact hS <| by simpa [Finset.insert_eq_of_mem h] using h₂
      · by_contra hB
        have h₁ := hant B (hsub (hΓ h) Formula.mem_subfmls_and_right) hB
        have h₂ := hD.andL (A := A) <| hD.wkL (Γ' := insert A (insert B Γ)) h₁ (by grind)
        exact hS <| by simpa [Finset.insert_eq_of_mem h] using h₂
    · intro A B h
      by_contra! ⟨hA, hB⟩
      have h₁ := hD.andR (hsuc A (hsub (hΔ h) Formula.mem_subfmls_and_left) hA)
        (hsuc B (hsub (hΔ h) Formula.mem_subfmls_and_right) hB)
      exact hS <| by simpa [Finset.insert_eq_of_mem h] using h₁
    · intro A B h
      by_contra! ⟨hA, hB⟩
      have h₁ := hD.orL (hant A (hsub (hΓ h) Formula.mem_subfmls_or_left) hA)
        (hant B (hsub (hΓ h) Formula.mem_subfmls_or_right) hB)
      exact hS <| by simpa [Finset.insert_eq_of_mem h] using h₁
    · intro A B h
      constructor
      · by_contra hA
        have h₁ := hsuc A (hsub (hΔ h) Formula.mem_subfmls_or_left) hA
        have h₂ := hD.orR (B := B) <| hD.wkR (Δ' := insert A (insert B Δ)) h₁ (by grind)
        exact hS <| by simpa [Finset.insert_eq_of_mem h] using h₂
      · by_contra hB
        have h₁ := hsuc B (hsub (hΔ h) Formula.mem_subfmls_or_right) hB
        have h₂ := hD.orR (A := A) <| hD.wkR (Δ' := insert A (insert B Δ)) h₁ (by grind)
        exact hS <| by simpa [Finset.insert_eq_of_mem h] using h₂
    · intro A B h
      by_contra! ⟨hA, hB⟩
      have h₁ := hD.impL (hsuc A (hsub (hΓ h) Formula.mem_subfmls_imp_left) hA)
        (hant B (hsub (hΓ h) Formula.mem_subfmls_imp_right) hB)
      exact hS <| by simpa [Finset.insert_eq_of_mem h] using h₁
  exact ⟨Γ ⟹ Δ, hS₀S, hS, saturated, Finset.union_subset hΓ hΔ, hant⟩

end Sequent

end FFL.IntuitionisticProvabilityLogic

end
