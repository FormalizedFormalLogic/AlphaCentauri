module

public import AlphaCentauri.ProvabilityLogic.GLPoint3.Gentzen.Basic
public import AlphaCentauri.ProvabilityLogic.Kripke.Linearity
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Finset.Powerset

/-!
# Kripke completeness of the sequent calculus of `𝐆𝐋.𝟑`

## References

- [VS83]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Formula Kripke Kripke.Model Kripke.Model.World

/-! ### Soundness -/

namespace Kripke

variable {κ α : Type*} [Nonempty κ] [DecidableEq α] {M : Model κ α} {Γ Δ : FormulaFinset α}

lemma Model.validateSequent_boxGLPoint3 [M.IsGL] [M.IsLinear] (hΔ : Δ.Nonempty)
    (h : ∀ Δ' ⊆ Δ, Δ'.Nonempty → M ⊧ (Γ ∪ Γ.box ∪ Δ'.box ⟹ Δ' ∪ (Δ \ Δ').box)) :
    M ⊧ (Γ.box ⟹ Δ.box) := by
  classical
  intro x hx
  by_contra! hxΔ
  have hΓ : ∀ C ∈ Γ, x ⊩ □C := fun C hC ↦ hx _ (Finset.mem_image_of_mem _ hC)
  obtain ⟨y, ⟨Rxy, hy⟩, hmax⟩ := M.terminalOf {y | x ≺ y ∧ ∀ A ∈ Δ, y ⊮ ⊡A} <|
    exists_rel_not_forces_boxdot hΔ (fun _ _ _ _ ↦ forces_linearityAxiom)
      fun A hA ↦ hxΔ _ (Finset.mem_image_of_mem _ hA)
  have hne : (Δ.filter (y ⊩ □·)).Nonempty := by
    by_contra! h
    obtain ⟨z, Ryz, hz⟩ := exists_rel_not_forces_boxdot (x := y) hΔ
      (fun _ _ _ _ ↦ forces_linearityAxiom) (Finset.filter_eq_empty_iff.mp h)
    exact hmax z ⟨IsTrans.trans _ _ _ Rxy Ryz, hz⟩ Ryz
  obtain ⟨D, hD, hyD⟩ := h _ (Finset.filter_subset _ _) hne y <| by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    rintro _ ((hC | ⟨C, hC, rfl⟩) | ⟨C, hC, rfl⟩)
    · exact hΓ _ hC y Rxy
    · exact fun z Ryz ↦ hΓ C hC z (IsTrans.trans _ _ _ Rxy Ryz)
    · exact hC.2
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff] at hD
  rcases hD with ⟨hD, hyD'⟩ | ⟨C, ⟨hC, hyC⟩, rfl⟩
  · exact hy D hD (forces_boxdot.mpr ⟨hyD, hyD'⟩)
  · exact hyC ⟨hC, hyD⟩

end Kripke

namespace GLPoint3.Gentzen

variable {α : Type*} [DecidableEq α] {S : Sequent α}

/-- - [VS83] -/
theorem sound {κ : Type*} [Nonempty κ] (M : Kripke.Model κ α) [M.IsGL] [M.IsLinear]
    (h : ⊢ᴳ[𝐆𝐋.𝟑] S) : M ⊧ S := by
  induction h with
  | boxGLPoint3 hΔ _ ih => exact validateSequent_boxGLPoint3 hΔ ih
  | _ => grind

end GLPoint3.Gentzen

/-! ### Completeness -/

namespace GLPoint3

variable {α : Type*} [DecidableEq α]

/-- The worlds of the canonical model of `BS`. -/
structure SaturatedSequent (BS : Sequent α) extends Sequent α where
  saturated : toSequent.Saturated
  subset_subfmls : ant ∪ suc ⊆ BS.subfmls
  unprovable : ⊬ᴳ[𝐆𝐋.𝟑] toSequent

namespace SaturatedSequent

variable {BS : Sequent α} {S : SaturatedSequent BS} {A : Formula α}

lemma not_mem_both : ¬(A ∈ S.ant ∧ A ∈ S.suc) := fun h ↦ S.unprovable (Gentzen.union _ h.1 h.2)

lemma bot_not_mem_ant : ⊥ ∉ S.ant := fun h ↦ S.unprovable (Gentzen.botL_mem h)

lemma ext {S T : SaturatedSequent BS} (ha : S.ant = T.ant) (hs : S.suc = T.suc) : S = T := by
  obtain ⟨⟨_, _⟩, _⟩ := S
  simp_all

instance : Finite (SaturatedSequent BS) :=
  Finite.of_injective
    (β := BS.subfmls.powerset × BS.subfmls.powerset)
    (fun S ↦ (⟨S.ant, Finset.mem_powerset.mpr (by grind [S.subset_subfmls])⟩,
              ⟨S.suc, Finset.mem_powerset.mpr (by grind [S.subset_subfmls])⟩))
    (fun _ _ h ↦ ext (congrArg (·.1.val) h) (congrArg (·.2.val) h))

lemma lindenbaum {S₀ : Sequent α} (h₀ : ⊬ᴳ[𝐆𝐋.𝟑] S₀) (hS₀ : S₀.ant ∪ S₀.suc ⊆ BS.subfmls) :
    ∃ S : SaturatedSequent BS, S₀ ⊆ S.toSequent := by
  obtain ⟨S, h₁, h₂, h₃, h₄, -⟩ := Sequent.exists_saturated
    ⟨fun h₁ h₂ ↦ Gentzen.union _ h₁ h₂, Gentzen.impL, Gentzen.impR⟩ h₀ hS₀
  exact ⟨⟨S, h₃, h₄, h₂⟩, h₁⟩

instance [Fact (⊬ᴳ[𝐆𝐋.𝟑] BS)] : Nonempty (SaturatedSequent BS) :=
  (lindenbaum (BS := BS) (S₀ := BS) Fact.out (by grind)).nonempty

end SaturatedSequent

open SaturatedSequent

/-- The canonical model of `BS`. Its restriction to a suitable chain is a countermodel of `BS`. -/
def canonicalModel (BS : Sequent α) [Fact (⊬ᴳ[𝐆𝐋.𝟑] BS)] :
    Kripke.Model (SaturatedSequent BS) α where
  Val' x a := #a ∈ x.ant
  Rel' x y := x.ant.prebox ⊂ y.ant.prebox ∧ x.ant.prebox ⊆ y.ant

namespace canonicalModel

variable {BS : Sequent α} [Fact (⊬ᴳ[𝐆𝐋.𝟑] BS)]

instance : (canonicalModel BS).IsFiniteGL where
  trans x y z Rxy Ryz := by
    obtain ⟨h₁, h₂⟩ := Rxy
    obtain ⟨h₃, h₄⟩ := Ryz
    exact ⟨h₁.trans h₃, h₁.subset.trans h₄⟩
  irrefl x h := h.1.ne rfl

lemma exists_rel {x : (canonicalModel BS).World} (hx : x.suc.prebox.Nonempty) :
    ∃ y, x ≺ y ∧ x.suc.prebox ⊆ y.suc.prebox ∪ y.suc := by
  obtain ⟨Δ, hΔ, ⟨A, hA⟩, h₀⟩ : ∃ Δ ⊆ x.suc.prebox, Δ.Nonempty ∧
      ⊬ᴳ[𝐆𝐋.𝟑] x.ant.prebox ∪ x.ant.prebox.box ∪ Δ.box ⟹ Δ ∪ (x.suc.prebox \ Δ).box := by
    by_contra! h
    exact x.unprovable <| (Gentzen.boxGLPoint3 hx h).wk
      FormulaFinset.box_prebox_subset FormulaFinset.box_prebox_subset
  obtain ⟨y, hy⟩ := lindenbaum (BS := BS) h₀ <| by
    have hsub {B : Formula α} (hB : □B ∈ x.ant ∪ x.suc) : B ∈ BS.subfmls :=
      Sequent.mem_subfmls_subfmls (x.subset_subfmls hB) Formula.mem_subfmls_box
    have := x.subset_subfmls
    intro B
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, FormulaFinset.mem_prebox]
    grind
  have hant := hy.ant
  have hsuc := hy.suc
  have h₁ : x.ant.prebox ⊆ y.ant.prebox := by
    intro B hB
    exact FormulaFinset.mem_prebox.mpr <| hant <| by grind
  have h₂ : A ∈ y.ant.prebox := FormulaFinset.mem_prebox.mpr <| hant <| by grind
  have h₃ : A ∉ x.ant.prebox := fun h ↦ not_mem_both (S := x)
    ⟨FormulaFinset.mem_prebox.mp h, FormulaFinset.mem_prebox.mp (hΔ hA)⟩
  use y
  and_intros
  · exact h₁
  · exact fun h ↦ h₃ (h h₂)
  · exact fun B hB ↦ hant (by grind)
  · intro B hB
    by_cases hBΔ : B ∈ Δ
    · exact Finset.mem_union_right _ (hsuc (by grind))
    · exact Finset.mem_union_left _ <| FormulaFinset.mem_prebox.mpr <| hsuc <| by grind

variable {C : Set (canonicalModel BS).World} [Nonempty C]

lemma truthlemma (hC : ∀ x ∈ C, ∀ A, □A ∈ x.suc → ∃ y ∈ C, x ≺ y ∧ A ∈ y.suc) {A : Formula α}
    {x : ((canonicalModel BS).restrict C).World} :
    (A ∈ x.val.ant → x ⊩ A) ∧ (A ∈ x.val.suc → x ⊮ A) := by
  induction A generalizing x with
  | atom a => exact ⟨id, fun h hf ↦ not_mem_both ⟨hf, h⟩⟩
  | falsum => exact ⟨fun h ↦ absurd h bot_not_mem_ant, fun _ ↦ id⟩
  | imp A B ihA ihB => exact x.val.saturated.truth_imp ihA ihB
  | box A ih =>
    constructor
    · exact fun h y Rxy ↦ ih.1 <| Rxy.2 (by simpa)
    · intro h
      obtain ⟨y, hy, Rxy, hA⟩ := hC x x.prop A h
      exact not_forces_box.mpr ⟨⟨y, hy⟩, Rxy, ih.2 hA⟩

end canonicalModel

namespace Gentzen

universe u

variable {α : Type u} [DecidableEq α] {S : Sequent α}

/-- - [VS83] -/
theorem complete
    (h : ∀ {κ : Type u} [Nonempty κ] (M : Kripke.Model κ α), [M.IsFiniteGL] → [M.IsLinear] →
      M ⊧ S) : ⊢ᴳ[𝐆𝐋.𝟑] S := by
  by_contra hS
  have : Fact (⊬ᴳ[𝐆𝐋.𝟑] S) := ⟨hS⟩
  obtain ⟨x, hx⟩ := lindenbaum (BS := S) hS (by grind)
  obtain ⟨C, hxC, -, hchain, hC⟩ := (canonicalModel S).exists_linear_set
    (X := fun x ↦ (x.suc.prebox : Set (Formula α))) (Y := fun x ↦ (x.suc : Set (Formula α)))
    (fun _ hx ↦ by simpa [← Finset.coe_union] using canonicalModel.exists_rel hx) x
  have : Nonempty C := ⟨x, hxC⟩
  have := isLinear_restrict hchain
  have ht := @canonicalModel.truthlemma _ _ S _ C _
    fun y hy A hA ↦ hC y hy A (by simpa using hA)
  obtain ⟨D, hD, hxD⟩ := h ((canonicalModel S).restrict C) ⟨x, hxC⟩ fun B hB ↦ ht.1 (hx.ant hB)
  exact ht.2 (hx.suc hD) hxD

lemma iff_valid : ⊢ᴳ[𝐆𝐋.𝟑] S ↔ ∀ {κ : Type u} [Nonempty κ] (M : Kripke.Model κ α),
    [M.IsFiniteGL] → [M.IsLinear] → M ⊧ S :=
  ⟨fun h _ _ M _ _ ↦ sound M h, complete⟩

end Gentzen

end GLPoint3

end FFL.ProvabilityLogic

end
