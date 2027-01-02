module

public import AlphaCentauri.ModalLogic.Gentzen.Basic
public import Foundation.ProvabilityLogic.Kripke.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Finite.Prod

/-!
# Kripke completeness of the sequent calculi of normal modal logics
-/

@[expose] public section

namespace FFL

open ProvabilityLogic Kripke Kripke.Model Kripke.Model.World

/-! ### Soundness -/

namespace ProvabilityLogic.Kripke.Model

variable {κ α : Type*} [Nonempty κ] [DecidableEq α] {M : Model κ α} {Γ Δ : FormulaFinset α}
         {A : Formula α}

lemma validateSequent_boxK (h : M ⊧ (Γ ⟹ {A})) : M ⊧ (Γ.box ⟹ {□A}) := by
  apply validateSequent_singleton_iff.mpr
  intro x hx y Rxy
  apply validateSequent_singleton_iff.mp h y
  exact fun C hC ↦ hx _ (Finset.mem_image_of_mem _ hC) y Rxy

lemma validateSequent_boxK4 [IsTrans _ M.Rel] (h : M ⊧ (Γ ∪ Γ.box ⟹ {A})) :
    M ⊧ (Γ.box ⟹ {□A}) := by
  apply validateSequent_singleton_iff.mpr
  intro x hx y Rxy
  apply validateSequent_singleton_iff.mp h y
  simp only [Finset.mem_union, Finset.mem_image]
  rintro C (hC | ⟨C, hC, rfl⟩)
  · exact hx _ (Finset.mem_image_of_mem _ hC) y Rxy
  · exact fun z Ryz ↦ hx _ (Finset.mem_image_of_mem _ hC) z (IsTrans.trans _ _ _ Rxy Ryz)

lemma validateSequent_boxT [Std.Refl M.Rel] (h : M ⊧ (insert A Γ ⟹ Δ)) :
    M ⊧ (insert (□A) Γ ⟹ Δ) := by
  intro x hx
  apply h x
  simp only [Finset.mem_insert]
  rintro C (rfl | hC)
  · exact hx _ (Finset.mem_insert_self _ _) x (Std.Refl.refl x)
  · exact hx C (Finset.mem_insert_of_mem hC)

end ProvabilityLogic.Kripke.Model

namespace ModalLogic.Gentzen

theorem sound {κ α : Type*} [Nonempty κ] [DecidableEq α] {R : Gentzen α} {S : Sequent α}
    (M : Model κ α) (h4 : .ruleK4 ∈ R → IsTrans _ M.Rel) (hT : .ruleT ∈ R → Std.Refl M.Rel)
    (h : R ⊢ S) : M ⊧ S := by
  induction (h : Derivable R S) with
  | boxK _ ih => exact validateSequent_boxK ih
  | boxK4 hR _ ih =>
    have := h4 hR
    exact validateSequent_boxK4 ih
  | boxT hR _ ih =>
    have := hT hR
    exact validateSequent_boxT ih
  | _ => grind

/-! ### Completeness -/

variable {α : Type*} [DecidableEq α] {R : Gentzen α} {BS : Sequent α} {A : Formula α}

/-- The worlds of the canonical countermodel of `BS`. -/
structure SaturatedSequent (R : Gentzen α) (BS : Sequent α) extends Sequent α where
  saturated : toSequent.Saturated
  boxT_closed : .ruleT ∈ R → ∀ {A}, □A ∈ ant → A ∈ ant
  subset_subfmls : ant ∪ suc ⊆ BS.subfmls
  unprovable : R ⊬ toSequent

namespace SaturatedSequent

variable {S : SaturatedSequent R BS}

lemma not_mem_both : ¬(A ∈ S.ant ∧ A ∈ S.suc) := fun h ↦ S.unprovable (.union h.1 h.2)

lemma bot_not_mem_ant : ⊥ ∉ S.ant := fun h ↦ S.unprovable (.botL_mem h)

lemma ext {S T : SaturatedSequent R BS} (ha : S.ant = T.ant) (hs : S.suc = T.suc) : S = T := by
  obtain ⟨⟨_, _⟩, _⟩ := S
  simp_all

instance : Finite (SaturatedSequent R BS) :=
  Finite.of_injective
    (β := BS.subfmls.powerset × BS.subfmls.powerset)
    (fun S ↦ (⟨S.ant, Finset.mem_powerset.mpr (by grind [S.subset_subfmls])⟩,
              ⟨S.suc, Finset.mem_powerset.mpr (by grind [S.subset_subfmls])⟩))
    (fun _ _ h ↦ ext (congrArg (·.1.val) h) (congrArg (·.2.val) h))

lemma lindenbaum {S₀ : Sequent α} (h₀ : R ⊬ S₀) (hS₀ : S₀.ant ∪ S₀.suc ⊆ BS.subfmls) :
    ∃ S : SaturatedSequent R BS, S₀ ⊆ S.toSequent := by
  obtain ⟨S, h₁, h₂, h₃, h₄, h₅⟩ := Sequent.exists_saturated Derivable.isImpClosed h₀ hS₀
  exact ⟨⟨S, h₃, fun hR ↦ h₅ (.boxT hR), h₄, h₂⟩, h₁⟩

instance [Fact (R ⊬ BS)] : Nonempty (SaturatedSequent R BS) :=
  (lindenbaum (S₀ := BS) Fact.out (by grind)).nonempty

end SaturatedSequent

open SaturatedSequent

def countermodel (R : Gentzen α) (BS : Sequent α) [Fact (R ⊬ BS)] :
    Model (SaturatedSequent R BS) α where
  Val' x a := #a ∈ x.ant
  Rel' x y := x.ant.prebox ⊆ y.ant ∧ (.ruleK4 ∈ R → x.ant.prebox ⊆ y.ant.prebox)

namespace countermodel

variable [Fact (R ⊬ BS)] {x : (countermodel R BS).World}

lemma isTrans (hR : .ruleK4 ∈ R) : IsTrans _ (countermodel R BS).Rel where
  trans _ _ _ Rxy Ryz := ⟨(Rxy.2 hR).trans Ryz.1, fun _ ↦ (Rxy.2 hR).trans (Ryz.2 hR)⟩

lemma refl (hR : .ruleT ∈ R) : Std.Refl (countermodel R BS).Rel where
  refl x := ⟨fun _ h ↦ x.boxT_closed hR (FormulaFinset.mem_prebox.mp h), fun _ ↦ subset_rfl⟩

lemma exists_rel_of_box_mem_suc (h : □A ∈ x.suc) : ∃ y, x ≺ y ∧ A ∈ y.suc := by
  have hx := x.subset_subfmls
  have hA : A ∈ BS.subfmls := Sequent.mem_subfmls_subfmls (hx (by grind)) Formula.mem_subfmls_box
  have hΓ : x.ant.prebox ∪ x.ant.prebox.box ⊆ BS.subfmls := by
    intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · exact Sequent.mem_subfmls_subfmls (hx (by grind)) Formula.mem_subfmls_box
    · exact hx <| Finset.mem_union_left _ <| FormulaFinset.box_prebox_subset hB
  have hbox : R ⊬ x.ant.prebox.box ⟹ {□A} := fun hp ↦
    x.unprovable <| .wk hp FormulaFinset.box_prebox_subset (by simpa using h)
  by_cases h4 : .ruleK4 ∈ R
  · obtain ⟨y, hy⟩ := lindenbaum (BS := BS) (fun hp ↦ hbox (.boxK4 h4 hp)) (by grind)
    have h₁ : x.ant.prebox ⊆ y.ant.prebox := fun B hB ↦
      FormulaFinset.mem_prebox.mpr <| hy.ant <| Finset.mem_union_right _ <|
        Finset.mem_image_of_mem _ hB
    exact ⟨y, ⟨Finset.subset_union_left.trans hy.ant, fun _ ↦ h₁⟩, hy.suc (by simp)⟩
  · obtain ⟨y, hy⟩ := lindenbaum (BS := BS) (fun hp ↦ hbox (.boxK hp)) (by grind)
    exact ⟨y, ⟨hy.ant, (absurd · h4)⟩, hy.suc (by simp)⟩

lemma truthlemma : (A ∈ x.ant → x ⊩ A) ∧ (A ∈ x.suc → x ⊮ A) := by
  induction A generalizing x with
  | atom a => exact ⟨id, fun h hf ↦ not_mem_both ⟨hf, h⟩⟩
  | falsum => exact ⟨fun h ↦ absurd h bot_not_mem_ant, fun _ ↦ id⟩
  | imp A B ihA ihB => exact x.saturated.truth_imp ihA ihB
  | box A ih =>
    constructor
    · exact fun h y Rxy ↦ ih.1 <| Rxy.1 (by simpa)
    · intro h
      obtain ⟨y, Rxy, hy⟩ := exists_rel_of_box_mem_suc h
      exact not_forces_box.mpr ⟨y, Rxy, ih.2 hy⟩

end countermodel

universe u

variable {α : Type u} [DecidableEq α] {R : Gentzen α} {S : Sequent α}

theorem complete
    (h : ∀ {κ : Type u} [Nonempty κ] [Finite κ] (M : Model κ α),
      (.ruleK4 ∈ R → IsTrans _ M.Rel) → (.ruleT ∈ R → Std.Refl M.Rel) → M ⊧ S) :
    R ⊢ S := by
  by_contra hS
  have : Fact (R ⊬ S) := ⟨hS⟩
  obtain ⟨x, hS₀⟩ := lindenbaum (BS := S) hS (by grind)
  obtain ⟨D, hD, hxD⟩ := h (countermodel R S) countermodel.isTrans countermodel.refl x
    fun C hC ↦ countermodel.truthlemma.1 (hS₀.ant hC)
  exact countermodel.truthlemma.2 (hS₀.suc hD) hxD

variable {Γ₁ Γ₂ Δ₁ Δ₂ : FormulaFinset α} {A : Formula α}

theorem cut (h₁ : R ⊢ Γ₁ ⟹ insert A Δ₁) (h₂ : R ⊢ insert A Γ₂ ⟹ Δ₂) :
    R ⊢ Γ₁ ∪ Γ₂ ⟹ Δ₁ ∪ Δ₂ :=
  complete fun M h4 hT x ↦ forcesSequent_cut (sound M h4 hT h₁ x) (sound M h4 hT h₂ x)

end ModalLogic.Gentzen

end FFL

end
