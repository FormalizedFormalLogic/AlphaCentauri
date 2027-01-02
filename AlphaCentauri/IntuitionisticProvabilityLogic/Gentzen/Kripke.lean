module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Gentzen.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Perfect
public import Mathlib.Basic.Finite.Prod

/-!
# Kripke completeness of the sequent calculi of intuitionistic provability logics

Soundness, completeness for finite models, and the admissibility of cut and substitution.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Formula Kripke Kripke.Model Kripke.Model.World

/-! ### Soundness -/

namespace Gentzen

theorem sound {κ α : Type*} [DecidableEq α] {R : Gentzen α} {S : Sequent α} (M : Model κ α)
    (h4 : .ruleK4 ∈ R → IsTrans _ M.MRel) (hGL : .ruleGL ∈ R → M.IsGL)
    (hSL : .ruleSL ∈ R → M.IsPerfect) (h : R ⊢ S) : M ⊧ S := by
  induction (h : Derivable R S) with
  | boxK _ ih => exact fun _ ↦ forcesSequent_boxK fun y _ ↦ ih y
  | boxK4 hR _ ih =>
    have := h4 hR
    exact fun _ ↦ forcesSequent_boxK4 fun y _ ↦ ih y
  | boxGL hR _ ih =>
    have := hGL hR
    exact fun _ ↦ forcesSequent_boxGL fun y _ ↦ ih y
  | boxSL hR _ ih =>
    have := hSL hR
    exact fun _ ↦ forcesSequent_boxSL fun y _ ↦ ih y
  | _ => grind

variable {α : Type*} [DecidableEq α] {R : Gentzen α} {BS : Sequent α} {A B : Formula α}

@[simp, grind .]
lemma not_provable_empty : R ⊬ ∅ ⟹ ∅ := by
  by_contra h
  simpa [ForcesSequent] using sound (pointModel fun _ ↦ False) (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) h 0

/-! ### Completeness -/

/-- The worlds of the canonical countermodel of `BS`: the underivable saturated sequents of
subformulas of `BS`. -/
structure SaturatedSequent (R : Gentzen α) (BS : Sequent α) extends Sequent α where
  saturated : toSequent.Saturated
  subset_subfmls : ant ∪ suc ⊆ BS.subfmls
  unprovable : R ⊬ toSequent

namespace SaturatedSequent

variable {S : SaturatedSequent R BS}

@[grind .]
lemma not_mem_both : ¬(A ∈ S.ant ∧ A ∈ S.suc) := fun h ↦ S.unprovable (.union _ h.1 h.2)

@[grind .]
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
  obtain ⟨S, h₁, h₂, h₃, h₄, -⟩ := Sequent.exists_saturated Derivable.isPropClosed
    (fun _ hB _ hC ↦ Sequent.mem_subfmls_subfmls hB hC) h₀ hS₀
  exact ⟨⟨S, h₃, h₄, h₂⟩, h₁⟩

end SaturatedSequent

open SaturatedSequent

def countermodel (R : Gentzen α) (BS : Sequent α) : Model (SaturatedSequent R BS) α where
  IRel' x y := x.ant ⊆ y.ant
  MRel' x y := x.ant.prebox ⊆ y.ant ∧
    (.ruleK4 ∈ R → x.ant.prebox ⊆ y.ant.prebox) ∧ (.ruleGL ∈ R → x.ant.prebox ⊂ y.ant.prebox) ∧
    (.ruleSL ∈ R → x.ant ⊆ y.ant ∧ x.ant.prebox ⊂ y.ant.prebox)
  Val' x a := #a ∈ x.ant
  iRel_refl _ := subset_rfl
  iRel_trans := Finset.Subset.trans
  val_persistent h ha := h ha
  mRel_of_iRel_mRel {x y z} h Ryz := by
    have h₁ : x.ant.prebox ⊆ y.ant.prebox := by grind
    exact ⟨h₁.trans Ryz.1, fun hR ↦ h₁.trans (Ryz.2.1 hR),
      fun hR ↦ h₁.trans_ssubset (Ryz.2.2.1 hR),
      fun hR ↦ ⟨h.trans (Ryz.2.2.2 hR).1, h₁.trans_ssubset (Ryz.2.2.2 hR).2⟩⟩

namespace countermodel

variable {x : (countermodel R BS).World}

lemma isTrans (hR : .ruleK4 ∈ R ∨ .ruleGL ∈ R) : IsTrans _ (countermodel R BS).MRel where
  trans x y z Rxy Ryz := by
    have h₁ : x.ant.prebox ⊆ y.ant.prebox := hR.elim Rxy.2.1 fun hR ↦ (Rxy.2.2.1 hR).subset
    exact ⟨h₁.trans Ryz.1, fun hR ↦ h₁.trans (Ryz.2.1 hR),
      fun hR ↦ h₁.trans_ssubset (Ryz.2.2.1 hR),
      fun hR ↦ ⟨(Rxy.2.2.2 hR).1.trans (Ryz.2.2.2 hR).1, h₁.trans_ssubset (Ryz.2.2.2 hR).2⟩⟩

lemma isGL (hR : .ruleGL ∈ R) : (countermodel R BS).IsGL := by
  have := isTrans (BS := BS) (.inr hR)
  have : Std.Irrefl (countermodel R BS).MRel := ⟨fun _ h ↦ (h.2.2.1 hR).ne rfl⟩
  have : Finite (countermodel R BS).World := inferInstanceAs (Finite (SaturatedSequent R BS))
  exact { }

lemma isPerfect (hR : .ruleSL ∈ R) : (countermodel R BS).IsPerfect := by
  have h₁ : ∀ {x y : (countermodel R BS).World}, x ⊏ y → x ≼ y := fun h ↦ (h.2.2.2 hR).1
  have : IsTrans _ (countermodel R BS).MRel :=
    ⟨fun _ _ _ Rxy Ryz ↦ (countermodel R BS).mRel_of_iRel_mRel (h₁ Rxy) Ryz⟩
  have : Std.Irrefl (countermodel R BS).MRel := ⟨fun _ h ↦ (h.2.2.2 hR).2.ne rfl⟩
  have : Finite (countermodel R BS).World := inferInstanceAs (Finite (SaturatedSequent R BS))
  exact {
    mRel_of_mRel_iRel := by
      intro x y z Rxy Ryz
      have h₂ : y.ant ⊆ z.ant := Ryz
      have h₃ : y.ant.prebox ⊆ z.ant.prebox := by grind
      exact ⟨Rxy.1.trans Ryz, fun hR ↦ (Rxy.2.1 hR).trans h₃,
        fun hR ↦ (Rxy.2.2.1 hR).trans_subset h₃,
        fun hR ↦ ⟨(Rxy.2.2.2 hR).1.trans Ryz, (Rxy.2.2.2 hR).2.trans_subset h₃⟩⟩
    cwf := Finite.converseWellFounded_of_trans_of_irrefl
    iRel_of_mRel := h₁ }

lemma exists_iRel_of_imp_mem_suc (h : A 🡒 B ∈ x.suc) : ∃ y, x ≼ y ∧ A ∈ y.ant ∧ B ∈ y.suc := by
  have h₀ : R ⊬ insert A x.ant ⟹ {B} := fun hp ↦ x.unprovable <| .wkR (.impR hp) (by simpa)
  have hx := x.subset_subfmls
  have hAB : A 🡒 B ∈ BS.subfmls := hx (by grind)
  have hA : A ∈ BS.subfmls := Sequent.mem_subfmls_subfmls hAB mem_subfmls_imp_left
  have hB : B ∈ BS.subfmls := Sequent.mem_subfmls_subfmls hAB mem_subfmls_imp_right
  obtain ⟨y, hy⟩ := lindenbaum (BS := BS) h₀ (by grind)
  exact ⟨y, (Finset.subset_insert _ _).trans hy.ant, hy.ant (by simp), hy.suc (by simp)⟩

lemma exists_mRel_of_box_mem_suc (h : □A ∈ x.suc) : ∃ y, x ⊏ y ∧ A ∈ y.suc := by
  have hx := x.subset_subfmls
  have hA : A ∈ BS.subfmls := Sequent.mem_subfmls_subfmls (hx (by grind)) mem_subfmls_box
  have hΓ : x.ant.prebox ∪ x.ant.prebox.box ⊆ BS.subfmls := by
    intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · exact Sequent.mem_subfmls_subfmls (hx (by grind)) mem_subfmls_box
    · exact hx <| Finset.mem_union_left _ <| FormulaFinset.box_prebox_subset hB
  have h₀ : R ⊬ x.ant.prebox.box ⟹ {□A} := fun hp ↦
    x.unprovable <| .wk hp FormulaFinset.box_prebox_subset (by simpa)
  have h₁ {y : SaturatedSequent R BS} (hy : x.ant.prebox ∪ x.ant.prebox.box ⊆ y.ant) :
      x.ant.prebox ⊆ y.ant.prebox := fun B hB ↦
    FormulaFinset.mem_prebox.mpr <| hy <| Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hB
  have h₆ {y : SaturatedSequent R BS} (h₁ : x.ant.prebox ⊆ y.ant.prebox) (h₂ : □A ∈ y.ant) :
      x.ant.prebox ⊂ y.ant.prebox := by
    apply Finset.ssubset_iff_subset_ne.mpr ∘ And.intro h₁
    intro h₃
    have h₄ : A ∈ x.ant.prebox := h₃ ▸ FormulaFinset.mem_prebox.mpr h₂
    exact not_mem_both (S := x) ⟨FormulaFinset.mem_prebox.mp h₄, h⟩
  by_cases hSL : .ruleSL ∈ R
  · have h₂ : insert (□A) (x.ant ∪ x.ant.prebox) ∪ {A} ⊆ BS.subfmls := by grind
    obtain ⟨y, hy⟩ := lindenbaum (BS := BS)
      (fun hp ↦ x.unprovable <| .wkR (.boxSL hSL hp) (by simpa)) h₂
    have h₃ : x.ant ∪ x.ant.prebox ⊆ y.ant := (Finset.subset_insert _ _).trans hy.ant
    have h₄ : x.ant ⊆ y.ant := Finset.subset_union_left.trans h₃
    have h₅ : x.ant.prebox ⊂ y.ant.prebox := h₆ (by grind) (hy.ant (by simp))
    use y, ⟨Finset.subset_union_right.trans h₃, fun _ ↦ h₅.subset, fun _ ↦ h₅, fun _ ↦ ⟨h₄, h₅⟩⟩
    exact hy.suc (by simp)
  by_cases hGL : .ruleGL ∈ R
  · obtain ⟨y, hy⟩ := lindenbaum (BS := BS) (fun hp ↦ h₀ (.boxGL hGL hp)) (by grind)
    have h₂ : x.ant.prebox ∪ x.ant.prebox.box ⊆ y.ant := (Finset.subset_insert _ _).trans hy.ant
    have h₃ : x.ant.prebox ⊂ y.ant.prebox := h₆ (h₁ h₂) (hy.ant (by simp))
    exact ⟨y, ⟨Finset.subset_union_left.trans h₂, fun _ ↦ h₁ h₂, fun _ ↦ h₃, (absurd · hSL)⟩,
      hy.suc (by simp)⟩
  by_cases hK4 : .ruleK4 ∈ R
  · obtain ⟨y, hy⟩ := lindenbaum (BS := BS) (fun hp ↦ h₀ (.boxK4 hK4 hp)) (by grind)
    have h₂ : x.ant.prebox ⊆ y.ant := Finset.subset_union_left.trans hy.ant
    use y, ⟨h₂, fun _ ↦ h₁ hy.ant, (absurd · hGL), (absurd · hSL)⟩
    exact hy.suc (by simp)
  · obtain ⟨y, hy⟩ := lindenbaum (BS := BS) (fun hp ↦ h₀ (.boxK hp)) (by grind)
    exact ⟨y, ⟨hy.ant, (absurd · hK4), (absurd · hGL), (absurd · hSL)⟩, hy.suc (by simp)⟩

lemma truthlemma : (A ∈ x.ant → x ⊩ A) ∧ (A ∈ x.suc → x ⊮ A) := by
  induction A generalizing x with
  | atom a => exact ⟨id, fun h hf ↦ not_mem_both ⟨hf, h⟩⟩
  | falsum => exact ⟨fun h ↦ absurd h bot_not_mem_ant, fun _ ↦ id⟩
  | and A B ihA ihB =>
    constructor
    · intro h
      obtain ⟨hA, hB⟩ := x.saturated.andL h
      exact ⟨ihA.1 hA, ihB.1 hB⟩
    · rintro h ⟨hA, hB⟩
      exact (x.saturated.andR h).elim (fun h ↦ ihA.2 h hA) (fun h ↦ ihB.2 h hB)
  | or A B ihA ihB =>
    constructor
    · exact fun h ↦ (x.saturated.orL h).imp ihA.1 ihB.1
    · intro h hAB
      obtain ⟨hA, hB⟩ := x.saturated.orR h
      exact hAB.elim (ihA.2 hA) (ihB.2 hB)
  | imp A B ihA ihB =>
    constructor
    · intro h y Rxy hA
      exact (y.saturated.impL (Rxy h)).elim (fun h ↦ absurd hA (ihA.2 h)) ihB.1
    · intro h hAB
      obtain ⟨y, Rxy, hA, hB⟩ := exists_iRel_of_imp_mem_suc h
      exact ihB.2 hB <| hAB y Rxy <| ihA.1 hA
  | box A ih =>
    constructor
    · exact fun h y Rxy ↦ ih.1 <| Rxy.1 (by simpa)
    · intro h
      obtain ⟨y, Rxy, hy⟩ := exists_mRel_of_box_mem_suc h
      exact not_forces_box.mpr ⟨y, Rxy, ih.2 hy⟩

end countermodel

universe u

variable {α : Type u} [DecidableEq α] {R : Gentzen α} {S : Sequent α}
  {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ : FormulaFinset α} {A : Formula α}

theorem complete
    (h : ∀ {κ : Type u} [Finite κ] (M : Model κ α), (.ruleK4 ∈ R → IsTrans _ M.MRel) →
      (.ruleGL ∈ R → M.IsGL) → (.ruleSL ∈ R → M.IsPerfect) → M ⊧ S) :
    R ⊢ S := by
  by_contra hS
  obtain ⟨x, hS₀⟩ := lindenbaum (BS := S) hS Sequent.subset_subfmls
  obtain ⟨D, hD, hxD⟩ := h (countermodel R S) (fun hR ↦ countermodel.isTrans (.inl hR))
    countermodel.isGL countermodel.isPerfect x fun C hC ↦ countermodel.truthlemma.1 (hS₀.ant hC)
  exact countermodel.truthlemma.2 (hS₀.suc hD) hxD

lemma iff_valid : R ⊢ S ↔
    ∀ {κ : Type u} [Finite κ] (M : Model κ α), (.ruleK4 ∈ R → IsTrans _ M.MRel) →
      (.ruleGL ∈ R → M.IsGL) → (.ruleSL ∈ R → M.IsPerfect) → M ⊧ S :=
  ⟨fun h _ _ M h4 hGL hSL ↦ sound M h4 hGL hSL h, complete⟩

theorem cut (h₁ : R ⊢ Γ₁ ⟹ insert A Δ₁) (h₂ : R ⊢ insert A Γ₂ ⟹ Δ₂) :
    R ⊢ Γ₁ ∪ Γ₂ ⟹ Δ₁ ∪ Δ₂ :=
  complete fun M h4 hGL hSL x ↦
    forcesSequent_cut (sound M h4 hGL hSL h₁ x) (sound M h4 hGL hSL h₂ x)

lemma subst (s : Substitution α α) (h : R ⊢ Γ ⟹ Δ) :
    R ⊢ Γ.image (·⟦s⟧) ⟹ Δ.image (·⟦s⟧) := by
  apply complete
  intro _ _ M h4 hGL hSL x hx
  obtain ⟨D, hD, hxD⟩ := sound (M.subst s) h4
    (fun hR ↦ have := hGL hR; inferInstance) (fun hR ↦ have := hSL hR; inferInstance) h x fun C hC ↦
      forces_subst.mpr (hx _ (Finset.mem_image_of_mem _ hC))
  exact ⟨_, Finset.mem_image_of_mem _ hD, forces_subst.mp hxD⟩

end Gentzen

end FFL.IntuitionisticProvabilityLogic

end
