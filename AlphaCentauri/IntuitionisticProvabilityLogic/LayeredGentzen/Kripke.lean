module

public import AlphaCentauri.IntuitionisticProvabilityLogic.LayeredGentzen.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Basic
public import Mathlib.Basic.Finite.Prod

/-!
# Kripke completeness of the layered sequent calculi

Soundness for gathering models, completeness for finite gathering models, and the admissibility of
cut and substitution.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Formula Kripke Kripke.Model Kripke.Model.World

/-! ### Soundness -/

namespace Kripke.Model.World

variable {κ α : Type*} [DecidableEq α] {M : Model κ α} {x : M.World} {Γ Δ : FormulaFinset α}
  {B : Formula α}

lemma forcesSequent_gather [M.IsGathering] (hx : IsAccessible x) (hB : B ∈ Γ)
    (h : x ⊩ (insert (□B) Γ ⟹ Δ)) : x ⊩ (Γ ⟹ Δ) := by
  intro hΓ
  obtain ⟨w, Rwx⟩ := hx
  exact h <| (Finset.forall_mem_insert _ _ _).mpr
    ⟨fun y Rxy ↦ (hΓ _ hB).mono (IsGathering.gathering Rwx Rxy), hΓ⟩

end Kripke.Model.World

namespace LayeredGentzen

section

variable {κ α : Type*} [DecidableEq α] {R : LayeredGentzen α} (M : Model κ α) [M.IsGathering]
  (h4 : .ruleK4 ∈ R → IsTrans _ M.MRel) (hGL : .ruleGL ∈ R → M.IsGL)
include h4 hGL

/-- A derivable sequent is forced at every world, if its level is `0`, and at every world that some
world sees, if its level is `1`. -/
lemma forcesSequent_of_provable {S : LayeredSequent 2 α} (h : R ⊢ S) (x : M.World)
    (hx : S.level = 1 → IsAccessible x) : x ⊩ S.toSequent := by
  induction (h : Derivable R S) generalizing x with
  | impR _ ih => exact validateSequent_impR (fun y ↦ ih y (by simp)) x
  | boxK _ ih => exact forcesSequent_boxK fun y Rxy ↦ ih y fun _ ↦ ⟨x, Rxy⟩
  | boxK4 hR _ ih =>
    have := h4 hR
    exact forcesSequent_boxK4 fun y Rxy ↦ ih y fun _ ↦ ⟨x, Rxy⟩
  | boxGL hR _ ih =>
    have := hGL hR
    exact forcesSequent_boxGL fun y Rxy ↦ ih y fun _ ↦ ⟨x, Rxy⟩
  | gather hB _ ih => exact forcesSequent_gather (hx rfl) hB (ih x hx)
  | _ => grind

theorem sound {Γ Δ : FormulaFinset α} (h : R ⊢ Γ ⟹[0] Δ) : M ⊧ (Γ ⟹ Δ) :=
  fun x ↦ forcesSequent_of_provable M h4 hGL h x (by simp)

end

variable {α : Type*} [DecidableEq α] {R : LayeredGentzen α} {BS : Sequent α} {A B : Formula α}

@[simp, grind .]
lemma not_provable_empty : R ⊬ ∅ ⟹[0] ∅ := by
  by_contra h
  have : (pointModel (α := α) fun _ ↦ False).IsGathering := ⟨by tauto⟩
  simpa [ForcesSequent] using sound (pointModel fun _ ↦ False) (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) h 0

/-! ### Completeness -/

/-- The subformulas of `BS` and their boxes. -/
def closure (BS : Sequent α) : FormulaFinset α := BS.subfmls ∪ BS.subfmls.box

lemma subfmls_subset_closure : BS.subfmls ⊆ closure BS := Finset.subset_union_left

@[grind →]
lemma mem_closure_subfmls (hA : A ∈ closure BS) (hB : B ∈ A.subfmls) : B ∈ closure BS := by
  rcases Finset.mem_union.mp hA with hA | hA
  · exact subfmls_subset_closure <| Sequent.mem_subfmls_subfmls hA hB
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_insert.mp (show B ∈ insert (□C) C.subfmls from hB) with rfl | hB
    · exact Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hC
    · exact subfmls_subset_closure <| Sequent.mem_subfmls_subfmls hC hB

lemma box_mem_closure_or_eq_box (hA : A ∈ closure BS) : □A ∈ closure BS ∨ ∃ B, A = □B := by
  rcases Finset.mem_union.mp hA with hA | hA
  · exact .inl <| Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hA
  · obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hA
    exact .inr ⟨B, rfl⟩

/-- The worlds of the canonical countermodel of `BS`: the underivable saturated sequents of formulas
in `closure BS`. At level `1`, the antecedent is closed under `□` inside `closure BS`. -/
structure SaturatedSequent (R : LayeredGentzen α) (BS : Sequent α) extends LayeredSequent 2 α where
  saturated : toSequent.Saturated
  subset_closure : ant ∪ suc ⊆ closure BS
  unprovable : R ⊬ toLayeredSequent
  box_mem_ant : level = 1 → ∀ A ∈ ant, □A ∈ closure BS → □A ∈ ant

namespace SaturatedSequent

variable {S : SaturatedSequent R BS}

@[grind .]
lemma not_mem_both : ¬(A ∈ S.ant ∧ A ∈ S.suc) := fun h ↦ S.unprovable (.union _ h.1 h.2)

@[grind .]
lemma bot_not_mem_ant : ⊥ ∉ S.ant := fun h ↦ S.unprovable (.botL_mem h)

lemma ext {S T : SaturatedSequent R BS} (ha : S.ant = T.ant) (hs : S.suc = T.suc)
    (hℓ : S.level = T.level) : S = T := by
  obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := S
  simp_all

instance : Finite (SaturatedSequent R BS) :=
  Finite.of_injective
    (β := (closure BS).powerset × (closure BS).powerset × Fin 2)
    (fun S ↦ (⟨S.ant, Finset.mem_powerset.mpr (by grind [S.subset_closure])⟩,
              ⟨S.suc, Finset.mem_powerset.mpr (by grind [S.subset_closure])⟩,
              S.level))
    (fun _ _ h ↦ ext (congrArg (·.1.val) h) (congrArg (·.2.1.val) h) (congrArg (·.2.2) h))

lemma lindenbaum {ℓ : Fin 2} {Γ Δ : FormulaFinset α} (h₀ : R ⊬ Γ ⟹[ℓ] Δ)
    (hS₀ : Γ ∪ Δ ⊆ closure BS) :
    ∃ S : SaturatedSequent R BS, (Γ ⟹ Δ) ⊆ S.toSequent ∧ S.level = ℓ := by
  obtain ⟨S, h₁, h₂, h₃, h₄, h₅⟩ := Sequent.exists_saturated (Derivable.isPropClosed ℓ)
    (fun _ hB _ hC ↦ mem_closure_subfmls hB hC) (S₀ := Γ ⟹ Δ) h₀ hS₀
  have h₆ : ℓ = 1 → ∀ A ∈ S.ant, □A ∈ closure BS → □A ∈ S.ant := by
    rintro rfl A hA hA'
    by_contra h
    exact h₂ <| .gather hA <| h₅ _ hA' h
  exact ⟨⟨⟨S, ℓ⟩, h₃, h₄, h₂, h₆⟩, h₁, rfl⟩

end SaturatedSequent

open SaturatedSequent

def countermodel (R : LayeredGentzen α) (BS : Sequent α) : Model (SaturatedSequent R BS) α where
  IRel' x y := x.ant ⊆ y.ant
  MRel' x y := x.ant.prebox ⊆ y.ant ∧ y.level = 1 ∧
    (.ruleK4 ∈ R → x.ant.prebox ⊆ y.ant.prebox) ∧ (.ruleGL ∈ R → x.ant.prebox ⊂ y.ant.prebox)
  Val' x a := #a ∈ x.ant
  iRel_refl _ := subset_rfl
  iRel_trans := Finset.Subset.trans
  val_persistent h ha := h ha
  mRel_of_iRel_mRel {x y z} h Ryz := by
    have h₁ : x.ant.prebox ⊆ y.ant.prebox := by grind
    exact ⟨h₁.trans Ryz.1, Ryz.2.1, fun hR ↦ h₁.trans (Ryz.2.2.1 hR),
      fun hR ↦ h₁.trans_ssubset (Ryz.2.2.2 hR)⟩

namespace countermodel

variable {x : (countermodel R BS).World}

lemma isTrans (hR : .ruleK4 ∈ R ∨ .ruleGL ∈ R) : IsTrans _ (countermodel R BS).MRel where
  trans x y z Rxy Ryz := by
    have h₁ : x.ant.prebox ⊆ y.ant.prebox := hR.elim Rxy.2.2.1 fun hR ↦ (Rxy.2.2.2 hR).subset
    exact ⟨h₁.trans Ryz.1, Ryz.2.1, fun hR ↦ h₁.trans (Ryz.2.2.1 hR),
      fun hR ↦ h₁.trans_ssubset (Ryz.2.2.2 hR)⟩

lemma isGL (hR : .ruleGL ∈ R) : (countermodel R BS).IsGL := by
  have := isTrans (BS := BS) (.inr hR)
  have : Std.Irrefl (countermodel R BS).MRel := ⟨fun _ h ↦ (h.2.2.2 hR).ne rfl⟩
  have : Finite (countermodel R BS).World := inferInstanceAs (Finite (SaturatedSequent R BS))
  exact { }

instance : (countermodel R BS).IsGathering where
  gathering {x y z} Rxy Ryz := by
    intro A hA
    have hA' : A ∈ closure BS := y.subset_closure (Finset.mem_union_left _ hA)
    rcases box_mem_closure_or_eq_box hA' with h | ⟨B, rfl⟩
    · exact Ryz.1 <| FormulaFinset.mem_prebox.mpr <| y.box_mem_ant Rxy.2.1 A hA h
    · exact z.box_mem_ant Ryz.2.1 B (Ryz.1 <| FormulaFinset.mem_prebox.mpr hA) hA'

lemma exists_iRel_of_imp_mem_suc (h : A 🡒 B ∈ x.suc) : ∃ y, x ≼ y ∧ A ∈ y.ant ∧ B ∈ y.suc := by
  have h₀ : R ⊬ insert A x.ant ⟹[0] {B} := fun hp ↦ x.unprovable <| .wkR (.impR hp) (by simpa)
  have hx := x.subset_closure
  have hAB : A 🡒 B ∈ closure BS := hx (by grind)
  have hA : A ∈ closure BS := mem_closure_subfmls hAB mem_subfmls_imp_left
  have hB : B ∈ closure BS := mem_closure_subfmls hAB mem_subfmls_imp_right
  obtain ⟨y, hy, -⟩ := lindenbaum (BS := BS) h₀ (by grind)
  exact ⟨y, (Finset.subset_insert _ _).trans hy.ant, hy.ant (by simp), hy.suc (by simp)⟩

lemma exists_mRel_of_box_mem_suc (h : □A ∈ x.suc) : ∃ y, x ⊏ y ∧ A ∈ y.suc := by
  have hx := x.subset_closure
  have hA : A ∈ closure BS := mem_closure_subfmls (hx (by grind)) mem_subfmls_box
  have hΓ : x.ant.prebox ∪ x.ant.prebox.box ⊆ closure BS := by
    intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · exact mem_closure_subfmls (hx (by grind)) mem_subfmls_box
    · exact hx <| Finset.mem_union_left _ <| FormulaFinset.box_prebox_subset hB
  have h₀ : R ⊬ x.ant.prebox.box ⟹[x.level] {□A} := fun hp ↦
    x.unprovable <| .wk hp FormulaFinset.box_prebox_subset (by simpa)
  have h₁ {y : SaturatedSequent R BS} (hy : x.ant.prebox ∪ x.ant.prebox.box ⊆ y.ant) :
      x.ant.prebox ⊆ y.ant.prebox := fun B hB ↦
    FormulaFinset.mem_prebox.mpr <| hy <| Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hB
  by_cases hGL : .ruleGL ∈ R
  · obtain ⟨y, hy, hℓ⟩ := lindenbaum (BS := BS) (fun hp ↦ h₀ (.boxGL hGL hp)) (by grind)
    have h₂ : x.ant.prebox ∪ x.ant.prebox.box ⊆ y.ant := (Finset.subset_insert _ _).trans hy.ant
    have h₃ : x.ant.prebox ⊂ y.ant.prebox := Finset.ssubset_iff_subset_ne.mpr ⟨h₁ h₂, by
      intro h₄
      have h₅ : A ∈ y.ant.prebox := FormulaFinset.mem_prebox.mpr <| hy.ant (by simp)
      exact not_mem_both (S := x) ⟨FormulaFinset.mem_prebox.mp (h₄ ▸ h₅), h⟩⟩
    exact ⟨y, ⟨Finset.subset_union_left.trans h₂, hℓ, fun _ ↦ h₁ h₂, fun _ ↦ h₃⟩, hy.suc (by simp)⟩
  by_cases hK4 : .ruleK4 ∈ R
  · obtain ⟨y, hy, hℓ⟩ := lindenbaum (BS := BS) (fun hp ↦ h₀ (.boxK4 hK4 hp)) (by grind)
    exact ⟨y, ⟨Finset.subset_union_left.trans hy.ant, hℓ, fun _ ↦ h₁ hy.ant, (absurd · hGL)⟩,
      hy.suc (by simp)⟩
  · obtain ⟨y, hy, hℓ⟩ := lindenbaum (BS := BS) (fun hp ↦ h₀ (.boxK hp)) (by grind)
    exact ⟨y, ⟨hy.ant, hℓ, (absurd · hK4), (absurd · hGL)⟩, hy.suc (by simp)⟩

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

variable {α : Type u} [DecidableEq α] {R : LayeredGentzen α} {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ : FormulaFinset α}
  {A : Formula α}

theorem complete
    (h : ∀ {κ : Type u} [Finite κ] (M : Model κ α) [M.IsGathering],
      (.ruleK4 ∈ R → IsTrans _ M.MRel) → (.ruleGL ∈ R → M.IsGL) → M ⊧ (Γ ⟹ Δ)) :
    R ⊢ Γ ⟹[0] Δ := by
  by_contra hS
  obtain ⟨x, hS₀, -⟩ := lindenbaum (BS := Γ ⟹ Δ) hS <|
    (Sequent.subset_subfmls (S := Γ ⟹ Δ)).trans subfmls_subset_closure
  obtain ⟨D, hD, hxD⟩ := h (countermodel R (Γ ⟹ Δ)) (fun hR ↦ countermodel.isTrans (.inl hR))
    countermodel.isGL x fun C hC ↦ countermodel.truthlemma.1 (hS₀.ant hC)
  exact countermodel.truthlemma.2 (hS₀.suc hD) hxD

lemma iff_valid : R ⊢ Γ ⟹[0] Δ ↔
    ∀ {κ : Type u} [Finite κ] (M : Model κ α) [M.IsGathering],
      (.ruleK4 ∈ R → IsTrans _ M.MRel) → (.ruleGL ∈ R → M.IsGL) → M ⊧ (Γ ⟹ Δ) :=
  ⟨fun h _ _ M _ h4 hGL ↦ sound M h4 hGL h, complete⟩

theorem cut (h₁ : R ⊢ Γ₁ ⟹[0] insert A Δ₁) (h₂ : R ⊢ insert A Γ₂ ⟹[0] Δ₂) :
    R ⊢ Γ₁ ∪ Γ₂ ⟹[0] Δ₁ ∪ Δ₂ :=
  complete fun M _ h4 hGL x ↦
    forcesSequent_cut (sound M h4 hGL h₁ x) (sound M h4 hGL h₂ x)

lemma subst (s : Substitution α α) (h : R ⊢ Γ ⟹[0] Δ) :
    R ⊢ Γ.image (·⟦s⟧) ⟹[0] Δ.image (·⟦s⟧) := by
  apply complete
  intro _ _ M _ h4 hGL x hx
  obtain ⟨D, hD, hxD⟩ := sound (M.subst s) h4
    (fun hR ↦ have := hGL hR; inferInstance) h x fun C hC ↦
      forces_subst.mpr (hx _ (Finset.mem_image_of_mem _ hC))
  exact ⟨_, Finset.mem_image_of_mem _ hD, forces_subst.mp hxD⟩

end LayeredGentzen

end FFL.IntuitionisticProvabilityLogic

end
