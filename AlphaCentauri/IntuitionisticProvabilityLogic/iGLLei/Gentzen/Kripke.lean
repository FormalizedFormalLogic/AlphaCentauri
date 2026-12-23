module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLLei.Gentzen.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Basic
public import Mathlib.Basic.Finite.Prod

/-!
# Kripke completeness of the sequent calculus of `iGL + Lei`

Soundness for gathering models, and completeness for finite gathering models.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Formula Kripke Kripke.Model Kripke.Model.World

namespace iGLLei

/-! ### Soundness -/

namespace Gentzen

variable {α : Type*} [DecidableEq α] {Γ Δ : FormulaFinset α} {κ : Type*}

private lemma sound_aux (M : Kripke.Model κ α) [M.IsGL] [M.IsGathering] {T : LayeredSequent 2 α}
    (h : ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] T) : ∀ x : M.World, (T.level = 1 → ∃ w, w ⊏ x) → x ⊩ T.toSequent := by
  induction h with
  | axm => exact fun _ _ ↦ forcesSequent_axm
  | botL => exact fun _ _ ↦ forcesSequent_botL
  | wkL _ hΓ ih => exact fun x hx ↦ forcesSequent_wkL (ih x hx) hΓ
  | wkR _ hΔ ih => exact fun x hx ↦ forcesSequent_wkR (ih x hx) hΔ
  | andL _ ih => exact fun x hx ↦ forcesSequent_andL (ih x hx)
  | andR _ _ ih₁ ih₂ => exact fun x hx ↦ forcesSequent_andR (ih₁ x hx) (ih₂ x hx)
  | orL _ _ ih₁ ih₂ => exact fun x hx ↦ forcesSequent_orL (ih₁ x hx) (ih₂ x hx)
  | orR _ ih => exact fun x hx ↦ forcesSequent_orR (ih x hx)
  | impL _ _ ih₁ ih₂ => exact fun x hx ↦ forcesSequent_impL (ih₁ x hx) (ih₂ x hx)
  | impR _ ih => exact fun x _ ↦ validateSequent_impR (fun y ↦ ih y (by simp)) x
  | @boxGL _ Γ A _ ih =>
    intro x _ hx
    have hΓ : ∀ C ∈ Γ, x ⊩ □C := fun C hC ↦ hx _ (Finset.mem_image_of_mem _ hC)
    use □A, Finset.mem_singleton_self _
    by_contra hA
    obtain ⟨y, Rxy, hy⟩ := not_forces_box.mp hA
    obtain ⟨t, ⟨Rxt, ht⟩, tmax⟩ := M.terminalOf {y | x ⊏ y ∧ y ⊮ A} ⟨y, Rxy, hy⟩
    obtain ⟨C, hC, htC⟩ := ih t (fun _ ↦ ⟨x, Rxt⟩) <| by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      rintro C (rfl | hC | ⟨C, hC, rfl⟩)
      · exact fun z Rtz ↦ by_contra fun hz ↦ tmax z ⟨IsTrans.trans _ _ _ Rxt Rtz, hz⟩ Rtz
      · exact hΓ C hC t Rxt
      · exact fun z Rtz ↦ hΓ C hC z (IsTrans.trans _ _ _ Rxt Rtz)
    obtain rfl := Finset.mem_singleton.mp hC
    exact ht htC
  | gather hB _ ih =>
    intro x hx hΓ
    obtain ⟨w, Rwx⟩ := hx rfl
    exact ih x hx <| (Finset.forall_mem_insert _ _ _).mpr
      ⟨fun y Rxy ↦ (hΓ _ hB).mono (IsGathering.gathering Rwx Rxy), hΓ⟩

/-- A derivable sequent of level `0` is forced at every world. -/
theorem sound_free (M : Kripke.Model κ α) [M.IsGL] [M.IsGathering] (h : ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] Γ ⟹[0] Δ)
    (x : M.World) : x ⊩ (Γ ⟹ Δ) :=
  sound_aux M h x (by simp)

/-- A derivable sequent of level `1` is forced at every world with a `⊏`-predecessor. -/
theorem sound_gathered (M : Kripke.Model κ α) [M.IsGL] [M.IsGathering]
    (h : ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] Γ ⟹[1] Δ) {w x : M.World} (hwx : w ⊏ x) : x ⊩ (Γ ⟹ Δ) :=
  sound_aux M h x fun _ ↦ ⟨w, hwx⟩

theorem sound (M : Kripke.Model κ α) [M.IsGL] [M.IsGathering] (h : ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] Γ ⟹[0] Δ) :
    M ⊧ (Γ ⟹ Δ) :=
  sound_free M h

end Gentzen

/-! ### Completeness -/

variable {α : Type*} [DecidableEq α]

/-- The subformulas of `BS` and their boxes. -/
def closure (BS : Sequent α) : FormulaFinset α := BS.subfmls ∪ BS.subfmls.box

lemma subfmls_subset_closure {BS : Sequent α} : BS.subfmls ⊆ closure BS := Finset.subset_union_left

@[grind →]
lemma mem_closure_subfmls {BS : Sequent α} {B C : Formula α} (hB : B ∈ closure BS)
    (hC : C ∈ B.subfmls) : C ∈ closure BS := by
  rcases Finset.mem_union.mp hB with hB | hB
  · exact subfmls_subset_closure <| Sequent.mem_subfmls_subfmls hB hC
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
    rcases Finset.mem_insert.mp (show C ∈ insert (□D) D.subfmls from hC) with rfl | hC
    · exact Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hD
    · exact subfmls_subset_closure <| Sequent.mem_subfmls_subfmls hD hC

lemma box_mem_closure_or_eq_box {BS : Sequent α} {B : Formula α} (hB : B ∈ closure BS) :
    □B ∈ closure BS ∨ ∃ C, B = □C := by
  rcases Finset.mem_union.mp hB with hB | hB
  · exact .inl <| Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hB
  · obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hB
    exact .inr ⟨C, rfl⟩

/-- The worlds of the canonical countermodel of `BS`: the underivable saturated sequents of formulas
in `closure BS`, whose antecedent is closed under `□` inside `closure BS` at level `1`. -/
structure SaturatedSequent (BS : Sequent α) extends LayeredSequent 2 α where
  saturated : toLayeredSequent.toSequent.Saturated
  subset_closure : ant ∪ suc ⊆ closure BS
  unprovable : ⊬ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] toLayeredSequent
  box_mem_ant : level = 1 → ∀ B ∈ ant, □B ∈ closure BS → □B ∈ ant

namespace SaturatedSequent

variable {BS : Sequent α} {S : SaturatedSequent BS} {A : Formula α}

@[grind .]
lemma not_mem_both : ¬(A ∈ S.ant ∧ A ∈ S.suc) := fun h ↦ S.unprovable (Gentzen.union _ h.1 h.2)

@[grind .]
lemma bot_not_mem_ant : ⊥ ∉ S.ant := fun h ↦ S.unprovable (Gentzen.botL_mem h)

lemma ext {S T : SaturatedSequent BS} (ha : S.ant = T.ant) (hs : S.suc = T.suc)
    (hℓ : S.level = T.level) : S = T := by
  obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := S
  obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := T
  grind

instance : Finite (SaturatedSequent BS) :=
  Finite.of_injective
    (β := (closure BS).powerset × (closure BS).powerset × Fin 2)
    (fun S ↦ (⟨S.ant, Finset.mem_powerset.mpr <|
                Finset.subset_union_left.trans S.subset_closure⟩,
              ⟨S.suc, Finset.mem_powerset.mpr <|
                Finset.subset_union_right.trans S.subset_closure⟩,
              S.level))
    (fun _ _ h ↦ ext (congrArg (·.1.val) h) (congrArg (·.2.1.val) h) (congrArg (·.2.2) h))

lemma lindenbaum {ℓ : Fin 2} {Γ₀ Δ₀ : FormulaFinset α} (h₀ : ⊬ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] Γ₀ ⟹[ℓ] Δ₀)
    (hS₀ : Γ₀ ∪ Δ₀ ⊆ closure BS) :
    ∃ S : SaturatedSequent BS, (Γ₀ ⟹ Δ₀) ⊆ S.toSequent ∧ S.level = ℓ := by
  obtain ⟨S, h₁, h₂, h₃, h₄, h₅⟩ := Sequent.exists_saturated (Gentzen.isPropClosed ℓ)
    (fun _ hB _ hC ↦ mem_closure_subfmls hB hC) (S₀ := Γ₀ ⟹ Δ₀) h₀ hS₀
  have gathered : ℓ = 1 → ∀ B ∈ S.ant, □B ∈ closure BS → □B ∈ S.ant := by
    rintro rfl B hB hBU
    by_contra h
    exact h₂ <| Gentzen.gather hB <| h₅ _ hBU h
  exact ⟨⟨⟨S, ℓ⟩, h₃, h₄, h₂, gathered⟩, h₁, rfl⟩

end SaturatedSequent

open SaturatedSequent

/-- The model of the worlds `SaturatedSequent BS`. -/
def countermodel (BS : Sequent α) : Kripke.Model (SaturatedSequent BS) α where
  IRel' x y := x.ant ⊆ y.ant
  MRel' x y := x.ant.prebox ⊂ y.ant.prebox ∧ x.ant.prebox ⊆ y.ant ∧ y.level = 1
  Val' x a := #a ∈ x.ant
  iRel_refl _ := subset_rfl
  iRel_trans := Finset.Subset.trans
  val_persistent h ha := h ha
  mRel_of_iRel_mRel {x y z} h R := by
    have : x.ant.prebox ⊆ y.ant.prebox := fun B hB ↦
      FormulaFinset.mem_prebox.mpr <| h <| FormulaFinset.mem_prebox.mp hB
    exact ⟨lt_of_le_of_lt (α := FormulaFinset α) this R.1, this.trans R.2.1, R.2.2⟩

namespace countermodel

variable {BS : Sequent α} {x : (countermodel BS).World} {A : Formula α}

instance : (countermodel BS).IsFiniteGL where
  trans _ _ _ Rxy Ryz := ⟨Rxy.1.trans Ryz.1, Rxy.1.subset.trans Ryz.2.1, Ryz.2.2⟩
  irrefl _ h := h.1.ne rfl
  finite := inferInstanceAs (Finite (SaturatedSequent BS))

instance : (countermodel BS).IsGathering where
  gathering {x y z} Rxy Ryz := by
    intro B hB
    have hBU : B ∈ closure BS := y.subset_closure (Finset.mem_union_left _ hB)
    rcases box_mem_closure_or_eq_box hBU with h | ⟨C, rfl⟩
    · exact Ryz.2.1 <| FormulaFinset.mem_prebox.mpr <| y.box_mem_ant Rxy.2.2 B hB h
    · exact FormulaFinset.mem_prebox.mp <| Ryz.1.subset <| FormulaFinset.mem_prebox.mpr hB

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
      have h₀ : ⊬ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] insert A x.ant ⟹[0] {B} := fun hp ↦
        x.unprovable <| Gentzen.wkR (Gentzen.impR hp) (by simpa using h)
      have hS₀ : insert A x.ant ∪ {B} ⊆ closure BS := by
        have hx := x.subset_closure
        have himp : A 🡒 B ∈ closure BS := hx (Finset.mem_union_right _ h)
        apply Finset.union_subset
        · exact Finset.insert_subset
            (mem_closure_subfmls himp mem_subfmls_imp_left)
            (Finset.subset_union_left.trans hx)
        · exact Finset.singleton_subset_iff.mpr <| mem_closure_subfmls himp mem_subfmls_imp_right
      obtain ⟨y, hy, -⟩ := lindenbaum h₀ hS₀
      have Rxy : (countermodel BS).IRel x y := (Finset.subset_insert _ _).trans hy.ant
      exact ihB.2 (hy.suc (Finset.mem_singleton_self _)) <|
        hAB y Rxy <| ihA.1 <| hy.ant <| Finset.mem_insert_self _ _
  | box A ih =>
    constructor
    · exact fun h y Rxy ↦ ih.1 <| Rxy.2.1 (by simpa)
    · intro h
      apply not_forces_box.mpr
      have h₀ : ⊬ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] insert (□A) (x.ant.prebox ∪ x.ant.prebox.box) ⟹[1] {A} := fun hp ↦
        x.unprovable <|
          Gentzen.wk (Gentzen.boxGL hp) FormulaFinset.box_prebox_subset (by simpa using h)
      have hS₀ : insert (□A) (x.ant.prebox ∪ x.ant.prebox.box) ∪ {A} ⊆ closure BS := by
        have hx := x.subset_closure
        have hbox : □A ∈ closure BS := hx (Finset.mem_union_right _ h)
        intro B
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          FormulaFinset.mem_prebox, Finset.mem_image]
        rintro ((rfl | hB | ⟨B, hB, rfl⟩) | rfl)
        · exact hbox
        · exact mem_closure_subfmls (hx (Finset.mem_union_left _ hB)) Formula.mem_subfmls_box
        · exact hx (Finset.mem_union_left _ hB)
        · exact mem_closure_subfmls hbox Formula.mem_subfmls_box
      obtain ⟨y, hy, hℓ⟩ := lindenbaum h₀ hS₀
      use y
      and_intros
      · exact fun B hB ↦ FormulaFinset.mem_prebox.mpr <| hy.ant <|
          Finset.mem_insert_of_mem <| Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hB
      · intro hsub
        have : A ∈ y.ant.prebox :=
          FormulaFinset.mem_prebox.mpr <| hy.ant <| Finset.mem_insert_self _ _
        exact not_mem_both (S := x) ⟨FormulaFinset.mem_prebox.mp (hsub this), h⟩
      · exact fun B hB ↦ hy.ant <| Finset.mem_insert_of_mem <| Finset.mem_union_left _ hB
      · exact hℓ
      · exact ih.2 (hy.suc (by simp))

end countermodel

namespace Gentzen

universe u

variable {α : Type u} [DecidableEq α] {Γ Δ : FormulaFinset α}

theorem complete
    (h : ∀ {κ : Type u} (M : Kripke.Model κ α), [M.IsFiniteGL] → [M.IsGathering] → M ⊧ (Γ ⟹ Δ)) :
    ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] Γ ⟹[0] Δ := by
  by_contra hS
  have hsub : Γ ∪ Δ ⊆ closure (Γ ⟹ Δ) :=
    (Sequent.subset_subfmls (S := Γ ⟹ Δ)).trans subfmls_subset_closure
  obtain ⟨x, hS₀, -⟩ := lindenbaum hS hsub
  obtain ⟨D, hD, hxD⟩ :=
    h (countermodel (Γ ⟹ Δ)) x (fun C hC ↦ countermodel.truthlemma.1 (hS₀.ant hC))
  exact countermodel.truthlemma.2 (hS₀.suc hD) hxD

lemma iff_valid : ⊢ᴳ[𝐢𝐆𝐋𝐋𝐞𝐢] Γ ⟹[0] Δ ↔
    ∀ {κ : Type u} (M : Kripke.Model κ α), [M.IsFiniteGL] → [M.IsGathering] → M ⊧ (Γ ⟹ Δ) :=
  ⟨fun h _ M _ _ ↦ sound M h, complete⟩

end Gentzen

end iGLLei

end FFL.IntuitionisticProvabilityLogic

end
