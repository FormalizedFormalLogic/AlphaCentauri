module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Gentzen.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Basic
public import Mathlib.Basic.Finite.Prod

/-!
# Kripke completeness of the sequent calculus of `iGL`

Soundness, completeness for finite models, and the admissibility of cut and substitution.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Formula Kripke Kripke.Model Kripke.Model.World

/-! ### Soundness -/

namespace Kripke

variable {κ α : Type*} [DecidableEq α] {M : Model κ α} {Γ : FormulaFinset α} {A : Formula α}

@[grind →]
lemma Model.validateSequent_boxGL [M.IsGL] (h : M ⊧ (insert (□A) (Γ ∪ Γ.box) ⟹ {A})) :
    M ⊧ (Γ.box ⟹ {□A}) := by
  apply validateSequent_singleton_iff.mpr
  intro x hx
  have hΓ : ∀ C ∈ Γ, x ⊩ □C := fun C hC ↦ hx _ (Finset.mem_image_of_mem _ hC)
  by_contra hA
  obtain ⟨y, Rxy, hy⟩ := not_forces_box.mp hA
  obtain ⟨t, ⟨Rxt, ht⟩, tmax⟩ := M.terminalOf {y | x ⊏ y ∧ y ⊮ A} ⟨y, Rxy, hy⟩
  apply ht
  apply validateSequent_singleton_iff.mp h t
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  rintro C (rfl | hC | ⟨C, hC, rfl⟩)
  · exact fun z Rtz ↦ by_contra fun hz ↦ tmax z ⟨IsTrans.trans _ _ _ Rxt Rtz, hz⟩ Rtz
  · exact hΓ C hC t Rxt
  · exact fun z Rtz ↦ hΓ C hC z (IsTrans.trans _ _ _ Rxt Rtz)

end Kripke

namespace iGL.Gentzen

variable {α : Type*} [DecidableEq α] {S : Sequent α}

theorem sound {κ : Type*} (M : Kripke.Model κ α) [M.IsGL] (h : ⊢ᴳ[𝐢𝐆𝐋] S) : M ⊧ S := by
  induction h <;> grind

@[simp, grind .]
lemma not_empty : ⊬ᴳ[𝐢𝐆𝐋] (∅ ⟹ ∅ : Sequent α) := by
  intro h
  simpa [Model.ValidateSequent, Model.World.ForcesSequent]
    using sound (Kripke.Model.pointModel (α := α) fun _ ↦ False) h 0

end iGL.Gentzen

/-! ### Completeness -/

namespace iGL

variable {α : Type*} [DecidableEq α]

/-- The worlds of the canonical countermodel of `BS`: the underivable saturated sequents of
subformulas of `BS`. -/
structure SaturatedSequent (BS : Sequent α) extends Sequent α where
  saturated : toSequent.Saturated
  subset_subfmls : ant ∪ suc ⊆ BS.subfmls
  unprovable : ⊬ᴳ[𝐢𝐆𝐋] toSequent

namespace SaturatedSequent

variable {BS : Sequent α} {S : SaturatedSequent BS} {A : Formula α}

@[grind .]
lemma not_mem_both : ¬(A ∈ S.ant ∧ A ∈ S.suc) := fun h ↦ S.unprovable (Gentzen.union _ h.1 h.2)

@[grind .]
lemma bot_not_mem_ant : ⊥ ∉ S.ant := fun h ↦ S.unprovable (Gentzen.botL_mem h)

lemma ext {S T : SaturatedSequent BS} (ha : S.ant = T.ant) (hs : S.suc = T.suc) : S = T := by
  obtain ⟨⟨_, _⟩, _⟩ := S
  obtain ⟨⟨_, _⟩, _⟩ := T
  grind

instance : Finite (SaturatedSequent BS) :=
  Finite.of_injective
    (β := BS.subfmls.powerset × BS.subfmls.powerset)
    (fun S ↦ (⟨S.ant, Finset.mem_powerset.mpr (by grind [S.subset_subfmls])⟩,
              ⟨S.suc, Finset.mem_powerset.mpr (by grind [S.subset_subfmls])⟩))
    (fun _ _ h ↦ ext (congrArg (·.1.val) h) (congrArg (·.2.val) h))

lemma lindenbaum {S₀ : Sequent α} (h₀ : ⊬ᴳ[𝐢𝐆𝐋] S₀) (hS₀ : S₀.ant ∪ S₀.suc ⊆ BS.subfmls) :
    ∃ S : SaturatedSequent BS, S₀ ⊆ S.toSequent := by
  obtain ⟨S, h₁, h₂, h₃, h₄, -⟩ := Sequent.exists_saturated
    ⟨fun h₁ h₂ ↦ Gentzen.union _ h₁ h₂, fun h hΓ ↦ Gentzen.wkL h hΓ,
      fun h hΔ ↦ Gentzen.wkR h hΔ, Gentzen.andL, Gentzen.andR,
      Gentzen.orL, Gentzen.orR, Gentzen.impL⟩
    (fun _ hB _ hC ↦ Sequent.mem_subfmls_subfmls hB hC) h₀ hS₀
  exact ⟨⟨S, h₃, h₄, h₂⟩, h₁⟩

end SaturatedSequent

open SaturatedSequent

/-- The model of the underivable saturated sequents of subformulas of `BS`. -/
def countermodel (BS : Sequent α) : Kripke.Model (SaturatedSequent BS) α where
  IRel' x y := x.ant ⊆ y.ant
  MRel' x y := x.ant.prebox ⊂ y.ant.prebox ∧ x.ant.prebox ⊆ y.ant
  Val' x a := #a ∈ x.ant
  iRel_refl _ := subset_rfl
  iRel_trans := Finset.Subset.trans
  val_persistent h ha := h ha
  mRel_of_iRel_mRel {x y z} h R := by
    have : x.ant.prebox ⊆ y.ant.prebox := fun B hB ↦
      FormulaFinset.mem_prebox.mpr <| h <| FormulaFinset.mem_prebox.mp hB
    exact ⟨lt_of_le_of_lt (α := FormulaFinset α) this R.1, this.trans R.2⟩

namespace countermodel

variable {BS : Sequent α} {x : (countermodel BS).World} {A : Formula α}

instance : (countermodel BS).IsFiniteGL where
  trans _ _ _ Rxy Ryz := ⟨Rxy.1.trans Ryz.1, Rxy.1.subset.trans Ryz.2⟩
  irrefl _ h := h.1.ne rfl
  finite := inferInstanceAs (Finite (SaturatedSequent BS))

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
      have h₀ : ⊬ᴳ[𝐢𝐆𝐋] insert A x.ant ⟹ {B} := fun hp ↦
        x.unprovable <| Gentzen.wkR (Gentzen.impR hp) (by simpa using h)
      have hS₀ : insert A x.ant ∪ {B} ⊆ BS.subfmls := by
        have hx := x.subset_subfmls
        have himp : A 🡒 B ∈ BS.subfmls := hx (Finset.mem_union_right _ h)
        apply Finset.union_subset
        · exact Finset.insert_subset
            (Sequent.mem_subfmls_subfmls himp mem_subfmls_imp_left)
            (Finset.subset_union_left.trans hx)
        · exact Finset.singleton_subset_iff.mpr <|
            Sequent.mem_subfmls_subfmls himp mem_subfmls_imp_right
      obtain ⟨y, hy⟩ := lindenbaum h₀ hS₀
      have Rxy : (countermodel BS).IRel x y := (Finset.subset_insert _ _).trans hy.ant
      exact ihB.2 (hy.suc (Finset.mem_singleton_self _)) <|
        hAB y Rxy <| ihA.1 <| hy.ant <| Finset.mem_insert_self _ _
  | box A ih =>
    constructor
    · exact fun h y Rxy ↦ ih.1 <| Rxy.2 (by simpa)
    · intro h
      apply not_forces_box.mpr
      have h₀ : ⊬ᴳ[𝐢𝐆𝐋] insert (□A) (x.ant.prebox ∪ x.ant.prebox.box) ⟹ {A} := fun hp ↦
        x.unprovable <|
          Gentzen.wk (Gentzen.boxGL hp) FormulaFinset.box_prebox_subset (by simpa using h)
      have hS₀ : (insert (□A) (x.ant.prebox ∪ x.ant.prebox.box) ⟹ {A}).ant ∪
          (insert (□A) (x.ant.prebox ∪ x.ant.prebox.box) ⟹ {A}).suc ⊆ BS.subfmls := by
        have hx := x.subset_subfmls
        have hbox : □A ∈ BS.subfmls := hx (Finset.mem_union_right _ h)
        intro B
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          FormulaFinset.mem_prebox, Finset.mem_image]
        rintro ((rfl | hB | ⟨B, hB, rfl⟩) | rfl)
        · exact hbox
        · exact Sequent.mem_subfmls_subfmls (hx (Finset.mem_union_left _ hB))
            Formula.mem_subfmls_box
        · exact hx (Finset.mem_union_left _ hB)
        · exact Sequent.mem_subfmls_subfmls hbox Formula.mem_subfmls_box
      obtain ⟨y, hy⟩ := lindenbaum h₀ hS₀
      use y
      and_intros
      · exact fun B hB ↦ FormulaFinset.mem_prebox.mpr <| hy.ant <|
          Finset.mem_insert_of_mem <| Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hB
      · intro hsub
        have : A ∈ y.ant.prebox :=
          FormulaFinset.mem_prebox.mpr <| hy.ant <| Finset.mem_insert_self _ _
        exact not_mem_both (S := x) ⟨FormulaFinset.mem_prebox.mp (hsub this), h⟩
      · exact fun B hB ↦ hy.ant <| Finset.mem_insert_of_mem <| Finset.mem_union_left _ hB
      · exact ih.2 (hy.suc (by simp))

end countermodel

namespace Gentzen

universe u

variable {α : Type u} [DecidableEq α] {S : Sequent α}

theorem complete (h : ∀ {κ : Type u} (M : Kripke.Model κ α), [M.IsFiniteGL] → M ⊧ S) :
    ⊢ᴳ[𝐢𝐆𝐋] S := by
  by_contra hS
  obtain ⟨x, hS₀⟩ := lindenbaum (BS := S) hS (by grind)
  obtain ⟨D, hD, hxD⟩ := h (countermodel S) x (fun C hC ↦ countermodel.truthlemma.1 (hS₀.ant hC))
  exact countermodel.truthlemma.2 (hS₀.suc hD) hxD

lemma iff_valid : ⊢ᴳ[𝐢𝐆𝐋] S ↔ ∀ {κ : Type u} (M : Kripke.Model κ α), [M.IsFiniteGL] → M ⊧ S :=
  ⟨fun h _ M _ ↦ sound M h, complete⟩

variable {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ : FormulaFinset α} {A : Formula α}

theorem cut (h₁ : ⊢ᴳ[𝐢𝐆𝐋] Γ₁ ⟹ insert A Δ₁) (h₂ : ⊢ᴳ[𝐢𝐆𝐋] insert A Γ₂ ⟹ Δ₂) :
    ⊢ᴳ[𝐢𝐆𝐋] Γ₁ ∪ Γ₂ ⟹ Δ₁ ∪ Δ₂ :=
  complete fun M _ x ↦ forcesSequent_cut (sound M h₁ x) (sound M h₂ x)

lemma subst (s : Substitution α α) (h : ⊢ᴳ[𝐢𝐆𝐋] Γ ⟹ Δ) :
    ⊢ᴳ[𝐢𝐆𝐋] Γ.image (·⟦s⟧) ⟹ Δ.image (·⟦s⟧) := by
  apply complete
  intro _ M _ x hx
  obtain ⟨D, hD, hxD⟩ := sound (M.subst s) h x
    fun C hC ↦ forces_subst.mpr (hx _ (Finset.mem_image_of_mem _ hC))
  exact ⟨_, Finset.mem_image_of_mem _ hD, forces_subst.mp hxD⟩

end Gentzen

end iGL

end FFL.IntuitionisticProvabilityLogic

end
