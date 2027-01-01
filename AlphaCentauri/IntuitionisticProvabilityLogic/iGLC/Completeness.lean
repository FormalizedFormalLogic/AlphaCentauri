module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.OfPropositional
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLC.Basic
public import AlphaCentauri.Propositional.Kripke.Completeness

/-!
# Kripke completeness of `𝐢𝐆𝐋𝐂`

`𝐢𝐆𝐋𝐂` is sound for perfect Kripke models and complete for the neat ones on finite rooted trees, and
its extension by `□⊥` is conservative over intuitionistic propositional logic.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

namespace Logic.iGLC

/-! ### Soundness -/

theorem sound {κ α : Type*} {A : Formula α} (K : Model κ α) [K.IsPerfect] (h : 𝐢𝐆𝐋𝐂 ⊢ A) :
    K ⊧ A := by
  apply normalOf.sound _ h
  rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨B, rfl⟩) x
  · exact iGL.sound K iGL.axiom4 x
  · exact iGL.forces_axiomL
  · exact fun y _ h z Ryz ↦ h.mono <| IsPerfect.iRel_of_mRel Ryz

instance {α : Type*} : Consistent (𝐢𝐆𝐋𝐂 : Logic α) :=
  .of_unprovable (φ := ⊥) fun h ↦ sound (pointModel fun _ ↦ False) h 0

/-! ### The canonical model -/

section canonicalModel

variable {α : Type*} [DecidableEq α] {A B C : Formula α}

/-- The subformulas of `A` and their boxes. -/
abbrev closure (A : Formula α) : FormulaFinset α := A.subfmls ∪ A.subfmls.box

lemma mem_closure_of_mem_subfmls (hB : B ∈ closure A) (hC : C ∈ B.subfmls) : C ∈ closure A := by
  rcases Finset.mem_union.mp hB with hB | hB
  · exact Finset.mem_union_left _ <| subfmls_trans hB hC
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact Finset.mem_union_right _ hB
    · exact Finset.mem_union_left _ <| subfmls_trans hD hC

lemma mem_subfmls_of_box_mem_closure (h : □B ∈ closure A) : B ∈ A.subfmls := by
  rcases Finset.mem_union.mp h with h | h
  · exact subfmls_trans h mem_subfmls_box
  · obtain ⟨C, hC, h⟩ := Finset.mem_image.mp h
    exact box_inj.mp h ▸ hC

lemma mem_closure_or (h : B ⋎ C ∈ closure A) : B ∈ closure A ∧ C ∈ closure A :=
  ⟨mem_closure_of_mem_subfmls h mem_subfmls_or_left,
    mem_closure_of_mem_subfmls h mem_subfmls_or_right⟩

/-- The model of the prime sets of subformulas of `A` and their boxes, ordered by inclusion.

- [AM18]
-/
def canonicalModel (A : Formula α) : Model (PrimeSet (𝐢𝐆𝐋𝐂 : Logic α) (closure A)) α where
  IRel' x y := x.formulas ⊆ y.formulas
  MRel' x y := (∀ B, □B ∈ x.formulas → B ∈ y.formulas) ∧ ∃ C, □C ∈ y.formulas ∧ □C ∉ x.formulas
  Val' x a := atom a ∈ x.formulas
  iRel_refl _ := subset_rfl
  iRel_trans := Finset.Subset.trans
  val_persistent h ha := h ha
  mRel_of_iRel_mRel := by
    rintro x y z hxy ⟨h, C, hz, hy⟩
    exact ⟨fun B hB ↦ h B <| hxy hB, C, hz, fun hx ↦ hy <| hxy hx⟩

namespace canonicalModel

variable {x y : (canonicalModel A).World}

@[grind =] lemma iRel_iff : x ≼ y ↔ x.formulas ⊆ y.formulas := Iff.rfl

@[grind =]
lemma mRel_iff :
    x ⊏ y ↔ (∀ B, □B ∈ x.formulas → B ∈ y.formulas) ∧ ∃ C, □C ∈ y.formulas ∧ □C ∉ x.formulas :=
  Iff.rfl

instance : (canonicalModel A).IsPerfect := by
  have h₁ : ∀ {x y : (canonicalModel A).World}, x ⊏ y → x ≼ y := by
    rintro x y ⟨h, -⟩ B hB
    have hBX : □B ∈ closure A ∨ ∃ C, B = □C := by
      rcases Finset.mem_union.mp (x.subset hB) with hB | hB
      · exact .inl <| Finset.mem_union_right _ <| Finset.mem_image_of_mem _ hB
      · obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hB
        exact .inr ⟨C, rfl⟩
    rcases hBX with hBX | ⟨C, rfl⟩
    · exact h B <| x.mem_of_provable hBX <| Context.of axiomCP ⨀ Context.by_axm hB
    · exact y.mem_of_provable (x.subset hB) <| Context.of axiomCP ⨀ Context.by_axm (h C hB)
  have : IsTrans _ (canonicalModel A).MRel :=
    ⟨fun _ _ _ Rxy Ryz ↦ (canonicalModel A).mRel_of_iRel_mRel (h₁ Rxy) Ryz⟩
  have : Std.Irrefl (canonicalModel A).MRel := ⟨fun _ ⟨_, _, h, h'⟩ ↦ h' h⟩
  exact {
    mRel_of_mRel_iRel := by
      rintro x y z ⟨h, C, hy, hx⟩ hyz
      exact ⟨fun B hB ↦ hyz <| h B hB, C, hyz hy, hx⟩
    cwf := Finite.converseWellFounded_of_trans_of_irrefl
    iRel_of_mRel := h₁ }

lemma exists_mRel_notMem (hB : □B ∈ closure A) (hx : □B ∉ x.formulas) :
    ∃ y : (canonicalModel A).World, x ⊏ y ∧ B ∉ y.formulas := by
  classical
  let Γ := (closure A).filter fun C ↦ ↑x.formulas *⊢[(𝐢𝐆𝐋𝐂 : Logic α)] □C
  have h₁ : ↑(insert (□B) Γ) *⊬[(𝐢𝐆𝐋𝐂 : Logic α)] B := by
    rw [Finset.coe_insert]
    intro h
    have h₂ : ↑x.formulas *⊢[(𝐢𝐆𝐋𝐂 : Logic α)] □(□B 🡒 B) :=
      normalOf.context_box (Context.deduct h) fun C hC ↦ (Finset.mem_filter.mp hC).2
    exact hx <| x.mem_of_provable hB <| Context.of axiomL ⨀ h₂
  obtain ⟨y, hy, hyB⟩ := PrimeSet.exists_extension mem_closure_or
    (Finset.insert_subset hB <| Finset.filter_subset _ _) h₁
  use y
  and_intros
  · intro C hC
    have hCX : C ∈ closure A := mem_closure_of_mem_subfmls (x.subset hC) mem_subfmls_box
    exact hy <| Finset.mem_insert_of_mem <| Finset.mem_filter.mpr ⟨hCX, Context.by_axm hC⟩
  · exact ⟨B, hy <| Finset.mem_insert_self _ _, hx⟩
  · exact fun h ↦ hyB <| Context.by_axm h

@[grind =]
lemma truthlemma (hB : B ∈ closure A) : x ⊩ B ↔ B ∈ x.formulas := by
  induction B generalizing x with
  | atom a => rfl
  | falsum => exact iff_of_false id PrimeSet.bot_notMem
  | and B C ihB ihC =>
    have hB' : B ∈ closure A := mem_closure_of_mem_subfmls hB mem_subfmls_and_left
    have hC' : C ∈ closure A := mem_closure_of_mem_subfmls hB mem_subfmls_and_right
    rw [forces_and, ihB hB', ihC hC', ← PrimeSet.and_mem_iff hB hB' hC']
  | or B C ihB ihC =>
    obtain ⟨hB', hC'⟩ := mem_closure_or hB
    rw [forces_or, ihB hB', ihC hC', ← PrimeSet.or_mem_iff hB hB' hC']
  | imp B C ihB ihC =>
    have hB' : B ∈ closure A := mem_closure_of_mem_subfmls hB mem_subfmls_imp_left
    have hC' : C ∈ closure A := mem_closure_of_mem_subfmls hB mem_subfmls_imp_right
    apply Iff.trans _ (PrimeSet.imp_mem_iff mem_closure_or hB hB' hC').symm
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr (ihB hB') (ihC hC')
  | box B ih =>
    have hB' : B ∈ closure A := mem_closure_of_mem_subfmls hB mem_subfmls_box
    constructor
    · intro h
      by_contra hx
      obtain ⟨y, Rxy, hy⟩ := exists_mRel_notMem hB hx
      exact hy <| (ih hB').mp <| h y Rxy
    · exact fun h y Rxy ↦ (ih hB').mpr <| Rxy.1 B h

end canonicalModel

end canonicalModel

/-! ### Completeness -/

variable {α : Type*} {A : Formula α}

/-- A formula that `𝐢𝐆𝐋𝐂` does not prove fails at the root of a neat perfect finite rooted tree with
worlds `Fin n`.

- [AM18]
-/
theorem exists_fin_root_not_forces (h : 𝐢𝐆𝐋𝐂 ⊬ A) :
    ∃ (n : ℕ) (K : Model (Fin n) α) (_ : K.IsPerfect) (_ : K.IsNeat) (_ : K.IsFiniteTree),
      K.root ⊮ A := by
  classical
  have hA : A ∈ closure A := Finset.mem_union_left _ mem_subfmls_self
  obtain ⟨x, hx⟩ := PrimeSet.exists_notMem mem_closure_or h
  let K := (canonicalModel A).iRelUnravelling x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K.World
  have : (K.comap e.symm).IsFiniteTree := IsFiniteTree.comap
  use n, K.comap e.symm, IsPerfect.comap, IsNeat.comap, this
  rw [forces_root_iff, models_comap e.symm.surjective, ← forces_root_iff,
    iRelUnravelling.forces_iff_tip, iRelUnravelling.tip_root]
  exact fun h ↦ hx <| (canonicalModel.truthlemma hA).mp h

universe v w

lemma provable_of_forall_forces_root
    (h : ∀ {κ : Type v} (K : Model κ α) [K.IsPerfect] [K.IsNeat] [K.IsFiniteTree], K.root ⊩ A) :
    𝐢𝐆𝐋𝐂 ⊢ A := by
  by_contra hA
  obtain ⟨n, K, _, _, _, hK⟩ := exists_fin_root_not_forces hA
  let K' : Model (ULift.{v} (Fin n)) α := K.comap Equiv.ulift
  have : K'.IsPerfect := IsPerfect.comap
  have : K'.IsNeat := IsNeat.comap
  have : K'.IsFiniteTree := IsFiniteTree.comap
  exact hK <| forces_root_iff.mpr <| (models_comap Equiv.ulift.surjective).mp <|
    forces_root_iff.mp <| h K'

/-- `𝐢𝐆𝐋𝐂` is sound and complete for perfect Kripke models, and already for the neat ones on finite
rooted trees.

- [AM18]
-/
theorem provability_TFAE : [
    𝐢𝐆𝐋𝐂 ⊢ A,
    ∀ {κ : Type v} (K : Model κ α) [K.IsPerfect], K ⊧ A,
    ∀ {κ : Type w} (K : Model κ α) [K.IsPerfect] [K.IsNeat] [K.IsFiniteTree], K.root ⊩ A
  ].TFAE := by
  tfae_have 1 → 2 := fun h _ K _ ↦ sound K h
  tfae_have 1 → 3 := fun h _ K _ _ _ ↦ sound K h _
  tfae_have 2 → 1 := fun h ↦ provable_of_forall_forces_root fun K _ _ _ ↦ h K _
  tfae_have 3 → 1 := provable_of_forall_forces_root
  tfae_finish

theorem iff_valid : 𝐢𝐆𝐋𝐂 ⊢ A ↔ ∀ {κ : Type v} (K : Model κ α) [K.IsPerfect], K ⊧ A :=
  provability_TFAE.{v, v}.out 1 2

theorem iff_forces_root :
    𝐢𝐆𝐋𝐂 ⊢ A ↔
      ∀ {κ : Type w} (K : Model κ α) [K.IsPerfect] [K.IsNeat] [K.IsFiniteTree], K.root ⊩ A :=
  provability_TFAE.{w, w}.out 1 3

/-! ### Conservativity over intuitionistic propositional logic -/

/-- The extension of `𝐢𝐆𝐋𝐂` by `□⊥` is conservative over `𝐈𝐧𝐭`.

- [AM18]
-/
theorem provable_boxBot_imp_toModal_iff {A : Propositional.Formula α} :
    𝐢𝐆𝐋𝐂 ⊢ □⊥ 🡒 A.toModal ↔ 𝐈𝐧𝐭 ⊢ A := by
  constructor
  · intro h
    apply Propositional.Logic.Int.provable_iff_forall_kripke.mpr
    intro _ M x
    exact forces_toModal.mp <| sound M.toModal h x x (M.rel_refl x) fun _ ↦ False.elim
  · intro h
    simpa using C_of_conseq (normalOf.provable_toModal_subst h atom)

end Logic.iGLC

end FFL.IntuitionisticProvabilityLogic

end
