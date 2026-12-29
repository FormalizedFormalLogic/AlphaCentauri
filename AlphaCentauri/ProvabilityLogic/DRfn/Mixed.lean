module

public import AlphaCentauri.ProvabilityLogic.DRfn.Order
public import AlphaCentauri.ProvabilityLogic.Truth
public import Foundation.ProvabilityLogic.Classification.DS
public import Mathlib.Tactic.FinCases

/-!
# `𝐃` with reflection for mixtures of two valuations

The logic between `𝐃` and `𝐃𝐑𝚫` whose formulas stay in `𝐃𝐑𝚫` when atoms are replaced by their
negations.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Filter Formula Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {A B C D : Formula α}

namespace Formula

/-- If `C` is true for two valuations of the atoms, then `D` is true for every valuation which at
each atom agrees with one of them, the boxed formulas having the same values throughout. -/
def MixedEntails (C D : Formula α) : Prop :=
  ∀ (v : Bool → α → Prop) (w : α → Prop) (b : Formula α → Prop),
    (∀ a, ∃ i, w a ↔ v i a) → (∀ i, C.Truth (v i) b) → D.Truth w b

variable [DecidableEq α]

open Classical in
/-- The instances of `□C 🡒 D`, where `C` entails `D` for mixtures, for the conjunctions `C` of
disjunctions, and the disjunctions `D`, of boxed subformulas of `A`, atoms of `A` and their
negations. -/
noncomputable def mixedRfl (A : Formula α) : FormulaFinset α :=
  letI Δ := A.subfmls.prebox.box ∪ (A.polarizedAtoms 𝚺 ∪ A.polarizedAtoms 𝚷)
  ((Δ.powerset.powerset ×ˢ Δ.powerset).filter fun p ↦
    (p.1.image Finset.disj).conj.MixedEntails p.2.disj).image fun p ↦
      □(p.1.image Finset.disj).conj 🡒 p.2.disj

lemma exists_mixedEntails_of_mem_mixedRfl (h : B ∈ A.mixedRfl) :
    ∃ C D : Formula α, C.MixedEntails D ∧ B = □C 🡒 D := by
  classical
  simp only [mixedRfl, Finset.mem_image, Finset.mem_filter] at h
  obtain ⟨p, ⟨-, hp⟩, rfl⟩ := h
  exact ⟨_, _, hp, rfl⟩

end Formula

/-! ### Replacing atoms by their negations -/

section

open Classical in
/-- The substitution that replaces the atoms in `e` by their negations. -/
noncomputable def Formula.Substitution.negOn (e : Set α) : Substitution α α := fun a ↦
  if a ∈ e then ∼#a else #a

@[simp]
lemma Formula.subst_negOn_empty : A⟦.negOn ∅⟧ = A := by
  induction A <;> simp_all [Substitution.negOn]

variable {κ : Type*} [Nonempty κ] {e : Set α}

lemma Kripke.Model.World.forces_negOn_iff {M : Model κ α} {x : M.World} {a : α} :
    x ⊩ Substitution.negOn e a ↔ (a ∉ e ↔ M x a) := by
  by_cases h : a ∈ e <;> simp [Substitution.negOn, h, forces_neg, forces_atom]

@[simp]
lemma Kripke.Model.toFreeTail.val_inr {M : Model κ α} {V : ℕ∞ → α → Prop} {i : ℕ∞} :
    (M.toFreeTail V).toModel (Sum.inr i) = V i := rfl

lemma Kripke.Model.World.forces_subst_negOn_subst_negOn_iff {M : Model κ α} {x : M.World} :
    x ⊩ A⟦.negOn e⟧⟦.negOn e⟧ ↔ x ⊩ A := by
  induction A generalizing x with
  | atom a => by_cases h : a ∈ e <;> simp [Substitution.negOn, h, forces_neg]
  | falsum => rfl
  | imp A B ihA ihB => exact imp_congr ihA ihB
  | box A ih => exact forall₂_congr fun _ _ ↦ ih

/-- `RootedModel.forces_root_of_forall_toFreeTail` for the formula and the valuations in which the
atoms in `e` are negated. -/
lemma Kripke.RootedModel.forces_root_of_forall_toFreeTail_negOn [DecidableEq α]
    {M : RootedModel κ α} [M.IsGL] {ι : Type*} [Nonempty ι] [Countable ι] {v : ι → α → Prop}
    (hv : ∀ i, (M.withRoot (v i)).root.IsReflexiveOf A.subfmls.prebox)
    (h : ∀ (N : Model κ α) [N.IsGL] (V : ℕ∞ → α → Prop), (∀ a, V ⊤ a ↔ (a ∉ e ↔ M M.root a)) →
      (∀ i, ∃ᶠ n : ℕ in atTop, ∀ a, V n a ↔ (a ∉ e ↔ v i a)) →
        Sum.inr ⊤ ⊩[(N.toFreeTail V).toModel] A⟦.negOn e⟧) : M.root ⊩ A := by
  apply forces_root_of_forall_toFreeTail hv
  intro V h₁ h₂
  apply (forces_subst_negOn_subst_negOn_iff (e := e)).mp
  apply toFreeTail.forces_subst_iff.mp <| h _ _ _ _
  · simp [forces_negOn_iff, h₁]
  · exact fun i ↦ (h₂ i).mono fun n hn a ↦ by simp [forces_negOn_iff, hn]

end

lemma Kripke.Model.toFreeTail.forces_axiomT_of_modalizedIn {κ : Type*} [Nonempty κ] {M : Model κ α}
    {V : ℕ∞ → α → Prop} {a : α} (hV : ∃ᶠ n : ℕ in atTop, (V n a ↔ V ⊤ a))
    (hA : ∀ b ≠ a, A.ModalizedIn b) : Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] □A 🡒 A := by
  classical
  intro h
  obtain ⟨n, hn, hb⟩ := (hV.and_eventually <| (eventually_all_finset A.subfmls.prebox).mpr
    fun B _ ↦ eventually_forces_box_iff (M := M) (V := V) B).exists
  have h₁ (b) : A.ModalizedIn b ∨ (V n b ↔ V ⊤ b) := by
    by_cases hb : b = a
    · exact .inr <| hb ▸ hn
    · exact .inl <| hA b hb
  exact forces_iff_truth.mpr <| (Truth.congr_atom h₁).mp <|
    (Truth.congr_box <| by simpa using hb).mp <| forces_iff_truth.mp <| h (.inr n) <|
      rel_inr_inr.mpr <| by simp

section

variable [DecidableEq α] {κ : Type*} [Nonempty κ] {M : RootedModel κ α}

/-- If the root forces the instances `A.mixedRfl`, then there are truth values that make no more
formulas true than the root, for a valuation which at each atom agrees with one of two others, for
which they make no fewer formulas true than some point above the root. -/
private lemma Kripke.RootedModel.exists_truth_of_forces_mixedRfl (h : M.root ⊩ A.mixedRfl.conj) :
    letI Δ := A.subfmls.prebox.box ∪ (A.polarizedAtoms 𝚺 ∪ A.polarizedAtoms 𝚷)
    ∃ (v : Bool → α → Prop) (w : α → Prop) (b : Formula α → Prop), (∀ a, ∃ i, w a ↔ v i a) ∧
      (∀ B ∈ Δ, B.Truth w b → M.root ⊩ B) ∧
        ∀ i, ∃ x, M.root ≺ x ∧ ∀ B ∈ Δ, x ⊩ B → B.Truth (v i) b := by
  classical
  let Δ := A.subfmls.prebox.box ∪ (A.polarizedAtoms 𝚺 ∪ A.polarizedAtoms 𝚷)
  let X := Δ.powerset.filter fun Δ' ↦ M.root ⊩ □Δ'.disj
  let Δ₀ := Δ.filter (M.root ⊮ ·)
  have h₁ : ¬(X.image Finset.disj).conj.MixedEntails Δ₀.disj := by
    intro h₁
    have h₂ : M.root ⊩ □(X.image Finset.disj).conj 🡒 Δ₀.disj := by
      apply forces_conj.mp h
      simp only [mixedRfl, Finset.mem_image, Finset.mem_filter]
      exact ⟨(X, Δ₀), ⟨by simp [X, Δ₀, Δ], h₁⟩, rfl⟩
    have h₃ : M.root ⊩ □(X.image Finset.disj).conj := by
      intro x Rx
      simp only [forces_conj, Finset.forall_mem_image]
      exact fun Δ' hΔ' ↦ (Finset.mem_filter.mp hΔ').2 x Rx
    obtain ⟨B, hB, h₄⟩ := forces_disj.mp <| h₂ h₃
    exact (Finset.mem_filter.mp hB).2 h₄
  simp only [MixedEntails, not_forall] at h₁
  obtain ⟨v, w, b, hv, h₁, h₂⟩ := h₁
  replace h₂ : ∀ B ∈ Δ, B.Truth w b → M.root ⊩ B := by simpa [Δ₀, not_imp_not] using h₂
  use v, w, b, hv, h₂
  intro i
  by_contra! h₃
  have h₄ : Δ.filter (¬·.Truth (v i) b) ∈ X := by
    simp only [X, Finset.mem_filter, Finset.mem_powerset, Finset.filter_subset, true_and]
    intro x Rx
    obtain ⟨B, hB, hx, h₅⟩ := h₃ x Rx
    exact forces_disj.mpr ⟨B, by simp [Δ, hB, h₅], hx⟩
  obtain ⟨B, hB, h₅⟩ := Truth.disj_iff.mp <| Truth.conj_iff.mp (h₁ i) _ <|
    Finset.mem_image_of_mem _ h₄
  exact (Finset.mem_filter.mp hB).2 h₅

/-- If the root forces the instances `A.mixedRfl`, then it is reflexive for the boxed subformulas of
`A` once it carries either of some two valuations, one of which agrees with its own at each atom. -/
lemma Kripke.RootedModel.exists_isReflexiveOf_of_forces_mixedRfl [IsTrans _ M.Rel]
    [Std.Irrefl M.Rel] (h : M.root ⊩ A.mixedRfl.conj) :
    ∃ v : Bool → α → Prop, (∀ a, ∃ i, M M.root a ↔ v i a) ∧
      ∀ i, (M.withRoot (v i)).root.IsReflexiveOf A.subfmls.prebox := by
  classical
  obtain ⟨v, w, b, hv, h₁, h₂⟩ := exists_truth_of_forces_mixedRfl h
  choose x Rx hx using h₂
  use fun i a ↦ if a ∈ A.atoms then M (x i) a else M M.root a
  constructor
  · intro a
    by_cases ha : a ∈ A.atoms
    · obtain ⟨i, hi⟩ := hv a
      use i
      have h : ∼#a ∈ A.polarizedAtoms 𝚷 := mem_polarizedAtoms_pi.mpr ⟨a, ha, rfl⟩
      have h₂ := h₁ #a (by simp [ha])
      have h₃ := h₁ (∼#a) (by grind)
      have h₄ := hx i #a (by simp [ha])
      have h₅ := hx i (∼#a) (by grind)
      simp only [forces_atom, forces_neg, Truth.atom_iff, Truth.neg_iff] at h₂ h₃ h₄ h₅
      simp only [ha, ↓reduceIte]
      tauto
    · simp [ha]
  · intro i
    apply isReflexiveOf_withRoot_of_rel (Rx i) (by simp +contextual)
    intro B hB
    exact ⟨fun h ↦ h₁ (□B) (by simp [hB]) <| hx i (□B) (by simp [hB]) h,
      fun h y Ry ↦ h y <| IsTrans.trans _ _ _ (Rx i) Ry⟩

end

namespace Logic

variable {κ : Type*} [Nonempty κ]

/-- `𝐃` with `□A 🡒 B` for the formulas `A` and `B` such that `A` entails `B` for mixtures, closed
under modus ponens. -/
abbrev DRfnMixed : Logic α :=
  𝐃.sumMdp {□A 🡒 B | (A : Formula α) (B : Formula α) (_ : A.MixedEntails B)}

@[inherit_doc]
notation "𝐃𝐑±" => Logic.DRfnMixed

namespace DRfnMixed

lemma provable_of_mixedEntails (h : A.MixedEntails B) : 𝐃𝐑± ⊢ □A 🡒 B := sumMdp.mem₂ ⟨A, B, h, rfl⟩

instance : (𝐃 : Logic α) ⪯ 𝐃𝐑± := ⟨fun _ ↦ sumMdp.mem₁⟩

lemma sound_freeTail (h : 𝐃𝐑± ⊢ A) (M : Model κ α) [M.IsGL] {V : ℕ∞ → α → Prop}
    (hV : ∃ᶠ n : ℕ in atTop, ∃ᶠ m : ℕ in atTop, ∀ a, (V ⊤ a ↔ V n a) ∨ (V ⊤ a ↔ V m a)) :
    Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] A := by
  classical
  apply sumMdp.forces (fun _ h ↦ D.sound_freeTail h M V) _ h
  rintro _ ⟨C, D, hC, rfl⟩ h
  let b (B : Formula α) : Prop := Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] □B
  have h₁ : ∀ᶠ n : ℕ in atTop, C.Truth (V n) b := by
    filter_upwards [(eventually_all_finset C.subfmls.prebox).mpr fun B _ ↦
      toFreeTail.eventually_forces_box_iff (M := M) (V := V) B] with n hn
    apply (Truth.congr_box _).mp <| forces_iff_truth.mp <| h (.inr n) <|
      toFreeTail.rel_inr_inr.mpr <| by simp
    simpa using hn
  obtain ⟨n, hn, h₂⟩ := (hV.and_eventually h₁).exists
  obtain ⟨m, hm, h₃⟩ := (hn.and_eventually h₁).exists
  apply forces_iff_truth.mpr <| hC (fun i ↦ V <| cond i n m) _ b _ <| by simp [h₂, h₃]
  exact fun a ↦ (hm a).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩

variable [DecidableEq α]

lemma forces_root (h : 𝐃𝐑± ⊢ A) (M : RootedModel κ α) [M.IsGL] {v : Bool → α → Prop}
    (hv : ∀ a, ∃ i, M M.root a ↔ v i a)
    (hr : ∀ i, (M.withRoot (v i)).root.IsReflexiveOf A.subfmls.prebox) : M.root ⊩ A := by
  apply RootedModel.forces_root_of_forall_toFreeTail hr
  intro V h₁ h₂
  apply sound_freeTail h
  apply (h₂ true).mono
  intro n hn
  apply (h₂ false).mono
  intro m hm
  simpa [h₁, hn, hm, or_comm] using hv

/-- `𝐃𝐑±` in terms of finite rooted models whose root is reflexive for the boxed subformulas of the
formula once it carries either of some two valuations, one of which agrees with its own at each
atom, and of `𝐆𝐋`. -/
theorem provability_TFAE : [
    𝐃𝐑± ⊢ A,
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL] (v : Bool → α → Prop),
      (∀ a, ∃ i, M M.root a ↔ v i a) →
        (∀ i, (M.withRoot (v i)).root.IsReflexiveOf A.subfmls.prebox) → M.root ⊩ A,
    𝐆𝐋 ⊢ A.mixedRfl.conj 🡒 A
  ].TFAE := by
  tfae_have 1 → 2 := fun h _ _ M _ _ ↦ forces_root h M
  tfae_have 2 → 3 := by
    intro h
    apply GL.iff_root_forces.mpr
    intro _ _ M _ h₁
    obtain ⟨v, hv, hr⟩ := RootedModel.exists_isReflexiveOf_of_forces_mixedRfl h₁
    exact h M v hv hr
  tfae_have 3 → 1 := by
    intro h
    apply sumMdp.mem₁ (D.of_GL h) ⨀ FConj_iff_forall_provable.mpr _
    intro B hB
    obtain ⟨C, D, hC, rfl⟩ := exists_mixedEntails_of_mem_mixedRfl hB
    exact provable_of_mixedEntails hC
  tfae_finish

lemma iff_forces_root : 𝐃𝐑± ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL] (v : Bool → α → Prop),
      (∀ a, ∃ i, M M.root a ↔ v i a) →
        (∀ i, (M.withRoot (v i)).root.IsReflexiveOf A.subfmls.prebox) → M.root ⊩ A :=
  provability_TFAE.out 1 2

lemma iff_provable_GL : 𝐃𝐑± ⊢ A ↔ 𝐆𝐋 ⊢ A.mixedRfl.conj 🡒 A := provability_TFAE.out 1 3

omit [DecidableEq α]

/-- `𝐃𝐑±` consists of the formulas which stay in `𝐃𝐑𝚫` when any atoms are replaced by their
negations. -/
theorem provable_iff_forall_subst : 𝐃𝐑± ⊢ A ↔ ∀ e : Set α, 𝐃𝐑𝚫 ⊢ A⟦.negOn e⟧ := by
  classical
  constructor
  · intro h e
    apply DRfnDelta.iff_forces_root.mpr
    intro _ _ M _ v hv hr
    apply RootedModel.forces_root_of_forall_toFreeTail (v := fun b ↦ v (cond b 𝚺 𝚷)) fun _ ↦ hr _
    intro V h₁ h₂
    apply toFreeTail.forces_subst_iff.mp <| sound_freeTail h _ _
    apply (h₂ true).mono
    intro n hn
    apply (h₂ false).mono
    intro m hm a
    have h₃ : V n a → V ⊤ a := by simpa [hn, h₁] using hv 𝚺 a
    have h₄ : V ⊤ a → V m a := by simpa [hm, h₁] using hv 𝚷 a
    simp only [forces_negOn_iff, toFreeTail.val_inr]
    tauto
  · intro h
    apply iff_forces_root.mpr
    intro _ _ M _ v hv hr
    let e : Set α := {a | ¬((v true a → M M.root a) ∧ (M M.root a → v false a))}
    apply RootedModel.forces_root_of_forall_toFreeTail_negOn (e := e) hr
    intro N _ V h₁ h₂
    have h₃ (a) : (M M.root a ↔ v false a) ∨ (M M.root a ↔ v true a) := by simpa using hv a
    apply DRfnDelta.sound_freeTail (h e) N
    rintro (_ | _)
    · apply (h₂ true).mono
      intro n hn a
      have := h₃ a
      simp only [hn, h₁, e, Set.mem_ofPred_eq]
      tauto
    · apply (h₂ false).mono
      intro n hn a
      have := h₃ a
      simp only [hn, h₁, e, Set.mem_ofPred_eq]
      tauto

/-- For a logic `L` between `𝐃` and `𝐃𝐑 Γ`, `𝐃` consists of the formulas which stay in `L` when any
atoms are replaced by their negations. -/
theorem _root_.FFL.ProvabilityLogic.Logic.D.provable_iff_forall_subst {L : Logic α} {Γ : Polarity}
    (h₁ : 𝐃 ⪯ L) (h₂ : L ⪯ 𝐃𝐑 Γ) : 𝐃 ⊢ A ↔ ∀ e : Set α, L ⊢ A⟦.negOn e⟧ := by
  classical
  constructor
  · exact fun h _ ↦ h₁.pbl <| D.provable_subst h
  · intro h
    apply D.iff_forces_root.mpr
    intro _ _ M _ v hr
    let e : Set α := {a | PolarizedLE Γ (fun _ : Unit ↦ v a) fun _ ↦ M M.root a}ᶜ
    apply RootedModel.forces_root_of_forall_toFreeTail_negOn (e := e) fun _ : Unit ↦ hr
    intro N _ V h₁ h₃
    apply DRfn.sound_freeTail (h₂.pbl <| h e) N
    apply (h₃ ()).mono
    intro n hn
    cases Γ <;> intro a <;> simp [hn, h₁, e, Pi.le_def] <;> tauto

/-! ### Order -/

variable {a b c : α}

lemma axiomT (h : ∀ b ≠ a, A.ModalizedIn b) : 𝐃𝐑± ⊢ □A 🡒 A := by
  apply provable_of_mixedEntails
  intro v w b hw hv
  obtain ⟨i, hi⟩ := hw a
  exact (Truth.congr_atom (by grind)).mpr (hv i)

lemma provable_box_majority_imp : 𝐃𝐑± ⊢ □((#a ⋏ #b) ⋎ (#b ⋏ #c) ⋎ (#c ⋏ #a)) 🡒 #a ⋎ #b ⋎ #c := by
  apply provable_of_mixedEntails
  intro v w _ hw hv
  have h₁ (i) : v i a ∧ v i b ∨ v i b ∧ v i c ∨ v i c ∧ v i a := by simpa using hv i
  suffices w a ∨ w b ∨ w c by simpa
  simp only [Bool.exists_bool] at hw
  grind [hw a, hw b, hw c, h₁ true, h₁ false]

instance : (𝐃𝐑± : Logic α) ⪯ 𝐃𝐑𝚫 := by
  constructor
  intro A hA
  have h₁ := provable_iff_forall_subst.mp hA ∅
  rwa [subst_negOn_empty] at h₁

lemma unprovable_axiomT_or (hab : a ≠ b) : 𝐃𝐑± ⊬ □(#a ⋎ #b) 🡒 #a ⋎ #b := by
  classical
  intro h
  have h₁ (c : α) : ∃ i, False ↔ c = cond i a b := by simpa using by grind
  have h₂ := forces_root h (.point fun _ ↦ False) h₁ fun i ↦
    RootedModel.isReflexiveOf_withRoot_point_iff.mpr <| by
      cases i <;> simp [subfmls, forces_or, Val]
  grind

lemma unprovable_axiomT_neg_or_neg (hab : a ≠ b) : 𝐃𝐑± ⊬ □(∼#a ⋎ ∼#b) 🡒 ∼#a ⋎ ∼#b := by
  classical
  intro h
  have h₁ (c : α) : ∃ i, True ↔ c ≠ cond i a b := by simpa using by grind
  have h₂ := forces_root h (.point fun _ ↦ True) h₁ fun i ↦
    RootedModel.isReflexiveOf_withRoot_point_iff.mpr <| by
      cases i <;> simp [subfmls, forces_or, forces_neg, Val]
  grind

theorem not_weakerThan_DRfn [Nonempty α] {Γ : Polarity} : ¬(𝐃𝐑± : Logic α) ⪯ 𝐃𝐑 Γ := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty α›
  cases Γ with
  | sigma =>
    exact DRfn.unprovable_axiomT_neg_atom (a := a) <| h.pbl <| axiomT fun _ h ↦ ⟨h.symm, trivial⟩
  | pi => exact DRfn.unprovable_axiomT_atom (a := a) <| h.pbl <| axiomT fun _ h ↦ h.symm

theorem _root_.FFL.ProvabilityLogic.Logic.DRfn.not_weakerThan_DRfnMixed [Nontrivial α]
    {Γ : Polarity} : ¬(𝐃𝐑 Γ : Logic α) ⪯ 𝐃𝐑± := by
  classical
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  cases Γ with
  | sigma => exact unprovable_axiomT_or hab <| h.pbl <| DRfn.axiomT (by simp)
  | pi => exact unprovable_axiomT_neg_or_neg hab <| h.pbl <| DRfn.axiomT (by simp)

instance [Nonempty α] : (𝐃 : Logic α) ⪱ 𝐃𝐑± :=
  ⟨inferInstance, fun h ↦ not_weakerThan_DRfn (Γ := 𝚺) <| h.trans inferInstance⟩

instance [Nontrivial α] : (𝐃𝐑± : Logic α) ⪱ 𝐃𝐑𝚫 :=
  ⟨inferInstance, fun h ↦ DRfn.not_weakerThan_DRfnMixed (Γ := 𝚺) <|
    (inferInstance : 𝐃𝐑𝚺 ⪯ 𝐃𝐑𝚫).trans h⟩

theorem eq_DRfnDelta_iff : (𝐃𝐑± : Logic α) = 𝐃𝐑𝚫 ↔ Subsingleton α := by
  constructor
  · intro h
    by_contra! h₁
    exact (inferInstance : (𝐃𝐑± : Logic α) ⪱ 𝐃𝐑𝚫).notWT ⟨h.ge⟩
  · intro _
    apply weakerThan_antisymm inferInstance
    rcases isEmpty_or_nonempty α with _ | ⟨⟨a⟩⟩
    · exact (inferInstance : 𝐃𝐑𝚫 ⪯ 𝐒).trans <| D.eq_S (α := α) ▸ inferInstance
    · exact DRfnDelta.weakerThan_iff.mpr fun Γ ↦ DRfn.weakerThan_iff.mpr ⟨inferInstance,
        fun _ _ ↦ axiomT (a := a) fun b h ↦ (h <| Subsingleton.elim b a).elim⟩

private lemma forces_root_of_sumMdp_modalizedIn [DecidableEq α] {ι : Type*} [Nonempty ι]
    [Countable ι]
    (h : 𝐃.sumMdp {□A 🡒 A | (a : α) (A : Formula α) (_ : ∀ b ≠ a, A.ModalizedIn b)} ⊢ B)
    (M : RootedModel κ α) [M.IsGL] {v : ι → α → Prop} (hv : ∀ a, ∃ i, v i a ↔ M M.root a)
    (hr : ∀ i, (M.withRoot (v i)).root.IsReflexiveOf B.subfmls.prebox) : M.root ⊩ B := by
  apply RootedModel.forces_root_of_forall_toFreeTail hr
  intro V h₁ h₂
  apply sumMdp.forces (fun _ h ↦ D.sound_freeTail h _ V) _ h
  rintro _ ⟨a, A, hA, rfl⟩
  obtain ⟨i, hi⟩ := hv a
  exact toFreeTail.forces_axiomT_of_modalizedIn ((h₂ i).mono fun _ hn ↦ hn ▸ h₁ ▸ hi) hA

/-- Reflection for the formulas with at most one atom outside the boxes does not axiomatize `𝐃𝐑±`,
as `provable_box_majority_imp` shows. -/
theorem unprovable_box_majority_imp (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    𝐃.sumMdp {□A 🡒 A | (d : α) (A : Formula α) (_ : ∀ b ≠ d, A.ModalizedIn b)} ⊬
      □((#a ⋏ #b) ⋎ (#b ⋏ #c) ⋎ (#c ⋏ #a)) 🡒 #a ⋎ #b ⋎ #c := by
  classical
  intro h
  let v (i : Fin 3) (d : α) : Prop := (d = a ∨ d = b ∨ d = c) ∧ d ≠ ![a, b, c] i
  have h₁ (d) : ∃ i, v i d ↔ False := by
    simpa [v, Fin.exists_fin_succ] using by grind
  have h₂ := forces_root_of_sumMdp_modalizedIn h (.point fun _ ↦ False) h₁ fun i ↦
    RootedModel.isReflexiveOf_withRoot_point_iff.mpr <| by
      fin_cases i <;> simp [subfmls, forces_or, forces_and, Val, v] <;> grind
  grind

end DRfnMixed

end Logic

end FFL.ProvabilityLogic
