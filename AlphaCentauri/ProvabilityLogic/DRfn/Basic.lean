module

public import AlphaCentauri.ProvabilityLogic.Kripke.WithRoot
public import Foundation.ProvabilityLogic.D.Basic
public import Foundation.Syntax.Predicate.Quantifier
public import Mathlib.Order.Filter.AtTopBot.ModEq

/-!
# `𝐃` with reflection for polarized formulas

Quasi-normal logics between `𝐃` and `𝐒`, obtained by restricting `□A 🡒 A` to the formulas `A` in
which the atoms outside the boxes occur with a fixed polarity.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Filter Formula Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type*} {A B : Formula α} {Γ : Polarity}

/-! ### Polarized formulas -/

/-- Every occurrence of an atom outside the boxes is positive for `𝚺`, and negative for `𝚷`. -/
def Formula.Polarized : Polarity → Formula α → Prop
  | Γ, #_    => Γ = 𝚺
  | _, ⊥     => True
  | Γ, A 🡒 B => Polarized Γ.alt A ∧ Polarized Γ B
  | _, □_    => True

namespace Formula.Polarized

@[simp] lemma atom_iff {a : α} : (#a).Polarized Γ ↔ Γ = 𝚺 := Iff.rfl

@[simp] lemma falsum : (⊥ : Formula α).Polarized Γ := trivial

@[simp] lemma box : (□A).Polarized Γ := trivial

@[simp] lemma imp_iff : (A 🡒 B).Polarized Γ ↔ A.Polarized Γ.alt ∧ B.Polarized Γ := Iff.rfl

@[simp] lemma neg_iff : (∼A).Polarized Γ ↔ A.Polarized Γ.alt := and_iff_left trivial

@[simp] lemma verum : (⊤ : Formula α).Polarized Γ := ⟨trivial, trivial⟩

@[simp] lemma or_iff : (A ⋎ B).Polarized Γ ↔ A.Polarized Γ ∧ B.Polarized Γ := by
  change ((A.Polarized Γ.alt.alt ∧ True) ∧ _) ↔ _
  simp

@[simp] lemma and_iff : (A ⋏ B).Polarized Γ ↔ A.Polarized Γ ∧ B.Polarized Γ := by
  change ((A.Polarized Γ.alt.alt ∧ (B.Polarized Γ.alt.alt ∧ True)) ∧ True) ↔ _
  simp

lemma disj {Δ : FormulaFinset α} (h : ∀ A ∈ Δ, A.Polarized Γ) : Δ.disj.Polarized Γ := by
  have : ∀ l : List (Formula α), (∀ A ∈ l, A.Polarized Γ) → (⋁l).Polarized Γ := by
    intro l
    induction l using List.induction_with_singleton with
    | hnil => simp
    | hsingle => simp
    | hcons A l hl ih => simp_all
  exact this _ (by simpa using h)

end Formula.Polarized

/-- The atoms of `A` for `𝚺`, and their negations for `𝚷`. -/
def Formula.polarizedAtoms [DecidableEq α] (A : Formula α) : Polarity → FormulaFinset α
  | 𝚺 => A.atoms.image (#·)
  | 𝚷 => A.atoms.image (∼#·)

lemma Formula.polarized_of_mem_polarizedAtoms [DecidableEq α] (h : B ∈ A.polarizedAtoms Γ) :
    B.Polarized Γ := by
  rcases Γ with _ | _ <;>
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
    simp

/-- The pointwise order of valuations for `𝚺`, and the reverse order for `𝚷`. -/
def Kripke.PolarizedLE : Polarity → (α → Prop) → (α → Prop) → Prop
  | 𝚺, v, w => v ≤ w
  | 𝚷, v, w => w ≤ v

namespace Kripke.PolarizedLE

variable {v w : α → Prop}

@[simp] lemma sigma_iff : PolarizedLE 𝚺 v w ↔ v ≤ w := Iff.rfl

@[simp] lemma pi_iff : PolarizedLE 𝚷 v w ↔ w ≤ v := Iff.rfl

@[simp] lemma alt_iff : PolarizedLE Γ.alt v w ↔ PolarizedLE Γ w v := by rcases Γ <;> rfl

@[simp, refl] lemma refl : PolarizedLE Γ v v := by rcases Γ <;> exact le_rfl

end Kripke.PolarizedLE

lemma Kripke.Model.World.forces_of_polarized [DecidableEq α] {κ κ' : Type*} [Nonempty κ]
    [Nonempty κ'] {M : Model κ α} {N : Model κ' α} {x : M.World} {y : N.World}
    (hv : PolarizedLE Γ (M x) (N y)) (hb : ∀ B, □B ∈ A.subfmls → (x ⊩ □B ↔ y ⊩ □B))
    (hA : A.Polarized Γ) (hx : x ⊩ A) : y ⊩ A := by
  suffices h : ∀ Γ, A.Polarized Γ → (PolarizedLE Γ (M x) (N y) → x ⊩ A → y ⊩ A) ∧
      (PolarizedLE Γ (N y) (M x) → y ⊩ A → x ⊩ A) from (h Γ hA).1 hv hx
  clear hA hv hx
  intro Γ hA
  induction A generalizing Γ with
  | atom a =>
    obtain rfl := hA
    exact ⟨fun h ↦ h a, fun h ↦ h a⟩
  | falsum => exact ⟨fun _ ↦ id, fun _ ↦ id⟩
  | imp A B ihA ihB =>
    replace ihA := ihA (fun C hC ↦ hb C (subfmls_trans mem_subfmls_imp_left hC)) _ hA.1
    replace ihB := ihB (fun C hC ↦ hb C (subfmls_trans mem_subfmls_imp_right hC)) _ hA.2
    simp only [PolarizedLE.alt_iff] at ihA
    exact ⟨fun h hx hy ↦ ihB.1 h (hx (ihA.2 h hy)), fun h hy hx ↦ ihB.2 h (hy (ihA.1 h hx))⟩
  | box A => exact ⟨fun _ ↦ (hb A mem_subfmls_self).mp, fun _ ↦ (hb A mem_subfmls_self).mpr⟩

/-! ### The logics -/

/-- A logic closed under modus ponens contains `L₁.sumMdp L₂` if it contains `L₁` and `L₂`. -/
lemma Logic.sumMdp.weakerThan_of {L₁ L₂ L : Logic α} [ModusPonens L] (h₁ : L₁ ⪯ L)
    (h₂ : ∀ A ∈ L₂, L ⊢ A) : L₁.sumMdp L₂ ⪯ L := by
  constructor
  intro A hA
  induction (hA : SumMdp _ _ A) with
  | mem₁ hA => exact h₁.pbl hA
  | mem₂ hA => exact h₂ _ hA
  | mdp _ _ ih₁ ih₂ => exact (show L ⊢ _ 🡒 _ from ih₁) ⨀ (show L ⊢ _ from ih₂)

/-- `𝐃` with `□A 🡒 A` for the formulas `A` polarized for some `Γ ∈ P`, closed under modus
ponens. -/
def Logic.DRfn (P : Set Polarity) : Logic α :=
  Logic.sumMdp 𝐃 {C | ∃ Γ ∈ P, ∃ A : Formula α, A.Polarized Γ ∧ C = □A 🡒 A}

notation "𝐃𝐑" => Logic.DRfn

/-- `𝐃` with `(□A 🡒 A) ⋎ (□B 🡒 B)` for `A` polarized for `𝚺` and `B` polarized for `𝚷`, closed
under modus ponens. -/
def Logic.DRfnOr : Logic α :=
  Logic.sumMdp 𝐃 {C | ∃ A B : Formula α, A.Polarized 𝚺 ∧ B.Polarized 𝚷 ∧
    C = (□A 🡒 A) ⋎ (□B 🡒 B)}

notation "𝐃𝐑∨" => Logic.DRfnOr

/-- The instances `□(⩖ B ∈ Δ, B) 🡒 ⩖ B ∈ Δ, B` of reflection for sets `Δ` of boxed subformulas of
`A` and of elements of `X`. -/
noncomputable def Formula.rflDisj [DecidableEq α] (A : Formula α) (X : FormulaFinset α) :
    FormulaFinset α :=
  (A.subfmls.prebox.box ∪ X).powerset.image fun Δ : FormulaFinset α ↦ □Δ.disj 🡒 Δ.disj

/-- If the root forces the instances `A.rflDisj X`, then some point above it forces the same boxed
subformulas of `A` and no more elements of `X`. -/
lemma Kripke.RootedModel.exists_rel_of_forces_rflDisj [DecidableEq α] {κ : Type*} [Nonempty κ]
    {M : RootedModel κ α} [IsTrans _ M.Rel] {X : FormulaFinset α}
    (h : M.root ⊩ (A.rflDisj X).conj) :
    ∃ x, M.root ≺ x ∧ (∀ B, □B ∈ A.subfmls → (x ⊩ □B ↔ M.root ⊩ □B)) ∧
      ∀ B ∈ X, x ⊩ B → M.root ⊩ B := by
  classical
  let Δ := (A.subfmls.prebox.box ∪ X).filter fun B ↦ M.root ⊮ B
  have h₁ : M.root ⊩ □Δ.disj 🡒 Δ.disj := forces_conj.mp h _ <|
    Finset.mem_image.mpr ⟨Δ, Finset.mem_powerset.mpr (Finset.filter_subset _ _), rfl⟩
  have h₂ : M.root ⊮ Δ.disj := fun h ↦ by
    obtain ⟨B, hB, hB'⟩ := forces_disj.mp h
    exact (Finset.mem_filter.mp hB).2 hB'
  obtain ⟨x, Rx, hx⟩ := not_forces_box.mp fun h ↦ h₂ (h₁ h)
  have h₃ {B : Formula α} (hB : B ∈ A.subfmls.prebox.box ∪ X) (hB' : x ⊩ B) : M.root ⊩ B :=
    by_contra fun h ↦ hx <| forces_disj.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, h⟩, hB'⟩
  refine ⟨x, Rx, fun B hB ↦ ⟨h₃ ?_, fun h y Ry ↦ h y (IsTrans.trans _ _ _ Rx Ry)⟩,
    fun B hB ↦ h₃ (Finset.mem_union_right _ hB)⟩
  exact Finset.mem_union_left _ <|
    Finset.mem_image.mpr ⟨B, FormulaFinset.mem_prebox.mpr hB, rfl⟩

namespace Logic.DRfn

variable {P P' : Set Polarity}

lemma of_D (h : 𝐃 ⊢ A) : 𝐃𝐑 P ⊢ A := sumMdp.mem₁ h

lemma axiomT (hΓ : Γ ∈ P) (hA : A.Polarized Γ) : 𝐃𝐑 P ⊢ □A 🡒 A :=
  sumMdp.mem₂ ⟨Γ, hΓ, A, hA, rfl⟩

instance : Entailment.Cl (𝐃𝐑 P : Logic α) := inferInstanceAs (Entailment.Cl (Logic.sumMdp _ _))

instance : (𝐃 : Logic α) ⪯ 𝐃𝐑 P := ⟨fun _ ↦ of_D⟩

/-- A logic closed under modus ponens contains `𝐃𝐑 P` if it contains the axioms. -/
lemma weakerThan_of {L : Logic α} [ModusPonens L] (hD : 𝐃 ⪯ L)
    (h : ∀ Γ ∈ P, ∀ A : Formula α, A.Polarized Γ → L ⊢ □A 🡒 A) : 𝐃𝐑 P ⪯ L := by
  apply sumMdp.weakerThan_of hD
  rintro _ ⟨Γ, hΓ, A, hA, rfl⟩
  exact h Γ hΓ A hA

lemma weakerThan_of_subset (h : P ⊆ P') : (𝐃𝐑 P : Logic α) ⪯ 𝐃𝐑 P' :=
  weakerThan_of inferInstance fun _ hΓ _ ↦ axiomT (h hΓ)

@[simp] lemma empty_eq : (𝐃𝐑 ∅ : Logic α) = 𝐃 :=
  weakerThan_antisymm (weakerThan_of inferInstance <| by simp) inferInstance

instance : (𝐃𝐑 P : Logic α) ⪯ 𝐒 := weakerThan_of inferInstance fun _ _ _ _ ↦ S.axiomT

instance : Consistent (𝐃𝐑 P : Logic α) := .of_le (𝓢 := 𝐒) inferInstance inferInstance

/-- `𝐃𝐑 P` is sound for the root of a chain on which, for every `Γ ∈ P`, valuations below the one
of the root in the order of `Γ` recur. -/
lemma sound_freeTail (h : 𝐃𝐑 P ⊢ A) {κ : Type*} [Nonempty κ] (M : Model κ α) [M.IsGL]
    {V : ℕ∞ → α → Prop} (hV : ∀ Γ ∈ P, ∃ᶠ n : ℕ in atTop, PolarizedLE Γ (V n) (V ⊤)) :
    Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] A := by
  classical
  induction (h : SumMdp _ _ A) with
  | mem₁ h => exact D.sound_freeTail h M V
  | mem₂ h =>
    obtain ⟨Γ, hΓ, A, hA, rfl⟩ := h
    intro h
    obtain ⟨n, hn, hb⟩ := ((hV Γ hΓ).and_eventually <|
      toFreeTail.eventually_forces_box_iff (M := M) (V := V) A.subfmls.prebox).exists
    exact forces_of_polarized (x := Sum.inr (n : ℕ∞)) hn
      (fun B hB ↦ hb B (FormulaFinset.mem_prebox.mpr hB)) hA
      (h _ (toFreeTail.rel_inr_inr.mpr (by simp)))
  | mdp _ _ ih₁ ih₂ => exact ih₁ ih₂

end Logic.DRfn

open Classical in
/-- The instances of the axioms of `𝐃𝐑 P` which decide whether `𝐃𝐑 P` proves `A`. -/
noncomputable def Formula.polarizedRfl [DecidableEq α] (A : Formula α) (P : Set Polarity)
    (Γ : Polarity) : FormulaFinset α :=
  A.rflDisj (if Γ ∈ P then A.polarizedAtoms Γ else ∅)

namespace Logic.DRfn

variable {P P' : Set Polarity}

lemma provable_of_mem_polarizedRfl [DecidableEq α] (h : B ∈ A.polarizedRfl P Γ) : 𝐃𝐑 P ⊢ B := by
  obtain ⟨Δ, hΔ, rfl⟩ := Finset.mem_image.mp h
  replace hΔ := Finset.mem_powerset.mp hΔ
  by_cases hΓ : Γ ∈ P
  · refine axiomT hΓ <| Polarized.disj fun B hB ↦ ?_
    rcases Finset.mem_union.mp (hΔ hB) with hB | hB
    · obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hB
      simp
    · exact polarized_of_mem_polarizedAtoms (by simpa [hΓ] using hB)
  · have : Δ = Δ.prebox.box := by
      ext B
      constructor
      · intro hB
        have h : B ∈ A.subfmls.prebox.box := by simpa [hΓ] using hΔ hB
        obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨C, FormulaFinset.mem_prebox.mpr hB, rfl⟩
      · exact fun hB ↦ FormulaFinset.box_prebox_subset hB
    exact of_D (this ▸ D.axiomD_disj)

variable {α : Type u} {A : Formula α}

/-- `𝐃𝐑 P` in terms of chains whose root carries its own valuation, of finite rooted models with
further valuations of the root, and of `𝐆𝐋`. -/
theorem provability_TFAE [DecidableEq α] : [
    𝐃𝐑 P ⊢ A,
    ∀ {κ : Type u} [Nonempty κ] (M : Model κ α) [M.IsGL] (V : ℕ∞ → α → Prop),
      (∀ Γ ∈ P, ∃ᶠ n : ℕ in atTop, PolarizedLE Γ (V n) (V ⊤)) →
        Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] A,
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL] (w : Polarity → α → Prop),
      (∀ Γ ∈ P, PolarizedLE Γ (w Γ) (M M.root)) → (∀ Γ, M.Reflects (w Γ) A) → M.root ⊩ A,
    𝐆𝐋 ⊢ (A.polarizedRfl P 𝚺).conj 🡒 (A.polarizedRfl P 𝚷).conj 🡒 A
  ].TFAE := by
  classical
  tfae_have 1 → 2 := fun h _ _ M _ V hV ↦ sound_freeTail h M hV
  tfae_have 2 → 3 := by
    intro h κ _ M _ w hw hr
    let V : ℕ∞ → α → Prop := fun i ↦
      if i = ⊤ then M M.root else if Even i.toNat then w 𝚺 else w 𝚷
    have hV₁ {n : ℕ} (hn : Even n) : V n = w 𝚺 := by simp [V, hn]
    have hV₂ {n : ℕ} (hn : Odd n) : V n = w 𝚷 := by simp [V, Nat.not_even_iff_odd.mpr hn]
    have h₁ := h (M.withRoot (V 0)).toModel V fun Γ hΓ ↦ by
      have hp : ∃ᶠ n : ℕ in atTop, V n = w Γ := by
        rcases Γ with _ | _
        · exact Nat.frequently_even.mono fun _ ↦ hV₁
        · exact Nat.frequently_odd.mono fun _ ↦ hV₂
      exact hp.mono fun n hn ↦ by simpa [hn, V] using hw Γ hΓ
    have h₂ := (RootedModel.forces_toFreeTail_iff_of_reflects (M := M) (V := V) (A := A)
      (fun n ↦ n.even_or_odd.elim (hV₁ · ▸ hr 𝚺) (hV₂ · ▸ hr 𝚷)) mem_subfmls_self ⊤).mp h₁
    have h₃ : V ⊤ = M M.root := by simp [V]
    rwa [h₃, RootedModel.withRoot.eq_self] at h₂
  tfae_have 3 → 4 := by
    intro h
    apply GL.iff_root_forces.mpr
    intro κ _ M _ h₁ h₂
    have h₃ : ∀ Γ, M.root ⊩ (A.polarizedRfl P Γ).conj := by rintro (_ | _); exacts [h₁, h₂]
    choose x Rx hb ha using fun Γ ↦ RootedModel.exists_rel_of_forces_rflDisj (h₃ Γ)
    apply h M fun Γ a ↦ if a ∈ A.atoms then M (x Γ) a else M M.root a
    · intro Γ hΓ
      have h₄ := ha Γ
      rcases Γ with _ | _
      · intro a h
        by_cases haA : a ∈ A.atoms
        · exact h₄ (#a) (by rw [ite_eq_left hΓ]; exact Finset.mem_image_of_mem _ haA)
            (by simpa [haA] using h)
        · simpa [haA] using h
      · intro a h
        by_cases haA : a ∈ A.atoms
        · suffices x .pi ⊩ #a by simpa [haA] using this
          by_contra h'
          exact h₄ (∼#a) (by rw [ite_eq_left hΓ]; exact Finset.mem_image_of_mem _ haA) h' h
        · simpa [haA] using h
    · intro Γ B hB h
      exact (RootedModel.forces_root_withRoot_iff_of_forall_box (N := M.toModel) (x := x Γ)
        (by simp +contextual) (hb Γ) (subfmls_trans hB (by grind))).mpr (h _ (Rx Γ))
  tfae_have 4 → 1 := fun h ↦ of_D (D.of_GL h) ⨀
    FConj_iff_forall_provable.mpr (fun _ ↦ provable_of_mem_polarizedRfl) ⨀
    FConj_iff_forall_provable.mpr (fun _ ↦ provable_of_mem_polarizedRfl)
  tfae_finish

lemma iff_provable_GL [DecidableEq α] : 𝐃𝐑 P ⊢ A ↔
    𝐆𝐋 ⊢ (A.polarizedRfl P 𝚺).conj 🡒 (A.polarizedRfl P 𝚷).conj 🡒 A := provability_TFAE.out 1 4

lemma iff_forces_freeTail : 𝐃𝐑 P ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : Model κ α) [M.IsGL] (V : ℕ∞ → α → Prop),
      (∀ Γ ∈ P, ∃ᶠ n : ℕ in atTop, PolarizedLE Γ (V n) (V ⊤)) →
        Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] A := by
  classical
  exact provability_TFAE.out 1 2

lemma iff_forces_root [DecidableEq α] : 𝐃𝐑 P ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL] (w : Polarity → α → Prop),
      (∀ Γ ∈ P, PolarizedLE Γ (w Γ) (M M.root)) → (∀ Γ, M.Reflects (w Γ) A) → M.root ⊩ A :=
  provability_TFAE.out 1 3

lemma exists_countermodel [DecidableEq α] (h : 𝐃𝐑 P ⊬ A) :
    ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α) (_ : M.IsFiniteGL)
      (w : Polarity → α → Prop),
      (∀ Γ ∈ P, PolarizedLE Γ (w Γ) (M M.root)) ∧ (∀ Γ, M.Reflects (w Γ) A) ∧ M.root ⊮ A := by
  simpa using iff_forces_root.not.mp h

end Logic.DRfn

end FFL.ProvabilityLogic

end
