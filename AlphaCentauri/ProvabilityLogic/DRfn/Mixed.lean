module

public import AlphaCentauri.ProvabilityLogic.DRfn.Order
public import Foundation.ProvabilityLogic.Classification.DS
public import Mathlib.Tactic.FinCases

/-!
# `𝐃` with reflection for mixtures of two valuations

The logic between `𝐃` and `𝐃𝐑𝚺𝚷` whose formulas stay in `𝐃𝐑𝚺𝚷` when atoms are replaced by their
negations.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Filter Formula Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {A B : Formula α}

namespace Formula

/-- If `C` is true for two valuations of the atoms, then `D` is true for every valuation which at
each atom agrees with one of them, the boxed formulas having the same values throughout. -/
def MixedEntails (C D : Formula α) : Prop :=
  ∀ (v : Bool → α → Prop) (w : α → Prop) (b : Formula α → Prop),
    (∀ a, ∃ i, w a ↔ v i a) → (∀ i, C.IsTrue (v i) b) → D.IsTrue w b

variable [DecidableEq α]

open Classical in
/-- The instances of `□C 🡒 D` with `C.MixedEntails D` for the conjunctions `C` of disjunctions, and
the disjunctions `D`, of boxed subformulas of `A`, atoms of `A` and their negations. -/
noncomputable def mixedRfl (A : Formula α) : FormulaFinset α :=
  letI Δ := A.subfmls.prebox.box ∪ (A.polarizedAtoms 𝚺 ∪ A.polarizedAtoms 𝚷)
  ((Δ.powerset.powerset ×ˢ Δ.powerset).filter fun p ↦
    (p.1.image Finset.disj).conj.MixedEntails p.2.disj).image fun p ↦
      □(p.1.image Finset.disj).conj 🡒 p.2.disj

lemma forall_mem_mixedRfl {P : Formula α → Prop} : (∀ B ∈ A.mixedRfl, P B) ↔
    letI Δ := A.subfmls.prebox.box ∪ (A.polarizedAtoms 𝚺 ∪ A.polarizedAtoms 𝚷)
    ∀ X ⊆ Δ.powerset, ∀ Δ' ⊆ Δ, (X.image Finset.disj).conj.MixedEntails Δ'.disj →
      P (□(X.image Finset.disj).conj 🡒 Δ'.disj) := by
  simp only [mixedRfl, Finset.forall_mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powerset, and_imp, Prod.forall]
  grind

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

lemma Formula.MixedEntails.subst_negOn (h : A.MixedEntails B) :
    (A⟦.negOn e⟧).MixedEntails (B⟦.negOn e⟧) := by
  intro v w b hw hA
  apply IsTrue.subst_iff.mpr <| h _ _ _ _ fun i ↦ IsTrue.subst_iff.mp (hA i)
  intro a
  apply (hw a).imp
  intro i hi
  by_cases ha : a ∈ e <;> simp [Substitution.negOn, ha, hi]

lemma Kripke.Model.World.forces_negOn_iff {M : Model κ α} {x : M.World} {a : α} :
    x ⊩ Substitution.negOn e a ↔ (a ∉ e ↔ M x a) := by
  by_cases h : a ∈ e <;> simp [Substitution.negOn, h, forces_neg, forces_atom]

lemma Kripke.Model.World.forces_subst_negOn_subst_negOn_iff {M : Model κ α} {x : M.World} :
    x ⊩ A⟦.negOn e⟧⟦.negOn e⟧ ↔ x ⊩ A := by
  induction A generalizing x with
  | atom a => by_cases h : a ∈ e <;> simp [Substitution.negOn, h, forces_neg]
  | falsum => rfl
  | imp A B ihA ihB => exact imp_congr ihA ihB
  | box A ih => exact forall₂_congr fun _ _ ↦ ih

/-- Let the root of `M` be reflexive for the boxed subformulas of `A` once it carries any of the
countably many valuations `v i`. If `A` with the atoms in `e` negated is true at the limit of the
tails in which these valuations, negated in `e`, recur, then the root forces `A`. -/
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
  · intro i
    apply (h₂ i).mono
    intro n hn
    simp [forces_negOn_iff, hn]

end

section

variable [DecidableEq α] {κ : Type*} [Nonempty κ] {M : RootedModel κ α}

/-- If the root forces the instances `A.mixedRfl`, then there are two points above it that force no
other boxed subformulas of `A`, and one of which agrees with it at each atom of `A`. -/
lemma Kripke.RootedModel.exists_rel_of_forces_mixedRfl (h : M.root ⊩ A.mixedRfl.conj) :
    ∃ x : Bool → M.World, (∀ i, M.root ≺ x i) ∧
      (∀ i, ∀ B, □B ∈ A.subfmls → x i ⊩ □B → M.root ⊩ □B) ∧
        ∀ a ∈ A.atoms, ∃ i, M M.root a ↔ M (x i) a := by
  classical
  let Δ := A.subfmls.prebox.box ∪ (A.polarizedAtoms 𝚺 ∪ A.polarizedAtoms 𝚷)
  let X := Δ.powerset.filter fun Δ' ↦ M.root ⊩ □Δ'.disj
  let Δ₀ := Δ.filter (M.root ⊮ ·)
  have h₁ : ¬(X.image Finset.disj).conj.MixedEntails Δ₀.disj := by
    intro h₁
    have h₂ := forall_mem_mixedRfl.mp (forces_conj.mp h) X (Finset.filter_subset _ _) Δ₀
      (Finset.filter_subset _ _) h₁ fun x Rx ↦ forces_conj.mpr <| Finset.forall_mem_image.mpr
        fun Δ' hΔ' ↦ (Finset.mem_filter.mp hΔ').2 x Rx
    grind
  simp only [MixedEntails, not_forall] at h₁
  obtain ⟨v, w, b, hv, h₁, h₂⟩ := h₁
  replace h₂ : ∀ B ∈ Δ, B.IsTrue w b → M.root ⊩ B := by simpa [Δ₀, not_imp_not] using h₂
  have h₃ (i) : ∃ x, M.root ≺ x ∧ ∀ B ∈ Δ, x ⊩ B → B.IsTrue (v i) b := by
    by_contra! h₃
    have h₄ : Δ.filter (¬·.IsTrue (v i) b) ∈ X := by
      simp only [X, Finset.mem_filter, Finset.mem_powerset, Finset.filter_subset, true_and]
      intro x Rx
      grind [h₃ x Rx]
    obtain ⟨B, hB, h₅⟩ := IsTrue.disj_iff.mp <| IsTrue.conj_iff.mp (h₁ i) _ <|
      Finset.mem_image_of_mem _ h₄
    grind
  choose x Rx hx using h₃
  use x, Rx
  constructor
  · exact fun i B hB h ↦ h₂ (□B) (by simp [Δ, hB]) <| hx i (□B) (by simp [Δ, hB]) h
  · intro a ha
    have h₄ : #a ∈ Δ ∧ ∼#a ∈ Δ := by simpa [Δ, ha] using ⟨a, ha, rfl⟩
    apply (hv a).imp
    intro i hi
    grind [IsTrue.atom_iff, IsTrue.neg_iff, h₂ _ h₄.1, h₂ _ h₄.2, hx i _ h₄.1, hx i _ h₄.2]

/-- If the root forces the instances `A.mixedRfl`, then it is reflexive for the boxed subformulas of
`A` once it carries either of some two valuations, one of which agrees with its own at each atom. -/
lemma Kripke.RootedModel.exists_isReflexiveOf_of_forces_mixedRfl [IsTrans _ M.Rel]
    [Std.Irrefl M.Rel] (h : M.root ⊩ A.mixedRfl.conj) :
    ∃ v : Bool → α → Prop, (∀ a, ∃ i, M M.root a ↔ v i a) ∧
      ∀ i, (M.withRoot (v i)).root.IsReflexiveOf A.subfmls.prebox := by
  obtain ⟨x, Rx, hb, ha⟩ := exists_rel_of_forces_mixedRfl h
  use fun i a ↦ if a ∈ A.atoms then M (x i) a else M M.root a
  constructor
  · intro a
    by_cases h₁ : a ∈ A.atoms <;> simp [h₁, ha]
  · exact fun i ↦ isReflexiveOf_withRoot_of_rel (Rx i) (by simp +contextual) fun B hB ↦
      ⟨hb i B hB, fun h y Ry ↦ h y <| IsTrans.trans _ _ _ (Rx i) Ry⟩

end

namespace Logic

variable {κ : Type*} [Nonempty κ]

/-- `𝐃` with `□A 🡒 B` for the formulas `A` and `B` with `A.MixedEntails B`, closed under modus
ponens. -/
abbrev DRfnMixed : Logic α :=
  𝐃.sumMdp {□A 🡒 B | (A : Formula α) (B : Formula α) (_ : A.MixedEntails B)}

@[inherit_doc]
notation "𝐃𝐑±" => Logic.DRfnMixed

namespace DRfnMixed

lemma provable_of_mixedEntails (h : A.MixedEntails B) : 𝐃𝐑± ⊢ □A 🡒 B := sumMdp.mem₂ ⟨A, B, h, rfl⟩

instance : (𝐃 : Logic α) ⪯ 𝐃𝐑± := ⟨fun _ ↦ sumMdp.mem₁⟩

lemma provable_subst_negOn {e : Set α} (h : 𝐃𝐑± ⊢ A) : 𝐃𝐑± ⊢ A⟦.negOn e⟧ := by
  induction (h : SumMdp _ _ A) with
  | mem₁ h => exact sumMdp.mem₁ <| D.provable_subst h
  | mem₂ h =>
    obtain ⟨A, B, h, rfl⟩ := h
    exact provable_of_mixedEntails h.subst_negOn
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂

lemma sound_freeTail (h : 𝐃𝐑± ⊢ A) (M : Model κ α) [M.IsGL] {V : ℕ∞ → α → Prop}
    (hV : ∃ᶠ n : ℕ in atTop, ∃ᶠ m : ℕ in atTop, ∀ a, (V ⊤ a ↔ V n a) ∨ (V ⊤ a ↔ V m a)) :
    Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] A := by
  classical
  apply sumMdp.forces (fun _ h ↦ D.sound_freeTail h M V) _ h
  rintro _ ⟨C, D, hC, rfl⟩ h
  let b (B : Formula α) : Prop := Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] □B
  have h₁ : ∀ᶠ n : ℕ in atTop, C.IsTrue (V n) b := by
    filter_upwards [(eventually_all_finset C.subfmls.prebox).mpr fun B _ ↦
      toFreeTail.eventually_forces_box_iff (M := M) (V := V) B] with n hn
    apply (IsTrue.congr (by simp) _).mp <| forces_iff_isTrue.mp <| h (.inr n) <|
      toFreeTail.rel_inr_inr.mpr <| by simp
    simpa using hn
  obtain ⟨n, hn, h₂⟩ := (hV.and_eventually h₁).exists
  obtain ⟨m, hm, h₃⟩ := (hn.and_eventually h₁).exists
  apply forces_iff_isTrue.mpr <| hC (fun i ↦ V <| cond i n m) _ b _ <| by simp [h₂, h₃]
  exact fun a ↦ (hm a).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩

section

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
  tfae_have 3 → 1 := fun h ↦ sumMdp.mem₁ (D.of_GL h) ⨀ (FConj_iff_forall_provable.mpr <|
    forall_mem_mixedRfl.mpr fun _ _ _ _ ↦ provable_of_mixedEntails)
  tfae_finish

lemma iff_forces_root : 𝐃𝐑± ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL] (v : Bool → α → Prop),
      (∀ a, ∃ i, M M.root a ↔ v i a) →
        (∀ i, (M.withRoot (v i)).root.IsReflexiveOf A.subfmls.prebox) → M.root ⊩ A :=
  provability_TFAE.out 1 2

lemma iff_provable_GL : 𝐃𝐑± ⊢ A ↔ 𝐆𝐋 ⊢ A.mixedRfl.conj 🡒 A := provability_TFAE.out 1 3

omit [DecidableEq α]

end

instance : (𝐃𝐑± : Logic α) ⪯ 𝐃𝐑𝚺𝚷 := by
  classical
  constructor
  intro A h
  apply DRfnSigmaPi.iff_forces_root.mpr
  intro _ _ M _ v hv hr
  apply forces_root h M (v := fun i ↦ v (cond i 𝚺 𝚷)) _ fun _ ↦ hr _
  intro a
  have h₁ : v 𝚺 a → M M.root a := hv 𝚺 a
  have h₂ : M M.root a → v 𝚷 a := hv 𝚷 a
  simp only [Bool.exists_bool, Bool.cond_true, Bool.cond_false]
  tauto

/-- `𝐃𝐑±` consists of the formulas which stay in `𝐃𝐑𝚺𝚷` when any atoms are replaced by their
negations. -/
theorem provable_iff_forall_subst : 𝐃𝐑± ⊢ A ↔ ∀ e : Set α, 𝐃𝐑𝚺𝚷 ⊢ A⟦.negOn e⟧ := by
  classical
  apply Iff.intro fun h _ ↦ WeakerThan.pbl <| provable_subst_negOn h
  intro h
  apply iff_forces_root.mpr
  intro _ _ M _ v hv hr
  let e : Set α := {a | ¬((v true a → M M.root a) ∧ (M M.root a → v false a))}
  apply RootedModel.forces_root_of_forall_toFreeTail_negOn (e := e) hr
  intro N _ V h₁ h₂
  apply DRfnSigmaPi.sound_freeTail (h e) N
  have h₃ (a) : (M M.root a ↔ v false a) ∨ (M M.root a ↔ v true a) := by simpa using hv a
  intro Γ
  apply (h₂ (Γ = 𝚺)).mono
  intro n hn
  cases Γ <;> intro a <;> have := h₃ a <;> simp [hn, h₁, e] <;> tauto

end DRfnMixed

/-- For a logic `L` between `𝐃` and `𝐃𝐑 Γ`, `𝐃` consists of the formulas which stay in `L` when any
atoms are replaced by their negations. -/
theorem D.provable_iff_forall_subst {L : Logic α} {Γ : Polarity} (h₁ : 𝐃 ⪯ L) (h₂ : L ⪯ 𝐃𝐑 Γ) :
    𝐃 ⊢ A ↔ ∀ e : Set α, L ⊢ A⟦.negOn e⟧ := by
  classical
  apply Iff.intro fun h _ ↦ h₁.pbl <| D.provable_subst h
  intro h
  apply D.iff_forces_root.mpr
  intro _ _ M _ v hr
  let e : Set α := {a | PolarizedLE Γ (fun _ : Unit ↦ v a) fun _ ↦ M M.root a}ᶜ
  apply RootedModel.forces_root_of_forall_toFreeTail_negOn (e := e) fun _ : Unit ↦ hr
  intro N _ V h₃ h₄
  apply DRfn.sound_freeTail (h₂.pbl <| h e) N
  apply (h₄ ()).mono
  intro n hn
  cases Γ <;> intro a <;> simp [hn, h₃, e, Pi.le_def] <;> tauto

/-! ### The formulas which stay in a logic when atoms are replaced by their negations -/

/-- The formulas which stay in `L` when any atoms are replaced by their negations. -/
def negCore (L : Logic α) : Logic α := {A | ∀ e : Set α, L ⊢ A⟦.negOn e⟧}

section

variable {L L' : Logic α}

lemma negCore_weakerThan : L.negCore ⪯ L := ⟨fun A h ↦ subst_negOn_empty (A := A) ▸ h ∅⟩

lemma negCore_eq_self (hL : ∀ {A} {s : Substitution α α}, L ⊢ A → L ⊢ A⟦s⟧) : L.negCore = L :=
  negCore_weakerThan.subset.antisymm fun _ h _ ↦ hL h

@[simp]
lemma negCore_sumQuasiNormal : (L +ᴸ L').negCore = (L +ᴸ L') := negCore_eq_self sumQuasiNormal.subst

@[simp]
lemma negCore_inter : (L ∩ L').negCore = L.negCore ∩ L'.negCore := Set.ext fun _ ↦ forall_and

@[simp]
lemma negCore_D : (𝐃 : Logic α).negCore = 𝐃 := negCore_eq_self D.provable_subst

@[simp]
lemma negCore_DRfnSigmaPi : (𝐃𝐑𝚺𝚷 : Logic α).negCore = 𝐃𝐑± :=
  Set.ext fun _ ↦ DRfnMixed.provable_iff_forall_subst.symm

lemma negCore_eq_D {Γ : Polarity} (h₁ : 𝐃 ⪯ L) (h₂ : L ⪯ 𝐃𝐑 Γ) : L.negCore = 𝐃 :=
  Set.ext fun _ ↦ (D.provable_iff_forall_subst h₁ h₂).symm

lemma negCore_mem (hL : L ∈ ({𝐃, 𝐃𝐑𝚫, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚺𝚷, 𝐒} : Set (Logic α))) :
    L.negCore ∈ ({𝐃, 𝐃𝐑±, 𝐒} : Set (Logic α)) := by
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact .inl <| negCore_eq_D (Γ := 𝚺) inferInstance inferInstance
  · exact .inl <| negCore_eq_D inferInstance (.refl _)
  · exact .inl <| negCore_eq_D inferInstance (.refl _)
  · simp
  · simp

end

/-! ### Order -/

namespace DRfnMixed

variable {Γ : Polarity} {a b c : α}

lemma axiomT (h : ∀ b ≠ a, A.ModalizedIn b) : 𝐃𝐑± ⊢ □A 🡒 A := by
  classical
  apply provable_of_mixedEntails
  intro v w b hw hv
  obtain ⟨i, hi⟩ := hw a
  exact (IsTrue.congr (by grind) (by simp)).mpr (hv i)

theorem weakerThan_DRfn_iff : (𝐃𝐑± : Logic α) ⪯ 𝐃𝐑 Γ ↔ IsEmpty α := by
  constructor
  · intro h
    by_contra! h₁
    obtain ⟨a⟩ := h₁
    cases Γ with
    | sigma =>
      exact DRfn.unprovable_axiomT_neg_atom (a := a) <| h.pbl <| axiomT fun _ h ↦ ⟨h.symm, trivial⟩
    | pi => exact DRfn.unprovable_axiomT_atom (a := a) <| h.pbl <| axiomT fun _ h ↦ h.symm
  · intro h
    exact (inferInstance : 𝐃𝐑± ⪯ 𝐃𝐑𝚺𝚷).trans <| (inferInstance : 𝐃𝐑𝚺𝚷 ⪯ 𝐒).trans <|
      D.eq_S_iff.mpr h ▸ inferInstance

instance [Nonempty α] : (𝐃 : Logic α) ⪱ 𝐃𝐑± := ⟨inferInstance, fun h ↦
  not_isEmpty_of_nonempty α <| (weakerThan_DRfn_iff (Γ := 𝚺)).mp <| h.trans inferInstance⟩

theorem _root_.FFL.ProvabilityLogic.Logic.DRfn.weakerThan_DRfnMixed_iff :
    (𝐃𝐑 Γ : Logic α) ⪯ 𝐃𝐑± ↔ Subsingleton α := by
  classical
  constructor
  · intro h
    by_contra! h₁
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    let l (c : α) : Formula α := if Γ = 𝚺 then #c else ∼#c
    have h₂ (c : α) : ∃ i, Γ = 𝚷 ↔ (c = cond i a b ↔ Γ = 𝚺) := by
      cases Γ <;> simpa using by grind
    have h₃ := forces_root (A := □(l a ⋎ l b) 🡒 l a ⋎ l b)
      (h.pbl <| DRfn.axiomT (by cases Γ <;> simp [l])) (.point fun _ ↦ Γ = 𝚷) h₂ fun i ↦
        RootedModel.isReflexiveOf_withRoot_point_iff.mpr <| by
          cases Γ <;> cases i <;> simp [l, subfmls, forces_or, forces_neg, Val]
    cases Γ <;> simp [l, forces_box, forces_neg, forces_or, forces_imp, Val] at h₃
  · intro _
    rcases isEmpty_or_nonempty α with h | ⟨⟨a⟩⟩
    · exact (inferInstance : 𝐃𝐑 Γ ⪯ 𝐃𝐑𝚺𝚷).trans <| (inferInstance : 𝐃𝐑𝚺𝚷 ⪯ 𝐒).trans <|
        D.eq_S_iff.mpr h ▸ inferInstance
    · exact DRfn.weakerThan_iff.mpr ⟨inferInstance,
        fun _ _ ↦ axiomT (a := a) fun b h ↦ (h <| Subsingleton.elim b a).elim⟩

theorem eq_DRfnSigmaPi_iff : (𝐃𝐑± : Logic α) = 𝐃𝐑𝚺𝚷 ↔ Subsingleton α := by
  constructor
  · intro h
    exact DRfn.weakerThan_DRfnMixed_iff.mp <| h ▸ (inferInstance : 𝐃𝐑𝚺 ⪯ 𝐃𝐑𝚺𝚷)
  · intro h
    exact weakerThan_antisymm inferInstance <| DRfnSigmaPi.weakerThan_iff.mpr fun _ ↦
      DRfn.weakerThan_DRfnMixed_iff.mpr h

instance [Nontrivial α] : (𝐃𝐑± : Logic α) ⪱ 𝐃𝐑𝚺𝚷 := ⟨inferInstance, fun h ↦ not_subsingleton α <|
  eq_DRfnSigmaPi_iff.mp <| weakerThan_antisymm inferInstance h⟩

theorem eq_S_iff : (𝐃𝐑± : Logic α) = 𝐒 ↔ Subsingleton α := by
  constructor
  · intro h
    exact DRfn.weakerThan_DRfnMixed_iff.mp <| h ▸
      (inferInstance : 𝐃𝐑𝚺 ⪯ 𝐃𝐑𝚺𝚷).trans (inferInstance : 𝐃𝐑𝚺𝚷 ⪯ 𝐒)
  · exact fun h ↦ (eq_DRfnSigmaPi_iff.mpr h).trans <| DRfnSigmaPi.eq_S_iff.mpr h

/-- `𝐃𝐑𝚫` is contained in `𝐃𝐑±` if and only if there are at most three atoms. -/
theorem _root_.FFL.ProvabilityLogic.Logic.DRfnDelta.weakerThan_DRfnMixed_iff :
    (𝐃𝐑𝚫 : Logic α) ⪯ 𝐃𝐑± ↔ IsEmpty (Fin 4 ↪ α) := by
  classical
  constructor
  · intro h
    by_contra! h₁
    obtain ⟨f⟩ := h₁
    have h₂ (a : α) : ∃ i, (a = f 2 ∨ a = f 3) ↔ (a = f (cond i 0 1) ∨ a = f (cond i 2 3)) := by
      simpa using by grind
    have h₃ := forces_root (h.pbl <| DRfnDelta.axiomT (A := #(f 0) ⋎ #(f 1))
      (B := ∼#(f 2) ⋎ ∼#(f 3)) (by simp) (by simp)) (.point fun a ↦ a = f 2 ∨ a = f 3) h₂ fun i ↦
        RootedModel.isReflexiveOf_withRoot_point_iff.mpr <| by
          cases i <;> simp [subfmls, forces_or, forces_neg, Val]
    simp [forces_box, forces_neg, forces_or, forces_imp, Val] at h₃
  · intro h
    constructor
    intro A hA
    apply iff_forces_root.mpr
    intro _ _ M _ v hv hr
    obtain ⟨Γ, i, h₁⟩ : ∃ Γ i, PolarizedLE Γ (v i) (M M.root) := by
      by_contra! h₁
      choose f hf using fun i : Bool ↦ (by simpa [Pi.le_def] using h₁ 𝚺 i :
        ∃ a, v i a ∧ ¬M M.root a)
      choose g hg using fun i : Bool ↦ (by simpa [Pi.le_def] using h₁ 𝚷 i :
        ∃ a, M M.root a ∧ ¬v i a)
      simp only [Bool.exists_bool] at hv
      apply h.false ⟨![f true, f false, g true, g false], _⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> grind [hf true, hf false, hg true, hg false]
    exact DRfn.forces_root (DRfnDelta.provable_iff.mp hA Γ) M h₁ (hr i)

private lemma forces_root_of_sumMdp_modalizedIn [DecidableEq α] {ι : Type*} [Nonempty ι]
    [Countable ι] {v : ι → α → Prop} (M : RootedModel κ α) [M.IsGL]
    (h : 𝐃.sumMdp {□A 🡒 A | (a : α) (A : Formula α) (_ : ∀ b ≠ a, A.ModalizedIn b)} ⊢ B)
    (hv : ∀ a, ∃ i, v i a ↔ M M.root a)
    (hr : ∀ i, (M.withRoot (v i)).root.IsReflexiveOf B.subfmls.prebox) : M.root ⊩ B := by
  apply RootedModel.forces_root_of_forall_toFreeTail hr
  intro V h₁ h₂
  apply sumMdp.forces (fun _ h ↦ D.sound_freeTail h _ V) _ h
  rintro _ ⟨a, A, hA, rfl⟩
  obtain ⟨i, hi⟩ := hv a
  exact toFreeTail.forces_axiomT_of_modalizedIn ((h₂ i).mono fun _ hn ↦ hn ▸ h₁ ▸ hi) hA

/-- `𝐃𝐑±` is not axiomatized by reflection for the formulas with at most one atom outside the
boxes. -/
theorem sumMdp_modalizedIn_strictlyWeakerThan (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    𝐃.sumMdp {□A 🡒 A | (d : α) (A : Formula α) (_ : ∀ e ≠ d, A.ModalizedIn e)} ⪱ 𝐃𝐑± := by
  classical
  have : 𝐃.sumMdp {□A 🡒 A | (d : α) (A : Formula α) (_ : ∀ e ≠ d, A.ModalizedIn e)} ⪯ 𝐃𝐑± := by
    apply sumMdp.weakerThan_iff.mpr ⟨inferInstance, _⟩
    rintro _ ⟨d, A, hA, rfl⟩
    exact axiomT hA
  apply StrictlyWeakerThan.of_unprovable_provable
    (φ := □((#a ⋏ #b) ⋎ (#b ⋏ #c) ⋎ (#c ⋏ #a)) 🡒 #a ⋎ #b ⋎ #c)
  · intro h
    let v (i : Fin 3) (d : α) : Prop := (d = a ∨ d = b ∨ d = c) ∧ d ≠ ![a, b, c] i
    have h₁ (d) : ∃ i, v i d ↔ False := by simpa [v, Fin.exists_fin_succ] using by grind
    have h₂ := forces_root_of_sumMdp_modalizedIn (.point fun _ ↦ False) h h₁ fun i ↦
      RootedModel.isReflexiveOf_withRoot_point_iff.mpr <| by
        fin_cases i <;> simp [subfmls, forces_or, forces_and, Val, v] <;> grind
    grind
  · apply provable_of_mixedEntails
    intro v w _ hw hv
    have h₁ (i) : v i a ∧ v i b ∨ v i b ∧ v i c ∨ v i c ∧ v i a := by simpa using hv i
    suffices w a ∨ w b ∨ w c by simpa
    simp only [Bool.exists_bool] at hw
    grind [hw a, hw b, hw c, h₁ true, h₁ false]

end DRfnMixed

end Logic

end FFL.ProvabilityLogic
