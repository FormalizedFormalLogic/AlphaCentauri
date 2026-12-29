module

public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Basic

/-!
# Solovay realizations with given sentences at the root

Realizations that interpret the atoms as a Solovay realization does at the points above the root of
the model, and by given sentences at the root.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic Formula
open Kripke Kripke.Model Kripke.Model.World Kripke.RootedModel
open Bootstrapping.SolovaySentences

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] {κ α : Type*} [Nonempty κ]
  {M : RootedModel κ α} [Fintype M.World] [M.IsGL] {θ : α → ArithmeticSentence} {A B : Formula α}

/-- `σ` proves `π` in `𝗜𝚺₁` if `p` holds, and refutes it otherwise. -/
def Decides (σ π : ArithmeticSentence) (p : Prop) : Prop :=
  (p → 𝗜𝚺₁ ⊢ σ 🡒 π) ∧ (¬p → 𝗜𝚺₁ ⊢ σ 🡒 ∼π)

@[simp]
lemma decides_true {σ π : ArithmeticSentence} : Decides σ π True ↔ 𝗜𝚺₁ ⊢ σ 🡒 π := by
  simp [Decides]

@[simp]
lemma decides_false {σ π : ArithmeticSentence} : Decides σ π False ↔ 𝗜𝚺₁ ⊢ σ 🡒 ∼π := by
  simp [Decides]

open Classical in
variable (T M) in
/-- The Solovay realization of `M`, except that the root sentence interprets the atoms as `θ`
does. -/
noncomputable def solovayRealizationWithRoot (θ : α → ArithmeticSentence) : Realization α ℒₒᵣ :=
  ⟨fun a ↦ (⩖ x ∈ {x : M.World | x ≠ M.root ∧ x ⊩ #a}, T.solovay M x) ⋎ (T.solovay M M.root ⋏ θ a)⟩

variable (T M) in
lemma exists_realizationOn_provable_iff_solovayWithRoot [𝗜𝚺₁ ⪯ T] {C : ArithmeticSentence → Prop}
    [IsLatticeClass C] (hθ : ∀ a, C (θ a)) : ∃ f : RealizationOn α C, ∀ A,
      𝗜𝚺₁ ⊢ f.toRealization T A 🡘 solovayRealizationWithRoot T M θ T A :=
  exists_realizationOn_provable_iff fun a ↦ IsLatticeClass.or
    (IsLatticeClass.fdisj' fun x _ ↦ equivClosure_solovay x)
    (IsLatticeClass.and (equivClosure_solovay _) ⟨_, hθ a, E_id⟩)

open Classical in
variable (T) in
lemma provable_solovay_imp_neg_fdisj' {x : M.World} {a : α} (h : x = M.root ∨ x ⊮ #a) :
    𝗜𝚺₁ ⊢ T.solovay M x 🡒 ∼⩖ y ∈ {y : M.World | y ≠ M.root ∧ y ⊩ #a}, T.solovay M y := by
  apply CN_of_CN_right
  apply left_Fdisj'_intro
  intro y hy
  apply CN_of_CN_right
  apply provable_solovay_imp_not_solovay
  grind

variable [𝗜𝚺₁ ⪯ T]

/-- If `⊥` is not `M.height`-times iteratedly provable, then the root sentence holds. -/
lemma provable_solovay_root :
    𝗜𝚺₁ ⊢ ∼T.standardProvability^[M.height] ⊥ 🡒 T.solovay M M.root := by
  classical
  have h (x : M.World) : 𝗜𝚺₁ ⊢ T.solovay M x 🡒 ∼T.standardProvability^[M.height] ⊥ 🡒
      T.solovay M M.root := by
    by_cases hx : x = M.root
    · subst hx
      exact implyK
    · have h₁ : 𝗜𝚺₁ ⊢ T.solovay M x 🡒 T.standardProvability^[M.height] ⊥ := by
        simpa using mainlemma T (Ne.symm hx) (A := □^[M.height] ⊥) <|
          forces_boxItr_bot_iff.mpr <| RootedModel.rank_lt_height <| M.root_rel x hx
      cl_prover [h₁]
  exact left_Udisj_intro _ h ⨀ provable_disjunction_solovay T M

lemma decides_solovay {x : M.World} (hx : x ≠ M.root) :
    Decides (T.solovay M x) (solovayRealizationWithRoot T M θ T A) (x ⊩ A) := by
  classical
  induction A generalizing x with
  | atom a =>
    have h₁ := provable_solovay_imp_not_solovay T hx
    dsimp only [standardInterpret, interpret, solovayRealizationWithRoot]
    constructor
    · intro h
      exact C_trans (right_Fdisj'_intro _ _ <| by simpa [hx] using h) or₁
    · intro h
      cl_prover [h₁, provable_solovay_imp_neg_fdisj' T (x := x) (a := a) (.inr h)]
  | falsum => simp [Decides, standardInterpret, interpret]
  | imp A B ihA ihB => exact interpret_imp_of (ihA hx) (ihB hx)
  | box A ih =>
    have hy {y : M.World} (Rxy : x ≺ y) : y ≠ M.root := ne_root_of_rel Rxy
    constructor
    · intro h
      apply C_trans (provable_solovay_imp_box_disjunction T hx.symm)
      apply T.standardProvability.mono'
      apply left_Fdisj'_intro
      intro y Rxy
      replace Rxy : x ≺ y := by simpa using Rxy
      exact (ih (hy Rxy)).1 (h y Rxy)
    · intro h
      obtain ⟨y, Rxy, hyA⟩ := not_forces_box.mp h
      exact C_trans (provable_solovay_imp_consistent T Rxy) <| contra <|
        T.standardProvability.mono' <| CN_of_CN_right <| (ih (hy Rxy)).2 hyA

lemma provable_box_imp_box_of_forall_solovay {σ π : ArithmeticSentence}
    (h : ∀ x : M.World, 𝗜𝚺₁ ⊢ T.solovay M x 🡒 T.standardProvability σ 🡒 σ 🡒 π) :
    𝗜𝚺₁ ⊢ T.standardProvability σ 🡒 T.standardProvability π := by
  have h₁ := T.standardProvability.mono' <|
    left_Udisj_intro _ h ⨀ provable_disjunction_solovay T M
  have h₂ := C_trans T.standardProvability.D3 <| C_trans h₁ T.standardProvability.D2
  cl_prover [h₂]

variable [DecidableEq α] {w : Polarity → α → Prop} {ρ : Polarity → ArithmeticSentence}
  {σ π : ArithmeticSentence} {v : α → Prop}

/-- Let `ρ Γ` decide the sentences `θ a` as the valuation `w Γ` does, let the root of
`M.withRoot (w Γ)` be reflexive for the boxed subformulas of `A`, and let `σ` imply `ρ 𝚺 ⋎ ρ 𝚷`. If
`π` decides the sentences `θ a` as the valuation `v` does, then the root sentence together with the
provability of `σ` and with `π` decides the interpretations of the subformulas of `A` as the root of
`M.withRoot v` does. -/
lemma decides_solovay_root (hr : ∀ Γ, (M.withRoot (w Γ)).root.IsReflexiveOf A.subfmls.prebox)
    (hw : ∀ Γ a, Decides (ρ Γ) (θ a) (w Γ a)) (hσ : 𝗜𝚺₁ ⊢ σ 🡒 ρ 𝚺 ⋎ ρ 𝚷) (hB : B ∈ A.subfmls)
    (hv : ∀ a, Decides π (θ a) (v a)) :
    Decides (T.solovay M M.root ⋏ T.standardProvability σ ⋏ π)
      (solovayRealizationWithRoot T M θ T B) ((M.withRoot v).root ⊩ B) := by
  induction B generalizing v π with
  | atom a =>
    rw [withRoot.forces_root_atom]
    have h₁ := provable_solovay_imp_neg_fdisj' T (a := a) (M := M) (.inl rfl)
    dsimp only [standardInterpret, interpret, solovayRealizationWithRoot]
    constructor
    · intro h
      cl_prover [h₁, (hv a).1 h]
    · intro h
      cl_prover [h₁, (hv a).2 h]
  | falsum => simp [Decides, standardInterpret, interpret]
  | imp B C ihB ihC =>
    exact interpret_imp_of (ihB (subfmls_trans hB (by grind)) hv)
      (ihC (subfmls_trans hB (by grind)) hv)
  | box B ih =>
    rw [withRoot.forces_root_box_iff]
    constructor
    · intro h
      have h₁ (x : M.World) : 𝗜𝚺₁ ⊢ T.solovay M x 🡒 T.standardProvability σ 🡒 σ 🡒
          solovayRealizationWithRoot T M θ T B := by
        by_cases hx : x = M.root
        · have h₂ (Γ) := (ih (subfmls_trans hB (by grind)) (hw Γ)).1 <|
            hr Γ B (by simpa) <| withRoot.forces_root_box_iff.mpr h
          subst hx
          cl_prover [h₂ 𝚺, h₂ 𝚷, hσ]
        · cl_prover [(decides_solovay (T := T) (θ := θ) hx).1 <| h x <| M.root_rel x hx]
      have h₂ := provable_box_imp_box_of_forall_solovay h₁
      dsimp only [standardInterpret, interpret] at h₂ ⊢
      cl_prover [h₂]
    · intro h
      obtain ⟨x, Rx, hx⟩ := not_forces_box.mp h
      apply C_trans and₁
      exact C_trans (provable_solovay_imp_consistent T Rx) <| contra <|
        T.standardProvability.mono' <| CN_of_CN_right <| (decides_solovay <| ne_root_of_rel Rx).2 hx

end FFL.ProvabilityLogic
