module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.ProvabilityLogic.Arithmetic.Interpret
public import AlphaCentauri.ProvabilityLogic.GLV.Trace
public import Foundation.ProvabilityLogic.Classification.AD

/-!
# `𝚺ᴬ₁` realizations for the classification of provability logics

For persistent Kripke models, the realizations of the Solovay constructions can be chosen to be
`𝚺ᴬ₁`. Local reflection for `𝚺ᴬ₁` sentences implies reflection for every interpretation under a
`𝚺ᴬ₁` realization.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula
open Kripke Kripke.Model Kripke.Model.World

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1]

/-! ### Soundness of `𝐆𝐋𝐕` -/

section

variable {α : Type*} {A : Formula α}

/-- `𝐆𝐋𝐕` is sound for `𝚺ᴬ₁` realizations already over `𝗜𝚺₁`, for the provability of any `T`. -/
lemma Logic.GLV.provable_ISigma1_of_provable [𝗜𝚺₁ ⪯ T] (h : 𝐆𝐋𝐕 ⊢ A)
    (f : Sigma1Realization α) : 𝗜𝚺₁ ⊢ f.toRealization T A := by
  induction h with
  | axm hA =>
    rcases hA with hA | ⟨a, rfl⟩
    · exact Logic.GL.arithmetical_soundness (normalOf.axm hA)
    · exact provable_sigma_one_complete (f.mem a)
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | nec _ ih => exact T.standardProvability.D1 (WeakerThan.pbl ih)
  | axiomK => exact T.standardProvability.D2
  | _ => dsimp [Formula.standardInterpret, Formula.interpret]; cl_prover

end

/-! ### `𝚺ᴬ₁` realizations from Solovay sentences -/

section

open Bootstrapping.SolovaySentences RootedModel LetterlessFormula

variable [𝗜𝚺₁ ⪯ T] {κ α : Type*} [Nonempty κ] {A : Formula α} (M : RootedModel κ α)
  [Fintype M.World] [M.IsGL]

lemma provable_solovayRealization_imp_alpha (hA : M.root ⊮ A) :
    𝗜𝚺₁ ⊢ T.solovayRealization M.extendRoot T (A 🡒 alpha M.height) := by
  have h : ∀ i, 𝗜𝚺₁ ⊢ T.solovay M.extendRoot i 🡒
      T.solovayRealization M.extendRoot T (A 🡒 alpha M.height) := by
    rintro (_ | x)
    · have h₁ : 𝗜𝚺₁ ⊢ T.solovay M.extendRoot (some M.root) 🡒
          ∼T.solovayRealization M.extendRoot T (□^[M.height]⊥) :=
        mainlemma_neg T (Option.some_ne_none _).symm <| by simp [root_forces_boxItr_bot_iff]
      have h₂ := contra <| T.standardProvability.mono' <| CN_of_CN_right h₁
      have h₃ := provable_solovay_imp_consistent T (M := M.extendRoot) (i := none)
        (j := some M.root) trivial
      simp only [standardInterpret, interpret, alpha, interpret_boxItr,
        Function.iterate_succ_apply'] at h₂ ⊢
      cl_prover [h₂, h₃]
    · apply mainlemma T (Option.some_ne_none x).symm
      apply extendRoot.forces_some.mpr
      by_cases hx : x = M.root
      · exact hx ▸ fun h ↦ absurd h hA
      · exact fun _ ↦ forces_alpha_iff.mpr (rank_lt_height (M.root_rel x hx)).ne
  cl_prover [left_Udisj_intro _ h, provable_disjunction_solovay T M.extendRoot]

lemma provable_solovayRealization_neg [DecidableEq α] (hA : M.root ⊮ A)
    (hr : ∀ B, □B ∈ A.subfmls → M.root ⊩ □B 🡒 B) :
    𝗜𝚺₁ ⊢ ∼T.solovayRealization M.extendRoot T
      (A ⋏ lift (⩕ i ∈ Finset.range M.height, alpha i)) := by
  have h : ∀ i, 𝗜𝚺₁ ⊢ T.solovay M.extendRoot i 🡒
      ∼T.solovayRealization M.extendRoot T (A ⋏ lift (⩕ i ∈ Finset.range M.height, alpha i)) := by
    rintro (_ | x)
    · have := (rfl_mainlemma T hr mem_subfmls_self).2 hA
      simp only [standardInterpret, interpret] at this ⊢
      cl_prover [this]
    · apply mainlemma_neg T (Option.some_ne_none x).symm
      apply extendRoot.forces_some.not.mpr
      by_cases hx : x = M.root
      · exact hx ▸ fun h ↦ hA (forces_and.mp h).1
      · by_contra h
        have h₃ : ∀ i < M.height, rank (M := M.toModel) x ≠ i := by
          simpa using forces_lift_iff.mp (forces_and.mp h).2
        exact h₃ _ (rank_lt_height (M.root_rel x hx)) rfl
  cl_prover [left_Udisj_intro _ h, provable_disjunction_solovay T M.extendRoot]

section

variable {U : ArithmeticTheory} [𝗜𝚺₁ ⪯ U] {f : Realization α ℒₒᵣ} (hM : M.root ⊮ A)
  (hf : 𝗜𝚺₁ ⊢ f T A 🡘 T.solovayRealization M.extendRoot T A) (hA : U ⊢ f T A)

include hM hf hA

lemma provable_letterlessInterpret_alpha_of_solovay :
    U ⊢ T.letterlessInterpret (alpha M.height) := by
  have h₁ := provable_solovayRealization_imp_alpha (T := T) M hM
  rw [← lift_alpha] at h₁
  rw [← standardInterpret_lift (T.solovayRealization M.extendRoot)]
  exact (WeakerThan.pbl h₁ : U ⊢ T.solovayRealization M.extendRoot T (A 🡒 lift (alpha M.height))) ⨀
    (WeakerThan.pbl (K_left hf) ⨀ hA)

lemma provable_letterlessInterpret_neg_conj_alpha_of_solovay [DecidableEq α]
    (hr : ∀ B, □B ∈ A.subfmls → M.root ⊩ □B 🡒 B) :
    U ⊢ T.letterlessInterpret (∼⩕ i ∈ Finset.range M.height, alpha i) := by
  have h₁ : U ⊢ _ := WeakerThan.pbl <| provable_solovayRealization_neg (T := T) M hM hr
  have h₂ : U ⊢ T.solovayRealization M.extendRoot T A := WeakerThan.pbl (K_left hf) ⨀ hA
  rw [← standardInterpret_lift (T.solovayRealization M.extendRoot)]
  dsimp only [standardInterpret, interpret, lift_neg] at h₁ h₂ ⊢
  cl_prover [h₁, h₂]

end

variable {M}

lemma exists_sigma1Realization_provable_iff (hM : M.toModel.IsPersistent) (A : Formula α) :
    ∃ f : Sigma1Realization α,
      𝗜𝚺₁ ⊢ f.toRealization T A 🡘 T.solovayRealization M.extendRoot T A := by
  classical
  exact ⟨T.sigma1SolovayRealization M.extendRoot, interpret_iff_of_atoms fun a _ ↦
    provable_sigma1SolovayRealization_iff T (extendRoot.forces_atom_of_rel (hM a))⟩

end

/-! ### `𝚺ᴬ₁` realizations from modified Solovay sentences -/

section

open Bootstrapping.ModifiedSolovaySentences

variable [𝗜𝚺₁ ⪯ T] {κ α : Type*} [Nonempty κ] [DecidableEq α] {A : Formula α}
  {M : StrongReflexiveCountermodel κ A} [Fintype M.World] [M.IsGL]
  {σ : ArithmeticSentence} {θ : ℬ[<, ℒₒᵣ].Semisentence 1}

lemma exists_sigma1Realization_provable_iff_modifiedSolovay (hθ : 𝗜𝚺₁ ⊢ σ 🡘 ∃¹ θ.val)
    (hM : ∀ a ∈ A.atoms, ∀ {x y : M.World}, x ≺ y → x ⊩ #a → y ⊩ #a) :
    ∃ f : Sigma1Realization α,
      𝗜𝚺₁ ⊢ f.toRealization T A 🡘 T.modifiedSolovayRealization M σ θ T A := by
  classical
  let N := M.extendRoot
  have hN {a : α} (ha : a ∈ A.atoms) {x y : N.World} (hxy : x ≺ y) (hx : x ⊩ #a) : y ⊩ #a := by
    rcases x with _ | x <;> rcases y with _ | y
    · exact absurd hxy RootedModel.extendRoot.not_rel_none
    · rcases eq_or_ne y M.root with rfl | hy
      · exact hx
      · exact hM a ha (M.root_rel y hy) hx
    · exact absurd hxy RootedModel.extendRoot.not_rel_none
    · exact hM a ha hxy hx
  use ⟨⟨fun a ↦ ⩖ i ∈ {i : N.World | i ⊩ #a}, H T M σ θ i⟩, fun a ↦ by simp [H_sigma_one]⟩
  apply interpret_iff_of_atoms
  intro a ha
  apply complete _ _ fun (V : Type) _ _ ↦ ?_
  have hθσ : V ⊧/![] σ ↔ ∃ w, V ⊧/![w] θ.val := by
    simpa using consequence_iff.mp (Theory.Proof.sound hθ) V inferInstance
  suffices (∃ i : N.World, i ⊩ #a ∧ Reach T M σ θ V i) ↔
      ∃ i : N.World, i ⊩ #a ∧ T.ModifiedSolovay M σ θ V i by
    simpa [FirstOrder.models_iff, Theory.modifiedSolovayRealization]
  constructor
  · rintro ⟨i, hi, hR⟩
    rcases hR.disjunction hθσ with hS | ⟨j, hij, hS⟩
    · exact ⟨i, hi, hS⟩
    · exact ⟨j, hN ha hij hi, hS⟩
  · rintro ⟨i, hi, hS⟩
    exact ⟨i, hi, hS.1⟩

lemma provable_refl_of_modifiedSolovay {U : ArithmeticTheory} [𝗜𝚺₁ ⪯ U] {f : Realization α ℒₒᵣ}
    (hθ : 𝗜𝚺₁ ⊢ σ 🡘 ∃¹ θ.val) (hf : 𝗜𝚺₁ ⊢ f T A 🡘 T.modifiedSolovayRealization M σ θ T A)
    (hA : U ⊢ f T A) (hU : U ⊢ ∼T.standardProvability^[M.height] ⊥) :
    U ⊢ T.standardProvability.refl σ := by
  have h₁ : U ⊢ T.modifiedSolovayRealization M σ θ T A := WeakerThan.pbl (K_left hf) ⨀ hA
  have h₂ : U ⊢ T.standardProvability.conItr M.height 🡒 _ :=
    WeakerThan.pbl <| Bootstrapping.ModifiedSolovaySentences.reflection T (M := M) hθ
  dsimp only [Provability.conItr] at h₂
  cl_prover [hU, h₁, h₂]

end

/-! ### Reflection for Boolean combinations of `𝚺ᴬ₁` sentences -/

section

variable [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U]

/-- Local reflection for `𝚺ᴬ₁` sentences yields local reflection for the interpretations of all
formulas by `𝚺ᴬ₁` realizations. -/
theorem provable_refl_sigma1Realization {α : Type*} (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)
    (f : Sigma1Realization α) (A : Formula α) :
    U ⊢ T.standardProvability.refl (f.toRealization T A) := by
  let K (ρ : ArithmeticSentence) : Prop :=
    ∀ σ π, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ → ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 π →
      U ⊢ T.standardProvability.refl (σ 🡒 ρ ⋎ π)
  have h₁ {τ : ArithmeticSentence} (hτ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 τ) (ρ) (hρ : K ρ) :
      K (τ ⋎ ρ) ∧ K (∼τ ⋎ ρ) := by
    constructor
    · intro σ π hσ hπ
      exact provable_refl_congr (by cl_prover) <| hρ σ (τ ⋎ π) hσ (by simp [hτ, hπ])
    · intro σ π hσ hπ
      exact provable_refl_congr (by cl_prover) <| hρ (σ ⋏ τ) π (by simp [hτ, hσ]) hπ
  have h₂ : ∀ ρ, K ρ → K (f.toRealization T A ⋎ ρ) ∧ K (∼f.toRealization T A ⋎ ρ) := by
    induction A with
    | atom a => exact h₁ (f.mem a)
    | falsum => exact h₁ (by simp [standardInterpret])
    | box A => exact h₁ (by simp [standardInterpret, standardProvability_def])
    | imp A B ihA ihB =>
      intro ρ hρ
      change K ((f.toRealization T A 🡒 f.toRealization T B) ⋎ ρ) ∧
        K (∼(f.toRealization T A 🡒 f.toRealization T B) ⋎ ρ)
      generalize f.toRealization T A = τ₁, f.toRealization T B = τ₂ at ihA ihB ⊢
      constructor
      · intro σ π hσ hπ
        apply provable_refl_congr _ <| (ihA _ (ihB ρ hρ).1).2 σ π hσ hπ
        cl_prover
      · intro σ π hσ hπ
        apply provable_refl_congr _ <|
          provable_refl_and ((ihA ρ hρ).1 σ π hσ hπ) ((ihB ρ hρ).2 σ π hσ hπ)
        cl_prover 64
  have h₃ : K ⊥ := fun σ π hσ hπ ↦
    provable_refl_congr (by cl_prover) (provable_refl_imp_of_sigma1 hσ (h ⟨π, hπ, rfl⟩))
  exact provable_refl_congr (by cl_prover) <| (h₂ ⊥ h₃).1 ⊤ ⊥ (by simp) (by simp)

end

end FFL.ProvabilityLogic

end
