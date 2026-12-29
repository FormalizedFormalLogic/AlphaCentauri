module

public import AlphaCentauri.ProvabilityLogic.GLV.Trace
public import Foundation.ProvabilityLogic.SV.Arithmetic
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

/-! ### Provability logics of realizations in a class of sentences -/

section

variable {α : Type*} {Γ : ArithmeticSentence → Prop} {A B : Formula α}

lemma provabilityLogicRelativeToOn_mdp (h₁ : A 🡒 B ∈ T.provabilityLogicRelativeToOn U Γ)
    (h₂ : A ∈ T.provabilityLogicRelativeToOn U Γ) : B ∈ T.provabilityLogicRelativeToOn U Γ :=
  fun f ↦ h₁ f ⨀ h₂ f

lemma lift_mem_provabilityLogicRelativeToOn {A : LetterlessFormula} (f : Realization α ℒₒᵣ)
    (h : U ⊢ f T A.lift) : A.lift ∈ T.provabilityLogicRelativeToOn U Γ (α := α) :=
  fun g ↦ by simpa only [Formula.standardInterpret, LetterlessFormula.interpret_lift] using h

/-- Adding the interpretation of a letterless formula `C` to `U` amounts to assuming `C`. -/
lemma mem_provabilityLogicRelativeToOn_insert_iff {C : LetterlessFormula}
    (f : Realization α ℒₒᵣ) :
    A ∈ T.provabilityLogicRelativeToOn (insert (f T C.lift) U) Γ ↔
      C.lift 🡒 A ∈ T.provabilityLogicRelativeToOn U Γ := by
  apply forall_congr'
  intro g
  apply deduction_iff.trans
  rw [show f T C.lift = g.toRealization T C.lift by
    simp only [Formula.standardInterpret, LetterlessFormula.interpret_lift]]
  exact .rfl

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

instance : Consistent (𝐒𝐕 : Logic α) :=
  consistent_iff_exists_unprovable.mpr ⟨⊥, fun h ↦ by
    simpa [Formula.standardInterpret] using
      Logic.SV.arithmetical_soundness (T := 𝗜𝚺₁) h ⟨⟨fun _ ↦ ⊥⟩, by simp⟩⟩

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

end

/-! ### Reflection for Boolean combinations of `𝚺ᴬ₁` sentences -/

section

variable [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U]

lemma provable_refl_congr {φ ψ : ArithmeticSentence} (e : 𝗜𝚺₁ ⊢ φ 🡘 ψ)
    (h : U ⊢ T.standardProvability.refl φ) : U ⊢ T.standardProvability.refl ψ := by
  have h₁ : U ⊢ T.standardProvability ψ 🡒 T.standardProvability φ :=
    WeakerThan.pbl <| T.standardProvability.mono' <| K_right e
  exact C_trans h₁ <| C_trans h <| WeakerThan.pbl <| K_left e

lemma provable_refl_and {φ ψ : ArithmeticSentence} (h₁ : U ⊢ T.standardProvability.refl φ)
    (h₂ : U ⊢ T.standardProvability.refl ψ) : U ⊢ T.standardProvability.refl (φ ⋏ ψ) := by
  have h₃ : U ⊢ T.standardProvability (φ ⋏ ψ) 🡒 T.standardProvability φ :=
    WeakerThan.pbl <| T.standardProvability.mono' and₁
  have h₄ : U ⊢ T.standardProvability (φ ⋏ ψ) 🡒 T.standardProvability ψ :=
    WeakerThan.pbl <| T.standardProvability.mono' and₂
  exact CK_of_C_of_C (C_trans h₃ h₁) (C_trans h₄ h₂)

/-- Local reflection for `𝚺ᴬ₁` sentences yields local reflection for the implications between
them. -/
lemma provable_refl_imp_of_sigma1
    (h : U ⊢* T.standardProvability.reflOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)) {σ π : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 π) :
    U ⊢ T.standardProvability.refl (σ 🡒 π) := by
  have h₁ : U ⊢ σ 🡒 T.standardProvability σ :=
    WeakerThan.pbl <| provable_sigma_one_complete (T := T) hσ
  have h₂ : U ⊢ T.standardProvability (σ 🡒 π) 🡒 T.standardProvability σ 🡒
      T.standardProvability π := WeakerThan.pbl T.standardProvability.D2
  have h₃ : U ⊢ T.standardProvability π 🡒 π := h ⟨π, hπ, rfl⟩
  change U ⊢ T.standardProvability (σ 🡒 π) 🡒 σ 🡒 π
  generalize T.standardProvability (σ 🡒 π) = φ, T.standardProvability σ = ψ,
    T.standardProvability π = χ at h₁ h₂ h₃ ⊢
  cl_prover [h₁, h₂, h₃]

/-- Local reflection for `𝚺ᴬ₁` sentences yields local reflection for the interpretations of all
formulas by `𝚺ᴬ₁` realizations. -/
theorem provable_refl_sigma1Realization {α : Type*}
    (h : U ⊢* T.standardProvability.reflOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1))
    (f : Sigma1Realization α) (A : Formula α) :
    U ⊢ T.standardProvability.refl (f.toRealization T A) := by
  let K (χ : ArithmeticSentence) : Prop :=
    ∀ σ π, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ → ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 π →
      U ⊢ T.standardProvability.refl (σ 🡒 χ ⋎ π)
  have sigma1 {φ : ArithmeticSentence} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (χ) (hχ : K χ) :
      K (φ ⋎ χ) ∧ K (∼φ ⋎ χ) :=
    ⟨fun σ π hσ hπ ↦ provable_refl_congr (by cl_prover) (hχ σ (φ ⋎ π) hσ (by simp [hφ, hπ])),
      fun σ π hσ hπ ↦ provable_refl_congr (by cl_prover) (hχ (σ ⋏ φ) π (by simp [hφ, hσ]) hπ)⟩
  have imp {φ ψ : ArithmeticSentence} (hφ : ∀ χ, K χ → K (φ ⋎ χ) ∧ K (∼φ ⋎ χ))
      (hψ : ∀ χ, K χ → K (ψ ⋎ χ) ∧ K (∼ψ ⋎ χ)) (χ) (hχ : K χ) :
      K ((φ 🡒 ψ) ⋎ χ) ∧ K (∼(φ 🡒 ψ) ⋎ χ) :=
    ⟨fun σ π hσ hπ ↦ provable_refl_congr (complete _ _ fun (V : Type) _ _ ↦ by
        simp [FirstOrder.models_iff]; tauto)
        ((hφ _ (hψ χ hχ).1).2 σ π hσ hπ),
      fun σ π hσ hπ ↦ provable_refl_congr (complete _ _ fun (V : Type) _ _ ↦ by
        simp [FirstOrder.models_iff]; tauto)
        (provable_refl_and ((hφ χ hχ).1 σ π hσ hπ) ((hψ χ hχ).2 σ π hσ hπ))⟩
  have main : ∀ χ, K χ → K (f.toRealization T A ⋎ χ) ∧ K (∼f.toRealization T A ⋎ χ) := by
    induction A with
    | atom a => exact sigma1 (f.mem a)
    | falsum => exact sigma1 (by simp [standardInterpret])
    | box A => exact sigma1 (by simp [standardInterpret, standardProvability_def])
    | imp A B ihA ihB => exact imp ihA ihB
  have base : K ⊥ := fun σ π hσ hπ ↦
    provable_refl_congr (by cl_prover) (provable_refl_imp_of_sigma1 h hσ hπ)
  exact provable_refl_congr (by cl_prover) ((main ⊥ base).1 ⊤ ⊥ (by simp) (by simp))

end

end FFL.ProvabilityLogic

end
