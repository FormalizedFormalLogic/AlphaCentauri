module

public import AlphaCentauri.ProvabilityLogic.GLV.Arithmetic
public import AlphaCentauri.ProvabilityLogic.SV.Basic
public import Foundation.ProvabilityLogic.S.Arithmetic

/-! # Arithmetical completeness of `𝐒𝐕` -/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder Arithmetic ProvabilityAbstraction Bootstrapping.SolovaySentences
open Kripke Kripke.Model Kripke.Model.World

universe u

namespace Logic.SV

variable {α : Type u} {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [ℕ↓[ℒₒᵣ] ⊧* T]
  {A : Formula α}

lemma arithmetical_soundness (h : 𝐒𝐕 ⊢ A) (f : Sigma1Realization α) :
    ℕ↓[ℒₒᵣ] ⊧ f.toRealization T A := by
  induction (h : SumMdp _ _ A) with
  | mem₁ h => exact models_of_provable inferInstance (GLV.arithmetical_soundness h f)
  | mem₂ h =>
    obtain ⟨B, rfl⟩ := h
    change ℕ↓[ℒₒᵣ] ⊧ T.standardProvability (f.toRealization T B) 🡒 f.toRealization T B
    exact Semantics.Imp.models_imply.mpr fun h ↦
      models_of_provable inferInstance (T.standardProvability.sound_on h)
  | mdp _ _ ih₁ ih₂ => exact Semantics.Imp.models_imply.mp ih₁ ih₂

variable [DecidableEq α]

lemma GLV_rflSubfmls_of_arithmetical
    (h : ∀ f : Sigma1Realization α, ℕ↓[ℒₒᵣ] ⊧ f.toRealization T A) :
    𝐆𝐋𝐕 ⊢ A.rflSubfmls.conj 🡒 A := by
  have : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (inferInstance : ℕ↓[ℒₒᵣ] ⊧* T)
  contrapose! h
  obtain ⟨κ, _, M, _, hM⟩ : ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α)
      (_ : M.IsFiniteGL),
      M.root ⊮ ⊡(A.rflSubfmls.conj 🡒 A).persistenceAxiom 🡒 A.rflSubfmls.conj 🡒 A := by
    have := mt GLV.of_GL_boxdot_persistenceAxiom h
    simpa using Logic.GL.iff_root_forces.not.mp this
  obtain ⟨hMC, hMB⟩ := not_forces_imp.mp hM
  obtain ⟨hMrfl, hMA⟩ := not_forces_imp.mp hMB
  have : Fintype M.World := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := GLV.exists_sigma1Realization (T := T) M _
    fun _ ha _ _ ↦ GLV.persistent_of_forces_boxdot_persistenceAxiom hMC ha
  use f
  have hroot (B : Formula α) (hB : □B ∈ A.subfmls) : M.root ⊩ □B 🡒 B :=
    forces_conj.mp hMrfl _ (Finset.mem_image.mpr ⟨B, FormulaFinset.mem_prebox.mpr hB, rfl⟩)
  have h₁ : 𝗜𝚺₁ ⊢ T.solovay M.extendRoot none 🡒 ∼T.solovayRealization M.extendRoot T A :=
    (rfl_mainlemma T hroot Formula.mem_subfmls_self).2 hMA
  have h₂ : 𝗜𝚺₁ ⊢ f.toRealization T A 🡘 T.solovayRealization M.extendRoot T A :=
    Formula.interpret_iff_of_atoms fun a ha ↦ hf a (by simp [ha])
  have h₃ : 𝗜𝚺₁ ⊢ T.solovay M.extendRoot none 🡒 ∼f.toRealization T A := by cl_prover [h₁, h₂]
  replace h₃ : ℕ↓[ℒₒᵣ] ⊧ _ := models_of_provable inferInstance h₃
  have h₄ : ℕ↓[ℒₒᵣ] ⊧ T.solovay M.extendRoot none :=
    models_iff.mpr <| val_solovay.mpr <| solovay_root_sound T (M := M.extendRoot)
  simp only [Semantics.Imp.models_imply, Semantics.Not.models_not] at h₃
  exact h₃ h₄

/-- - [Vis81]
- [Boo93, Chapter 9, p. 136] -/
theorem provability_TFAE : [
    𝐒𝐕 ⊢ A,
    𝐆𝐋𝐕 ⊢ A.rflSubfmls.conj 🡒 A,
    ∀ f : Sigma1Realization α, ℕ↓[ℒₒᵣ] ⊧ f.toRealization T A
  ].TFAE := by
  tfae_have 1 → 3 := fun h f ↦ arithmetical_soundness h f
  tfae_have 3 → 2 := GLV_rflSubfmls_of_arithmetical
  tfae_have 2 → 1 := of_GLV_rflSubfmls
  tfae_finish

lemma iff_provable_GLV_rflSubfmls : 𝐒𝐕 ⊢ A ↔ 𝐆𝐋𝐕 ⊢ A.rflSubfmls.conj 🡒 A :=
  (provability_TFAE (T := 𝗜𝚺₁)).out 1 2

omit [DecidableEq α] in
lemma arithmetical_completeness_iff :
    𝐒𝐕 ⊢ A ↔ ∀ f : Sigma1Realization α, ℕ↓[ℒₒᵣ] ⊧ f.toRealization T A := by
  classical
  exact provability_TFAE.out 1 3

end Logic.SV

end FFL.ProvabilityLogic

end
