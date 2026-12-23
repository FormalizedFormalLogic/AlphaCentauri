module

public import AlphaCentauri.ProvabilityLogic.GLV.Basic
public import Foundation.ProvabilityLogic.GL.Arithmetic

/-! # Arithmetical completeness of `𝐆𝐋𝐕` -/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder Arithmetic ProvabilityAbstraction Bootstrapping.SolovaySentences
open Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {T : ArithmeticTheory} [T.Δ₁]

def Realization.IsSigma1 (T : ArithmeticTheory) (f : Realization α ℒₒᵣ) : Prop :=
  ∀ a, ∃ σ : 𝚺ᴬ₁.Semisentence 0, T ⊢ f.val a 🡘 σ.val

namespace Logic.GLV

variable [𝗜𝚺₁ ⪯ T] {A : Formula α}

lemma arithmetical_soundness (h : 𝐆𝐋𝐕 ⊢ A) {f : Realization α ℒₒᵣ} (hf : f.IsSigma1 T) :
    T ⊢ f T A := by
  induction (h : NormalOf _ A) with
  | axm hA =>
    rcases hA with hA | ⟨a, rfl⟩
    · exact WeakerThan.pbl (Logic.GL.arithmetical_soundness (T := 𝗜𝚺₁) (normalOf.axm hA))
    · obtain ⟨σ, hσ⟩ := hf a
      have h₁ : T ⊢ σ.val 🡒 T.standardProvability σ.val :=
        WeakerThan.pbl (provable_sigma_one_complete σ.sigma_prop)
      have h₂ : T ⊢ T.standardProvability σ.val 🡒 T.standardProvability (f.val a) :=
        WeakerThan.pbl (T.standardProvability.D2 ⨀ T.standardProvability.D1 (K_right hσ))
      change T ⊢ f.val a 🡒 T.standardProvability (f.val a)
      cl_prover [hσ, h₁, h₂]
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | nec _ ih => exact WeakerThan.pbl (T.standardProvability.D1 ih)
  | axiomK => exact WeakerThan.pbl (Logic.GL.arithmetical_soundness (T := 𝗜𝚺₁) normalOf.axiomK)
  | _ => exact WeakerThan.pbl (Logic.GL.arithmetical_soundness (T := 𝗜𝚺₁) (by simp))

lemma arithmetical_completeness_of_height_eq_top (height : T.height = ⊤) :
    (∀ f : Realization α ℒₒᵣ, f.IsSigma1 T → T ⊢ f T A) → 𝐆𝐋𝐕 ⊢ A := by
  classical
  contrapose!
  intro hA
  set C : FormulaFinset α := A.atoms.image fun a ↦ Formula.atom a 🡒 □Formula.atom a
  have hC : 𝐆𝐋𝐕 ⊢ C.conj := by
    apply right_Fconj_intro ⊤ C _ ⨀ verum
    intro B hB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hB
    exact C_of_conseq (axiomPersistence a)
  obtain ⟨κ, _, M, _, hM⟩ : ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α)
      (_ : M.IsFiniteGL), M.root ⊮ ⊡C.conj 🡒 A := by
    have : 𝐆𝐋 ⊬ ⊡C.conj 🡒 A := fun h ↦ hA (of_GL h ⨀ K_intro hC (normalOf.nec hC))
    simpa using Logic.GL.iff_root_forces.not.mp this
  obtain ⟨hMC, hMA⟩ := not_forces_imp.mp hM
  replace hMC := forces_boxdot.mp hMC
  have : Fintype M.World := Fintype.ofFinite _
  have persistent {a : α} (ha : a ∈ A.atoms) {x y : M.World} (hxy : x ≺ y) (hx : x ⊩ #a) :
      y ⊩ #a := by
    have hCx : x ⊩ C.conj := by
      rcases eq_or_ne x M.root with rfl | hx
      · exact hMC.1
      · exact hMC.2 x (M.root_rel x hx)
    exact forces_conj.mp hCx _ (Finset.mem_image_of_mem _ ha) hx y hxy
  set N := M.extendRoot
  have persistentN {a : α} (ha : a ∈ A.atoms) {x y : N.World} (hxy : x ≺ y) (hx : x ⊩ #a) :
      y ⊩ #a := by
    rcases x with _ | x <;> rcases y with _ | y
    · exact absurd hxy RootedModel.extendRoot.not_rel_none
    · rcases eq_or_ne y M.root with rfl | hy
      · exact hx
      · exact persistent ha (M.root_rel y hy) hx
    · exact absurd hxy RootedModel.extendRoot.not_rel_none
    · exact persistent ha hxy hx
  let f : Realization α ℒₒᵣ := ⟨fun a ↦ if a ∈ A.atoms then (T.solovayRealization N).val a else ⊥⟩
  use f
  constructor
  · intro a
    by_cases ha : a ∈ A.atoms
    · use .mkSigma (⩖ i ∈ {i : N.World | i ⊩ #a}, θ T N i) (by simp)
      simp only [f, ha, ite_true, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
      apply WeakerThan.pbl (𝓢 := 𝗜𝚺₁)
      apply complete _ _ fun (V : Type) _ _ ↦ ?_
      suffices (∃ i : N.World, i ⊩ #a ∧ T.Solovay N V i) ↔ ∃ i : N.World, i ⊩ #a ∧ Θ T N V i by
        simpa [FirstOrder.models_iff, Theory.solovayRealization]
      constructor
      · rintro ⟨i, hi, hS⟩
        exact ⟨i, hi, hS.1⟩
      · rintro ⟨i, hi, hΘ⟩
        rcases Θ.disjunction i hΘ with hS | ⟨j, hij, hS⟩
        · exact ⟨i, hi, hS⟩
        · exact ⟨j, persistentN ha hij hi, hS⟩
    · use .mkSigma ⊥ (by simp)
      simp [f, ha]
  · intro hf
    have : T.solovayRealization N T A = f T A :=
      Formula.interpret_congr_atoms fun a ha ↦ by simp [f, ha]
    replace hf : T ⊢ T.solovayRealization N T A := this ▸ hf
    have := theory_height T (M := N)
      (forces_dia.mpr ⟨some M.root, trivial, RootedModel.extendRoot.forces_some.not.mpr hMA⟩) hf
    simp [height] at this

/-- - [Vis81]
- [Boo93, Chapter 9, p. 135] -/
theorem arithmetical_completeness_iff [T.SoundOnHierarchy 𝚺 1] :
    𝐆𝐋𝐕 ⊢ A ↔ ∀ f : Realization α ℒₒᵣ, f.IsSigma1 T → T ⊢ f T A :=
  ⟨fun h _ hf ↦ arithmetical_soundness h hf,
    arithmetical_completeness_of_height_eq_top (Arithmetic.height_eq_top_of_sigma1_sound T)⟩

end Logic.GLV

end FFL.ProvabilityLogic

end
