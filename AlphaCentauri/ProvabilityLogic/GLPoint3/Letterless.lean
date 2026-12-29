module

public import AlphaCentauri.ProvabilityLogic.GLPoint3.Basic
public import Foundation.ProvabilityLogic.GL.Letterless

/-!
# Letterless substitutions and `𝐆𝐋.𝟑`

## References

- [VS83]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World LetterlessFormula

namespace Logic.GLPoint3

universe u

variable {α : Type u} {A : Formula α}

lemma GL_subst_letterless (h : 𝐆𝐋.𝟑 ⊢ A) (s : Substitution α Empty) : 𝐆𝐋 ⊢ A⟦s⟧ := by
  apply GL.mem_iff_spectrum_eq_univ.mpr
  apply Set.eq_univ_of_forall
  intro n
  have := forces_subst.mp <| sound ((finiteLineModel n Empty).subst s) h (Fin.last n)
  rw [← lift_eq_self (A⟦s⟧)] at this
  simpa using forces_lift_iff.mp this

/-- - [VS83] -/
theorem iff_forall_GL_subst_letterless :
    𝐆𝐋.𝟑 ⊢ A ↔ ∀ s : Substitution α Empty, 𝐆𝐋 ⊢ A⟦s⟧ := by
  classical
  apply Iff.intro GL_subst_letterless
  contrapose!
  intro hA
  obtain ⟨κ, _, M, _, _, hM⟩ : ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α)
      (_ : M.IsLinear) (_ : M.IsFiniteGL), M.root ⊮ A := by
    simpa [and_comm] using iff_root_forces.not.mp hA
  have : Fintype M.World := Fintype.ofFinite _
  let s : Substitution α Empty := fun a ↦
    ∼((Finset.univ.filter fun x : M.World ↦ x ⊩ #a).image rank).conj' alpha
  let N : Model κ Empty := M.subst Empty.elim
  have hN (a : α) (x : M.World) : x ⊩[N] s a ↔ M x a := by
    calc
      _ ↔ x ⊩[N] lift (s a) := by rw [lift_eq_self]
      _ ↔ rank (M := N) x ∈ spectrum (s a) := forces_lift_iff
      _ ↔ rank (M := M.toModel) x ∈ spectrum (s a) := Iff.rfl
      _ ↔ M x a := by simp [s, RootedModel.rank_injective.eq_iff]
  use s
  intro h
  exact hM <| (forces_congr (M := N.subst s) (N := M.toModel) rfl fun x a ↦ hN a x).mp <|
    forces_subst.mpr <| GL.sound N h M.root

/-- - [VS83] -/
theorem iff_provable_GL_of_letterless {A : LetterlessFormula} :
    𝐆𝐋.𝟑 ⊢ (A : Formula α) ↔ 𝐆𝐋 ⊢ (A : Formula α) := by
  constructor
  swap
  · exact of_GL
  intro h
  apply GL.lift_mem_iff.mpr
  apply GL.mem_iff_spectrum_eq_univ.mp
  have hA : ∀ B : LetterlessFormula, (B : Formula α)⟦fun _ ↦ (⊥ : LetterlessFormula)⟧ = B := by
    intro B
    induction B with
    | atom a => exact a.elim
    | falsum => rfl
    | imp B C ihB ihC => exact congrArg₂ (· 🡒 ·) ihB ihC
    | box B ih => exact congrArg (□·) ih
  exact hA A ▸ GL_subst_letterless h fun _ ↦ ⊥

end Logic.GLPoint3

end FFL.ProvabilityLogic

end
