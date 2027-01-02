module

public import AlphaCentauri.ProvabilityLogic.GL.Decidability
public import Foundation.ProvabilityLogic.D.Basic

/-!
# Decidability of `𝐃`
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Logic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {A : Formula α}

lemma D.iff_provable_GL_boxedSubfmls :
    𝐃 ⊢ A ↔ 𝐆𝐋 ⊢ ⋀(A.boxedSubfmls.sublists'.map fun l ↦ □⋁(l.map (□·)) 🡒 ⋁(l.map (□·))) 🡒 A := by
  classical
  apply D.iff_provable_GL.trans
  apply GL.provable_congr
  intro _ _ M _ x
  have h₁ {l : List (Formula α)} {Γ : FormulaFinset α} (h : ∀ B, B ∈ l ↔ B ∈ Γ) :
      x ⊩ □⋁(l.map (□·)) 🡒 ⋁(l.map (□·)) ↔ x ⊩ □Γ.box.disj 🡒 Γ.box.disj := by
    simp [forces_imp, forces_box, forces_disj₂, h]
  have h₂ : x ⊩ A.dSubfmls.conj ↔
      x ⊩ ⋀(A.boxedSubfmls.sublists'.map fun l ↦ □⋁(l.map (□·)) 🡒 ⋁(l.map (□·))) := by
    simp only [forces_conj, forces_conj₂, dSubfmls, Finset.forall_mem_image, List.forall_mem_map,
      Finset.mem_powerset, List.mem_sublists']
    constructor
    · intro h l hl
      apply (h₁ (Γ := l.toFinset) <| by simp).mpr
      apply h
      intro B hB
      simpa using hl.subset <| List.mem_toFinset.mp hB
    · intro h Γ hΓ
      apply (h₁ (l := A.boxedSubfmls.filter (· ∈ Γ)) _).mp <| h _ List.filter_sublist
      intro B
      simpa using fun hB ↦ FormulaFinset.mem_prebox.mp <| hΓ hB
  simp only [forces_imp, h₂]

/-- `𝐃` is decidable. -/
theorem D.computablePred_provable [Denumerable α] : ComputablePred ((𝐃 : Logic α) ⊢ ·) := by
  apply GL.computablePred_provable_of_iff _ fun _ ↦ D.iff_provable_GL_boxedSubfmls
  have h : Primrec fun l : List (Formula α) ↦ ⋁(l.map (□·)) :=
    primrec_disj₂.comp <| Primrec.list_map .id <| primrec_box .snd
  exact primrec_imp (primrec_conj₂.comp <|
    Primrec.list_map (Primrec.list_sublists'.comp primrec_boxedSubfmls) <|
      primrec_imp (primrec_box <| h.comp .snd) (h.comp .snd)) .id

instance [Denumerable α] : Entailment.Decidable (𝐃 : Logic α) := ⟨D.computablePred_provable⟩

end FFL.ProvabilityLogic.Logic

end
