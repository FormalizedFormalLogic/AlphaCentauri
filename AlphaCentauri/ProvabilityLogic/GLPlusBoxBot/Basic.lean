module

public import AlphaCentauri.Logic.BooleanCombination
public import Foundation.ProvabilityLogic.GLPlusBoxBot.Basic
public import Foundation.ProvabilityLogic.Kripke.Rank

/-!
# Local tabularity of `𝐆𝐋 + □^[n]⊥`

- [MBS25]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Formula

variable {α : Type*}

/-- Representatives, up to provable equivalence in `𝐆𝐋 + □^[n]⊥`, of the formulas with atoms in
`Q`. -/
def boundedDepthFormulas (Q : List α) : ℕ → List (Formula α)
  | 0 => booleanCombinations (Q.map (#·))
  | n + 1 => booleanCombinations (Q.map (#·) ++ (boundedDepthFormulas Q n).map (□·))

lemma atoms_subset_of_mem_boundedDepthFormulas [DecidableEq α] {Q : List α} {n : ℕ} :
    ∀ A ∈ boundedDepthFormulas Q n, ∀ a ∈ A.atoms, a ∈ Q := by
  induction n with
  | zero => exact booleanCombinations.forall_mem (by simp) (by simp) <| by grind
  | succ n ih => exact booleanCombinations.forall_mem (by simp) (by simp) <| by grind

namespace Logic.GLPlusBoxBot

open normalOf

variable {n : ℕ} {Q : List α} {A B : Formula α}

instance : Entailment.Cl (GLPlusBoxBot n : Logic α) :=
  inferInstanceAs (Entailment.Cl (𝐆𝐋 +ᴸ {□^[n]⊥}))

lemma box_iff_box (h : GLPlusBoxBot n ⊢ A 🡘 B) : GLPlusBoxBot (n + 1 : ℕ) ⊢ □A 🡘 □B := by
  have h₁ := iff_provable_GL.mp h
  have h₂ : 𝐆𝐋 ⊢ □(□^[n]⊥) 🡒 □(A 🡒 B) := box_mono <| by cl_prover [h₁]
  have h₃ : 𝐆𝐋 ⊢ □(□^[n]⊥) 🡒 □(B 🡒 A) := box_mono <| by cl_prover [h₁]
  have h₄ : 𝐆𝐋 ⊢ □(A 🡒 B) 🡒 □A 🡒 □B := axiomK
  have h₅ : 𝐆𝐋 ⊢ □(B 🡒 A) 🡒 □B 🡒 □A := axiomK
  apply iff_provable_GL.mpr
  rw [boxItr_succ]
  cl_prover [h₂, h₃, h₄, h₅]

/-- - [MBS25] -/
theorem exists_mem_boundedDepthFormulas_iff [DecidableEq α] (hA : ∀ a ∈ A.atoms, a ∈ Q) :
    ∃ B ∈ boundedDepthFormulas Q n, GLPlusBoxBot n ⊢ A 🡘 B := by
  induction A generalizing n with
  | atom a =>
    have h : a ∈ Q := hA a <| by simp
    cases n <;> exact booleanCombinations.exists_iff_of_mem _ <| by simp [h]
  | falsum => cases n <;> exact booleanCombinations.exists_iff_bot _ _
  | imp A B ihA ihB =>
    obtain ⟨A', hA', h₁⟩ := ihA (n := n) fun a ha ↦ hA a <| by simp [ha]
    obtain ⟨B', hB', h₂⟩ := ihB (n := n) fun a ha ↦ hA a <| by simp [ha]
    obtain ⟨C, hC, h₃⟩ : ∃ C ∈ boundedDepthFormulas Q n, GLPlusBoxBot n ⊢ (A' 🡒 B') 🡘 C := by
      cases n <;> exact booleanCombinations.exists_iff_imp _ hA' hB'
    exact ⟨C, hC, by cl_prover [h₁, h₂, h₃]⟩
  | box A ih =>
    cases n with
    | zero =>
      obtain ⟨B, hB, -⟩ := booleanCombinations.exists_iff_bot (𝐆𝐋 : Logic α) (Q.map (#·))
      exact ⟨B, hB, iff_provable_GL.mpr efq⟩
    | succ n =>
      obtain ⟨B, hB, h₁⟩ := ih (n := n) hA
      obtain ⟨C, hC, h₂⟩ := booleanCombinations.exists_iff_of_mem
        (GLPlusBoxBot (n + 1 : ℕ)) (φ := □B)
        (Γ := Q.map (#·) ++ (boundedDepthFormulas Q n).map (□·)) (by simp [hB])
      have h₃ := box_iff_box h₁
      exact ⟨C, hC, by cl_prover [h₂, h₃]⟩

end Logic.GLPlusBoxBot

open Kripke Kripke.Model.World in
/-- - [MBS25] -/
theorem Logic.GL.iff_forall_boxItr_bot_imp {A : Formula α} :
    𝐆𝐋 ⊢ A ↔ ∀ n, 𝐆𝐋 ⊢ □^[n]⊥ 🡒 A := by
  constructor
  · exact fun h n ↦ C_of_conseq h
  · intro h
    apply iff_valid_finite.mpr
    intro κ _ M _ x
    have : Fintype M.World := Fintype.ofFinite _
    exact sound M (h (x.rank + 1)) x <| Model.forces_boxItr_bot_iff.mpr <| Nat.lt_succ_self _

end FFL.ProvabilityLogic

end
