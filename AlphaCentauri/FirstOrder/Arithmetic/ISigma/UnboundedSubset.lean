module

public import AlphaCentauri.FirstOrder.Arithmetic.Prenex
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv

/-!
# Unbounded `𝚫ᴬ_[n + 1]` subsets of unbounded `𝚺ᴬ_[n + 1]` sets

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bounding.HierarchySymbol

-- `definability` applies these only at the ranks `0` and `n + 1`, not at a variable rank.
attribute [local aesop 6 (rule_sets := [Definability]) safe]
  Definable.arithmetic_bounded_comp₁
  Definable.arithmetic_bounded_comp₂
attribute [local aesop 8 (rule_sets := [Definability]) safe]
  Definable.arithmetic_ball_blt

variable {V : Type*} [ORingStructure V] {n : ℕ}

private lemma exists_pi_iff_exists_pair [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {P : V → Prop}
    (hP : PrenexDefinablePred 𝚺 (n + 1) P) :
    ∃ T : V → Prop, 𝚷ᴬ_[n].DefinablePred T ∧ ∀ x, P x ↔ ∃ y, T ⟪x, y⟫ := by
  obtain ⟨φ, hφ, hPφ⟩ := hP
  obtain ⟨ψ, hψ, rfl⟩ := Bounding.PrenexHierarchy.sigma_succ_iff.mp hφ
  have hR : 𝚷ᴬ_[n].DefinableRel fun y x ↦ ψ.Eval ![y, x] id :=
    Definable.of_iff (PrenexDefinable.definable ⟨ψ, hψ, fun _ ↦ Iff.rfl⟩) fun v ↦ by
      simp [← Matrix.fun_eq_vec_two]
  use fun w ↦ ψ.Eval ![π₂ w, π₁ w] id
  constructor
  · exact Definable.arithmetic_bounded_comp₂ (hR := hR) (by definability) (by definability)
  · intro x
    exact (hPφ ![x]).symm.trans <| by simp

/-- In a model of `𝗜𝚺 n`, every unbounded `𝚺ᴬ_[n + 1]` set has an unbounded `𝚫ᴬ_[n + 1]` subset.
- [HP98] -/
theorem exists_unbounded_delta_subset [V↓[ℒₒᵣ] ⊧* 𝗜𝚺n] {P : V → Prop}
    (hP : PrenexDefinablePred 𝚺 (n + 1) P) (h : ∀ a, ∃ x > a, P x) :
    ∃ Q : V → Prop, PrenexDefinablePred 𝚺 (n + 1) Q ∧ PrenexDefinablePred 𝚷 (n + 1) Q ∧
      (∀ a, ∃ x > a, Q x) ∧ ∀ x, Q x → P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_ISigmaZero_of_models_InductionOnPrenexHierarchy V 𝚺 n
  have hE : 𝚺ᴬ₀.DefinableRel fun v w : V ↦ π₁ w = v := by definability
  obtain ⟨T, hT, hPT⟩ := exists_pi_iff_exists_pair hP
  -- `M v w`: `w` is the least element of `T` whose first component is at least `v`.
  obtain ⟨M, hM⟩ : ∃ M : V → V → Prop, ∀ v w, M v w ↔
      (v ≤ π₁ w ∧ ∀ w' < w, T w' → π₁ w' < v) ∧ T w := ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hMdef : ∀ E : V → V → Prop, 𝚺ᴬ₀.DefinableRel E →
      PrenexDefinablePred 𝚺 (n + 1) fun v ↦ ∃ w, E v w ∧ M v w := by
    intro E _
    have h₁ : 𝚺ᴬ_[n].DefinableRel fun w v ↦
        E v w ∧ v ≤ π₁ w ∧ ∀ w' < w, T w' → π₁ w' < v := by
      definability
    have h₂ : 𝚷ᴬ_[n].DefinableRel fun w _ : V ↦ T w := hT.retraction ![0]
    replace h₁ := prenexDefinableRel_of_models_IBroadSigma (Γ := 𝚺) h₁
    replace h₂ := prenexDefinableRel_of_models_IBroadSigma (Γ := 𝚷) h₂
    exact ((h₁.of_lt n.lt_succ_self).and (h₂.of_lt n.lt_succ_self)).exs.of_iff
      fun v ↦ by simp [hM, and_assoc]
  have hMex : ∀ v, ∃ w, M v w := by
    intro v
    obtain ⟨x, hx, hPx⟩ := h v
    obtain ⟨y, hy⟩ := (hPT x).mp hPx
    obtain ⟨w, ⟨hvw, hw⟩, hlt⟩ := InductionOnHierarchy.least_number 𝚷 n
      (P := fun w ↦ v ≤ π₁ w ∧ T w) (by definability) (x := ⟪x, y⟫) (by simp [hy, hx.le])
    exact ⟨w, (hM v w).mpr ⟨⟨hvw, fun w' hw' hTw' ↦ not_le.mp fun h ↦ hlt w' hw' ⟨h, hTw'⟩⟩, hw⟩⟩
  use fun v ↦ ∃ w, π₁ w = v ∧ M v w
  and_intros
  · exact hMdef _ hE
  · obtain ⟨φ, hφ, hQ⟩ := hMdef (fun v w ↦ π₁ w ≠ v) (Definable.not (Γ := 𝚺) hE.of_zero)
    use ∼φ, hφ.neg
    intro v
    obtain ⟨w, hw⟩ := hMex (v 0)
    suffices (∀ w, M (v 0) w → π₁ w = v 0) ↔ ∃ w, π₁ w = v 0 ∧ M (v 0) w by
      simpa [hQ v, not_imp_not] using this
    grind
  · intro a
    obtain ⟨w, hw⟩ := hMex (a + 1)
    obtain ⟨⟨hv, hlt⟩, hTw⟩ := (hM _ _).mp hw
    exact ⟨π₁ w, lt_iff_succ_le.mpr hv, w, rfl, (hM _ _).mpr
      ⟨⟨le_rfl, fun w' hw' hTw' ↦ (hlt w' hw' hTw').trans_le hv⟩, hTw⟩⟩
  · rintro _ ⟨w, rfl, hw⟩
    exact (hPT _).mpr ⟨π₂ w, by simpa using ((hM _ _).mp hw).right⟩

end FFL.FirstOrder.Arithmetic
