module

public import AlphaCentauri.Propositional.Kripke.BoundedBisimulation
public import AlphaCentauri.Propositional.Kripke.Subextendible
public import Mathlib.Basic.Finite.Sigma

/-!
# Projective resolutions relative to `NNIL`

Over finitely many parameters, finitely many formulas which are projective relative to the `NNIL`
formulas in the parameters and imply a given formula account for all its substitution instances
which follow from such an `NNIL` formula.

- [Moj25v3]
-/

@[expose] public section

namespace FFL.Propositional

open Entailment Formula Kripke Kripke.Model Kripke.Model.World Kripke.PointedModel

universe w w'

section

variable {α : Type*} {X Y : Finset α} {n : ℕ}

lemma Kripke.PointedModel.BoundedSim.subsimulatedBy {P : PointedModel.{w} α}
    {P' : PointedModel.{w'} α} (h : P'.BoundedSim Y n P) (hXY : X ⊆ Y) (hn : X.card ≤ n) :
    P'.SubsimulatedBy X P := by
  apply subsimulatedBy_iff.mpr
  intro A hA hPA
  rcases Logic.Int.provable_or_exists_nnil_impDepth_le_card A hA with h₁ | ⟨B, hBX, hB, hAB⟩
  · exact Logic.Int.kripke_sound _ h₁ _
  · apply (models_congr_of_provable_iff hAB).mpr
    apply boundedSim_iff.mp h B.val (fun a ha ↦ hXY (hBX a ha)) (hB.trans hn)
    exact (models_congr_of_provable_iff hAB).mp hPA

/-- The finite models simulated up to more than `X.card` steps by a member of a subextendible class
with respect to `X` form such a class again. -/
lemma Kripke.Subextendible.boundedSim {𝒦 : Set (PointedModel.{w} α)} (h : Subextendible X 𝒦)
    (h𝒦 : ∀ P ∈ 𝒦, ∀ x : P.model.World, P.point ≼ x → ⟨P.model, x⟩ ∈ 𝒦) (hXY : X ⊆ Y)
    (hn : X.card < n) :
    Subextendible X {P' : PointedModel.{w} α | P'.IsFinite ∧ ∃ P ∈ 𝒦, P'.BoundedSim Y n P} := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hn)
  replace hn : X.card ≤ n := by omega
  have h₁ {P' : PointedModel.{w} α} (hP' : ∃ P ∈ 𝒦, P'.BoundedSim Y (n + 1) P)
      (x : P'.model.World) (Rx : P'.point ≼ x) :
      ∃ P ∈ 𝒦, BoundedBisim Y n ⟨P'.model, x⟩ P := by
    obtain ⟨P, hP, hP'⟩ := hP'
    obtain ⟨y, Ry, hy⟩ := hP' x Rx
    exact ⟨_, h𝒦 P hP y Ry, hy⟩
  intro m Q hQ P ⟨_, hP⟩ hQP
  obtain ⟨N, hN, hPN⟩ := h₁ hP _ (P.model.rel_refl _)
  have (i : Fin m) : Finite {x // (Q i).point ≼ x} := (hQ i).left.to_subtype
  choose M hM hQM using fun z : Σ i, {x : (Q i).model.World // (Q i).point ≼ x} ↦
    h₁ (hQ z.1).right z.2.val z.2.prop
  obtain ⟨N', hN', hN'M, hN'N⟩ := h.exists_extends hM hN <| by
    intro ⟨i, x, Rx⟩
    have h₂ : SubsimulatedBy X ⟨(Q i).model, x⟩ P :=
      subsimulatedBy_iff.mpr fun A hA hPA ↦ (subsimulatedBy_iff.mp (hQP i) A hA hPA).mono Rx
    exact ((hQM _).symm.boundedSim.subsimulatedBy hXY hn).trans <|
      h₂.trans <| hPN.boundedSim.subsimulatedBy hXY hn
  have hV : ∀ i, ∀ a ∈ {a | a ∈ Y ∧ N' ⊧ #a}, Q i ⊧ #a := by
    intro i a ha
    apply (boundedBisim_iff.mp (hQM ⟨i, _, (Q i).model.rel_refl _⟩) #a _ (by simp)).mpr
    · exact hN'M.models_of_models ha.right _
    · simpa using ha.left
  let K := glue Q _ hV
  have hKY : ∀ a ∈ Y, K ⊧ #a ↔ N' ⊧ #a := fun a ha ↦ and_iff_right ha
  use K
  and_intros
  · exact IsFinite.glue fun i ↦ (hQ i).left
  · use N', hN'
    rintro _ (_ | Rx | _)
    · exact ⟨_, N'.model.rel_refl _, extends_glue_above.boundedBisim hN'M hQM hKY⟩
    · obtain ⟨y, Ry, hy, -⟩ := hN'M
      use y ⟨_, _, Rx⟩, Ry _
      apply boundedBisim_iff.mpr
      intro A hA hAn
      exact (forces_glue_some (hV := hV)).trans <|
        (boundedBisim_iff.mp (hQM ⟨_, _, Rx⟩) A hA hAn).trans (hy _ A).symm
  · exact extends_glue
  · intro a ha
    rw [hKY a (hXY ha), hN'N a ha]
    exact (boundedBisim_iff.mp hPN #a (by simpa using hXY ha) (by simp)).symm

end

/-- Over finitely many parameters, every formula `A` has a finite set of formulas `B` which are
projective relative to the `NNIL` formulas in the parameters, imply `A`, and have bounded
implication depth, such that for every substitution `s` which fixes the parameters, every `NNIL`
formula in the parameters which implies `A⟦s⟧` is equivalent to `B⟦s⟧` for some of them.

- [Moj25v3] -/
theorem exists_finset_projectiveIn_nnil {ν π : Type*} [Fintype π] (A : Formula (ν ⊕ π)) :
    ∃ Δ : FormulaFinset (ν ⊕ π),
      (∀ B ∈ Δ, B.ProjectiveIn {E | E.IsNNIL} ∧ 𝐈𝐧𝐭 ⊢ B 🡒 A ∧
        B.impDepth ≤ max A.impDepth (1 + Fintype.card π)) ∧
      ∀ {μ : Type w} (s : Substitution (ν ⊕ π) (μ ⊕ π)), (∀ a, s (.inr a) = #(.inr a)) →
        ∀ E : Formula.NNIL π, 𝐈𝐧𝐭 ⊢ E.val.ofParam 🡒 A⟦s⟧ →
          ∃ B ∈ Δ, 𝐈𝐧𝐭 ⊢ E.val.ofParam 🡘 B⟦s⟧ := by
  classical
  let X : Finset (ν ⊕ π) := Finset.univ.map .inr
  let Y := A.atoms.toFinset ∪ X
  let n := max A.impDepth (1 + Fintype.card π)
  have hX : X.card < n := by simp [X, n]
  obtain ⟨Δ, hΔ, h⟩ := Logic.Int.exists_finset_impDepth_le Y n
  use Δ.filter fun B ↦ B.ProjectiveIn {E | E.IsNNIL} ∧ 𝐈𝐧𝐭 ⊢ B 🡒 A
  constructor
  · intro B hB
    obtain ⟨hB, h₁, h₂⟩ := Finset.mem_filter.mp hB
    exact ⟨h₁, h₂, (hΔ B hB).right⟩
  intro μ s hs ⟨E, hE⟩ hEA
  let 𝒦 : Set (PointedModel.{0} (ν ⊕ π)) :=
    (·.subst s) '' {P : PointedModel (μ ⊕ π) | P.IsFinite ∧ P ⊧ E.ofParam}
  have hE' : (E.ofParam : Formula (μ ⊕ π)).ProjectiveIn {E | E.IsNNIL} :=
    ⟨_, E, hE, projectsTo_ofParam E⟩
  have h𝒦 : Subextendible X 𝒦 :=
    ((projectiveIn_nnil_iff_subextendible fun a _ ↦ Finset.mem_univ a).mp hE').image_subst
      fun a _ ↦ hs a
  obtain ⟨C, hCY, hC, hC𝒦⟩ := exists_models_iff_boundedSim.{0, 0} Y (by omega : 1 ≤ n) 𝒦
  obtain ⟨B, hB, hCB⟩ := h C hCY hC
  replace hC𝒦 : ∀ P : PointedModel.{0} (ν ⊕ π), P ⊧ B ↔ ∃ P' ∈ 𝒦, P.BoundedSim Y n P' :=
    fun P ↦ (models_congr_of_provable_iff hCB).symm.trans (hC𝒦 P)
  have h₁ : E.ofParam⟦s⟧ = E.ofParam := by
    rw [← subst_comp]
    exact subst_congr fun a _ ↦ hs a
  have h₂ : ∀ P ∈ 𝒦, ∀ x : P.model.World, P.point ≼ x → ⟨P.model, x⟩ ∈ 𝒦 := by
    rintro _ ⟨P, ⟨hP, hPE⟩, rfl⟩ x Rx
    exact ⟨⟨P.model, x⟩, ⟨hP.subset fun y Rxy ↦ P.model.rel_trans Rx Rxy, hPE.mono Rx⟩, rfl⟩
  have h₃ : Subextendible X {P : PointedModel.{0} (ν ⊕ π) | P.IsFinite ∧ P ⊧ B} := by
    simpa only [hC𝒦] using h𝒦.boundedSim h₂ Finset.subset_union_right hX
  use B
  constructor
  · apply Finset.mem_filter.mpr
    and_intros
    · exact hB
    · exact (projectiveIn_nnil_iff_subextendible fun a _ ↦ Finset.mem_univ a).mpr h₃
    · apply provable_imp_iff_forall_isFinite.{0}.mpr
      intro P _ hPB
      obtain ⟨_, ⟨P', ⟨-, hP'⟩, rfl⟩, h₄⟩ := (hC𝒦 P).mp hPB
      apply boundedSim_iff.mp h₄ A (by simp +contextual [Y]) (le_max_left _ _)
      exact models_subst.mpr <| models_of_provable_imp hEA hP'
  · apply E_intro
    all_goals
      apply provable_imp_iff_forall_isFinite.{0}.mpr
      intro P hP h₄
    · apply models_subst.mp
      exact (hC𝒦 _).mpr ⟨_, ⟨P, ⟨hP, h₄⟩, rfl⟩, .refl Y n _⟩
    · obtain ⟨_, ⟨P', ⟨-, hP'⟩, rfl⟩, h₅⟩ := (hC𝒦 _).mp <| models_subst.mpr h₄
      rw [← h₁] at hP' ⊢
      apply models_subst.mp
      apply subsimulatedBy_iff.mp (h₅.subsimulatedBy Finset.subset_union_right hX.le)
        ⟨E.ofParam, hE.subst (by simp)⟩ (by simp [X])
      exact models_subst.mpr hP'

end FFL.Propositional

end
