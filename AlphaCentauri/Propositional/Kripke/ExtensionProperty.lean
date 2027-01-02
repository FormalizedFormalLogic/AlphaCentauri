module

public import AlphaCentauri.Propositional.Admissible
public import AlphaCentauri.Propositional.Kripke.Projective
public import Mathlib.Basic.Finite.Sigma

/-!
# Admissible rules and the extension property

A rule is admissible in `𝐈𝐧𝐭` iff it preserves validity in the classes of pointed Kripke models in
which every finite family of members can be extended from below.

- [AB05]
-/

@[expose] public section

namespace FFL.Propositional

open Entailment Formula Kripke Kripke.Model Kripke.Model.World Kripke.PointedModel

universe w

variable {α : Type*} {A B : Formula α} {𝒦 : Set (PointedModel.{w} α)}

namespace Kripke

/-- The class `𝒦` is closed under moving the point upwards, and every finite family of members of
`𝒦`, the empty one included, is extended by a member of `𝒦`. -/
structure HasExtensionProperty (𝒦 : Set (PointedModel.{w} α)) : Prop where
  upward : ∀ P ∈ 𝒦, ∀ x : P.model.World, P.point ≼ x → ⟨P.model, x⟩ ∈ 𝒦
  extension : ∀ {n : ℕ} (Q : Fin n → PointedModel.{w} α), (∀ i, Q i ∈ 𝒦) → ∃ P ∈ 𝒦, P.Extends Q

/-- Every finite set of worlds of `M`, the empty one included, has a tight predecessor: a world
below its elements such that every world above is equivalent to it or lies above an element.

- [AB05] -/
def Model.HasTightPredecessors {κ : Type*} (M : Model κ α) : Prop :=
  ∀ X : Set M.World, X.Finite →
    ∃ y : M.World, (∀ x ∈ X, y ≼ x) ∧ ∀ z, y ≼ z → z ≼ y ∨ ∃ x ∈ X, x ≼ z

namespace HasExtensionProperty

lemma exists_extends {ι : Type*} [Finite ι] (h𝒦 : HasExtensionProperty 𝒦)
    {Q : ι → PointedModel.{w} α} (hQ : ∀ i, Q i ∈ 𝒦) : ∃ P ∈ 𝒦, P.Extends Q := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨P, hP, y, hy, hyQ, hz⟩ := h𝒦.extension (Q ∘ e.symm) fun i ↦ hQ _
  exact ⟨P, hP, y ∘ e, fun i ↦ hy _, by simp [hyQ], by simpa [e.exists_congr_left] using hz⟩

lemma range_mk {κ : Type w} {M : Model κ α} (h : M.HasTightPredecessors) :
    HasExtensionProperty (Set.range (PointedModel.mk M)) := by
  constructor
  · rintro _ ⟨_, rfl⟩ x _
    exact ⟨x, rfl⟩
  · intro n Q hQ
    choose x hx using hQ
    obtain rfl : (fun i ↦ ⟨M, x i⟩) = Q := funext hx
    obtain ⟨y, hy, hz⟩ := h (Set.range x) (Set.finite_range x)
    exact ⟨⟨M, y⟩, ⟨y, rfl⟩, x, fun i ↦ hy _ ⟨i, rfl⟩, fun _ _ ↦ Iff.rfl, by simpa using hz⟩

lemma range_subst {β : Type*} (s : Substitution β α) :
    HasExtensionProperty (Set.range fun P : PointedModel.{w} α ↦ P.subst s) := by
  constructor
  · rintro _ ⟨P, rfl⟩ x _
    exact ⟨⟨P.model, x⟩, rfl⟩
  · intro n Q hQ
    choose Q' hQ' using hQ
    obtain rfl : (fun i ↦ (Q' i).subst s) = Q := funext hQ'
    use (glue Q' ∅ (by simp)).subst s, ⟨_, rfl⟩
    obtain ⟨y, hy, hyQ, hz⟩ := extends_glue (Q := Q') (V := ∅) (hV := by simp)
    exact ⟨y, hy, fun i B ↦ forces_subst.trans <| (hyQ i _).trans models_subst.symm, hz⟩

end HasExtensionProperty

/-- Some formula says that every world forces the same subformulas of `A` as some member of `𝒦`. -/
private lemma exists_models_iff [DecidableEq α] (𝒦 : Set (PointedModel.{w} α)) (A : Formula α) :
    ∃ C : Formula α, ∀ P : PointedModel.{w} α, P ⊧ C ↔
      ∀ x : P.model.World, P.point ≼ x → ∃ P' ∈ 𝒦, ∀ B ∈ A.subformulas, x ⊩ B ↔ P' ⊧ B := by
  classical
  let T := A.subformulas.powerset.filter fun Γ ↦
    ¬∃ P' ∈ 𝒦, ∀ B ∈ A.subformulas, B ∈ Γ ↔ P' ⊧ B
  use (T.image fun Γ ↦ Γ.conj 🡒 (A.subformulas \ Γ).disj).conj
  intro P
  simp only [PointedModel.models_iff, forces_finset_conj, Finset.forall_mem_image]
  constructor
  · intro h x Rx
    by_contra hx
    obtain ⟨B, hB, hxB⟩ := forces_finset_disj.mp <|
      h (x := A.subformulas.filter (x ⊩ ·)) (by grind) x Rx <| forces_finset_conj.mpr (by simp)
    simp_all
  · intro h Γ hΓ x Rx hx
    obtain ⟨hΓA, hΓ⟩ := Finset.mem_filter.mp hΓ
    obtain ⟨P', hP', hx'⟩ := h x Rx
    by_contra hxΓ
    simp only [forces_finset_conj, forces_finset_disj] at hx hxΓ
    exact hΓ ⟨P', hP', by grind⟩

/-- A formula valid in a class with the extension property follows from a projective one which is
valid in the class as well. -/
theorem HasExtensionProperty.exists_projective (h𝒦 : HasExtensionProperty 𝒦)
    (hA : ∀ P ∈ 𝒦, P ⊧ A) : ∃ C : Formula α, C.Projective ∧ (∀ P ∈ 𝒦, P ⊧ C) ∧ 𝐈𝐧𝐭 ⊢ C 🡒 A := by
  classical
  obtain ⟨C, hC⟩ := exists_models_iff.{w} 𝒦 A
  use C
  and_intros
  · apply projective_iff_extends.{w}.mpr
    intro n Q hQ
    have h₁ : ∀ i (x : {x : (Q i).model.World | (Q i).point ≼ x}),
        ∃ P ∈ 𝒦, ∀ B ∈ A.subformulas, x.val ⊩ B ↔ P ⊧ B :=
      fun i x ↦ (hC _).mp (hQ i).right x.val x.prop
    choose Q' hQ' hQQ' using h₁
    have h₂ : ∀ i, Finite {x : (Q i).model.World | (Q i).point ≼ x} := fun i ↦ (hQ i).left
    obtain ⟨P', hP', hP'Q'⟩ := h𝒦.exists_extends (Q := Sigma.uncurry Q') fun i ↦ hQ' _ _
    let V : Set α := {a | #a ∈ A.subformulas ∧ P' ⊧ #a}
    have hV : ∀ i, ∀ a ∈ V, Q i ⊧ #a := by
      rintro i a ⟨ha, hP'a⟩
      exact (hQQ' i ⟨_, (Q i).model.rel_refl _⟩ _ ha).mpr <|
        hP'Q'.models_of_models hP'a ⟨i, _, (Q i).model.rel_refl _⟩
    have h₃ : ∀ B ∈ A.subformulas, (∀ i, Q i ⊧ B) ↔ ∀ i, Sigma.uncurry Q' i ⊧ B := by
      intro B hB
      constructor
      · rintro h ⟨i, x⟩
        exact (hQQ' i x B hB).mp <| (h i).mono x.prop
      · intro h i
        exact (hQQ' i ⟨_, (Q i).model.rel_refl _⟩ B hB).mpr <| h ⟨i, _⟩
    use glue Q V hV, .glue fun i ↦ (hQ i).left, extends_glue
    apply (hC _).mpr
    rintro _ (_ | h | _)
    · exact ⟨P', hP', fun B ↦
        extends_glue.models_iff_of_mem_subformulas hP'Q' h₃ (by simp +contextual [V])⟩
    · exact ⟨_, hQ' _ ⟨_, h⟩, fun B hB ↦ forces_glue_some.trans <| hQQ' _ ⟨_, h⟩ B hB⟩
  · exact fun P hP ↦ (hC P).mpr fun x Rx ↦ ⟨_, h𝒦.upward P hP x Rx, fun _ _ ↦ Iff.rfl⟩
  · apply Logic.Int.provable_iff_forall_finite_kripke.{_, w}.mpr
    intro κ M _ _ _ y _ hy
    obtain ⟨P, hP, hPA⟩ := (hC ⟨M, y⟩).mp hy y (M.rel_refl y)
    exact (hPA A subformulas.mem_self).mpr <| hA P hP

end Kripke

/-- A rule is admissible in `𝐈𝐧𝐭` iff it preserves validity in every class of pointed models with
the extension property.

- [AB05] -/
theorem Logic.Int.admissible_iff_forall_hasExtensionProperty :
    (𝐈𝐧𝐭 : Logic α).Admissible A B ↔ ∀ 𝒦 : Set (PointedModel.{w} α), HasExtensionProperty 𝒦 →
      (∀ P ∈ 𝒦, P ⊧ A) → ∀ P ∈ 𝒦, P ⊧ B := by
  classical
  constructor
  · intro h 𝒦 h𝒦 hA P hP
    obtain ⟨C, ⟨s, hs, hsC⟩, hC, hCA⟩ := h𝒦.exists_projective hA
    have h₁ : 𝐈𝐧𝐭 ⊢ B⟦s⟧ := h s <| by simpa using provable_subst (s := s) hCA ⨀ hs
    have h₂ : 𝐈𝐧𝐭 ⊢ C 🡒 B := by
      have h₃ := provable_imp_iff_subst (A := B) hsC
      int_prover [h₁, h₃]
    exact models_of_provable_imp h₂ (hC P hP)
  · intro h s hA
    apply provable_iff_forall_finite_kripke.{_, w}.mpr
    intro κ M _ _ x
    apply models_subst.mp <| h _ (.range_subst s) _ _ ⟨⟨M, x⟩, rfl⟩
    rintro _ ⟨P, rfl⟩
    exact models_subst.mpr <| kripke_sound _ hA _

/-- An admissible rule preserves validity in every model in which each finite set of worlds has a
tight predecessor.

- [AB05] -/
theorem Logic.Int.models_of_admissible {κ : Type*} {M : Model κ α} (hM : M.HasTightPredecessors)
    (h : (𝐈𝐧𝐭 : Logic α).Admissible A B) (hA : M ⊧ A) : M ⊧ B := by
  intro x
  apply admissible_iff_forall_hasExtensionProperty.mp h _ (.range_mk hM) _ _ ⟨x, rfl⟩
  rintro _ ⟨y, rfl⟩
  exact hA y

end FFL.Propositional

end
