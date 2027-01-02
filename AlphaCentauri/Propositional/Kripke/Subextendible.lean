module

public import AlphaCentauri.Propositional.Kripke.Projective
public import AlphaCentauri.Propositional.Kripke.Subsimulation

/-!
# Projectivity relative to `NNIL` and extensions of Kripke models

A formula is projective relative to the `NNIL` formulas in the parameters iff every finite family of
its finite pointed models which are subsimulated by one of them can be extended from below.

- [Moj25v3]
-/

@[expose] public section

namespace FFL.Propositional

open Entailment Formula Kripke Kripke.Model Kripke.Model.World Kripke.PointedModel

universe w

/-- Every finite family of members of `𝒦` which are subsimulated by a member `P` of `𝒦` with respect
to the atoms in `X` is extended by a member of `𝒦` whose point forces the same atoms in `X` as `P`.

The source asks for embeddings into `P` instead of subsimulations. That the two notions are
equivalent is not proved here.

- [Moj25v3] -/
def Kripke.Subextendible {α : Type*} (X : Finset α) (𝒦 : Set (PointedModel.{w} α)) : Prop :=
  ∀ ⦃n : ℕ⦄ (Q : Fin n → PointedModel.{w} α), (∀ i, Q i ∈ 𝒦) →
    ∀ P ∈ 𝒦, (∀ i, (Q i).SubsimulatedBy X P) →
      ∃ P' ∈ 𝒦, P'.Extends Q ∧ ∀ a ∈ X, P' ⊧ #a ↔ P ⊧ #a

namespace Kripke.Subextendible

variable {α : Type*} {X : Finset α} {𝒦 : Set (PointedModel.{w} α)}

lemma exists_extends {ι : Type*} [Finite ι] (h : Subextendible X 𝒦) {Q : ι → PointedModel.{w} α}
    (hQ : ∀ i, Q i ∈ 𝒦) {P : PointedModel.{w} α} (hP : P ∈ 𝒦)
    (hQP : ∀ i, (Q i).SubsimulatedBy X P) :
    ∃ P' ∈ 𝒦, P'.Extends Q ∧ ∀ a ∈ X, P' ⊧ #a ↔ P ⊧ #a := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨P', hP', ⟨y, hy, hQ', hz⟩, hX⟩ := h (Q ∘ e.symm) (fun i ↦ hQ _) P hP fun i ↦ hQP _
  use P', hP'
  constructor
  · use y ∘ e
    and_intros
    · exact fun i ↦ hy _
    · exact fun i A ↦ by simpa using hQ' (e i) A
    · intro z Rz
      apply (hz z Rz).imp_right
      rintro ⟨i, hi⟩
      exact ⟨e.symm i, by simpa using hi⟩
  · exact hX

lemma image_subst {ν μ π : Type*} {X : Finset π} {𝒦 : Set (PointedModel.{w} (μ ⊕ π))}
    (h : Subextendible (X.map .inr) 𝒦) {s : Substitution (ν ⊕ π) (μ ⊕ π)}
    (hs : ∀ a ∈ X, s (.inr a) = #(.inr a)) :
    Subextendible (X.map .inr) ((·.subst s) '' 𝒦) := by
  rintro n Q hQ _ ⟨P, hP, rfl⟩ hQP
  choose N hN hNQ using hQ
  obtain rfl : (fun i ↦ (N i).subst s) = Q := funext hNQ
  obtain ⟨P', hP', hP'N, hP'P⟩ := h N hN P hP fun i ↦ (subsimulatedBy_subst_iff hs).mp (hQP i)
  use P'.subst s, Set.mem_image_of_mem _ hP', hP'N.subst_subst s
  simp only [Finset.forall_mem_map] at hP'P ⊢
  intro a ha
  simpa [hs a ha] using hP'P a ha

end Kripke.Subextendible

variable {ν π : Type*} {A : Formula (ν ⊕ π)} {X : Finset π}

/-- `A` is projective relative to `NNIL` iff the class of its finite pointed models is subextendible
with respect to the parameters in any given finite set that contains those of `A`.

- [Moj25v3] -/
theorem projectiveIn_nnil_iff_subextendible (hX : ∀ a, .inr a ∈ A.atoms → a ∈ X) :
    A.ProjectiveIn {E | E.IsNNIL} ↔
      Subextendible (X.map .inr) {P : PointedModel.{w} (ν ⊕ π) | P.IsFinite ∧ P ⊧ A} := by
  classical
  constructor
  · rintro ⟨s, E, hE, hs⟩ n Q hQ P ⟨-, hPA⟩ hQP
    obtain ⟨t, F, ht, -, hF, -, -, hFE⟩ := hs.exists_atoms_mem
    let N := glue Q {a | a ∈ X.map .inr ∧ P ⊧ #a} fun i a ha ↦ (hQP i).models_atom ha.left ha.right
    have hN : ∀ a ∈ X.map .inr, N ⊧ #a ↔ P ⊧ #a := fun a ha ↦ and_iff_right ha
    have hNF : N ⊧ F.ofParam := by
      apply subsimulatedBy_iff.mp (extends_glue.subsimulatedBy hQP hN)
        ⟨F.ofParam, (hFE hE).subst (by simp)⟩
      · simpa using fun a ha ↦ hX a (hF a ha)
      · exact models_of_provable_imp ht.provable_imp_ofParam hPA
    obtain ⟨P', hP', hP'Q, hP'A, h⟩ := (exists_projectsTo_iff_extends.mp ⟨t, ht⟩).right Q N hQ
      (IsFinite.glue fun i ↦ (hQ i).left) extends_glue hNF
    use P', ⟨hP', hP'A⟩, hP'Q
    intro a ha
    rw [← hN a ha]
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp ha
    exact h a
  · intro h
    obtain ⟨⟨C, hC⟩, hCX, hAC, hCA⟩ := exists_nnil_models_iff.{w, w} (X.map .inr) A
    let E : Formula π := C⟦Sum.elim (fun _ ↦ ⊥) atom⟧
    have hEC : E.ofParam = C := by
      rw [ofParam, ← subst_comp]
      apply Eq.trans (subst_congr _) subst_id
      intro a ha
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (hCX a ha)
      rfl
    suffices h₁ : ∃ s, A.ProjectsTo s E by
      obtain ⟨s, hs⟩ := h₁
      exact ⟨s, E, hC.subst (by rintro (_ | _) <;> simp), hs⟩
    apply exists_projectsTo_iff_extends.{w}.mpr
    rw [hEC]
    use hAC
    intro n Q P hQ hP hPQ hPC
    obtain ⟨K, hK, hKA, hPK⟩ := (hCA P).mp hPC
    obtain ⟨x, Rx, hx, hPx⟩ := hPK.exists_rel
    obtain ⟨P₁, ⟨-, hP₁A⟩, hP₁Q, hP₁⟩ := h Q hQ ⟨K.model, x⟩
      ⟨hK.subset fun y Rxy ↦ K.model.rel_trans Rx Rxy, hKA.mono Rx⟩ <| by
        intro i
        apply subsimulatedBy_iff.mpr
        intro B hBX hxB
        exact hPQ.models_of_models (subsimulatedBy_iff.mp hPx B hBX hxB) i
    let N := glue Q {a | if a ∈ A.atoms then P₁ ⊧ #a else P ⊧ #a} <| by
      intro i a ha
      by_cases haA : a ∈ A.atoms
      · exact hP₁Q.models_of_models (by simpa [haA] using ha) i
      · exact hPQ.models_of_models (by simpa [haA] using ha) i
    use N
    and_intros
    · exact IsFinite.glue fun i ↦ (hQ i).left
    · exact extends_glue
    · exact (extends_glue.models_congr hP₁Q fun a ha ↦ by simp [ha]).mpr hP₁A
    · intro a
      by_cases ha : .inr a ∈ A.atoms
      · have haX : .inr a ∈ X.map (.inr : π ↪ ν ⊕ π) := by simpa using hX a ha
        have h₁ : N ⊧ #(.inr a) ↔ P₁ ⊧ #(.inr a) := by simp [N, ha]
        exact h₁.trans <| (hP₁ _ haX).trans (hx _ haX).symm
      · simp [N, ha]

end FFL.Propositional

end
