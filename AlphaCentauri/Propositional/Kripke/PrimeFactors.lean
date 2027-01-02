module

public import AlphaCentauri.Propositional.Entailment.PrimeFactorization
public import AlphaCentauri.Propositional.Formula.NNIL
public import AlphaCentauri.Propositional.Kripke.Completeness
public import AlphaCentauri.Propositional.Kripke.Pointed

/-!
# Prime factors of propositional formulas

Every formula is equivalent in `𝐈𝐧𝐭` to a finite disjunction of formulas which imply a disjunction
only if they imply one of its disjuncts.

- [Vis02]
-/

@[expose] public section

namespace FFL.Propositional

open FFL.Entailment
open Kripke Kripke.Model Kripke.Model.World

universe u

namespace Kripke

variable {α : Type u} [DecidableEq α] {A B C D : Formula α}

namespace PrimeSet

variable {x : PrimeSet (𝐈𝐧𝐭 : Logic α) A.subformulas}

/-- The push down lemma: a model that extends a family forces the same subformulas of `A` as `x` if
it does so for atoms, and `x` consists of the subformulas of `A` forced in the whole family. -/
lemma models_iff_mem_of_extends {ι : Type*} {P : PointedModel α} {Q : ι → PointedModel α}
    (h : P.Extends Q) (hQ : ∀ B ∈ A.subformulas, (∀ i, Q i ⊧ B) ↔ B ∈ x.formulas)
    (ha : ∀ a, P ⊧ #a ↔ #a ∈ x.formulas) (hB : B ∈ A.subformulas) :
    P ⊧ B ↔ B ∈ x.formulas := by
  let y : (canonicalModel A).World := x
  induction B with
  | atom a => exact ha a
  | falsum => exact canonicalModel.truthlemma (x := y) hB
  | and B C ihB ihC =>
    have h₁ := Formula.subformulas.mem_and hB
    rw [← canonicalModel.truthlemma (x := y) hB, forces_and,
      canonicalModel.truthlemma h₁.left, canonicalModel.truthlemma h₁.right]
    exact and_congr (ihB h₁.left) (ihC h₁.right)
  | or B C ihB ihC =>
    have h₁ := Formula.subformulas.mem_or hB
    rw [← canonicalModel.truthlemma (x := y) hB, forces_or,
      canonicalModel.truthlemma h₁.left, canonicalModel.truthlemma h₁.right]
    exact or_congr (ihB h₁.left) (ihC h₁.right)
  | imp B C ihB ihC =>
    have h₁ := Formula.subformulas.mem_imp hB
    rw [h.models_imp_iff, hQ _ hB, and_iff_right_iff_imp]
    intro h₂ h₃
    exact (ihC h₁.right).mpr <| x.mem_of_provable h₁.right <|
      Context.mdp (Context.by_axm h₂) (Context.by_axm ((ihB h₁.left).mp h₃))

lemma provable_conj_imp_or_iff :
    𝐈𝐧𝐭 ⊢ x.formulas.conj 🡒 C ⋎ D ↔
      𝐈𝐧𝐭 ⊢ x.formulas.conj 🡒 C ∨ 𝐈𝐧𝐭 ⊢ x.formulas.conj 🡒 D := by
  constructor
  · intro h
    by_contra! hc
    have h₁ : ∀ {E : Formula α}, 𝐈𝐧𝐭 ⊬ x.formulas.conj 🡒 E →
        ∃ P : PointedModel.{u} α, (∀ B ∈ x.formulas, P ⊧ B) ∧ ¬P ⊧ E := by
      intro E hE
      by_contra! hE'
      apply hE
      apply Logic.Int.provable_iff_forall_kripke.mpr
      intro κ M _ y _ hy
      exact hE' ⟨M, y⟩ (forces_finset_conj.mp hy)
    obtain ⟨P, hP, hPC⟩ := h₁ hc.left
    obtain ⟨P', hP', hPD⟩ := h₁ hc.right
    let Q : Fin 3 → PointedModel.{u} α := ![⟨canonicalModel A, x⟩, P, P']
    have hQ : ∀ B ∈ A.subformulas, (∀ i, Q i ⊧ B) ↔ B ∈ x.formulas := by
      intro B hB
      have h₂ : Q 0 ⊧ B ↔ B ∈ x.formulas := canonicalModel.truthlemma hB
      constructor
      · intro h
        exact h₂.mp (h 0)
      · intro h i
        match i with
        | 0 => exact h₂.mpr h
        | 1 => exact hP B h
        | 2 => exact hP' B h
    have h₂ := PointedModel.extends_glue (Q := Q) (V := {a | #a ∈ x.formulas})
      (hV := fun i a ha ↦ (hQ _ (x.subset ha)).mpr ha i)
    have h₃ := PointedModel.models_of_provable_imp h <| forces_finset_conj.mpr fun B hB ↦
      (models_iff_mem_of_extends h₂ hQ (fun _ ↦ Iff.rfl) (x.subset hB)).mpr hB
    rcases h₃ with h₃ | h₃
    · exact hPC <| h₂.models_of_models h₃ 1
    · exact hPD <| h₂.models_of_models h₃ 2
  · rintro (h | h)
    · exact C_trans h or₁
    · exact C_trans h or₂

end PrimeSet

end Kripke

/-- An atom implies a disjunction only if it implies one of the disjuncts. -/
@[simp, grind .]
lemma Logic.Int.isPrime_atom {α : Type u} (a : α) : IsPrime (𝐈𝐧𝐭 : Logic α) #a := by
  intro B C h
  by_contra! hc
  have h₁ {E : Formula α} (hE : 𝐈𝐧𝐭 ⊬ #a 🡒 E) : ∃ P : PointedModel.{u} α, P ⊧ #a ∧ ¬P ⊧ E := by
    by_contra! h
    exact hE <| Logic.Int.provable_iff_forall_kripke.mpr fun M _ y _ ↦ h ⟨M, y⟩
  obtain ⟨P, hP, hPB⟩ := h₁ hc.left
  obtain ⟨P', hP', hPC⟩ := h₁ hc.right
  let P₀ := PointedModel.glue ![P, P'] {a} (by simp [Fin.forall_fin_two, hP, hP'])
  have h₂ : P₀.Extends ![P, P'] := PointedModel.extends_glue
  rcases PointedModel.models_of_provable_imp (P := P₀) h (Set.mem_singleton a) with h₃ | h₃
  · exact hPB <| h₂.models_of_models h₃ 0
  · exact hPC <| h₂.models_of_models h₃ 1

namespace Formula

variable {α : Type u} [DecidableEq α] {A B C D : Formula α}

/-- The conjunctions of the prime sets of subformulas of `A` which contain `A`.

- [Vis02]
-/
noncomputable def primeFactors (A : Formula α) : Finset (Formula α) :=
  (Set.toFinite {x : PrimeSet (𝐈𝐧𝐭 : Logic α) A.subformulas | A ∈ x.formulas}).toFinset.image
    fun x ↦ x.formulas.conj

lemma mem_primeFactors :
    B ∈ A.primeFactors ↔ ∃ x : PrimeSet (𝐈𝐧𝐭 : Logic α) A.subformulas,
      A ∈ x.formulas ∧ x.formulas.conj = B := by
  simp [primeFactors]

@[grind →]
lemma provable_imp_of_mem_primeFactors (hB : B ∈ A.primeFactors) : 𝐈𝐧𝐭 ⊢ B 🡒 A := by
  obtain ⟨x, hx, rfl⟩ := mem_primeFactors.mp hB
  exact left_Fconj_intro hx

/-- A formula is equivalent to the disjunction of its prime factors.

- [Vis02]
-/
theorem provable_iff_disj_primeFactors (A : Formula α) : 𝐈𝐧𝐭 ⊢ A 🡘 A.primeFactors.disj := by
  classical
  apply Logic.Int.provable_iff_forall_kripke.mpr
  intro κ M z
  constructor
  · intro y _ hA
    let Γ := A.subformulas.filter (y ⊩ ·)
    have hΓ : ∀ B, B ∈ Γ ↔ B ∈ A.subformulas ∧ y ⊩ B := fun _ ↦ Finset.mem_filter
    have hy : y ⊩ Γ.conj := forces_finset_conj.mpr fun B hB ↦ ((hΓ B).mp hB).right
    have h₁ : ∀ {B}, ↑Γ *⊢[(𝐈𝐧𝐭 : Logic α)] B → y ⊩ B :=
      fun h ↦ Logic.Int.kripke_sound M (FConj_DT.mpr h) y y (M.rel_refl y) hy
    let x : PrimeSet (𝐈𝐧𝐭 : Logic α) A.subformulas :=
      { formulas := Γ
        subset := Finset.filter_subset _ _
        mem_of_provable {B} hB h := (hΓ B).mpr ⟨hB, h₁ h⟩
        unprovable_bot h := h₁ h
        mem_or_mem h := by grind [Formula.subformulas.mem_or] }
    apply forces_finset_disj.mpr
    exact ⟨Γ.conj, mem_primeFactors.mpr ⟨x, (hΓ A).mpr ⟨subformulas.mem_self, hA⟩, rfl⟩, hy⟩
  · intro y _ hy
    obtain ⟨B, hB, hy⟩ := forces_finset_disj.mp hy
    exact Logic.Int.kripke_sound M (provable_imp_of_mem_primeFactors hB) y y (M.rel_refl y) hy

/-- A prime factor implies a disjunction iff it implies one of the disjuncts.

- [Vis02]
-/
theorem provable_imp_or_iff_of_mem_primeFactors (hB : B ∈ A.primeFactors) :
    𝐈𝐧𝐭 ⊢ B 🡒 C ⋎ D ↔ 𝐈𝐧𝐭 ⊢ B 🡒 C ∨ 𝐈𝐧𝐭 ⊢ B 🡒 D := by
  obtain ⟨x, -, rfl⟩ := mem_primeFactors.mp hB
  exact PrimeSet.provable_conj_imp_or_iff

lemma provable_imp_iff_forall_primeFactors :
    𝐈𝐧𝐭 ⊢ A 🡒 C ↔ ∀ B ∈ A.primeFactors, 𝐈𝐧𝐭 ⊢ B 🡒 C := by
  constructor
  · intro h B hB
    exact C_trans (provable_imp_of_mem_primeFactors hB) h
  · intro h
    exact C_trans (K_left (provable_iff_disj_primeFactors A)) (left_Fdisj_intro _ h)

@[grind →]
lemma IsNNIL.of_mem_primeFactors (hA : A.IsNNIL) (hB : B ∈ A.primeFactors) : B.IsNNIL := by
  obtain ⟨x, -, rfl⟩ := mem_primeFactors.mp hB
  apply isNNIL_conj₂.mpr
  intro C hC
  exact hA.of_mem_subformulas <| x.subset (Finset.mem_toList.mp hC)

end Formula

end FFL.Propositional

end
