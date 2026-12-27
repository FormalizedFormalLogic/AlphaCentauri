module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Kripke.Leaves
public import AlphaCentauri.FirstOrder.Incompleteness.ProvabilityAbstraction.ExactHeight
public import AlphaCentauri.FirstOrder.Kripke.Soundness
public import AlphaCentauri.Propositional.Kripke.Completeness
public import AlphaCentauri.Propositional.Kripke.Interpret

/-!
# The propositional logic of `𝗛𝗔`

A propositional formula is provable in intuitionistic propositional logic if and only if `𝗛𝗔`
proves its interpretation under every realization (de Jongh's theorem). So the
propositional logic of `𝗛𝗔` is intuitionistic propositional logic.

- [AB05]
- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open FFL.Entailment ProvabilityAbstraction
open Propositional (Hilbert Realization)
open Propositional.Kripke (WithLeaves)
open Propositional.Kripke.WithLeaves Propositional.Kripke.Model Propositional.Kripke.Model.World
open Kripke.Structure Kripke.Structure.ofLeaves
open scoped FFL.FirstOrder.KripkeStructure

section

variable {P : Type*} [Finite P] (A : P → Sentenceᵢ ℒₒᵣ)

/-- The disjunction over the worlds `x ∈ S` of the conjunction of the negations of `A y` for the
leaves `leaf y` which are not accessible from `x` along `R`. -/
noncomputable def upperSetSentence (R : P → P → Prop) (S : Set (WithLeaves P)) : Sentenceᵢ ℒₒᵣ :=
  ⩖ x ∈ S.toFinite.toFinset,
    ⩕ y ∈ {y | ¬WithLeaves.Rel R x (WithLeaves.leaf y)}.toFinite.toFinset, ∼A y

variable {A} [Nonempty P] {R : P → P → Prop} [Std.Refl R] [IsTrans P R] {M : P → Type*}
  [∀ x, ORingStructure (M x)] [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗥₀]

lemma forces_upperSetSentence_iff
    (hA : ∀ x y, WithLeaves.leaf y ⊩[ofLeaves R M] A x ↔ x = y) {S : Set (WithLeaves P)}
    (hS : ∀ {x y}, WithLeaves.Rel R x y → x ∈ S → y ∈ S)
    (hS' : ∀ x, (∀ y, R x y → x = y) → WithLeaves.leaf x ∈ S → WithLeaves.world x ∈ S)
    {z : (ofLeaves R M).World} :
    z ⊩ (upperSetSentence A R S) ↔ z ∈ S := by
  have hneg : ∀ y, z ⊩ ∼A y ↔ ¬WithLeaves.Rel R z (WithLeaves.leaf y) := by
    intro y
    rw [Forces.not]
    constructor
    · intro h
      by_contra hy
      exact h _ hy ((hA y y).mpr rfl)
    · intro hy z' hz hA'
      obtain ⟨x, hx⟩ : ∃ x, WithLeaves.Rel R z' (WithLeaves.leaf x) := by
        cases z' with
        | world x => exact ⟨x, Std.Refl.refl x⟩
        | leaf x => exact ⟨x, rfl⟩
      obtain rfl := (hA y x).mp <|
        Forces.monotone (K := ofLeaves R M) (fun i ↦ i.elim0) (fun i ↦ i.elim) hA' hx
      exact hy (IsTrans.trans _ _ _ hz hx)
  simp only [upperSetSentence, Forces.disj', Forces.conj', Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, hneg]
  constructor
  · rintro ⟨x, hx, h⟩
    have hle : ∀ y, WithLeaves.Rel R z (WithLeaves.leaf y) →
        WithLeaves.Rel R x (WithLeaves.leaf y) := by
      intro y hy
      by_contra hxy
      exact h y hxy hy
    cases z with
    | leaf z => exact hS (hle z rfl) hx
    | world z =>
      cases x with
      | world x => exact hS (rel_world_world.mpr (hle z (Std.Refl.refl z))) hx
      | leaf x =>
        obtain rfl : x = z := hle z (Std.Refl.refl z)
        exact hS' x hle hx
  · intro hz
    exact ⟨z, hz, fun _ h ↦ h⟩

end

/-- Realizations by arithmetic sentences jointly embed intuitionistic propositional logic
faithfully into `𝗛𝗔`: a formula is provable in the logic if and only if `𝗛𝗔` proves its
interpretation under every realization.

- [AB05]
- [Tro73] -/
theorem forall_provable_interpret_iff {α : Type*} {A : Propositional.Formula α} :
    (∀ f : Realization α ℒₒᵣ, 𝗛𝗔 ⊢ A.interpret f) ↔ (Hilbert.Int : Hilbert α) ⊢ A := by
  constructor
  · intro h
    by_contra hA
    rw [Propositional.Hilbert.Int.provable_iff_forall_finite_kripke] at hA
    push Not at hA
    obtain ⟨κ, N, _, _, hN⟩ := hA
    obtain ⟨x₀, hx₀⟩ := not_forall.mp hN
    have : Nonempty N.World := ⟨x₀⟩
    obtain ⟨i, hi⟩ := exists_injective_nat N.World
    choose M _ hPA hM using fun x ↦ exists_model_exactHeight_iff.{0} 𝗣𝗔 (i x)
    have : ∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := hPA
    have hAx : ∀ x y, WithLeaves.leaf y ⊩[ofLeaves N.Rel M]
        (𝗣𝗔.standardProvability.exactHeight (i x))ⁱ ↔ x = y := by
      intro x y
      rw [forces_leaf_iff, Semiformula.eval_toClassical_toIntuitionistic]
      simpa [models_iff, Matrix.empty_eq, Empty.eq_elim, hi.eq_iff] using hM y (i x)
    choose m hm hmax using exists_rel_isMaximal (M := N)
    let f : Realization α ℒₒᵣ := ⟨fun a ↦
      upperSetSentence (fun x ↦ (𝗣𝗔.standardProvability.exactHeight (i x))ⁱ) N.Rel
        {z | (N.addLeaves m hm) z a}⟩
    have hf : ∀ a (z : (ofLeaves N.Rel M).World), z ⊩ f.val a ↔
        (N.addLeaves m hm) z a := by
      intro a z
      apply forces_upperSetSentence_iff hAx
      · intro x y Rxy hx
        exact (N.addLeaves m hm).val_persistent Rxy hx
      · intro x hx ha
        simpa [← hx _ (hm x)] using ha
    have hK := (forces_interpret_iff (N := N.addLeaves m hm) (fun _ _ ↦ Iff.rfl) hf).mp <|
      sound_theory (h f) (models_ofLeaves (R := N.Rel) (M := M)) (WithLeaves.world x₀)
    exact hx₀ <| (forces_addLeaves_world hmax).mp hK
  · intro h f
    exact Propositional.Hilbert.Int.provable_interpret h

/-- de Jongh's theorem. -/
alias deJongh := forall_provable_interpret_iff

end FFL.FirstOrder.Arithmetic.HeytingArithmetic

end
