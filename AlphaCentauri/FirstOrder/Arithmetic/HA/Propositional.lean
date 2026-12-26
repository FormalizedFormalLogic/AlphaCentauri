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
open Propositional.Kripke.WithLeaves Propositional.Kripke.Model
open Kripke.Structure Kripke.Structure.ofLeaves
open scoped FFL.FirstOrder.KripkeStructure

section

variable {P : Type*} [Finite P] (A : P → Sentenceᵢ ℒₒᵣ)

/-- The disjunction over the worlds `w ∈ S` of the conjunction of the negations of `A y` for the
leaves `leaf y` which are not accessible from `w`. -/
noncomputable def lowerSetSentence [LE P] (S : Set (WithLeaves P)) : Sentenceᵢ ℒₒᵣ :=
  ⩖ w ∈ S.toFinite.toFinset, ⩕ y ∈ {y | ¬WithLeaves.leaf y ≤ w}.toFinite.toFinset, ∼A y

variable {A} [Preorder P] [Nonempty P] {M : P → Type*} [∀ x, ORingStructure (M x)]
  [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗥₀]

lemma forces_lowerSetSentence_iff
    (hA : ∀ x y, Forces (K := ofLeaves P M) (WithLeaves.leaf y) ![] Empty.elim (A x) ↔ x = y)
    {S : Set (WithLeaves P)} (hS : IsLowerSet S)
    (hS' : ∀ x, IsMin x → WithLeaves.leaf x ∈ S → WithLeaves.world x ∈ S) {z : WithLeaves P} :
    Forces (K := ofLeaves P M) z ![] Empty.elim (lowerSetSentence A S) ↔ z ∈ S := by
  have hneg : ∀ y, Forces (K := ofLeaves P M) z ![] Empty.elim (∼A y) ↔
      ¬WithLeaves.leaf y ≤ z := by
    intro y
    rw [Forces.not]
    constructor
    · intro h
      by_contra hy
      exact h _ hy ((hA y y).mpr rfl)
    · intro hy v hv hvA
      obtain ⟨u, hu⟩ : ∃ u, WithLeaves.leaf u ≤ v := by
        cases v with
        | world u => exact ⟨u, le_refl u⟩
        | leaf u => exact ⟨u, rfl⟩
      obtain rfl := (hA y u).mp <|
        Forces.monotone (K := ofLeaves P M) (fun i ↦ i.elim0) (fun i ↦ i.elim) hvA hu
      exact hy (le_trans hu hv)
  simp only [lowerSetSentence, Forces.disj', Forces.conj', Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, hneg]
  constructor
  · rintro ⟨w, hw, h⟩
    have hle : ∀ y, WithLeaves.leaf y ≤ z → WithLeaves.leaf y ≤ w := by
      intro y hy
      by_contra hyw
      exact h y hyw hy
    cases z with
    | leaf u => exact hS (hle u rfl) hw
    | world u =>
      cases w with
      | world v => exact hS (world_le_world.mpr (hle u (le_refl u))) hw
      | leaf v =>
        obtain rfl : u = v := hle u (le_refl u)
        exact hS' u (fun t ht ↦ (leaf_le_leaf.mp (hle t ht)).ge) hw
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
    obtain ⟨κ, _, _, N, hN⟩ := hA
    obtain ⟨x₀, hx₀⟩ := not_forall.mp hN
    have : Nonempty κ := ⟨x₀⟩
    obtain ⟨i, hi⟩ := exists_injective_nat κ
    choose M _ hPA hM using fun x ↦ exists_model_exactHeight_iff.{0} 𝗣𝗔 (i x)
    have : ∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := hPA
    have hAx : ∀ x y, Forces (K := ofLeaves κ M) (WithLeaves.leaf y) ![] Empty.elim
        (𝗣𝗔.standardProvability.exactHeight (i x))ⁱ ↔ x = y := by
      intro x y
      rw [forces_leaf_iff, Semiformula.eval_toClassical_toIntuitionistic]
      simpa [models_iff, Matrix.empty_eq, Empty.eq_elim, hi.eq_iff] using hM y (i x)
    have : ∀ x : κ, ∃ y ≤ x, IsMin y := by
      intro x
      obtain ⟨y, hyx, hy⟩ := exists_minimal_le_of_wellFoundedLT (fun _ ↦ True) x trivial
      exact ⟨y, hyx, minimal_true.mp hy⟩
    choose m hm hmin using this
    let f : Realization α ℒₒᵣ := ⟨fun a ↦
      lowerSetSentence (fun x ↦ (𝗣𝗔.standardProvability.exactHeight (i x))ⁱ)
        {z | (N.addLeaves m hm).Val z a}⟩
    have hf : ∀ a z, Forces (K := ofLeaves κ M) z ![] Empty.elim (f.val a) ↔
        (N.addLeaves m hm).Val z a := by
      intro a z
      apply forces_lowerSetSentence_iff hAx
      · intro u v hvu hu
        exact (N.addLeaves m hm).val_persistent hvu hu
      · intro x hx ha
        have e : m x = x := le_antisymm (hm x) (hx (hm x))
        simpa [e] using ha
    have hK := (forces_interpret_iff (N := N.addLeaves m hm) hf).mp <|
      sound_theory (h f) (models_ofLeaves (P := κ) (M := M)) (WithLeaves.world x₀)
    exact hx₀ <| (forces_addLeaves_world hmin).mp hK
  · intro h f
    exact Propositional.Hilbert.Int.provable_interpret h

/-- de Jongh's theorem. -/
alias deJongh := forall_provable_interpret_iff

end FFL.FirstOrder.Arithmetic.HeytingArithmetic

end
