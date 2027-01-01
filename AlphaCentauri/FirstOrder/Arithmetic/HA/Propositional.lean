module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Kripke.Leaves
public import AlphaCentauri.FirstOrder.Incompleteness.ProvabilityAbstraction.ExactHeight
public import AlphaCentauri.FirstOrder.Kripke.Soundness
public import AlphaCentauri.Propositional.Admissible
public import AlphaCentauri.Propositional.Kripke.Completeness
public import AlphaCentauri.Propositional.Kripke.Interpret
public import AlphaCentauri.Propositional.Kripke.Unprovable
public import AlphaCentauri.ProvabilityLogic.Arithmetic.UniformSolovaySentences

/-!
# The propositional logic of `𝗛𝗔`

A propositional formula is provable in intuitionistic propositional logic if and only if `𝗛𝗔`
proves its interpretation under every realization (de Jongh's theorem). So the
propositional logic of `𝗛𝗔` is intuitionistic propositional logic. Over countably many variables a
single realization does this for all formulas at once.

- [AB05]
- [Tro73]
- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open FFL.Entailment ProvabilityAbstraction Bootstrapping.UniformSolovaySentences
open Propositional (Realization)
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
    Set.mem_ofPred_eq, hneg, not_imp_not]
  exact exists_mem_forall_rel_leaf_iff hS hS'

omit [Finite P] in
lemma forces_exs_not_not_iff_mem {c : WithLeaves P → ℕ} (hc : Function.Injective c)
    {S : Set (WithLeaves P)} (hS : ∀ {x y}, WithLeaves.Rel R x y → x ∈ S → y ∈ S)
    (hS' : ∀ x, (∀ y, R x y → x = y) → WithLeaves.leaf x ∈ S → WithLeaves.world x ∈ S)
    {δ : ArithmeticSemisentence 1}
    (hδ : ∀ x (b : M x), (M x) ⊧/![b] δ ↔
      ∃ z ∈ S, WithLeaves.Rel R z (WithLeaves.leaf x) ∧ b = ORingStructure.numeral (c z))
    {w : (ofLeaves R M).World} :
    w ⊩ (∃¹ ∼∼δⁱ) ↔ w ∈ S := by
  have hleaf : ∀ x (b : (ofLeaves R M).Carrier),
      WithLeaves.leaf x ⊩[ofLeaves R M][![b]|Empty.elim] δⁱ ↔ (M x) ⊧/![b x] δ := by
    intro x b
    rw [forces_leaf_iff, Semiformula.eval_toClassical_toIntuitionistic]
    simp [Matrix.constant_eq_singleton, Empty.eq_elim]
  suffices w ⊩ (∃¹ ∼∼δⁱ) ↔ ∃ z ∈ S, ∀ y, WithLeaves.Rel R w (WithLeaves.leaf y) →
      WithLeaves.Rel R z (WithLeaves.leaf y) by
    rw [this]
    exact exists_mem_forall_rel_leaf_iff hS hS'
  cases w with
  | world x =>
    have h₁ : WithLeaves.world x ⊩[ofLeaves R M] (∃¹ ∼∼δⁱ) ↔
        ∃ n : ℕ, ∀ y, R x y → (M y) ⊧/![ORingStructure.numeral n] δ := by
      simp only [Kripke.Structure.Forces.ex, forces_not_not_iff_forall_leaf, hleaf]
      exact Set.exists_range_iff
    simp only [h₁, hδ, numeral_inj_iff, WithLeaves.rel_world_leaf]
    constructor
    · rintro ⟨n, h⟩
      obtain ⟨z, hz, -, rfl⟩ := h x (Std.Refl.refl x)
      use z, hz
      intro y hy
      obtain ⟨z', -, hz', e⟩ := h y hy
      exact hc e ▸ hz'
    · rintro ⟨z, hz, h⟩
      exact ⟨c z, fun y hy ↦ ⟨z, hz, h y hy, rfl⟩⟩
  | leaf x =>
    have h₁ : WithLeaves.leaf x ⊩[ofLeaves R M] (∃¹ ∼∼δⁱ) ↔ ∃ b : M x, (M x) ⊧/![b] δ := by
      simp only [Kripke.Structure.Forces.ex, forces_not_not_iff_forall_leaf, hleaf]
      constructor
      · rintro ⟨b, -, h⟩
        exact ⟨b x, h x rfl⟩
      · rintro ⟨b, h⟩
        have : ∀ y, Nonempty (M y) := fun _ ↦ ⟨0⟩
        obtain ⟨d, rfl⟩ := Function.surjective_eval (β := M) x b
        use d, trivial
        rintro y rfl
        exact h
    simp only [h₁, hδ, WithLeaves.rel_leaf_leaf, forall_eq']
    constructor
    · rintro ⟨_, z, hz, hzx, -⟩
      exact ⟨z, hz, hzx⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨_, z, hz, hzx, rfl⟩

end

/-- Realizations by arithmetic sentences jointly embed intuitionistic propositional logic
faithfully into `𝗛𝗔`: a formula is provable in the logic if and only if `𝗛𝗔` proves its
interpretation under every realization.

- [AB05]
- [Tro73] -/
theorem forall_provable_interpret_iff {α : Type*} {A : Propositional.Formula α} :
    (∀ f : Realization α ℒₒᵣ, 𝗛𝗔 ⊢ A.interpret f) ↔ 𝐈𝐧𝐭 ⊢ A := by
  classical
  constructor
  · intro h
    by_contra hA
    rw [Propositional.Logic.Int.provable_iff_forall_finite_kripke] at hA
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
      simpa [Matrix.empty_eq, Empty.eq_elim, hi.eq_iff] using hM y (i x)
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
    have hK := (forces_interpret_iff (N := N.addLeaves m hm) (fun _ _ ↦ Iff.rfl)
      fun a _ ↦ hf a).mp <|
      sound_theory (h f) (models_ofLeaves (R := N.Rel) (M := M)) (WithLeaves.world x₀)
    exact hx₀ <| (forces_addLeaves_world hmax).mp hK
  · intro h f
    exact Propositional.Logic.Int.provable_interpret h

/-- de Jongh's theorem. -/
alias deJongh := forall_provable_interpret_iff

/-- A propositional rule admissible in `𝗛𝗔` is admissible in `𝐈𝐧𝐭`.

- [Vis02] -/
theorem int_admissible_of_admissible {α : Type*} {A B : Propositional.Formula α}
    (h : 𝗛𝗔.Admissible A B) : (𝐈𝐧𝐭 : Propositional.Logic α).Admissible A B :=
  h.int_admissible fun _ ↦ forall_provable_interpret_iff.mp

/-- `𝗛𝗔` does not prove every instance of the distribution of an implication with a negated
antecedent over disjunction.

- [Tro73] -/
theorem exists_unprovable_neg_imp_or_distrib : ∃ A B C : Sentenceᵢ ℒₒᵣ,
    𝗛𝗔 ⊬ (∼A 🡒 B ⋎ C) 🡒 (∼A 🡒 B) ⋎ (∼A 🡒 C) := by
  obtain ⟨f, hf⟩ := not_forall.mp <| forall_provable_interpret_iff.not.mpr <|
    Propositional.Logic.Int.unprovable_neg_imp_or_distrib (α := Fin 3) (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide)
  exact ⟨f.val 0, f.val 1, f.val 2, hf⟩

/-- An instance of the Kreisel–Putnam implication unprovable in `𝗛𝗔`. -/
alias exists_unprovable_kreiselPutnam := exists_unprovable_neg_imp_or_distrib

section

variable {α : Type*} [Encodable α]

/-- The formula saying that `atomDef 𝗣𝗔` holds of the pair of the code of `a` and `v`. -/
noncomputable def uniformRealizationWitness (a : α) : ArithmeticSemisentence 1 :=
  “v. ∃ u, !pairDef u ↑(Encodable.encode a) v ∧ !(atomDef 𝗣𝗔) u”

/-- A realization under which `𝗛𝗔` proves the interpretation of no formula unprovable in
intuitionistic propositional logic. -/
noncomputable def uniformRealization : Realization α ℒₒᵣ :=
  ⟨fun a ↦ ∃¹ ∼∼(uniformRealizationWitness a)ⁱ⟩

lemma exists_model_uniformRealizationWitness_iff (S : Finset (α × ℕ)) :
    ∃ (M : Type*) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧ ∀ (a : α) (b : M),
      M ⊧/![b] (uniformRealizationWitness a) ↔ ∃ n, (a, n) ∈ S ∧ b = ORingStructure.numeral n := by
  obtain ⟨M, _, hPA, hM⟩ :=
    exists_model_atomDef_iff 𝗣𝗔 (S.image fun p ↦ ⟪Encodable.encode p.1, p.2⟫)
  use M, inferInstance, hPA
  intro a b
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) hPA
  have e : M ⊧/![b] (uniformRealizationWitness a) ↔
      M ⊧/![⟪(Encodable.encode a : M), b⟫] (atomDef 𝗣𝗔) := by
    simp [uniformRealizationWitness, Arithmetic.numeral_eq_natCast]
  simp only [e, hM, Finset.mem_image, Arithmetic.numeral_eq_natCast]
  constructor
  · rintro ⟨_, ⟨⟨a', n⟩, hn, rfl⟩, h⟩
    rw [nat_cast_pair, pair_ext_iff, Nat.cast_inj, Encodable.encode_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, ⟨(a, n), hn, rfl⟩, by rw [nat_cast_pair]⟩

/-- A single realization by arithmetic sentences embeds intuitionistic propositional logic
faithfully into `𝗛𝗔`.

- [AB05] -/
theorem provable_interpret_uniformRealization_iff {A : Propositional.Formula α} :
    𝗛𝗔 ⊢ A.interpret uniformRealization ↔ 𝐈𝐧𝐭 ⊢ A := by
  classical
  apply Iff.intro (mpr := Propositional.Logic.Int.provable_interpret)
  intro h
  by_contra hA
  rw [Propositional.Logic.Int.provable_iff_forall_finite_kripke] at hA
  push Not at hA
  obtain ⟨κ, N, _, _, hN⟩ := hA
  obtain ⟨x₀, hx₀⟩ := not_forall.mp hN
  have : Nonempty N.World := ⟨x₀⟩
  choose m hm hmax using exists_rel_isMaximal (M := N)
  let V := N.addLeaves m hm
  obtain ⟨c, hc⟩ := exists_injective_nat (WithLeaves N.World)
  have hatoms : {a : α | Propositional.Formula.atom a ∈ A.subformulas}.Finite :=
    A.subformulas.finite_toSet.preimage fun _ _ _ _ h ↦ Propositional.Formula.atom.inj h
  have hfin : ∀ y, {p : α × ℕ | Propositional.Formula.atom p.1 ∈ A.subformulas ∧
      ∃ z, V z p.1 ∧ WithLeaves.Rel N.Rel z (WithLeaves.leaf y) ∧ c z = p.2}.Finite := by
    intro y
    apply (hatoms.prod (Set.finite_range c)).subset
    rintro ⟨a, _⟩ ⟨ha, z, -, -, rfl⟩
    exact ⟨ha, z, rfl⟩
  choose M _ hPA hM using
    fun y ↦ exists_model_uniformRealizationWitness_iff.{_, 0} (hfin y).toFinset
  have : ∀ y, (M y)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := hPA
  have hf : ∀ a, Propositional.Formula.atom a ∈ A.subformulas →
      ∀ w : (ofLeaves N.Rel M).World, w ⊩ uniformRealization.val a ↔ V w a := by
    intro a ha w
    apply forces_exs_not_not_iff_mem hc (S := {z | V z a})
      (hδ := fun y b ↦ by simp [hM, ha, and_assoc])
    · intro x y Rxy hx
      exact V.val_persistent Rxy hx
    · intro x hx hxa
      simpa [V, ← hx _ (hm x)] using hxa
  have hK := (forces_interpret_iff (N := V) (fun _ _ ↦ Iff.rfl) hf).mp <|
    sound_theory h (models_ofLeaves (R := N.Rel) (M := M)) (WithLeaves.world x₀)
  exact hx₀ <| (forces_addLeaves_world hmax).mp hK

end

theorem exists_forall_provable_interpret_iff (α : Type*) [Countable α] :
    ∃ f : Realization α ℒₒᵣ, ∀ A : Propositional.Formula α,
      𝗛𝗔 ⊢ A.interpret f ↔ 𝐈𝐧𝐭 ⊢ A := by
  have := Encodable.ofCountable α
  exact ⟨uniformRealization, fun _ ↦ provable_interpret_uniformRealization_iff⟩

end FFL.FirstOrder.Arithmetic.HeytingArithmetic

end
