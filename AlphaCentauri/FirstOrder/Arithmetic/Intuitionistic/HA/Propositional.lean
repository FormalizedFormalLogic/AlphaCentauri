module

public import AlphaCentauri.FirstOrder.Incompleteness.IndependentFormula
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Kripke
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Kripke.Leaves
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
single realization does this for all formulas at once. The realizations can be restricted to
disjunctions of `Π₁` sentences, or of double negations of `Σ₁` sentences.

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
    have h₁ : ∀ x, (M x)↓[ℒₒᵣ] ⊧ (A y)ᶜ ↔ y = x := by
      intro x
      simpa [models_iff, Matrix.empty_eq, Empty.eq_elim] using hA y x
    rw [forces_not_iff_forall_leaf]
    simp [h₁, imp_not_comm]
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

/-- A realization which, on the variables of `A`, agrees with a finite countermodel of `A` with
leaves added refutes `A` in `𝗛𝗔`. -/
lemma unprovable_interpret_of_forces_iff {α : Type*} [DecidableEq α] {κ : Type*}
    {A : Propositional.Formula α} {N : Propositional.Kripke.Model κ α} [Nonempty N.World]
    {m : N.World → N.World} (hm : ∀ x, x ≼ m x) (hmax : ∀ x, (m x).IsMaximal) {x₀ : N.World}
    (hx₀ : x₀ ⊮[N] A) {M : N.World → Type*} [∀ x, ORingStructure (M x)]
    [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔] {f : Realization α ℒₒᵣ}
    (hf : ∀ a, Propositional.Formula.atom a ∈ A.subformulas →
      ∀ w : (ofLeaves N.Rel M).World, w ⊩ f.val a ↔ (N.addLeaves m hm) w a) :
    𝗛𝗔 ⊬ A.interpret f := by
  by_contra h
  have hK := (forces_interpret_iff (N := N.addLeaves m hm) (fun _ _ ↦ Iff.rfl) hf).mp <|
    sound_theory h (models_ofLeaves (R := N.Rel) (M := M)) (WithLeaves.world x₀)
  exact hx₀ <| (forces_addLeaves_world hmax).mp hK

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
    rw [Propositional.Logic.Int.provable_iff_forall_finite_kripke.{_, 0}] at hA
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
    exact unprovable_interpret_of_forces_iff hm hmax hx₀ (fun a _ ↦ hf a) (h f)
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
  rw [Propositional.Logic.Int.provable_iff_forall_finite_kripke.{_, 0}] at hA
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
  exact unprovable_interpret_of_forces_iff hm hmax hx₀ hf h

end

theorem exists_forall_provable_interpret_iff (α : Type*) [Countable α] :
    ∃ f : Realization α ℒₒᵣ, ∀ A : Propositional.Formula α,
      𝗛𝗔 ⊢ A.interpret f ↔ 𝐈𝐧𝐭 ⊢ A := by
  have := Encodable.ofCountable α
  exact ⟨uniformRealization, fun _ ↦ provable_interpret_uniformRealization_iff⟩

section

universe u

variable {α : Type u} {g : ArithmeticSentence → Sentenceᵢ ℒₒᵣ} {Q : ArithmeticSentence → Prop}

/-- Suppose that, for any family of `Σ₁` sentences separating the leaves, every set of leaves can be
avoided by a sentence `g σ` with `Q σ`. Then a formula unprovable in intuitionistic propositional
logic has an unprovable interpretation by disjunctions of such sentences. -/
private lemma exists_unprovable_interpret_disj
    (H : ∀ (P : Type u) [Finite P] [Nonempty P] (R : P → P → Prop) [Std.Refl R] [IsTrans P R]
      (M : P → Type) [∀ x, ORingStructure (M x)] [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔]
      (θ : P → ArithmeticSentence), (∀ x, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (θ x)) →
      (∀ x y, (M y)↓[ℒₒᵣ] ⊧ θ x ↔ x = y) → ∀ I : Set P, ∃ σ, Q σ ∧
        ∀ w : (ofLeaves R M).World, w ⊩ g σ ↔ ∀ y, WithLeaves.Rel R w (WithLeaves.leaf y) → y ∉ I)
    {A : Propositional.Formula α} (hA : 𝐈𝐧𝐭 ⊬ A) :
    ∃ f : Realization α ℒₒᵣ, 𝗛𝗔 ⊬ A.interpret f ∧
      ∀ a, ∃ s : List ArithmeticSentence, s ≠ [] ∧ (∀ σ ∈ s, Q σ) ∧ f.val a = ⋁(s.map g) := by
  classical
  replace hA := (not_congr Propositional.Logic.Int.provable_iff_forall_finite_kripke.{_, u}).mp hA
  push Not at hA
  obtain ⟨κ, N, _, _, hN⟩ := hA
  obtain ⟨x₀, hx₀⟩ := not_forall.mp hN
  have : Nonempty N.World := ⟨x₀⟩
  choose m hm hmax using exists_rel_isMaximal (M := N)
  let V := N.addLeaves m hm
  obtain ⟨c, hc⟩ := exists_injective_nat N.World
  obtain ⟨ξ, hξ, h⟩ := exists_independent_formula (T := 𝗣𝗔) 𝚺
  have h₁ (x) : ∃ (M : Type) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧
      ∀ k : ℕ, M↓[ℒₒᵣ] ⊧ ξ/[k] ↔ k = c x := by
    by_contra! h₂
    let U : ArithmeticTheory := 𝗣𝗔 ∪ .range fun k : ℕ ↦ bif k = c x then ξ/[k] else ∼ξ/[k]
    have h₃ : 𝗣𝗔 ⊆ U := Set.subset_union_left
    have : 𝗘𝗤 ℒₒᵣ ⪯ U := .trans (𝓣 := 𝗣𝗔) inferInstance <| Axiomatized.le_of_subset h₃
    apply (consistent_iff_unprovable_bot (𝓢 := U)).mp (h (· = c x)) <| complete.{0} _ _ _
    intro M _ hM
    obtain ⟨k, hk⟩ := h₂ M inferInstance <| hM.of_subset h₃
    have := hM.models_set <| .inr ⟨k, rfl⟩
    by_cases e : k = c x <;> simp_all
  choose M _ hPA hM using h₁
  have : ∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := hPA
  choose σ hQ hσ using H N.World N.Rel M (fun x ↦ ξ/[↑(c x)])
    (fun _ ↦ by simp [hξ.hierarchy]) (fun x y ↦ by simp [hM, hc.eq_iff])
  let s (a : α) : List ArithmeticSentence :=
    σ Set.univ :: {z | V z a}.toFinite.toFinset.toList.map
      fun z ↦ σ {y | ¬WithLeaves.Rel N.Rel z (WithLeaves.leaf y)}
  let f : Realization α ℒₒᵣ := ⟨fun a ↦ ⋁((s a).map g)⟩
  have hf : ∀ a (w : (ofLeaves N.Rel M).World), w ⊩ f.val a ↔ V w a := by
    intro a w
    have huniv : ¬w ⊩ g (σ Set.univ) := by
      rw [hσ]
      intro h
      obtain ⟨y, hy⟩ := exists_rel_leaf (R := N.Rel) w
      exact h y hy trivial
    have hmem : w ⊩ f.val a ↔ ∃ z ∈ {z | V z a}, ∀ y, WithLeaves.Rel N.Rel w (WithLeaves.leaf y) →
        WithLeaves.Rel N.Rel z (WithLeaves.leaf y) := by
      simp [f, s, Forces.disj₂, huniv, hσ]
    apply hmem.trans
    apply exists_mem_forall_rel_leaf_iff
    · intro x y Rxy hx
      exact V.val_persistent Rxy hx
    · intro x hx ha
      simpa [V, ← hx _ (hm x)] using ha
  use f, unprovable_interpret_of_forces_iff hm hmax hx₀ (fun a _ ↦ hf a)
  intro a
  have hs : ∀ τ ∈ s a, Q τ := by
    intro τ hτ
    rcases List.mem_cons.mp hτ with rfl | hτ
    · exact hQ _
    · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hτ
      exact hQ _
  exact ⟨s a, List.cons_ne_nil _ _, hs, rfl⟩

/-- A formula unprovable in intuitionistic propositional logic has an interpretation unprovable in
`𝗛𝗔` by disjunctions of `Π₁` sentences `∀¹ ∼δ` with `δ` bounded.

- [Tro73] -/
theorem exists_unprovable_interpret_disj_pi1 {A : Propositional.Formula α} (h : 𝐈𝐧𝐭 ⊬ A) :
    ∃ f : Realization α ℒₒᵣ, 𝗛𝗔 ⊬ A.interpret f ∧ ∀ a, ∃ s : List ArithmeticSentence, s ≠ [] ∧
      (∀ π ∈ s, ∃ δ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 δ ∧ π = ∀¹ ∼δ) ∧
      f.val a = ⋁(s.map fun π ↦ πⁱ) := by
  apply exists_unprovable_interpret_disj (hA := h)
  intro P _ _ R _ _ M _ _ θ hθ hM I
  classical
  let σ : ArithmeticSentence := ⩖ x ∈ I.toFinite.toFinset, θ x
  obtain ⟨δ, hδ⟩ := ISigma1.exists_matrix_provable_of_sentence (σ := σ) (by simp [σ, hθ])
  have hb : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 δ.val := .bounded _ _ _ δ.bounded
  use ∀¹ ∼δ.val, ⟨δ.val, hb, rfl⟩
  intro w
  rw [forces_toIntuitionistic_all_neg_iff models_ofLeaves hb, forces_not_iff_forall_leaf]
  apply forall₂_congr
  intro y _
  apply not_congr
  have : (M y)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  have e : (M y)↓[ℒₒᵣ] ⊧ σ ↔ (M y)↓[ℒₒᵣ] ⊧ (∃¹ δ.val : ArithmeticSentence) := by
    simpa [models_iff] using
      consequence_iff.mp (Theory.Proof.sound hδ) (M y) inferInstance
  rw [show (M y)↓[ℒₒᵣ] ⊧ (∃¹ δ.val : ArithmeticSentence)ⁱᶜ ↔ (M y)↓[ℒₒᵣ] ⊧ σ by
    simpa [models_iff, Semiformula.eval_toClassical_toIntuitionistic] using e.symm]
  have hM' : ∀ x, (M y)↓[ℒₒᵣ] ⊧ θ x ↔ x = y := fun x ↦ hM x y
  simp only [models_iff] at hM' ⊢
  simp [σ, hM']

/-- A formula unprovable in intuitionistic propositional logic has an interpretation unprovable in
`𝗛𝗔` by disjunctions of double negations of `Σ₁` sentences.

- [Tro73] -/
theorem exists_unprovable_interpret_disj_not_not_sigma1 {A : Propositional.Formula α}
    (h : 𝐈𝐧𝐭 ⊬ A) :
    ∃ f : Realization α ℒₒᵣ, 𝗛𝗔 ⊬ A.interpret f ∧ ∀ a, ∃ s : List ArithmeticSentence, s ≠ [] ∧
      (∀ σ ∈ s, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) ∧ f.val a = ⋁(s.map fun σ ↦ ∼∼σⁱ) := by
  apply exists_unprovable_interpret_disj (hA := h)
  intro P _ _ R _ _ M _ _ θ hθ hM I
  classical
  have := Fintype.ofFinite P
  let σ : ArithmeticSentence :=
    ⩕ x ∈ I.toFinite.toFinset, ⩖ y ∈ ({y | y ≠ x} : Set P).toFinite.toFinset, θ y
  use σ, by simp [σ, hθ]
  intro w
  rw [forces_not_not_iff_forall_leaf]
  apply forall₂_congr
  intro y _
  have hM' : ∀ x, (M y)↓[ℒₒᵣ] ⊧ θ x ↔ x = y := fun x ↦ hM x y
  simp only [models_iff] at hM'
  rw [forces_leaf_iff, Semiformula.eval_toClassical_toIntuitionistic]
  simp [σ, Matrix.empty_eq, Empty.eq_elim, hM']
  grind

end

end FFL.FirstOrder.Arithmetic.HeytingArithmetic

end
