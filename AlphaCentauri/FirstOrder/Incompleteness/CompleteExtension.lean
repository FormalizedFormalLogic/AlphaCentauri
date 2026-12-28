module

public import Foundation.FirstOrder.Incompleteness.Essentially
public import Foundation.FirstOrder.Tarski.Skolemization
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Complete extensions of arithmetic theories

- [Kay91]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic Cardinal

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

section branch

variable (g : ArithmeticSentence → ArithmeticSentence) (f : ℕ → Bool)

/-- The conjunction of the first `n` choices along the branch `f`, where `g σ` is the sentence to be
decided after `σ`. -/
private def branch : ℕ → ArithmeticSentence
  | 0 => ⊤
  | n + 1 => branch n ⋏ bif f n then g (branch n) else ∼g (branch n)

variable {g f}

private lemma branch_congr {f' : ℕ → Bool} {n : ℕ} (h : ∀ m < n, f m = f' m) :
    branch g f n = branch g f' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [branch, ih fun m hm ↦ h m (by omega), h n (by omega)]

variable {T : ArithmeticTheory}

private lemma branch_imp_of_le {m n : ℕ} (h : m ≤ n) : T ⊢ branch g f n 🡒 branch g f m := by
  induction n, h using Nat.le_induction with
  | base => cl_prover
  | succ n _ ih =>
    rw [branch]
    cl_prover [ih]

private lemma branch_unrefutable [Consistent T]
    (hg : ∀ σ, T ⊬ ∼σ → T ⊬ σ 🡒 g σ ∧ T ⊬ σ 🡒 ∼g σ) (n : ℕ) : T ⊬ ∼branch g f n := by
  induction n with
  | zero => exact fun h ↦ Consistent.not_bot (𝓢 := T) <| by cl_prover [h]
  | succ n ih =>
    rw [branch]
    cases f n <;> dsimp only [Bool.cond_true, Bool.cond_false]
    · exact fun h ↦ (hg _ ih).1 <| by cl_prover [h]
    · exact fun h ↦ (hg _ ih).2 <| by cl_prover [h]

private lemma consistent_union_range_branch [Consistent T]
    (hg : ∀ σ, T ⊬ ∼σ → T ⊬ σ 🡒 g σ ∧ T ⊬ σ 🡒 ∼g σ) :
    Consistent (T ∪ Set.range (branch g f)) := by
  apply consistent_iff_unprovable_bot.mpr
  intro h
  obtain ⟨⟨s, hs⟩, hsb⟩ := Theory.compact_add_right h
  choose! k hk using fun σ (hσ : σ ∈ s) ↦ hs hσ
  have h₁ : T ⊢ branch g f (s.sup k) 🡒 s.conj := by
    apply right_Fconj_intro
    intro σ hσ
    simpa [hk σ hσ] using branch_imp_of_le (T := T) (g := g) (f := f) (Finset.le_sup (f := k) hσ)
  exact branch_unrefutable hg (s.sup k) <| by cl_prover [h₁, hsb]

end branch

variable (T : ArithmeticTheory) [T.RE] [𝗥₀ ⪯ T]

private lemma exists_independent_of_unrefutable {σ : ArithmeticSentence} (h : T ⊬ ∼σ) :
    ∃ π, T ⊬ σ 🡒 π ∧ T ⊬ σ 🡒 ∼π := by
  have h₁ : Consistent (insert σ T) := by
    apply consistent_iff_unprovable_bot.mpr
    intro hb
    have : T ⊢ σ 🡒 ⊥ := deduction_iff.mp hb
    exact h <| by cl_prover [this]
  have h₂ : 𝗥₀ ⪯ insert σ T :=
    WeakerThan.trans ‹𝗥₀ ⪯ T› <| Axiomatized.le_of_subset <| Set.subset_insert _ _
  have h₃ : (insert σ T).RE := .add (.ofFinite <| Set.finite_singleton σ) ‹T.RE›
  obtain ⟨π, hπ₁, hπ₂⟩ := incomplete_def.mp <|
    (Theory.essentiallyUndecidable_iff_essentiallyIncomplete (T := 𝗥₀)).mp inferInstance
      |>.essentially_incomplete _ h₂ h₁ h₃
  exact ⟨π, deduction_iff.not.mp hπ₁, deduction_iff.not.mp hπ₂⟩

variable [Consistent T]

/-- A consistent r.e. extension of `𝗥₀` has continuum many countable models, no two of which are
elementarily equivalent.
- [Kay91] -/
theorem exists_continuum_countable_models : ∃ S : (ℕ → Bool) → Tarski.Struc.{0, 0} ℒₒᵣ,
    (∀ f, Countable (S f)) ∧ (∀ f, Tarski.Structure.Eq ℒₒᵣ (S f)) ∧ (∀ f, S f ⊧* T) ∧
      ∀ f g, (S f ≡ₑ[ℒₒᵣ] S g) → f = g := by
  choose! d hd using fun σ ↦ exists_independent_of_unrefutable T (σ := σ)
  have h₁ (f : ℕ → Bool) : ∃ M : Tarski.Struc.{0, 0} ℒₒᵣ, Countable M ∧
      Tarski.Structure.Eq ℒₒᵣ M ∧ M ⊧* T ∪ Set.range (branch d f) := by
    let U := T ∪ Set.range (branch d f)
    have hT : T ⪯ U := Axiomatized.le_of_subset Set.subset_union_left
    have : 𝗘𝗤 ℒₒᵣ ⪯ U :=
      (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗥₀).trans <| WeakerThan.trans ‹𝗥₀ ⪯ T› hT
    obtain ⟨M, _, _, _, hM⟩ := satisfiable_iff_eq.mp <|
      Theory.small_satisfiable_of_consistent (consistent_union_range_branch (f := f) hd)
    let N := Tarski.Structure.SkolemHull₀ ℒₒᵣ M
    exact ⟨⟨N, inferInstance, inferInstance⟩, Tarski.Structure.SkolemHull.countable₀,
      Tarski.Structure.SkolemHull.eq,
      (Tarski.Structure.SkolemHull.elementaryEquiv (M := M)).modelsTheory.mpr hM⟩
  choose S hcount heq hS using h₁
  refine ⟨S, hcount, heq, fun f ↦ (Semantics.ModelsSet.union_iff.mp (hS f)).1, ?_⟩
  intro f g hfg
  by_contra! hne
  have h₂ : ∃ n, f n ≠ g n := Function.ne_iff.mp hne
  let n := Nat.find h₂
  have hn : f n ≠ g n := Nat.find_spec h₂
  have h₃ : branch d f n = branch d g n :=
    branch_congr fun m hm ↦ by simpa using Nat.find_min h₂ hm
  have h₄ (f : ℕ → Bool) : S f ⊧ branch d f (n + 1) :=
    (hS f).models _ <| .inr ⟨n + 1, rfl⟩
  have hf := h₄ f
  have hg : S f ⊧ branch d g (n + 1) := hfg.models.mpr (h₄ g)
  rw [branch, h₃] at hf
  rw [branch] at hg
  cases h : f n <;> cases h' : g n <;> simp_all

/-- A consistent r.e. extension of `𝗥₀` has continuum many deductively closed complete consistent
extensions.
- [Kay91] -/
theorem mk_completeExtensions :
    #{U : ArithmeticTheory // T ⊆ U ∧ Consistent U ∧ Entailment.Complete U ∧
      ∀ σ, U ⊢ σ → σ ∈ U} = 𝔠 := by
  apply le_antisymm
  · calc
      _ ≤ #(Set ArithmeticSentence) := Cardinal.mk_subtype_le _
      _ ≤ 𝔠 := by
        rw [Cardinal.mk_set, ← Cardinal.two_power_aleph0]
        exact Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
  · obtain ⟨S, -, -, hS, hinj⟩ := exists_continuum_countable_models T
    have h₁ (f : ℕ → Bool) (σ : ArithmeticSentence) (h : Semantics.theory (S f) ⊢ σ) : S f ⊧ σ :=
      models_of_provable (M := S f) (Semantics.modelsTheory_theory (S f)) h
    have h₂ (f : ℕ → Bool) : Entailment.Complete (Semantics.theory (S f) : ArithmeticTheory) := by
      apply complete_def.mpr
      intro σ
      by_cases h : S f ⊧ σ
      · exact .inl <| by_axm h
      · exact .inr <| by_axm <| by simpa [Semantics.theory] using h
    calc
      𝔠 = #(ℕ → Bool) := by simp
      _ ≤ _ := Cardinal.mk_le_of_injective (f := fun f ↦ ⟨Semantics.theory (S f),
          fun σ hσ ↦ (hS f).models _ hσ,
          Theory.consistent_of_satisfiable (Semantics.theory_satisfiable (S f)), h₂ f, h₁ f⟩)
        fun f g h ↦ hinj f g ⟨Set.ext_iff.mp (congrArg Subtype.val h) _⟩

end FFL.FirstOrder.Arithmetic
