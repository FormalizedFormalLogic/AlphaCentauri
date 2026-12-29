module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.ArithmetizedCompleteness
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Henkin
public import AlphaCentauri.FirstOrder.Arithmetic.Model.CodedTheory
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Saturation
public import Foundation.FirstOrder.Incompleteness.Definability
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local

/-!
# Local reflection over `𝗣𝗔` and the arithmetized completeness theorem
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding
open FFL.Entailment ProvabilityAbstraction Bootstrapping

universe u

variable {M : Type u} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {Rcl Hcl : ArithmeticSentence → Prop}

private lemma models_union_localReflectionOn_of_completion (hneg : ∀ σ, Rcl σ → Hcl (∼σ))
    (C : Completion 𝗣𝗔 M) (hC : ∀ σ, Hcl σ → M↓[ℒₒᵣ] ⊧ σ → C.Model↓[ℒₒᵣ] ⊧ σ) :
    M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∪ 𝗥𝗳𝗻[Rcl] 𝗣𝗔 := by
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · infer_instance
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨σ, hσ, rfl⟩
  apply Semantics.Imp.models_imply.mpr
  intro hpr
  by_contra hn
  have h₁ : M↓[ℒₒᵣ] ⊧ ∼σ := Semantics.Not.models_not.mpr hn
  have h₂ := hC _ (hneg σ hσ) h₁
  have h₃ : (⌜σ⌝ : Bootstrapping.Formula M ℒₒᵣ).val ∈ C :=
    C.mem_of_provable (Semiformula.isSemiformula_zero _)
      (models_standardProvability_iff_provable.mp hpr)
  exact Semantics.Not.models_not.mp h₂ ((C.models_iff σ).mpr h₃)

section disjunction

variable {N : Type u} [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private noncomputable def negationSet (l : List ArithmeticSentence) : N :=
  l.foldr (fun σ s ↦ insert (⌜∼σ⌝ : N) s) ∅

private abbrev negationDisjunction (l : List ArithmeticSentence) : ArithmeticSentence :=
  l.foldr (fun σ θ ↦ ∼σ ⋎ θ) ⊥

@[simp]
private lemma mem_negationSet {l : List ArithmeticSentence} {y : N} :
    y ∈ (negationSet l : N) ↔ ∃ σ ∈ l, y = ⌜∼σ⌝ := by
  induction l with
  | nil => simp [negationSet]
  | cons σ l ih =>
    simp only [negationSet, List.foldr_cons, mem_bitInsert_iff] at ih ⊢
    grind

private lemma derivable_insert_negationDisjunction (l : List ArithmeticSentence) :
    ∀ s : N, IsFormulaSet ℒₒᵣ s → Derivable 𝗣𝗔 (negationSet l ∪ s) →
      Derivable 𝗣𝗔 (insert (⌜negationDisjunction l⌝ : N) s) := by
  induction l with
  | nil =>
    intro s hs hd
    apply hd.wk (by simp [hs, Sentence.quote_falsum])
    intro y hy
    rcases mem_cup_iff.mp hy with h | h
    · simp [negationSet] at h
    · exact mem_bitInsert_iff.mpr (Or.inr h)
  | cons σ l ih =>
    intro s hs hd
    have hσ : IsFormula ℒₒᵣ (⌜∼σ⌝ : N) := Sentence.quote_isSemiformula₀ _
    have e : (⌜negationDisjunction (σ :: l)⌝ : N) = (⌜∼σ⌝ : N) ^⋎ ⌜negationDisjunction l⌝ := rfl
    rw [e]
    apply Derivable.or
    apply Derivable.exchange
    apply ih (insert (⌜∼σ⌝ : N) s) (by simp [hσ, hs])
    apply hd.ofSetEq
    intro y
    simp only [mem_cup_iff, mem_bitInsert_iff, mem_negationSet, List.mem_cons, exists_eq_or_imp]
    grind

private lemma models_negationDisjunction_iff (l : List ArithmeticSentence) :
    N↓[ℒₒᵣ] ⊧ negationDisjunction l ↔ ∃ σ ∈ l, ¬N↓[ℒₒᵣ] ⊧ σ := by
  induction l with
  | nil => simp
  | cons σ l ih => simp [ih]

private lemma exists_completion_of_coded {S : N → Prop} (hS : 𝚺ᴬ_[1]-Predicate S)
    (hSq : ∀ σ : ArithmeticSentence, S ⌜σ⌝ ↔ Hcl σ) (hne : ∃ σ, Hcl σ ∧ N↓[ℒₒᵣ] ⊧ σ)
    {c : N} (hc0 : ∀ m : ℕ, (m : N) < c)
    (hc : ∀ σ, Hcl σ → ((⌜σ⌝ : N) ∈ c ↔ N↓[ℒₒᵣ] ⊧ σ)) (hR : N↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[Rcl] 𝗣𝗔)
    (hdisj : ∀ l, (∀ σ ∈ l, Hcl σ) → Rcl (negationDisjunction l)) :
    ∃ C : Completion 𝗣𝗔 N, (𝚺ᴬ₂-Predicate C.Mem) ∧
      ∀ σ, Hcl σ → N↓[ℒₒᵣ] ⊧ σ → C.Model↓[ℒₒᵣ] ⊧ σ := by
  have : IsNonstandard N := ⟨⟨c, hc0⟩⟩
  have hQ : {e : ℕ | ∃ σ : ArithmeticSentence, (Hcl σ ∧ N↓[ℒₒᵣ] ⊧ σ) ∧ ⌜σ⌝ = e} ∈
      standardSystem N := by
    apply Set.mem_of_eq_of_mem _ <| setOf_mem_standardSystem (m := 0)
      (P := fun e ↦ (ℒₒᵣ).IsSemisentence ((0 : ℕ) : N) e ∧ S e ∧ e ∈ c) (by definability)
    ext e
    constructor
    · rintro ⟨σ, ⟨h₁, h₂⟩, rfl⟩
      simp [(hSq σ).mpr h₁, (hc σ h₁).mpr h₂]
    · rintro ⟨he, hSe, hec⟩
      obtain ⟨σ, rfl⟩ := he.sound_natCast
      rw [Sentence.coe_quote_eq_quote] at hSe hec
      have h₁ := (hSq σ).mp hSe
      use σ
      and_intros
      · exact h₁
      · exact (hc σ h₁).mp hec
      · rfl
  have hR' : 𝚺ᴬ_[1 + 1]-Relation fun (x e : N) ↦
      IsFormulaSet ℒₒᵣ x ∧ ¬Derivable 𝗣𝗔 x ∧ neg ℒₒᵣ e ∈ x := by
    have h₁ : 𝚷ᴬ₂-Predicate (Derivable 𝗣𝗔 : N → Prop) :=
      (Derivable.definable (T := 𝗣𝗔)).of_lt (by simp)
    have h₂ : 𝚺ᴬ₂-Predicate (IsFormula ℒₒᵣ : N → Prop) :=
      (by definability : 𝚺ᴬ₁-Predicate (IsFormula ℒₒᵣ : N → Prop)).of_lt (by simp)
    definability
  obtain ⟨x, hx⟩ := exists_forall_of_setOf_mem_standardSystem (q := id) (k := 0)
    (Q := fun σ ↦ Hcl σ ∧ N↓[ℒₒᵣ] ⊧ σ) hQ hR' <| by
    intro s hs
    use negationSet s.toList
    intro σ hσ
    have hl : ∀ τ ∈ s.toList, Hcl τ := by
      intro τ hτ
      exact (hs τ (Finset.mem_toList.mp hτ)).1
    and_intros
    · intro y hy
      obtain ⟨τ, -, rfl⟩ := mem_negationSet.mp hy
      exact Sentence.quote_isSemiformula₀ _
    · intro hd
      have h₀ := derivable_insert_negationDisjunction s.toList ∅ IsFormulaSet.empty <|
        hd.ofSetEq (by simp)
      have h₃ := models_standardProvability_iff_provable.mpr h₀.toProvable
      have h₄ := Semantics.Imp.models_imply.mp
        (Semantics.modelsSet_iff.mp hR ⟨_, hdisj _ hl, rfl⟩) h₃
      obtain ⟨τ, hτ, hn⟩ := (models_negationDisjunction_iff _).mp h₄
      exact hn (hs τ (Finset.mem_toList.mp hτ)).2
    · rw [show (⌜id σ⌝ : N) = ⌜σ⌝ from rfl, ← quote_neg_sentence]
      exact mem_negationSet.mpr ⟨σ, Finset.mem_toList.mpr hσ, rfl⟩
  obtain ⟨σ₀, h₀⟩ := hne
  obtain ⟨hx₁, hx₂, -⟩ := hx σ₀ h₀
  obtain ⟨C, hC₀, hC⟩ := exists_completion hx₁ hx₂
  use C, hC₀
  intro σ hσ hσ'
  apply (C.models_iff σ).mpr
  have h₁ : neg ℒₒᵣ (neg ℒₒᵣ (⌜σ⌝ : N)) ∈ C := hC _ (hx σ ⟨hσ, hσ'⟩).2.2
  rwa [IsUFormula.neg_neg (Sentence.quote_isSemiformula₀ σ).isUFormula] at h₁

private lemma exists_model_completion
    (hS : ∀ (N : Type u) [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∃ S : N → Prop, (𝚺ᴬ_[1]-Predicate S) ∧ ∀ σ : ArithmeticSentence, S ⌜σ⌝ ↔ Hcl σ)
    (hne : ∃ σ, Hcl σ ∧ M↓[ℒₒᵣ] ⊧ σ) (hR : M↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[Rcl] 𝗣𝗔)
    (hdisj : ∀ l, (∀ σ ∈ l, Hcl σ) → Rcl (negationDisjunction l)) :
    ∃ (N : Type u) (_ : ORingStructure N) (_ : N↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      (∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ ↔ N↓[ℒₒᵣ] ⊧ σ) ∧
        ∃ C : Completion 𝗣𝗔 N, (𝚺ᴬ₂-Predicate C.Mem) ∧
          ∀ σ, Hcl σ → N↓[ℒₒᵣ] ⊧ σ → C.Model↓[ℒₒᵣ] ⊧ σ := by
  obtain ⟨N, _, _, hMN, c, hc0, hc⟩ := exists_model_codedTheory M
  obtain ⟨S, hS₁, hS₂⟩ := hS N
  use N, inferInstance, inferInstance
  and_intros
  · exact hMN
  · apply exists_completion_of_coded (Rcl := Rcl) hS₁ hS₂
    · obtain ⟨σ, h₁, h₂⟩ := hne
      use σ
      exact ⟨h₁, (hMN σ).mp h₂⟩
    · exact hc0
    · intro σ _
      rw [Sentence.quote_eq_encode]
      exact hc σ
    · apply Semantics.modelsSet_iff.mpr
      rintro _ ⟨σ, hσ, rfl⟩
      exact (hMN _).mp (Semantics.modelsSet_iff.mp hR ⟨σ, hσ, rfl⟩)
    · exact hdisj

end disjunction

/-- A sentence is provable from `𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔` if and only if it is true in every model `M` of `𝗣𝗔`
having a `𝚺ᴬ₂`-definable completion `C` in which every sentence true in `M` holds.
- [KK00, Theorem 3.1] -/
theorem provable_union_localReflection_iff (φ : ArithmeticSentence) :
    𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔 ⊢ φ ↔
      ∀ (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (C : Completion 𝗣𝗔 M),
        (𝚺ᴬ₂-Predicate C.Mem) →
          (∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ → C.Model↓[ℒₒᵣ] ⊧ σ) → M↓[ℒₒᵣ] ⊧ φ := by
  constructor
  · intro h M _ _ C _ hC
    exact models_of_provable
      (models_union_localReflectionOn_of_completion (Rcl := fun _ ↦ True) (Hcl := fun _ ↦ True)
        (fun _ _ ↦ trivial) C fun σ _ ↦ hC σ) h
  · intro H
    apply Arithmetic.complete.{u}
    intro M _ hM
    by_contra hφ
    obtain ⟨_, hR⟩ := Semantics.ModelsSet.union_iff.mp hM
    have hS : ∀ (N : Type u) [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔],
        ∃ S : N → Prop, (𝚺ᴬ_[1]-Predicate S) ∧ ∀ σ : ArithmeticSentence, S ⌜σ⌝ ↔ True := by
      intro N _ _
      use fun _ ↦ True
      and_intros
      · definability
      · simp
    have hne : ∃ σ : ArithmeticSentence, True ∧ M↓[ℒₒᵣ] ⊧ σ := by
      use ⊤
      simp
    obtain ⟨N, _, _, hMN, C, hC₀, hC⟩ := exists_model_completion (M := M) (Rcl := fun _ ↦ True)
      (Hcl := fun _ ↦ True) hS hne hR (fun _ _ ↦ trivial)
    exact hφ <| (hMN φ).mpr <| H N C hC₀ fun σ h ↦ hC σ trivial h


/-- A sentence is provable from `𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] 𝗣𝗔` if and only if it is
true in every model `M` of `𝗣𝗔` having a `𝚺ᴬ₂`-definable completion `C` in which every prenex `𝚷 n`
sentence true in `M` holds.
- [KK00, Theorem 3.2] -/
theorem provable_union_localReflectionOn_iff {n : ℕ} [NeZero n] (φ : ArithmeticSentence) :
    𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] 𝗣𝗔 ⊢ φ ↔
      ∀ (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (C : Completion 𝗣𝗔 M),
        (𝚺ᴬ₂-Predicate C.Mem) →
          (∀ σ : ArithmeticSentence, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n σ →
            M↓[ℒₒᵣ] ⊧ σ → C.Model↓[ℒₒᵣ] ⊧ σ) → M↓[ℒₒᵣ] ⊧ φ := by
  have : 𝗕𝚺n ⪯ 𝗣𝗔 := BSigma_weakerThan_Peano
  constructor
  · intro h M _ _ C _ hC
    exact models_of_provable
      (models_union_localReflectionOn_of_completion (Rcl := ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n)
        (Hcl := ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n) (fun _ h ↦ h.neg) C hC) h
  · intro H
    apply Arithmetic.complete.{u}
    intro M _ hM
    by_contra hφ
    obtain ⟨_, hR⟩ := Semantics.ModelsSet.union_iff.mp hM
    have hR' : M↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n] 𝗣𝗔 := by
      apply Semantics.modelsSet_iff.mpr
      intro σ hσ
      exact models_of_provable (T := 𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] 𝗣𝗔)
        (Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, hR⟩)
        ((union_localReflectionOn_prenexHierarchy_equiv_hierarchy (k := n)).symm.le.pbl
          (Entailment.by_axm (Set.mem_union_right _ hσ)))
    have hne : ∃ σ : ArithmeticSentence, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n σ ∧ M↓[ℒₒᵣ] ⊧ σ := by
      use (Bounding.Prenex.verum : ℬ[<, ℒₒᵣ].Prenex 𝚷 n Empty 0).val
      and_intros
      · exact Bounding.Prenex.val_prenexHierarchy
      · exact (Bounding.Prenex.models_verum (M := M) ![]).mpr (by simp)
    have hdisj : ∀ l : List ArithmeticSentence, (∀ σ ∈ l, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n σ) →
        ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n (negationDisjunction l) := by
      intro l hl
      induction l with
      | nil => simp
      | cons σ l ih =>
        apply Bounding.Hierarchy.or_iff.mpr
        and_intros
        · exact (hl σ List.mem_cons_self).neg.hierarchy
        · exact ih fun τ hτ ↦ hl τ (List.mem_cons_of_mem _ hτ)
    obtain ⟨N, _, _, hMN, C, hC₀, hC⟩ := exists_model_completion (M := M)
      (Rcl := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) (Hcl := ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n)
      (fun N _ _ ↦ ⟨IsPrenexHierarchy 𝚷 n, (IsPrenexHierarchy.definable 𝚷 n).of_deltaOne,
        fun σ ↦ isPrenexHierarchy_quote_iff σ⟩) hne hR' hdisj
    exact hφ <| (hMN φ).mpr <| H N C hC₀ hC

end FFL.FirstOrder.Arithmetic
