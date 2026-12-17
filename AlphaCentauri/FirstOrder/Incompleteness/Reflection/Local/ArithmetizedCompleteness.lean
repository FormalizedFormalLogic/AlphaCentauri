module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.ArithmetizedCompleteness
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Henkin
public import AlphaCentauri.FirstOrder.Arithmetic.Model.CodedTheory
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Saturation
public import AlphaCentauri.FirstOrder.Incompleteness.Definability
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local

/-!
# Local reflection over `𝗣𝗔` and the arithmetized completeness theorem
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding
open FFL.Entailment ProvabilityAbstraction Bootstrapping

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {Rcl Hcl : ArithmeticSentence → Prop}

lemma models_union_localReflectionOn_of_completion (hneg : ∀ σ, Rcl σ → Hcl (∼σ))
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

variable {N : Type} [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The coded set of the negations of the sentences in `l`. -/
noncomputable def negationSet (l : List ArithmeticSentence) : N :=
  l.foldr (fun σ s ↦ insert (⌜∼σ⌝ : N) s) ∅

/-- The disjunction of the negations of the sentences in `l`. -/
abbrev negationDisjunction (l : List ArithmeticSentence) : ArithmeticSentence :=
  l.foldr (fun σ θ ↦ ∼σ ⋎ θ) ⊥

@[simp]
private lemma mem_negationSet {l : List ArithmeticSentence} {y : N} :
    y ∈ (negationSet l : N) ↔ ∃ σ ∈ l, y = ⌜∼σ⌝ := by
  induction l with
  | nil => simp [negationSet]
  | cons σ l ih =>
    simp only [negationSet, List.foldr_cons, mem_bitInsert_iff] at ih ⊢
    grind

private lemma isFormulaSet_negationSet (l : List ArithmeticSentence) :
    IsFormulaSet ℒₒᵣ (negationSet l : N) := by
  intro y hy
  obtain ⟨σ, -, rfl⟩ := mem_negationSet.mp hy
  exact Sentence.quote_isSemiformula₀ _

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

lemma exists_completion_of_coded {S : N → Prop} (hS : 𝚺ᴬ_[1]-Predicate S)
    (hSq : ∀ σ : ArithmeticSentence, S ⌜σ⌝ ↔ Hcl σ) (hne : ∃ σ, Hcl σ ∧ N↓[ℒₒᵣ] ⊧ σ)
    {c : N} (hc0 : ∀ m : ℕ, (m : N) < c)
    (hc : ∀ σ, Hcl σ → ((⌜σ⌝ : N) ∈ c ↔ N↓[ℒₒᵣ] ⊧ σ)) (hR : N↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[Rcl] 𝗣𝗔)
    (hdisj : ∀ l, (∀ σ ∈ l, Hcl σ) → Rcl (negationDisjunction l)) :
    ∃ C : Completion 𝗣𝗔 N, ∀ σ, Hcl σ → N↓[ℒₒᵣ] ⊧ σ → C.Model↓[ℒₒᵣ] ⊧ σ := by
  have : IsNonstandard N := ⟨⟨c, hc0⟩⟩
  have hQ : {e : ℕ | ∃ σ : ArithmeticSentence, (Hcl σ ∧ N↓[ℒₒᵣ] ⊧ σ) ∧ ⌜σ⌝ = e} ∈
      standardSystem N := by
    apply Set.mem_of_eq_of_mem _ <| setOf_mem_standardSystem (m := 0)
      (P := fun e ↦ (ℒₒᵣ).IsSemisentence ((0 : ℕ) : N) e ∧ S e ∧ e ∈ c) (by definability)
    ext e
    constructor
    · rintro ⟨σ, ⟨h₁, h₂⟩, rfl⟩
      simp [Sentence.coe_quote_eq_quote, (hSq σ).mpr h₁, (hc σ h₁).mpr h₂]
    · rintro ⟨he, hSe, hec⟩
      obtain ⟨σ, rfl⟩ := he.sound_natCast
      rw [Sentence.coe_quote_eq_quote] at hSe hec
      have h₁ := (hSq σ).mp hSe
      use σ
      exact ⟨⟨h₁, (hc σ h₁).mp hec⟩, rfl⟩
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
    have hl : ∀ τ ∈ s.toList, Hcl τ := fun τ hτ ↦ (hs τ (Finset.mem_toList.mp hτ)).1
    and_intros
    · exact isFormulaSet_negationSet _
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
  obtain ⟨C, hC⟩ := exists_completion hx₁ hx₂
  use C
  intro σ hσ hσ'
  apply (C.models_iff σ).mpr
  have h₁ : neg ℒₒᵣ (neg ℒₒᵣ (⌜σ⌝ : N)) ∈ C := hC _ (hx σ ⟨hσ, hσ'⟩).2.2
  rwa [IsUFormula.neg_neg (Sentence.quote_isSemiformula₀ σ).isUFormula] at h₁

end disjunction

end FFL.FirstOrder.Arithmetic
