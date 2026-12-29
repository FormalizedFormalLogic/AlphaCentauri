module

public import AlphaCentauri.FirstOrder.Arithmetic.Induction.Equiv
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local.Disjunction

/-!
# Independence of local reflection for `𝚺ᴬ_[n]` and for `𝚷ᴬ_[n]` sentences

The classes are those of the broad `Hierarchy`. Collection serves to bring their sentences to prenex
form.
-/

@[expose] public section

open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1]

/-! ### Fixed points -/

variable (T) in
/-- `Γ` formulas saying that some `γ(k)` fails for a `k` up to any proof of `p`. -/
private noncomputable def truncation (γ : ArithmeticSemisentence 1) :
    Polarity → ArithmeticSemisentence 1
  | 𝚷 => “p. ∀ b, !(proof T).sigma b p → ∃ k <⁺ b, ¬!γ k”
  | 𝚺 => “p. !(provable T) p → ∃ k, ¬!γ k ∧ ∀ b < k, ¬!(proof T).pi b p”

private instance truncation_defined {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {γ : ArithmeticSemisentence 1} {Γ : Polarity} :
    ℒₒᵣ-predicate[V] (fun p ↦ ∀ b, Proof T b p → ∃ k ≤ b, ¬V ⊧/![k] γ) via truncation T γ Γ := by
  constructor
  intro v
  cases Γ with
  | pi => simp [truncation, Bounding.HierarchySymbol.Semiformula.val_sigma]
  | sigma =>
    suffices (Provable T (v 0) → ∃ k, ¬V ⊧/![k] γ ∧ ∀ b < k, ¬Proof T b (v 0)) ↔
        ∀ b, Proof T b (v 0) → ∃ k ≤ b, ¬V ⊧/![k] γ by simpa [truncation]
    constructor
    · intro h b hb
      grind [h ⟨b, hb⟩]
    · intro h hp
      obtain ⟨b, hb, hb'⟩ := ProvabilityComparison.iff_le_refl_provable.mpr hp
      grind [h b hb]

private lemma hierarchy_truncation {γ : ArithmeticSemisentence 1} {Γ : Polarity} {n : ℕ}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 2) γ) :
    ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) (truncation T γ Γ) := by
  cases Γ <;> simp_all [truncation]

section fixedpoint

variable {U : ArithmeticTheory} {γ : ArithmeticSemisentence 1}

variable (T γ) in
/-- A sentence saying that some `γ(k)` fails for a `k` up to any of its own proofs. -/
private noncomputable def reflectionFixedpoint : ArithmeticSentence :=
  fixedpoint (truncation T γ 𝚷)

private lemma models_reflectionFixedpoint_iff (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    V↓[ℒₒᵣ] ⊧ reflectionFixedpoint T γ ↔
      ∀ b : V, Proof T b ⌜reflectionFixedpoint T γ⌝ → ∃ k ≤ b, ¬V ⊧/![k] γ := by
  have h := models_of_provable (M := V) inferInstance
    (diagonal (T := 𝗜𝚺₁) (truncation T γ 𝚷))
  simpa [reflectionFixedpoint, models_iff] using h

variable [𝗜𝚺₁ ⪯ T]

private lemma provable_reflectionFixedpoint_iff_truncation (Γ : Polarity) :
    T ⊢ reflectionFixedpoint T γ 🡘 (truncation T γ Γ)/[⌜reflectionFixedpoint T γ⌝] := by
  apply WeakerThan.pbl (𝓢 := 𝗜𝚺₁)
  apply Arithmetic.complete.{0}
  intro V _ _
  simpa [models_iff] using models_reflectionFixedpoint_iff (T := T) (γ := γ) V

private lemma exists_iff_reflectionFixedpoint {n : ℕ} {Γ : Polarity}
    (hγ : ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 2) γ) :
    ∃ ρ, ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) ρ ∧ T ⊢ reflectionFixedpoint T γ 🡘 ρ :=
  ⟨_, by simpa using hierarchy_truncation hγ, provable_reflectionFixedpoint_iff_truncation Γ⟩

private lemma exists_or_iff_reflectionFixedpoint_and {n : ℕ} {γ₁ γ₂ : ArithmeticSemisentence 1}
    (h₁ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) γ₁) (h₂ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2) γ₂) :
    ∃ σ π, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) σ ∧ ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2) π ∧
      T ⊢ reflectionFixedpoint T (γ₁ ⋏ γ₂) 🡘 σ ⋎ π := by
  set δ := reflectionFixedpoint T (γ₁ ⋏ γ₂)
  use (truncation T γ₂ 𝚺)/[⌜δ⌝], (truncation T γ₁ 𝚷)/[⌜δ⌝]
  and_intros
  · simpa using hierarchy_truncation (Γ := 𝚺) h₂
  · simpa using hierarchy_truncation (Γ := 𝚷) h₁
  · apply WeakerThan.pbl (𝓢 := 𝗜𝚺₁)
    apply Arithmetic.complete.{0}
    intro V _ _
    suffices (∀ b : V, Proof T b ⌜δ⌝ → ∃ k ≤ b, ¬V ⊧/![k] (γ₁ ⋏ γ₂)) ↔
        (∀ b : V, Proof T b ⌜δ⌝ → ∃ k ≤ b, ¬V ⊧/![k] γ₂) ∨
          ∀ b : V, Proof T b ⌜δ⌝ → ∃ k ≤ b, ¬V ⊧/![k] γ₁ by
      simpa [models_iff] using (models_reflectionFixedpoint_iff V).trans this
    suffices (∀ b : V, Proof T b ⌜δ⌝ → ∃ k ≤ b, ¬V ⊧/![k] γ₁ ∨ ¬V ⊧/![k] γ₂) ↔
        (∀ b : V, Proof T b ⌜δ⌝ → ∃ k ≤ b, ¬V ⊧/![k] γ₂) ∨
          ∀ b : V, Proof T b ⌜δ⌝ → ∃ k ≤ b, ¬V ⊧/![k] γ₁ by simpa [imp_iff_not_or]
    grind [le_total]

section

variable (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [V↓[ℒₒᵣ] ⊧* T],
  V↓[ℒₒᵣ] ⊧* U ↔ ∀ k : ℕ, V ⊧/![(k : V)] γ)

include h

private lemma unprovable_reflectionFixedpoint (hC : Consistent (T ∪ U)) :
    T ⊬ reflectionFixedpoint T γ := by
  rintro ⟨d⟩
  apply hC.not_bot
  have : 𝗜𝚺₁ ⪯ T ∪ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans <| .ofSubset Set.subset_union_left
  have : 𝗘𝗤 ℒₒᵣ ⪯ T ∪ U := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans inferInstance
  apply Arithmetic.complete.{0}
  intro V _ hV
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory hV
  obtain ⟨hT, hU⟩ := Semantics.ModelsSet.union_iff.mp hV
  obtain ⟨k, hk, hγ⟩ := (models_reflectionFixedpoint_iff V).mp (models_of_provable hT ⟨d⟩)
    (⌜d⌝ : ℕ) (by simp [coe_quote_proof_eq])
  obtain ⟨k, rfl⟩ := eq_nat_of_le_nat hk
  exact absurd ((h V).mp hU k) hγ

private lemma union_weakerThan_insert_neg_reflectionFixedpoint
    (hT : T ⊬ reflectionFixedpoint T γ) : T ∪ U ⪯ insert (∼reflectionFixedpoint T γ) T := by
  have hle : T ⪯ insert (∼reflectionFixedpoint T γ) T := .ofSubset (Set.subset_insert _ _)
  have : 𝗜𝚺₁ ⪯ insert (∼reflectionFixedpoint T γ) T := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hle
  have : 𝗘𝗤 ℒₒᵣ ⪯ insert (∼reflectionFixedpoint T γ) T :=
    (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans inferInstance
  apply Arithmetic.weakerThan_of_models.{0}
  intro V _ hV
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory hV
  obtain ⟨hδ, hT'⟩ := Semantics.ModelsSet.insert_iff.mp hV
  obtain ⟨b, hb, hγ⟩ : ∃ b : V, Proof T b ⌜reflectionFixedpoint T γ⌝ ∧ ∀ k ≤ b, V ⊧/![k] γ := by
    simpa using (models_reflectionFixedpoint_iff V).not.mp (Semantics.Not.models_not.mp hδ)
  apply Semantics.ModelsSet.union_iff.mpr ⟨hT', (h V).mpr _⟩
  intro k
  apply hγ
  by_contra! hlt
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hlt
  exact hT (provable_of_standard_proof hb)

/-- If the instances of `γ` axiomatize `U` over `T`, then `T ∪ U` does not prove local reflection
for a sentence equivalent to the fixed point of `γ`, unless it is inconsistent. -/
private lemma unprovable_refl_of_iff_reflectionFixedpoint (hC : Consistent (T ∪ U))
    {σ : ArithmeticSentence} (hσ : T ⊢ reflectionFixedpoint T γ 🡘 σ) :
    T ∪ U ⊬ T.standardProvability.refl σ := by
  have hT := unprovable_reflectionFixedpoint h hC
  intro h₁
  have h₂ : T ⊢ ∼reflectionFixedpoint T γ 🡒 T.standardProvability.refl σ :=
    deduction_iff.mp <| (union_weakerThan_insert_neg_reflectionFixedpoint h hT).pbl h₁
  exact hT <| ProvabilityAbstraction.löb_theorem (𝔅 := T.standardProvability) <| by
    cl_prover [h₂, K_right (provable_refl_iff_refl hσ hσ)]

end

end fixedpoint

section truth

variable (T) (n : ℕ) (Γ : Polarity)

/-- Local reflection of `T` for the prenex `Γ` sentence of level `n + 1` with code `y`. -/
private noncomputable def reflFormula : ArithmeticSemisentence 1 :=
  “y. !(isSentence ℒₒᵣ).sigma y ∧ !(isPrenexHierarchy Γ (n + 1)).sigma y ∧ !(provable T) y →
    !(partialTrue Γ n).val y”

/-- Local reflection of `T` for the disjunction with code `y` of a prenex `𝚺` and a prenex `𝚷`
sentence of level `n + 1`. -/
private noncomputable def reflOrFormula : ArithmeticSemisentence 1 :=
  “y. ∀ a < y, ∀ b < y, !(isSentence ℒₒᵣ).sigma a ∧ !(isSentence ℒₒᵣ).sigma b ∧
    !(isPrenexHierarchy 𝚺 (n + 1)).sigma a ∧ !(isPrenexHierarchy 𝚷 (n + 1)).sigma b ∧
    !qqOrDef y a b ∧ !(provable T) y → !(partialTrue 𝚺 n).val a ∨ !(partialTrue 𝚷 n).val b”

variable {T n Γ}

private lemma hierarchy_reflFormula : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) (reflFormula T (n + 1) Γ) := by
  simp [reflFormula]

private lemma hierarchy_reflOrFormula : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) (reflOrFormula T n) := by
  simp [reflOrFormula, (partialTrue 𝚺 n).sigma_prop.strict_mono Γ,
    (partialTrue 𝚷 n).pi_prop.strict_mono Γ]

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma exists_eq_quote_of_isPrenexHierarchy_of_le_natCast {k : ℕ} {y : V} (hy : y ≤ k)
    (hs : (ℒₒᵣ).IsSentence y) (hp : IsPrenexHierarchy Γ (n + 1) y) :
    ∃ σ : ArithmeticSentence, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (n + 1) σ ∧ y = ⌜σ⌝ := by
  obtain ⟨i, rfl⟩ := eq_nat_of_le_nat hy
  obtain ⟨σ, rfl⟩ := Language.IsSemisentence.sound_natCast (n := 0) (by simpa using hs)
  rw [Sentence.coe_quote_eq_quote] at hp ⊢
  exact ⟨σ, (isPrenexHierarchy_quote_iff σ).mp hp, rfl⟩

private lemma partialTrue_quote_iff_models {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (n + 1) σ) :
    PartialTrue Γ (n + 1) (⌜σ⌝ : V) ↔ V↓[ℒₒᵣ] ⊧ σ := by
  obtain ⟨φ, rfl⟩ := hσ
  exact partialTrue_quote_iff φ

end

private lemma exists_prenexHierarchy_iff {T : ArithmeticTheory} [𝗕𝚺(n + 1) ⪯ T]
    {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1) σ) :
    ∃ σ', ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (n + 1) σ' ∧ T ⊢ σ 🡘 σ' := by
  simpa using exists_prenexHierarchy_of_hierarchy T hσ

section

variable [𝗜𝚺₁ ⪯ T] {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [V↓[ℒₒᵣ] ⊧* T]

/-- If the sentences of `C` are up to equivalence in `T` those of `C'`, then a model of `T`
satisfies local reflection for `C` iff every sentence of `C'` which it takes for provable is true in
it. -/
private lemma models_localReflectionOn_iff {C C' : ArithmeticSentence → Prop}
    (h₁ : ∀ σ, C' σ → C σ) (h₂ : ∀ σ, C σ → ∃ σ', C' σ' ∧ T ⊢ σ 🡘 σ') :
    V↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[C] T ↔ ∀ σ, C' σ → Provable T (⌜σ⌝ : V) → V↓[ℒₒᵣ] ⊧ σ := by
  constructor
  · intro h σ hσ
    simpa [models_iff, standardProvability_def] using h.models_set ⟨σ, h₁ σ hσ, rfl⟩
  · intro h
    apply Semantics.modelsSet_iff.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨σ', hσ', e⟩ := h₂ σ hσ
    apply Semantics.Imp.models_imply.mp <| models_of_provable ‹_› <|
      K_right <| provable_refl_iff_refl e e
    simpa [models_iff, standardProvability_def] using h σ' hσ'

variable [𝗕𝚺(n + 1) ⪯ T]

private lemma models_localReflectionOn_hierarchy_iff :
    V↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1)] T ↔
      ∀ k : ℕ, V ⊧/![(k : V)] (reflFormula T n Γ) := by
  suffices V↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1)] T ↔ ∀ k : ℕ,
      (ℒₒᵣ).IsSentence (k : V) → IsPrenexHierarchy Γ (n + 1) (k : V) → Provable T (k : V) →
        PartialTrue Γ (n + 1) (k : V) by
    cases Γ <;> simpa [reflFormula, Bounding.HierarchySymbol.Semiformula.val_sigma,
      (PartialTrue.sigma_defined (V := V) n).df, (PartialTrue.pi_defined (V := V) n).df]
  rw [models_localReflectionOn_iff (fun _ h ↦ h.hierarchy) fun _ ↦ exists_prenexHierarchy_iff]
  constructor
  · intro h k hk hk' hT
    obtain ⟨σ, hσ, e⟩ := exists_eq_quote_of_isPrenexHierarchy_of_le_natCast le_rfl hk hk'
    simp_all [partialTrue_quote_iff_models hσ]
  · intro h σ hσ
    simpa [Sentence.coe_quote_eq_quote, isPrenexHierarchy_quote_iff, hσ,
      partialTrue_quote_iff_models hσ] using h ⌜σ⌝

private lemma models_localReflectionOn_isDisjSigmaPi_iff :
    V↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T ↔ ∀ k : ℕ, V ⊧/![(k : V)] (reflOrFormula T n) := by
  suffices V↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T ↔ ∀ k : ℕ, ∀ a < (k : V), ∀ b < (k : V),
      (ℒₒᵣ).IsSentence a → (ℒₒᵣ).IsSentence b → IsPrenexHierarchy 𝚺 (n + 1) a →
        IsPrenexHierarchy 𝚷 (n + 1) b → (k : V) = a ^⋎ b → Provable T (k : V) →
          PartialTrue 𝚺 (n + 1) a ∨ PartialTrue 𝚷 (n + 1) b by
    simpa [reflOrFormula, Bounding.HierarchySymbol.Semiformula.val_sigma,
      (PartialTrue.sigma_defined (V := V) n).df, (PartialTrue.pi_defined (V := V) n).df]
  apply (models_localReflectionOn_iff (C' := IsDisj (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (n + 1))
    (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1))) _ _).trans
  · have e (σ π : ArithmeticSentence) : ((⌜σ ⋎ π⌝ : ℕ) : V) = ⌜σ⌝ ^⋎ ⌜π⌝ := by
      rw [Sentence.coe_quote_eq_quote]
      simp [Sentence.quote_eq]
    constructor
    · intro h k a ha b hb hsa hsb hpa hpb hk hT
      obtain ⟨σ, hσ, rfl⟩ := exists_eq_quote_of_isPrenexHierarchy_of_le_natCast ha.le hsa hpa
      obtain ⟨π, hπ, rfl⟩ := exists_eq_quote_of_isPrenexHierarchy_of_le_natCast hb.le hsb hpb
      rw [partialTrue_quote_iff_models hσ, partialTrue_quote_iff_models hπ]
      simpa using h _ (.or hσ hπ) (by rwa [← Sentence.coe_quote_eq_quote, e, ← hk])
    · rintro h _ ⟨σ, π, hσ, hπ, rfl⟩ hT
      rw [← Sentence.coe_quote_eq_quote] at hT
      have h₁ := h ⌜σ ⋎ π⌝ ⌜σ⌝ (e σ π ▸ by simp) ⌜π⌝ (e σ π ▸ by simp) (.quote σ) (.quote π)
        ((isPrenexHierarchy_quote_iff σ).mpr hσ) ((isPrenexHierarchy_quote_iff π).mpr hπ)
        (e σ π) hT
      simpa [partialTrue_quote_iff_models, hσ, hπ] using h₁
  · rintro _ ⟨σ, π, hσ, hπ, rfl⟩
    exact .or hσ.hierarchy hπ.hierarchy
  · rintro _ ⟨σ, π, hσ, hπ, rfl⟩
    obtain ⟨σ', hσ', e₁⟩ := exists_prenexHierarchy_iff (T := T) hσ
    obtain ⟨π', hπ', e₂⟩ := exists_prenexHierarchy_iff (T := T) hπ
    exact ⟨_, .or hσ' hπ', by cl_prover [e₁, e₂]⟩

end

end truth

variable {n : ℕ}

/-- If `T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ n] T` is consistent for some `2 ≤ n`, then it does not prove
local reflection for the sentences of the dual class. For `Γ = 𝚷` this is up to prenex form
`not_provable_localReflectionOn_Sigma_of_Pi`. -/
theorem not_provable_localReflectionOn_alt {Γ : Polarity} [𝗕𝚺(n + 2) ⪯ T]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T)) :
    ¬T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T ⊢*
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 2)] T := by
  have : 𝗜𝚺₁ ⪯ T := (ISigma1_weakerThan_BSigma_add_two n).trans inferInstance
  obtain ⟨σ, hσ, e⟩ := exists_iff_reflectionFixedpoint (T := T) (Γ := Γ.alt) (n := n)
    (γ := reflFormula T (n + 1) Γ) (by simpa using hierarchy_reflFormula)
  exact fun h ↦ unprovable_refl_of_iff_reflectionFixedpoint
    (fun _ _ _ _ ↦ models_localReflectionOn_hierarchy_iff) hC e (h ⟨σ, hσ, rfl⟩)

/-- If `T` with local reflection for `𝚺ᴬ_[n]` and for `𝚷ᴬ_[n]` sentences is consistent for some
`2 ≤ n`, then it does not prove local reflection for the disjunctions of such sentences. -/
theorem not_provable_localReflectionOn_isDisjSigmaPi [𝗕𝚺(n + 2) ⪯ T]
    (hC : Consistent (T ∪ (𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ∪
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T))) :
    ¬T ∪ (𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T) ⊢*
      𝗥𝗳𝗻[IsDisjSigmaPi (n + 2)] T := by
  have : 𝗜𝚺₁ ⪯ T := (ISigma1_weakerThan_BSigma_add_two n).trans inferInstance
  obtain ⟨σ, π, hσ, hπ, e⟩ := exists_or_iff_reflectionFixedpoint_and (T := T) (n := n)
    (hierarchy_reflFormula (T := T) (Γ := 𝚺)) (hierarchy_reflFormula (T := T) (Γ := 𝚷))
  intro h
  apply unprovable_refl_of_iff_reflectionFixedpoint _ hC e (h ⟨_, .or hσ hπ, rfl⟩)
  intro V _ _ _
  simp [Semantics.ModelsSet.union_iff, models_localReflectionOn_hierarchy_iff, forall_and]

variable [𝗜𝚺₁ ⪯ T]

/-- If `T` with local reflection for the disjunctions of a `𝚺ᴬ_[n]` and a `𝚷ᴬ_[n]` sentence is
consistent for some `1 ≤ n`, then it does not prove local reflection for some `𝚺ᴬ_[n + 1]` sentence
that is equivalent in `T` to a `𝚷ᴬ_[n + 1]` sentence. -/
theorem exists_unprovable_refl_of_isDisjSigmaPi [𝗕𝚺(n + 1) ⪯ T]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T)) :
    ∃ σ π, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) σ ∧ ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2) π ∧ T ⊢ σ 🡘 π ∧
      T ∪ 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T ⊬ T.standardProvability.refl σ := by
  obtain ⟨σ, hσ, h₁⟩ := exists_iff_reflectionFixedpoint (T := T) (Γ := 𝚺)
    (hierarchy_reflOrFormula (T := T) (n := n))
  obtain ⟨π, hπ, h₂⟩ := exists_iff_reflectionFixedpoint (T := T) (Γ := 𝚷)
    (hierarchy_reflOrFormula (T := T) (n := n))
  exact ⟨σ, π, hσ, hπ, by cl_prover [h₁, h₂], unprovable_refl_of_iff_reflectionFixedpoint
    (fun _ _ _ _ ↦ models_localReflectionOn_isDisjSigmaPi_iff) hC h₁⟩

/-- If `T` with local reflection for the disjunctions of a `𝚺ᴬ_[n]` and a `𝚷ᴬ_[n]` sentence is
consistent for some `1 ≤ n`, then it does not prove the disjunctions of local reflection for a
`𝚺ᴬ_[n + 1]` sentence and for a `𝚷ᴬ_[n + 1]` sentence. -/
theorem not_provable_disjLocalReflectionOn_of_isDisjSigmaPi [𝗕𝚺(n + 1) ⪯ T]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T)) :
    ¬T ∪ 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T ⊢*
      T.disjLocalReflectionOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)) := by
  obtain ⟨σ, π, hσ, hπ, e, h⟩ := exists_unprovable_refl_of_isDisjSigmaPi hC
  intro h₁
  replace h₁ := h₁ ⟨σ, π, hσ, hπ, rfl⟩
  have h₂ : T ∪ 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T ⊢ _ := WeakerThan.pbl <| provable_refl_iff_refl e e
  exact h (by cl_prover [h₁, h₂])

end FFL.FirstOrder.Arithmetic
