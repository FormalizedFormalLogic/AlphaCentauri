module

public import AlphaCentauri.Bootstrapping.Interpretability.Interpretable
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.CraigTrick

/-!
# Tagged axiomatizations along a direct interpretation

The axioms of an interpreted theory, each tagged with a code of a proof of its translation.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace DirectInterpretation

variable {T U : ArithmeticTheory} [T.Δ₁] [𝗘𝗤 ℒₒᵣ ⪯ T] (π : T ⊳ U)

/-- The axioms of `U` padded with codes of `T`-proofs of their `π`-translations.
- [HP98, Lemma III.4.7] -/
def taggedTheory : ArithmeticTheory :=
  { φ | ∃ σ ∈ U, ∃ s : ℕ, Proof T s (⌜π.trln.translate σ⌝ : ℕ) ∧ φ = σ.padding s }

variable [U.Δ₁]

/-- `x` codes a sentence `p ^⋏ qqVerums s` where `p` is an axiom of `U` and `s` is a `T`-proof of
the translation of `p` along the table of `π`. -/
def IsTaggedAxiom (x : V) : Prop :=
  (∃ s p, x = p ^⋏ qqVerums s ∧ p ∈ U.Δ₁Class ∧
    Proof T s (Bootstrapping.translate ℒₒᵣ ℒₒᵣ (arithmeticTable π.trln) p)) ∧
    Language.IsSentence ℒₒᵣ x

/-- The formula defining `IsTaggedAxiom π`. -/
noncomputable def taggedAxiomDef : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. (∃ s < x, ∃ p < x, ∃ v < x, !qqVerumsGraph v s ∧ !qqAndDef x p v ∧
    !U.Δ₁ch.sigma p ∧ ∃ q, !(translateGraph ℒₒᵣ ℒₒᵣ) q ↑(arithmeticTable π.trln : ℕ) p ∧
    !(proof T).sigma s q) ∧ !(isSentence ℒₒᵣ).sigma x”)
  (.mkPi “x. (∃ s < x, ∃ p < x, ∃ v < x, (∀ v', !qqVerumsGraph v' s → v' = v) ∧
    !qqAndDef x p v ∧ !U.Δ₁ch.pi p ∧
    ∀ q, !(translateGraph ℒₒᵣ ℒₒᵣ) q ↑(arithmeticTable π.trln : ℕ) p → !(proof T).pi s q) ∧
    !(isSentence ℒₒᵣ).pi x”)

instance IsTaggedAxiom.defined : 𝚫ᴬ₁-Predicate[V] π.IsTaggedAxiom via π.taggedAxiomDef := .mk <| by
  have h {P : V → V → Prop} (x : V) : (∃ s < x, ∃ p < x, qqVerums s < x ∧ x = p ^⋏ qqVerums s ∧
      P s p) ↔ ∃ s p, x = p ^⋏ qqVerums s ∧ P s p := by
    constructor
    · rintro ⟨s, _, p, _, _, hx, hP⟩
      use s, p
    · rintro ⟨s, p, rfl, hP⟩
      use s
      and_intros
      · exact lt_of_le_of_lt (le_qqVerums s) (lt_K!_right _ _)
      · use p
        and_intros
        · exact lt_K!_left _ _
        · exact lt_K!_right _ _
        · rfl
        · exact hP
  constructor
  · intro v
    simp [taggedAxiomDef, numeral_eq_natCast, natCast_arithmeticTable]
  · intro v
    simp [taggedAxiomDef, IsTaggedAxiom, numeral_eq_natCast, natCast_arithmeticTable, h]

lemma isTaggedAxiom_quote_iff (φ : Proposition ℒₒᵣ) :
    π.IsTaggedAxiom (⌜φ⌝ : ℕ) ↔ ∃ σ ∈ π.taggedTheory, φ = σ := by
  have ht := isTableOf_arithmeticTable (V := ℕ) π.trln
  constructor
  · rintro ⟨⟨s, p, hφ, hp, hs⟩, -⟩
    obtain ⟨φ₁, φ₂, rfl, rfl, h₂⟩ := quote_eq_qqAnd_iff.mp hφ
    obtain ⟨σ, hσ, rfl⟩ := Δ₁Class.mem_iff_s.mp hp
    rw [← Sentence.quote_def, ht.translate_quote_sentence] at hs
    use σ.padding s
    and_intros
    · use σ
      and_intros
      · exact hσ
      · use s
    · rw [Semiformula.rew_padding]
      simp [Semiformula.padding, Semiformula.weight, quote_eq_qqVerums h₂.symm]
  · rintro ⟨_, ⟨σ, hσ, s, hs, rfl⟩, rfl⟩
    have h : (⌜(σ.padding s : Proposition ℒₒᵣ)⌝ : ℕ) = ⌜σ⌝ ^⋏ qqVerums s := by
      rw [← Sentence.quote_def, Sentence.quote_padding]
      simp
    constructor
    · use s, ⌜σ⌝
      rw [ht.translate_quote_sentence]
      exact ⟨h, Δ₁Class.mem_iff.mpr hσ, hs⟩
    · rw [← Sentence.quote_def]
      exact .quote _

noncomputable instance : π.taggedTheory.Δ₁ where
  ch := π.taggedAxiomDef
  mem_iff φ := (IsTaggedAxiom.defined π (V := ℕ)).iff.trans (π.isTaggedAxiom_quote_iff φ)
  isDelta1 :=
    Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
      fun _ _ _ ↦ (IsTaggedAxiom.defined π).proper

lemma mem_taggedTheory_Δ₁Class_iff {x : V} :
    x ∈ π.taggedTheory.Δ₁Class ↔ π.IsTaggedAxiom x := (IsTaggedAxiom.defined π).iff

instance : Theory.Δ₁.Sentential π.taggedTheory where
  isSentence h := ((mem_taggedTheory_Δ₁Class_iff π).mp h).2

open _root_.FFL.Entailment in
instance : π.taggedTheory ⪯ U := WeakerThan.ofAxm! <| by
  rintro _ ⟨σ, hσ, s, -, rfl⟩
  exact mdp (C_of_E_mpr (Entailment.padding_iff σ s)) (by_axm hσ)

open _root_.FFL.Entailment in
instance : U ⪯ π.taggedTheory := WeakerThan.ofAxm! <| by
  intro σ hσ
  obtain ⟨s, hs⟩ := internalize_provability (V := ℕ) (π.interpret_theory σ hσ)
  have h : σ.padding s ∈ π.taggedTheory := by
    use σ
    and_intros
    · exact hσ
    · use s
  exact mdp (C_of_E_mp (Entailment.padding_iff σ s)) (by_axm h)

instance : π.taggedTheory ≊ U := Entailment.Equiv.antisymm_iff.mpr ⟨inferInstance, inferInstance⟩

/-- In every model of $\mathsf{I}\Sigma_1$, `π` interprets the tagged axiomatization of `U` in `T`.
- [HP98, Lemma III.4.7] -/
theorem interpretable_taggedTheory : Interpretable V T π.taggedTheory := by
  have h := isTableOf_arithmeticTable (V := V) π.trln
  have hT := h.isTable Language.SymbolsStandard.oRing
  use arithmeticTable π.trln
  constructor
  · exact h.isTranslationTable Language.SymbolsStandard.oRing
  · intro x hx hf
    obtain ⟨⟨s, p, rfl, -, hs⟩, -⟩ := (mem_taggedTheory_Δ₁Class_iff π).mp hx
    have hp : IsFormula ℒₒᵣ p := (IsSemiformula.and.mp hf).1
    have hq := IsSemiformula.translate hT hp
    rw [translate_and hp.isUFormula (IsSemiformula.qqVerums (n := 0) s).isUFormula,
      translate_qqVerums]
    have h₁ : T.internalize V ⊢ (⟨_, hq⟩ : Bootstrapping.Formula V ℒₒᵣ) :=
      tprovable_iff_provable.mpr ⟨s, hs⟩
    have h₂ : T.internalize V ⊢ (verums s : Bootstrapping.Formula V ℒₒᵣ) :=
      tprovable_iff_provable.mpr (provable_qqVerums s)
    exact tprovable_iff_provable.mp (Entailment.K_intro h₁ h₂)

end DirectInterpretation

end FFL.FirstOrder
