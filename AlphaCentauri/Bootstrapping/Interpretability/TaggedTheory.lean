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

namespace Arithmetic.Bootstrapping

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₂.Encodable] [L₂.LORDefinable]

@[simp]
lemma translate_qqVerums [L₁.Eq] (tbl k : V) : translate L₁ L₂ tbl (qqVerums k) = qqVerums k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    rw [qqVerums_succ, translate_and (by simp) (IsSemiformula.qqVerums (n := 0) k).isUFormula, ih]
    simp

lemma provable_qqVerums {T : Theory L₁} [T.Δ₁] (k : V) : Provable T (qqVerums k) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    rw [← Semiformula.val_verums (L := L₁) (n := 0), ← tprovable_iff_provable]
    simp
  case succ k ih =>
    rw [← Semiformula.val_verums (L := L₁) (n := 0), ← tprovable_iff_provable] at ih ⊢
    simpa using Entailment.K_intro Entailment.verum ih

private lemma natCast_adjoin (a b : ℕ) : (((a ∷ b : ℕ)) : V) = (a : V) ∷ (b : V) := by
  simp [adjoin_def, nat_cast_pair]

private lemma natCast_matrixToVec {k : ℕ} (v : Fin k → ℕ) :
    ((matrixToVec v : ℕ) : V) = matrixToVec fun i ↦ (v i : V) := by
  induction k with
  | zero => simp
  | succ k ih => simp [natCast_adjoin, ih, Matrix.vecHead, Matrix.vecTail, Function.comp_def]

lemma natCast_arithmeticTable {T : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T]
    (π : DirectTranslation T ℒₒᵣ) : ((arithmeticTable π : ℕ) : V) = arithmeticTable π := by
  have e₁ : (fun i ↦ ((arithmeticRelationTable π i : ℕ) : V)) = arithmeticRelationTable π := by
    funext i
    unfold arithmeticRelationTable
    split <;> simp [Sentence.coe_quote_eq_quote]
  have e₂ : (fun i ↦ ((arithmeticFunctionTable π i : ℕ) : V)) = arithmeticFunctionTable π := by
    funext i
    unfold arithmeticFunctionTable
    split <;> simp [Sentence.coe_quote_eq_quote]
  rw [arithmeticTable, arithmeticTable, natCast_adjoin, natCast_adjoin, natCast_adjoin,
    natCast_matrixToVec, natCast_matrixToVec, e₁, e₂, Sentence.coe_quote_eq_quote, Nat.cast_zero]

end Arithmetic.Bootstrapping

namespace DirectInterpretation

variable {T U : ArithmeticTheory} [T.Δ₁] [𝗘𝗤 ℒₒᵣ ⪯ T] (κ : T ⊳ U)

/-- The axioms of `U` padded with codes of `T`-proofs of their `κ`-translations.
- [HP98, Lemma III.4.7] -/
def taggedTheory : ArithmeticTheory :=
  { φ | ∃ σ ∈ U, ∃ s : ℕ, Proof T s (⌜κ.trln.translate σ⌝ : ℕ) ∧ φ = σ.padding s }

variable [U.Δ₁]

/-- `x` codes a sentence `p ^⋏ qqVerums s` where `p` is an axiom of `U` and `s` is a `T`-proof of
the translation of `p` along the table of `κ`. -/
def IsTaggedAxiom (x : V) : Prop :=
  (∃ s p, x = p ^⋏ qqVerums s ∧ p ∈ U.Δ₁Class ∧
    Proof T s (Bootstrapping.translate ℒₒᵣ ℒₒᵣ (arithmeticTable κ.trln) p)) ∧
    Language.IsSentence ℒₒᵣ x

/-- The formula defining `IsTaggedAxiom κ`. -/
noncomputable def taggedAxiomDef : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. (∃ s < x, ∃ p < x, ∃ v < x, !qqVerumsGraph v s ∧ !qqAndDef x p v ∧
    !U.Δ₁ch.sigma p ∧ ∃ q, !(translateGraph ℒₒᵣ ℒₒᵣ) q ↑(arithmeticTable κ.trln : ℕ) p ∧
    !(proof T).sigma s q) ∧ !(isSentence ℒₒᵣ).sigma x”)
  (.mkPi “x. (∃ s < x, ∃ p < x, ∃ v < x, (∀ v', !qqVerumsGraph v' s → v' = v) ∧
    !qqAndDef x p v ∧ !U.Δ₁ch.pi p ∧
    ∀ q, !(translateGraph ℒₒᵣ ℒₒᵣ) q ↑(arithmeticTable κ.trln : ℕ) p → !(proof T).pi s q) ∧
    !(isSentence ℒₒᵣ).pi x”)

instance IsTaggedAxiom.defined : 𝚫ᴬ₁-Predicate[V] κ.IsTaggedAxiom via κ.taggedAxiomDef := .mk <| by
  have h {P : V → V → Prop} (x : V) : (∃ s < x, ∃ p < x, qqVerums s < x ∧ x = p ^⋏ qqVerums s ∧
      P s p) ↔ ∃ s p, x = p ^⋏ qqVerums s ∧ P s p := by
    constructor
    · rintro ⟨s, _, p, _, _, hx, hP⟩
      exact ⟨s, p, hx, hP⟩
    · rintro ⟨s, p, rfl, hP⟩
      exact ⟨s, lt_of_le_of_lt (le_qqVerums s) (lt_K!_right _ _), p, lt_K!_left _ _,
        lt_K!_right _ _, rfl, hP⟩
  constructor
  · intro v
    simp [taggedAxiomDef, numeral_eq_natCast, natCast_arithmeticTable]
  · intro v
    simp [taggedAxiomDef, IsTaggedAxiom, numeral_eq_natCast, natCast_arithmeticTable, h]

lemma isTaggedAxiom_quote_iff (φ : Proposition ℒₒᵣ) :
    κ.IsTaggedAxiom (⌜φ⌝ : ℕ) ↔ ∃ σ ∈ κ.taggedTheory, φ = σ := by
  have ht := isTableOf_arithmeticTable (V := ℕ) κ.trln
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

noncomputable instance : κ.taggedTheory.Δ₁ where
  ch := κ.taggedAxiomDef
  mem_iff φ := (IsTaggedAxiom.defined κ (V := ℕ)).iff.trans (κ.isTaggedAxiom_quote_iff φ)
  isDelta1 :=
    Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
      fun _ _ _ ↦ (IsTaggedAxiom.defined κ).proper

lemma mem_taggedTheory_Δ₁Class_iff {x : V} :
    x ∈ κ.taggedTheory.Δ₁Class ↔ κ.IsTaggedAxiom x := (IsTaggedAxiom.defined κ).iff

instance : Theory.Δ₁.Sentential κ.taggedTheory where
  isSentence h := ((mem_taggedTheory_Δ₁Class_iff κ).mp h).2

open _root_.FFL.Entailment in
instance : κ.taggedTheory ⪯ U := WeakerThan.ofAxm! <| by
  rintro _ ⟨σ, hσ, s, -, rfl⟩
  exact mdp (C_of_E_mpr (Entailment.padding_iff σ s)) (by_axm hσ)

open _root_.FFL.Entailment in
instance : U ⪯ κ.taggedTheory := WeakerThan.ofAxm! <| by
  intro σ hσ
  obtain ⟨s, hs⟩ := internalize_provability (V := ℕ) (κ.interpret_theory σ hσ)
  have h : σ.padding s ∈ κ.taggedTheory := ⟨σ, hσ, s, hs, rfl⟩
  exact mdp (C_of_E_mp (Entailment.padding_iff σ s)) (by_axm h)

instance : κ.taggedTheory ≊ U := Entailment.Equiv.antisymm_iff.mpr ⟨inferInstance, inferInstance⟩

/-- In every model of $\mathsf{I}\Sigma_1$, `κ` interprets the tagged axiomatization of `U` in `T`.
- [HP98, Lemma III.4.7] -/
theorem interpretable_taggedTheory : Interpretable V T κ.taggedTheory := by
  have h := isTableOf_arithmeticTable (V := V) κ.trln
  have hT := h.isTable Language.SymbolsStandard.oRing
  use arithmeticTable κ.trln
  constructor
  · exact h.isTranslationTable Language.SymbolsStandard.oRing
  · intro x hx hf
    obtain ⟨⟨s, p, rfl, -, hs⟩, -⟩ := (mem_taggedTheory_Δ₁Class_iff κ).mp hx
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
