module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import AlphaCentauri.FirstOrder.Arithmetic.R0.Representation
public import AlphaCentauri.FirstOrder.Incompleteness.Tarski
public import AlphaCentauri.ToMathlib.Computability.Primrec.List

/-!
# Theories numerating sets of sentences that depend on them

Extensions of `𝗥₀`, not necessarily r.e., and formulas which numerate in them their unprovable
sentences or binumerate their axioms.

- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic
open FFL.Entailment

namespace FFL.FirstOrder.Arithmetic

open Encodable ORingStructure

variable {U : ArithmeticTheory} [𝗥₀ ⪯ U]

/-- No formula numerates in `U` the set of the sentences which are not provable in `U`.
- [Lin97]
-/
theorem exists_not_provable_iff_unprovable (ξ : ArithmeticSemisentence 1) :
    ∃ σ : ArithmeticSentence, ¬(U ⊢ ξ/[⌜σ⌝] ↔ U ⊬ σ) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ArithmeticSentence, 𝗥₀ ⊢ σ 🡘 ξ/[⌜σ⌝] := ⟨_, R0.diagonal ξ 𝚺⟩
  replace hσ : U ⊢ σ 🡘 ξ/[⌜σ⌝] := WeakerThan.pbl hσ
  have h : U ⊢ σ ↔ U ⊢ ξ/[⌜σ⌝] := ⟨fun h ↦ by cl_prover [hσ, h], fun h ↦ by cl_prover [hσ, h]⟩
  exact ⟨σ, by tauto⟩

/-- The list coded by the first component of `y`. -/
private def codes (y : ℕ) : List ℕ := Denumerable.ofNat (List ℕ) y.unpair.1

private lemma primrec_codes : Primrec codes :=
  (Primrec.ofNat _).comp <| Primrec.fst.comp .unpair

private lemma lt_of_mem_codes {a y : ℕ} (h : a ∈ codes y) : a < y := calc
  a < encode (codes y) := encode_lt_encode_of_mem h
  _ = y.unpair.1 := Denumerable.encode_ofNat _
  _ ≤ y := y.unpair_left_le

/-- The sentences whose codes are in `l`. -/
private def ofCodes (l : List ℕ) : ArithmeticTheory := {σ | encode σ ∈ l}

omit [𝗥₀ ⪯ U] in
private lemma provable_iff_exists_ofCodes {σ : ArithmeticSentence} :
    U ⊢ σ ↔ ∃ l, (∀ a ∈ l, ∃ τ ∈ U, encode τ = a) ∧ ofCodes l ⊢ σ := by
  constructor
  · intro h
    obtain ⟨W, hW, hfin, h⟩ := Compact.finite_provable h
    replace hfin : W.Finite := (Set.adjunctiveSet_finite_iff W).mp hfin
    use hfin.toFinset.toList.map encode
    and_intros
    · simpa using fun τ hτ ↦ hW hτ
    · apply Axiomatized.weakening _ h
      intro τ hτ
      simpa [ofCodes] using hτ
  · rintro ⟨l, hl, h⟩
    apply Axiomatized.weakening _ h
    intro τ hτ
    obtain ⟨τ', hτ', h'⟩ := hl _ hτ
    exact encode_injective h' ▸ hτ'

private lemma exists_computablePred_ofCodes {f : ArithmeticSentence → ArithmeticSentence}
    (hf : Computable f) : ∃ R : ℕ → ℕ → Prop, ComputablePred (fun x : ℕ × ℕ ↦ R x.1 x.2) ∧
      ∀ (l : List ℕ) (σ : ArithmeticSentence),
        ofCodes l ⊢ f σ ↔ ∃ y, codes y = l ∧ R y (encode σ) := by
  have h₁ : REPred fun x : List ℕ × ArithmeticSentence ↦ x.2 ∈ ofCodes x.1 :=
    (PrimrecRel.list_mem.comp (Primrec.encode.comp .snd) .fst).computablePred.to_re
  have h₂ : REPred fun x : (List ℕ × ℕ) × ArithmeticSentence ↦
      encode x.2 = x.1.2 ∧ ofCodes x.1.1 ⊢ f x.2 :=
    (Primrec.eq.comp (Primrec.encode.comp .snd)
      (Primrec.snd.comp .fst)).computablePred.to_re.and <|
      (Theory.rePred_provable h₁).comp <| (Computable.fst.comp .fst).pair <| hf.comp .snd
  obtain ⟨R, hR, -, h⟩ := h₂.projection.exists_primrecRel
  use fun y x ↦ R (codes y, x) y.unpair.2
  constructor
  · exact (hR.comp ((primrec_codes.comp .fst).pair .snd)
      (Primrec.snd.comp <| .comp .unpair .fst)).computablePred
  · intro l σ
    have h₄ : ofCodes l ⊢ f σ ↔ ∃ n, R (l, encode σ) n := by simpa using h (l, encode σ)
    apply h₄.trans
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨encode (l, n), by simpa [codes] using hn⟩
    · rintro ⟨y, rfl, hy⟩
      exact ⟨_, hy⟩

private lemma exists_forall_mem_codes (b : U.Binumeration U) : ∃ α : ArithmeticSemisentence 1,
    ∀ (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* U] (y : ℕ),
      ((∀ a ∈ codes y, ∃ τ ∈ U, encode τ = a) → V ⊧/![numeral y] α) ∧
      (V ⊧/![numeral y] α → ofCodes (codes y) ⊆ U) := by
  obtain ⟨μ, -, hμ⟩ := R0.exists_sigma1_of_computablePred (R := fun a y ↦ a ∈ codes y) <|
    (PrimrecRel.list_mem.comp .fst <| primrec_codes.comp .snd).computablePred
  use “y. ∀ a < y, !μ a y → !b.formula a”
  intro V _ _ y
  have : V↓[ℒₒᵣ] ⊧* 𝗥₀ := ModelsTheory.of_provably_subtheory V 𝗥₀ U inferInstance
  have h₁ {τ : ArithmeticSentence} : V ⊧/![numeral (encode τ)] b.formula ↔ τ ∈ U := by
    by_cases h : τ ∈ U
    · simpa [h, gödelNumber'_eq_coe_encode, Matrix.constant_eq_singleton] using
        models_of_provable (M := V) inferInstance (b.provable τ h)
    · simpa [h, gödelNumber'_eq_coe_encode, Matrix.constant_eq_singleton] using
        models_of_provable (M := V) inferInstance (b.provable_neg τ h)
  suffices ((∀ a ∈ codes y, ∃ τ ∈ U, encode τ = a) →
        ∀ a < numeral y, V ⊧/![a, numeral y] μ → V ⊧/![a] b.formula) ∧
      ((∀ a < numeral y, V ⊧/![a, numeral y] μ → V ⊧/![a] b.formula) →
        ofCodes (codes y) ⊆ U) by simpa using this
  constructor
  · intro h a ha h₂
    obtain ⟨a, rfl⟩ := lt_numeral_iff.mp ha
    obtain ⟨τ, hτ, h₃⟩ := h a <| hμ.mp h₂
    exact h₃ ▸ h₁.mpr hτ
  · intro h τ hτ
    exact h₁.mp <| h _ (numeral_lt_numeral_iff.mpr <| lt_of_mem_codes hτ) <| hμ.mpr hτ

/-- If a formula binumerates the axioms of `U` in `U`, then the provable and the refutable sentences
are separated in `U` by a formula. -/
lemma exists_separation_of_binumeration (b : U.Binumeration U) :
    ∃ θ : ArithmeticSemisentence 1, ∀ σ : ArithmeticSentence,
      (U ⊢ σ → U ⊢ θ/[⌜σ⌝]) ∧ (U ⊢ ∼σ → U ⊢ ∼θ/[⌜σ⌝]) := by
  by_cases hU : Inconsistent U
  · exact ⟨⊤, fun _ ↦ ⟨fun _ ↦ hU _, fun _ ↦ hU _⟩⟩
  replace hU : Consistent U := not_inconsistent_iff_consistent.mp hU
  obtain ⟨R, hR, h₁⟩ := exists_computablePred_ofCodes .id
  obtain ⟨S, hS, h₂⟩ := exists_computablePred_ofCodes Sentence.computable_neg
  obtain ⟨ρ, -, hρ⟩ := R0.exists_sigma1_of_computablePred hR
  obtain ⟨ν, -, hν⟩ := R0.exists_sigma1_of_computablePred hS
  obtain ⟨α, hα⟩ := exists_forall_mem_codes b
  obtain ⟨θ, hθ⟩ : ∃ θ : ArithmeticSemisentence 1, ∀ {V : Type} [ORingStructure V]
      [V↓[ℒₒᵣ] ⊧* 𝗥₀] {x : V}, V ⊧/![x] θ ↔ ∃ y, IsRegular y ∧ V ⊧/![y] α ∧ V ⊧/![y, x] ρ ∧
        ∀ z < y, V ⊧/![z] α → ¬V ⊧/![z, x] ν :=
    ⟨“x. ∃ y, !isRegularDef y ∧ !α y ∧ !ρ y x ∧ ∀ z < y, !α z → ¬!ν z x”, by simp⟩
  use θ
  intro σ
  have h₃ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* U] [V↓[ℒₒᵣ] ⊧* 𝗥₀] {y : ℕ}
      (h : V ⊧/![numeral y] α) :
      (V ⊧/![numeral y, numeral (encode σ)] ρ → U ⊢ σ) ∧
      (V ⊧/![numeral y, numeral (encode σ)] ν → U ⊢ ∼σ) := by
    have h₄ := (hα V y).2 h
    exact ⟨fun h ↦ Axiomatized.weakening h₄ <| (h₁ _ σ).mpr ⟨y, rfl, hρ.mp h⟩,
      fun h ↦ Axiomatized.weakening h₄ <| (h₂ _ σ).mpr ⟨y, rfl, hν.mp h⟩⟩
  have h₄ : ¬(U ⊢ σ ∧ U ⊢ ∼σ) := by
    rintro ⟨h, h'⟩
    exact Consistent.not_bot (𝓢 := U) <| by cl_prover [h, h']
  have : 𝗘𝗤 ℒₒᵣ ⪯ U := WeakerThan.trans (𝓣 := 𝗥₀) inferInstance inferInstance
  constructor
  · intro h
    obtain ⟨_, hl, h₅⟩ := provable_iff_exists_ofCodes.mp h
    obtain ⟨y, rfl, hy⟩ := (h₁ _ σ).mp h₅
    apply complete.{0} U
    intro V _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗥₀ := ModelsTheory.of_provably_subtheory V 𝗥₀ U inferInstance
    suffices V ⊧/![numeral (encode σ)] θ by
      simpa [gödelNumber'_eq_coe_encode, Matrix.constant_eq_singleton] using this
    apply hθ.mpr
    use numeral y, isRegular_numeral y, (hα V y).1 hl, hρ.mpr hy
    intro z hz h₆ h₇
    obtain ⟨z, rfl⟩ := lt_numeral_iff.mp hz
    exact h₄ ⟨h, (h₃ h₆).2 h₇⟩
  · intro h
    obtain ⟨_, hl, h₅⟩ := provable_iff_exists_ofCodes.mp h
    obtain ⟨z, rfl, hz⟩ := (h₂ _ σ).mp h₅
    apply complete.{0} U
    intro V _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗥₀ := ModelsTheory.of_provably_subtheory V 𝗥₀ U inferInstance
    suffices ¬V ⊧/![numeral (encode σ)] θ by
      simpa [gödelNumber'_eq_coe_encode, Matrix.constant_eq_singleton] using this
    intro hσ
    obtain ⟨y, hy, h₆, h₇, h₈⟩ := hθ.mp hσ
    rcases exists_eq_numeral_or_numeral_le_of_isRegular hy z with ⟨y, -, rfl⟩ | rfl | h₉
    · exact (h₄ ⟨(h₃ h₆).1 h₇, h⟩).elim
    · exact (h₄ ⟨(h₃ h₆).1 h₇, h⟩).elim
    · exact h₈ _ h₉ ((hα V z).1 hl) (hν.mpr hz)

/-- If a formula binumerates the axioms of a consistent `U` in `U`, then `U` is incomplete.
- [Lin97]
-/
theorem incomplete_of_binumeration [Consistent U] (b : U.Binumeration U) : Incomplete U := by
  obtain ⟨θ, h⟩ := exists_separation_of_binumeration b
  let σ := R0.parameterizedFixedpoint (∼θ) 𝚺
  replace h := h σ
  have hσ : U ⊢ σ 🡘 ∼θ/[⌜σ⌝] := WeakerThan.pbl <| by simpa using R0.diagonal (∼θ) 𝚺
  apply incomplete_def.mpr ⟨σ, _, _⟩
  · intro h₁
    have h₂ := h.1 h₁
    exact Consistent.not_bot (𝓢 := U) <| by cl_prover [h₁, h₂, hσ]
  · intro h₁
    have h₂ := h.2 h₁
    exact Consistent.not_bot (𝓢 := U) <| by cl_prover [h₁, h₂, hσ]

end FFL.FirstOrder.Arithmetic
