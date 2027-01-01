module

public import AlphaCentauri.FirstOrder.Arithmetic.R0.Representation
public import AlphaCentauri.ToMathlib.Computability.Halting
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy
public import Foundation.FirstOrder.Incompleteness.Halting
public import Foundation.Meta.ClProver

/-!
# Binumerations of recursive sets in r.e. theories

- [HP98]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping FFL.Entailment

variable {T : ArithmeticTheory} {p : ℕ → Prop}

private lemma provable_iff_numeral {φ ψ : ArithmeticSemisentence 1}
    (h : T ⊢ “∀ x, !φ x ↔ !ψ x”) (k : ℕ) : T ⊢ φ/[k] 🡘 ψ/[k] := by
  simpa using Theory.Proof.specialize _ (k : ClosedTerm ℒₒᵣ) ⨀ h

variable [𝗥₀ ⪯ T]

private lemma unprovable_neg_iff_provable [T.SoundOnHierarchy 𝚺 1] {σ π : ArithmeticSemisentence 1}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π)
    (h : T ⊢ “∀ x, !σ x ↔ !π x”) (k : ℕ) : T ⊬ ∼π/[k] ↔ T ⊢ σ/[k] := by
  replace h := provable_iff_numeral h k
  constructor
  · intro hk
    have h₁ : T ⊢ π/[k] 🡒 σ/[k] := by cl_prover [h]
    have h₂ := T.soundOnHierarchy 𝚺 1 h₁ <| by simp [hσ, hπ]
    apply sigma_one_completeness (by simpa using hσ)
    apply Semantics.Imp.models_imply.mp h₂
    by_contra h₃
    exact hk <| sigma_one_completeness (by simpa using hπ) <| by simpa using h₃
  · intro h₁ h₂
    exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h, h₁, h₂]

variable [T.RE]

section consistent

variable [Consistent T]

/-- A set binumerated in a consistent r.e. extension `T` of `𝗥₀` by `γ` is also binumerated in `T`
by a `𝚺ᴬ₁` formula which `T` does not prove equivalent to `γ`.
- [HP98]
-/
theorem exists_inequivalent_binumeration {γ : ArithmeticSemisentence 1}
    (hγ : ∀ k : ℕ, (p k → T ⊢ γ/[k]) ∧ (¬p k → T ⊢ ∼γ/[k])) :
    ∃ γ' : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 γ' ∧
      (∀ k : ℕ, (p k → T ⊢ γ'/[k]) ∧ (¬p k → T ⊢ ∼γ'/[k])) ∧ T ⊬ “∀ x, !γ x ↔ !γ' x” := by
  have hT : REPred fun σ ↦ T ⊢ σ := Theory.rePred_theory
  have h₁ {ξ : ArithmeticSemisentence 1} {k : ℕ} : ¬(T ⊢ ξ/[k] ∧ T ⊢ ∼ξ/[k]) := by
    rintro ⟨h, h'⟩
    exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h, h']
  have hp : ComputablePred p := by
    have hs : Computable fun k : ℕ ↦ (γ/[k] : ArithmeticSentence) :=
      Sentence.computable₂_subst_numeral.comp (.const γ) .id
    apply ComputablePred.computable_iff_re_compl_re'.mpr
    and_intros
    · exact (hT.comp hs).of_eq fun k ↦ by grind
    · exact (hT.comp <| Sentence.computable_neg.comp hs).of_eq fun k ↦ by grind
  obtain ⟨R, hR, -, h₂⟩ :=
    (hT.comp <| Sentence.computable₂_all_iff.comp (.const γ) .id).exists_primrecRel
  classical
  replace hR := hR.computablePred.decide
  obtain ⟨ξ, hξ, h₃⟩ := R0.exists_sigma1_of_partrec
    (F := fun ξ k ↦ Part.some (decide (p k) ^^ decide (R ξ k)))
    ((Primrec.dom_bool₂ xor).to_comp.comp (hp.decide.comp .snd) hR).partrec
  have h₄ : T ⊬ “∀ x, !γ x ↔ !ξ x” := by
    intro h
    obtain ⟨k, hk⟩ := (h₂ ξ).mp h
    replace h := provable_iff_numeral h k
    apply h₁ (ξ := ξ) (k := k)
    by_cases hpk : p k
    · have h₅ : T ⊢ ∼ξ/[k] := WeakerThan.pbl <| (h₃ k).2 <| by simp [hpk, hk]
      have h₆ := (hγ k).1 hpk
      exact ⟨by cl_prover [h, h₆], h₅⟩
    · have h₅ : T ⊢ ξ/[k] := WeakerThan.pbl <| (h₃ k).1 <| by simp [hpk, hk]
      have h₆ := (hγ k).2 hpk
      exact ⟨h₅, by cl_prover [h, h₆]⟩
  refine ⟨ξ, hξ, ?_, h₄⟩
  intro k
  have h₅ : ¬R ξ k := fun h ↦ h₄ <| (h₂ ξ).mpr ⟨k, h⟩
  exact ⟨fun hk ↦ WeakerThan.pbl <| (h₃ k).1 <| by simp [hk, h₅],
    fun hk ↦ WeakerThan.pbl <| (h₃ k).2 <| by simp [hk, h₅]⟩

/-- Every recursive set is binumerated in a consistent r.e. extension `T` of `𝗥₀` by two `𝚺ᴬ₁`
formulas which `T` does not prove equivalent.
- [HP98]
-/
theorem exists_inequivalent_binumerations (hp : ComputablePred p) :
    ∃ γ₁ γ₂ : ArithmeticSemisentence 1, (∀ γ ∈ [γ₁, γ₂], ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 γ ∧
      ∀ k : ℕ, (p k → T ⊢ γ/[k]) ∧ (¬p k → T ⊢ ∼γ/[k])) ∧ T ⊬ “∀ x, !γ₁ x ↔ !γ₂ x” := by
  obtain ⟨γ, hγ, h⟩ := exists_numeration_pair (T := T) hp.to_re hp.not.to_re (by simp)
  replace h (k : ℕ) : (p k → T ⊢ γ/[k]) ∧ (¬p k → T ⊢ ∼γ/[k]) := ⟨(h k).1.mpr, (h k).2.mpr⟩
  obtain ⟨γ', hγ', h', hne⟩ := exists_inequivalent_binumeration h
  exact ⟨γ, γ', by simpa using ⟨⟨hγ, h⟩, hγ', h'⟩, hne⟩

end consistent

/-- If `T` is a `𝚺ᴬ₁`-sound r.e. extension of `𝗥₀`, there is a recursive set which is not
binumerated in `T` by any `𝚺ᴬ₁` formula that `T` proves equivalent to a `𝚷ᴬ₁` formula.
- [HP98]
-/
theorem exists_computablePred_not_delta1_binumerated [T.SoundOnHierarchy 𝚺 1] :
    ∃ p : ℕ → Prop, ComputablePred p ∧ ∀ σ π : ArithmeticSemisentence 1,
      ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ → ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1 π →
      T ⊢ “∀ x, !σ x ↔ !π x” → ¬∀ k : ℕ, (p k → T ⊢ σ/[k]) ∧ (¬p k → T ⊢ ∼σ/[k]) := by
  have hT : REPred fun σ ↦ T ⊢ σ := Theory.rePred_theory
  obtain ⟨R, hR, -, h₁⟩ := REPred.exists_primrecRel <|
    (((Sentence.computablePred_prenexHierarchy 𝚺 1 (n := 1)).to_re.comp .fst).and <|
      ((Sentence.computablePred_prenexHierarchy 𝚷 1 (n := 1)).to_re.comp .snd).and <|
        hT.comp Sentence.computable₂_all_iff)
  let P (x : (ArithmeticSemisentence 1 × ArithmeticSemisentence 1) × ℕ) : Prop :=
    R x.1 x.2 ∧ T ⊢ ∼x.1.2/[Encodable.encode x]
  have hP : ComputablePred P := by
    have hs {f : (ArithmeticSemisentence 1 × ArithmeticSemisentence 1) × ℕ → _}
        (hf : Computable f) :
        Computable fun x ↦ ((f x)/[Encodable.encode x] : ArithmeticSentence) :=
      Sentence.computable₂_subst_numeral.comp hf .encode
    apply ComputablePred.computable_iff_re_compl_re'.mpr
    and_intros
    · exact hR.computablePred.to_re.and <|
        hT.comp <| Sentence.computable_neg.comp <| hs <| Computable.snd.comp .fst
    · apply (hR.computablePred.not.to_re.or <| hT.comp <| hs <| Computable.fst.comp .fst).of_eq
      intro x
      have h₂ (h : R x.1 x.2) :
          T ⊬ ∼x.1.2/[Encodable.encode x] ↔ T ⊢ x.1.1/[Encodable.encode x] :=
        have ⟨hσ, hπ, h⟩ := (h₁ x.1).mpr ⟨_, h⟩
        unprovable_neg_iff_provable hσ.hierarchy hπ.hierarchy h _
      grind
  refine ⟨_, ComputablePred.iff_decoded_pred.mp hP, ?_⟩
  intro σ π hσ hπ h h₂
  obtain ⟨n, hn⟩ := (h₁ (σ, π)).mp ⟨hσ, hπ, h⟩
  let k := Encodable.encode ((σ, π), n)
  have h₃ : (Encodable.decode k).elim False P ↔ T ⊢ ∼π/[k] := by simp [k, P, hn]
  replace h := provable_iff_numeral h k
  apply Consistent.not_bot (𝓢 := T)
  by_cases hk : T ⊢ ∼π/[k]
  · have h₄ := (h₂ k).1 (h₃.mpr hk)
    cl_prover [h, hk, h₄]
  · have h₄ := (h₂ k).2 (h₃.not.mpr hk)
    exact (hk <| by cl_prover [h, h₄]).elim

end FFL.FirstOrder.Arithmetic
