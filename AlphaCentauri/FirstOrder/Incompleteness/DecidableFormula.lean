module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import AlphaCentauri.ToMathlib.Computability.RE
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.CraigTrick
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import Foundation.FirstOrder.Incompleteness.Definability
public import Foundation.Meta.ClProver

/-!
# Formulas decidable in a theory

- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open FFL.Entailment

/-- Every instance of the formula `ξ(x)` at a numeral is provable or refutable in `T`.
- [Lin97] -/
def ArithmeticTheory.DecidableFormula (T : ArithmeticTheory) (ξ : ArithmeticSemisentence 1) :
    Prop :=
  ∀ k : ℕ, T ⊢ ξ/[k] ∨ T ⊢ ∼ξ/[k]

namespace Arithmetic

variable {T U : ArithmeticTheory}

/-- If the members of an r.e. set `Y` are decidable in a consistent r.e. theory `T`, there is a
recursive set which no member of `Y` binumerates in `T`.
- [Lin97] -/
theorem exists_computablePred_not_binumerated [T.RE] [Consistent T]
    {Y : Set (ArithmeticSemisentence 1)} (hY : REPred (· ∈ Y))
    (h : ∀ ξ ∈ Y, T.DecidableFormula ξ) :
    ∃ p : ℕ → Prop, ComputablePred p ∧
      ∀ ξ ∈ Y, ¬∀ k : ℕ, (p k → T ⊢ ξ/[k]) ∧ (¬p k → T ⊢ ∼ξ/[k]) := by
  rcases Y.eq_empty_or_nonempty with rfl | hY'
  · exact ⟨fun _ ↦ False, .const False, by simp⟩
  obtain ⟨g, hg, rfl⟩ := (rePred_iff_exists_computable_range hY').mp hY
  have hT : REPred fun σ ↦ T ⊢ σ := Theory.rePred_theory
  have hs : Computable fun k ↦ ((g k)/[k] : ArithmeticSentence) :=
    Sentence.computable₂_subst_numeral.comp hg .id
  have h₁ (k : ℕ) : ¬(T ⊢ (g k)/[k] ∧ T ⊢ ∼(g k)/[k]) := by
    rintro ⟨h₁, h₂⟩
    exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h₁, h₂]
  have h₂ (k : ℕ) := h (g k) ⟨k, rfl⟩ k
  use fun k ↦ T ⊢ ∼(g k)/[k]
  constructor
  · apply ComputablePred.computable_iff_re_compl_re'.mpr
    use hT.comp <| Sentence.computable_neg.comp hs
    apply (hT.comp hs).of_eq
    intro k
    have := h₁ k
    have := h₂ k
    tauto
  · rintro _ ⟨k, rfl⟩ H
    have := h₁ k
    have := H k
    tauto

private lemma decidableFormula_of_sigma1_complete [U ⪯ T] [U.SoundOnHierarchy 𝚺 1]
    (hT : ∀ σ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ → ℕ↓[ℒₒᵣ] ⊧ σ → T ⊢ σ)
    {ξ σ π : ArithmeticSemisentence 1} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ)
    (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) (h₁ : U ⊢ “∀ x, !ξ x ↔ !σ x”) (h₂ : U ⊢ “∀ x, !ξ x ↔ !π x”) :
    T.DecidableFormula ξ := by
  intro k
  have h₃ : U ⊢ ξ/[k] 🡘 σ/[k] := by simpa using Theory.Proof.specialize _ _ ⨀ h₁
  have h₄ : U ⊢ ξ/[k] 🡘 π/[k] := by simpa using Theory.Proof.specialize _ _ ⨀ h₂
  have h₅ : ℕ↓[ℒₒᵣ] ⊧ (σ/[k] ⋎ ∼π/[k] : ArithmeticSentence) :=
    U.soundOnHierarchy 𝚺 1 (by cl_prover [h₃, h₄]) (by simp [hσ, hπ])
  have h₆ : ℕ↓[ℒₒᵣ] ⊧ (σ/[k] : ArithmeticSentence) ∨ ℕ↓[ℒₒᵣ] ⊧ (∼π/[k] : ArithmeticSentence) := by
    simpa using h₅
  rcases h₆ with h | h
  · left
    have h₇ : T ⊢ σ/[k] := hT _ (by simpa) h
    have h₈ : T ⊢ ξ/[k] 🡘 σ/[k] := WeakerThan.pbl h₃
    cl_prover [h₇, h₈]
  · right
    have h₇ : T ⊢ ∼π/[k] := hT _ (by simpa) h
    have h₈ : T ⊢ ξ/[k] 🡘 π/[k] := WeakerThan.pbl h₄
    cl_prover [h₇, h₈]

/-- A formula which a `𝚺ᴬ₁`-sound theory `U` proves equivalent both to a
`ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1` formula and to a `ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1` formula is decidable in every
common extension of `U` and `𝗥₀`.
- [Lin97] -/
theorem decidableFormula_of_delta1 [𝗥₀ ⪯ T] [U ⪯ T] [U.SoundOnHierarchy 𝚺 1]
    {ξ σ π : ArithmeticSemisentence 1} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ)
    (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) (h₁ : U ⊢ “∀ x, !ξ x ↔ !σ x”) (h₂ : U ⊢ “∀ x, !ξ x ↔ !π x”) :
    T.DecidableFormula ξ :=
  decidableFormula_of_sigma1_complete (fun _ ↦ sigma_one_completeness) hσ hπ h₁ h₂

/-- If a consistent theory `T` extends `𝗥₀` and a `𝚺ᴬ₁`-sound r.e. theory `U`, there is a
recursive set which is not binumerated in `T` by any formula that `U` proves equivalent both to a
`ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1` formula and to a `ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1` formula.
- [Lin97] -/
theorem exists_computablePred_not_binumerated_of_delta1 [𝗥₀ ⪯ T] [U ⪯ T] [Consistent T] [U.RE]
    [U.SoundOnHierarchy 𝚺 1] :
    ∃ p : ℕ → Prop, ComputablePred p ∧ ∀ ξ σ π : ArithmeticSemisentence 1,
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ → ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π →
      U ⊢ “∀ x, !ξ x ↔ !σ x” → U ⊢ “∀ x, !ξ x ↔ !π x” →
      ¬∀ k : ℕ, (p k → T ⊢ ξ/[k]) ∧ (¬p k → T ⊢ ∼ξ/[k]) := by
  have h (Γ : Polarity) : REPred fun ξ : ArithmeticSemisentence 1 ↦
      ∃ σ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].Hierarchy Γ 1 σ ∧ U ⊢ “∀ x, !ξ x ↔ !σ x” :=
    (((Sentence.computablePred_hierarchy Γ 1).to_re.comp .snd).and
      (Theory.rePred_theory.comp <| Sentence.computable₂_all_iff.comp .fst .snd)).projection
  let T₀ : ArithmeticTheory := U ∪ {σ | ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ ∧ 𝗣𝗔 ⊢ σ}
  have : T₀.RE := Theory.RE.add inferInstance
    ⟨(Sentence.computablePred_hierarchy 𝚺 1).to_re.and Theory.rePred_theory⟩
  have : U ⪯ T₀ := Axiomatized.le_of_subset Set.subset_union_left
  have hT : T₀ ⪯ T := by
    apply WeakerThan.ofAxm!
    rintro σ (hσ | ⟨hσ, h₁⟩)
    · exact WeakerThan.pbl (by_axm hσ : U ⊢ σ)
    · exact sigma_one_completeness hσ <| (sigma_one_completeness_iff hσ).mpr h₁
  have : Consistent T₀ := Consistent.of_le inferInstance hT
  have h₀ (σ : ArithmeticSentence) (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) (h : ℕ↓[ℒₒᵣ] ⊧ σ) : T₀ ⊢ σ :=
    by_axm <| Set.mem_union_right _ ⟨hσ, (sigma_one_completeness_iff hσ).mp h⟩
  obtain ⟨p, hp, H⟩ := exists_computablePred_not_binumerated (T := T₀)
    (Y := {ξ | (∃ σ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ ∧
      U ⊢ “∀ x, !ξ x ↔ !σ x”) ∧ ∃ π : ArithmeticSemisentence 1,
      ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π ∧ U ⊢ “∀ x, !ξ x ↔ !π x”}) ((h 𝚺).and (h 𝚷)) <| by
    rintro ξ ⟨⟨σ, hσ, h₁⟩, π, hπ, h₂⟩
    exact decidableFormula_of_sigma1_complete h₀ hσ hπ h₁ h₂
  use p, hp
  intro ξ σ π hσ hπ h₁ h₂ h₃
  apply H ξ ⟨⟨σ, hσ, h₁⟩, π, hπ, h₂⟩
  intro k
  have h₄ : ¬(T ⊢ ξ/[k] ∧ T ⊢ ∼ξ/[k]) := by
    rintro ⟨h₄, h₅⟩
    exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h₄, h₅]
  have h₅ : T₀ ⊢ ξ/[k] → T ⊢ ξ/[k] := hT.pbl
  have h₆ : T₀ ⊢ ∼ξ/[k] → T ⊢ ∼ξ/[k] := hT.pbl
  have := h₃ k
  have := decidableFormula_of_sigma1_complete h₀ hσ hπ h₁ h₂ k
  tauto

end Arithmetic

end FFL.FirstOrder
