module

public import AlphaCentauri.FirstOrder.Arithmetic.Q.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1
public import Foundation.Meta.ClProver

/-!
# Gödel's first incompleteness theorem

The independence of the Gödel sentences of theories extending `𝗥₀`, and of the Rosser sentences of
theories extending `𝗤`.

- [HP98]
- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.Entailment

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping ORingStructure

variable {T : ArithmeticTheory}

section gödel

variable [𝗥₀ ⪯ T] {π : ArithmeticSemisentence 1} {ν : ArithmeticSentence}
  (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 π)
  (h : ∀ σ : ArithmeticSentence, ℕ↓[ℒₒᵣ] ⊧ (π/[⌜σ⌝] : ArithmeticSentence) ↔ T ⊢ σ)
  (hν : T ⊢ ν 🡘 ∼π/[⌜ν⌝])

include hπ h hν

/-- A Gödel sentence `ν` of a consistent `T`, based on any `𝚺ᴬ₁` definition `π` of the theorems of
`T`, is not provable in `T`.
- [HP98]
- [Lin97]
-/
theorem unprovable_of_gödel_fixedpoint [Consistent T] : T ⊬ ν := by
  intro h₁
  have h₂ : T ⊢ π/[⌜ν⌝] := sigma_one_completeness (by simpa using hπ) <| (h ν).mpr h₁
  exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h₁, h₂, hν]

/-- A Gödel sentence `ν` of a `𝚺ᴬ₁`-sound `T`, based on any `𝚺ᴬ₁` definition `π` of the theorems of
`T`, is independent of `T`.
- [HP98]
- [Lin97]
-/
theorem independent_of_gödel_fixedpoint [T.SoundOnHierarchy 𝚺 1] : Independent T ν := by
  have h₁ : T ⊬ ν := unprovable_of_gödel_fixedpoint hπ h hν
  refine ⟨h₁, ?_⟩
  intro h₂
  have h₃ : T ⊢ π/[⌜ν⌝] := by cl_prover [h₂, hν]
  exact h₁ <| (h ν).mp <| T.soundOnHierarchy 𝚺 1 h₃ <| by simpa using hπ

end gödel

/-- A Rosser sentence `θ` of a consistent `T`, based on any `ρ` that binumerates `Proof T` in `T`,
is independent of `T`.
- [HP98]
- [Lin97]
-/
theorem independent_of_rosser_fixedpoint [𝗤 ⪯ T] [Consistent T] [T.Presentation 𝚺 1]
    {ρ : ArithmeticSemisentence 2} {θ : ArithmeticSentence}
    (hρ : ∀ (d : ℕ) (σ : ArithmeticSentence), Proof T d (⌜σ⌝ : ℕ) → T ⊢ ρ/[↑d, ⌜σ⌝])
    (hρ' : ∀ (d : ℕ) (σ : ArithmeticSentence), ¬Proof T d (⌜σ⌝ : ℕ) → T ⊢ ∼ρ/[↑d, ⌜σ⌝])
    (hθ : T ⊢ θ 🡘 “∀ z, !ρ z !!⌜θ⌝ → ∃ u <⁺ z, !ρ u !!⌜∼θ⌝”) : Independent T θ := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗤) inferInstance inferInstance
  have h₁ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] : M↓[ℒₒᵣ] ⊧* 𝗤 :=
    ModelsTheory.of_provably_subtheory M 𝗤 T inferInstance
  have h₂ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] : M↓[ℒₒᵣ] ⊧ θ ↔
      ∀ z : M, M ⊧/![z, numeral (Encodable.encode θ)] ρ →
        ∃ u < z + 1, M ⊧/![u, numeral (Encodable.encode (∼θ))] ρ := by
    simpa [gödelNumber'_eq_coe_encode, Semiformula.eval_bexsLTSucc] using
      models_of_provable (M := M) inferInstance hθ
  have h₃ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] {d : ℕ} {σ : ArithmeticSentence} :
      M ⊧/![numeral d, numeral (Encodable.encode σ)] ρ ↔ Proof T d (⌜σ⌝ : ℕ) := by
    by_cases h : Proof T d (⌜σ⌝ : ℕ)
    · simpa [h, gödelNumber'_eq_coe_encode] using
        models_of_provable (M := M) inferInstance (hρ d σ h)
    · simpa [h, gödelNumber'_eq_coe_encode] using
        models_of_provable (M := M) inferInstance (hρ' d σ h)
  have h₄ {σ : ArithmeticSentence} : T ⊢ σ ↔ ∃ d, Proof T d (⌜σ⌝ : ℕ) :=
    provable_iff_provable.symm
  have h₅ : ¬(T ⊢ θ ∧ T ⊢ ∼θ) := by
    rintro ⟨h, h'⟩
    exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h, h']
  constructor
  · intro h
    obtain ⟨d, hd⟩ := h₄.mp h
    apply Consistent.not_bot (𝓢 := T)
    apply complete.{0}
    intro M _ _
    have := h₁ M
    obtain ⟨u, hu, hρu⟩ := (h₂ M).mp (models_of_provable inferInstance h) _ <| h₃.mpr hd
    rw [numeral_add_one] at hu
    obtain ⟨e, -, rfl⟩ := iff_lt_numeral_exists_numeral.mp hu
    exact (h₅ ⟨h, h₄.mpr ⟨e, h₃.mp hρu⟩⟩).elim
  · intro h
    obtain ⟨e, he⟩ := h₄.mp h
    suffices T ⊢ θ from h₅ ⟨this, h⟩
    apply complete.{0}
    intro M _ _
    have := h₁ M
    apply (h₂ M).mpr
    intro z hz
    rcases lt_numeral_or_numeral_lt_add_one e z with hze | hez
    · obtain ⟨d, -, rfl⟩ := iff_lt_numeral_exists_numeral.mp hze
      exact (h₅ ⟨h₄.mpr ⟨d, h₃.mp hz⟩, h⟩).elim
    · exact ⟨numeral e, hez, h₃.mpr he⟩

end FFL.FirstOrder.Arithmetic
