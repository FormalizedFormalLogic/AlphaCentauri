module

public import Foundation.FirstOrder.Arithmetic.Schemata

/-! # The `𝚫` least number scheme `𝗟𝚫`

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.Entailment

/-- The least number principle for `φ`, under the assumption that `φ` is equivalent to `∼ψ`. -/
def deltaLeastNumber {ξ : Type*} (φ ψ : ArithmeticSemiformula ξ 1) : ArithmeticFormula ξ :=
  “(∀ x, !φ x ↔ ¬!ψ x) → (∃ x, !φ x) → ∃ z, !φ z ∧ ∀ x < z, ¬!φ x”

def DeltaLeastNumberScheme (Γ : ArithmeticSemiformula ℕ 1 → Prop) : Set ArithmeticSentence :=
  { σ | ∃ φ ψ : ArithmeticSemiformula ℕ 1, Γ φ ∧ Γ ψ ∧ σ = .univCl (deltaLeastNumber φ ψ) }

/-- The least number principle for `𝚫ᴬ_[n]` formulas over `𝗜𝚺₀`. -/
abbrev LDelta (n : ℕ) : ArithmeticTheory :=
  𝗜𝚺₀ ∪ DeltaLeastNumberScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n)

prefix:max "𝗟𝚫 " => LDelta

lemma mem_DeltaLeastNumberScheme_of_mem {C : ArithmeticSemiformula ℕ 1 → Prop}
    {φ ψ : ArithmeticSemiformula ℕ 1} (hφ : C φ) (hψ : C ψ) :
    .univCl (deltaLeastNumber φ ψ) ∈ DeltaLeastNumberScheme C := ⟨φ, ψ, hφ, hψ, rfl⟩

instance (n : ℕ) : 𝗜𝚺₀ ⪯ 𝗟𝚫 n := WeakerThan.ofSubset Set.subset_union_left

instance (n : ℕ) : 𝗘𝗤 ℒₒᵣ ⪯ 𝗟𝚫 n :=
  WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₀) inferInstance

section models

variable {V : Type*} [ORingStructure V]

lemma models_deltaLeastNumber_iff (φ ψ : ArithmeticSemiformula ℕ 1) :
    V↓[ℒₒᵣ] ⊧ .univCl (deltaLeastNumber φ ψ) ↔
      ∀ f : ℕ → V, (∀ x : V, φ.Eval ![x] f ↔ ¬ψ.Eval ![x] f) →
        (∃ x : V, φ.Eval ![x] f) → ∃ z : V, φ.Eval ![z] f ∧ ∀ x < z, ¬φ.Eval ![x] f := by
  simp [models_iff, Semiformula.eval_univCl, deltaLeastNumber, Semiformula.eval_substs]

/-- In a model of the scheme for prenex `𝚺ᴬ_[n]` formulas, a nonempty set which is `𝚺ᴬ_[n]`
together with its complement has a least element. -/
lemma DeltaLeastNumberScheme.least_number {n : ℕ}
    [V↓[ℒₒᵣ] ⊧* DeltaLeastNumberScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n)] {P : V → Prop}
    (hP : PrenexDefinablePred 𝚺 n P) (hPc : PrenexDefinablePred 𝚺 n (¬P ·)) {x : V} (h : P x) :
    ∃ y, P y ∧ ∀ z < y, ¬P z := by
  classical
  obtain ⟨φ, hφ, hφP⟩ := hP
  obtain ⟨ψ, hψ, hψP⟩ := hPc
  have : Inhabited V := Classical.inhabited_of_nonempty'
  let r : V → ℕ := (φ ⋎ ψ).idxOfFVar
  let e : ℕ → V := (φ ⋎ ψ).enumerateFVar
  have H : ∀ χ : ArithmeticSemiformula V 1, (∀ z, χ.FVar? z → (φ ⋎ ψ).FVar? z) →
      ∀ x : V, (Rew.rewriteMap r ▹ χ).Eval ![x] e ↔ χ.Eval ![x] id := by
    intro χ hχ x
    rw [Semiformula.eval_rewriteMap]
    apply Semiformula.eval_iff_of_funEqOn
    intro z hz
    exact Semiformula.enumerateFVar_idxOfFVar <| Semiformula.mem_fvarList_iff_fvar?.mpr <| hχ z hz
  have h₁ : ∀ x : V, (Rew.rewriteMap r ▹ φ).Eval ![x] e ↔ P x :=
    fun x ↦ (H φ (by simp +contextual) x).trans (hφP ![x])
  have h₂ : ∀ x : V, (Rew.rewriteMap r ▹ ψ).Eval ![x] e ↔ ¬P x :=
    fun x ↦ (H ψ (by simp +contextual) x).trans (hψP ![x])
  have hax := (models_deltaLeastNumber_iff _ _).mp <|
    Theory.models (T := DeltaLeastNumberScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n)) V <|
      mem_DeltaLeastNumberScheme_of_mem (hφ.rew (Rew.rewriteMap r)) (hψ.rew (Rew.rewriteMap r))
  simpa [h₁] using hax e (by simp [h₁, h₂]) ⟨x, (h₁ x).mpr h⟩

end models

end FFL.FirstOrder.Arithmetic
