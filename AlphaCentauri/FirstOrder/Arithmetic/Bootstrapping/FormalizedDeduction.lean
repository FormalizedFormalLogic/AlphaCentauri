module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvability

/-!
# The formalized deduction theorem

The provability predicate of the extension of a theory by one sentence `σ` says of `φ` what the
predicate of the theory says of `σ 🡒 φ`.

- [Fef60]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace FefermanProvableᵢ

variable {τ τ' : ArithmeticSemisentence 1} {p q : V}

lemma insert_iff (hp : IsSentenceᵢ ℒₒᵣ p)
    (hτ' : ∀ a : V, V ⊧/![a] τ' ↔ a = p ∨ V ⊧/![a] τ) :
    FefermanProvableᵢ τ' q ↔ FefermanProvableᵢ τ (p ^🡒 q) := by
  constructor
  · rintro ⟨s, hs, d⟩
    use bitRemove p s
    and_intros
    · intro a ha
      obtain ⟨hap, has⟩ : a ≠ p ∧ a ∈ s := by simpa using ha
      exact ⟨(hs a has).1, ((hτ' a).mp (hs a has).2).resolve_left hap⟩
    · have hf : IsFormulaSetᵢ ℒₒᵣ (insert p (bitRemove p s)) :=
        IsFormulaSetᵢ.insert_iff.mpr ⟨hp.isFormulaᵢ, fun a ha ↦
          (hs a (mem_bitRemove_iff.mp ha).2).1.isFormulaᵢ⟩
      apply Derivableᵢ.impRight
      apply Derivableᵢ.weakening hf _ d
      intro a ha
      by_cases hap : a = p <;> simp [hap, ha]
  · intro h
    apply (h.mono fun a _ ha ↦ (hτ' a).mpr <| .inr ha).mp
    exact .of_axiom hp <| (hτ' p).mpr <| .inl rfl

end FefermanProvableᵢ

open FFL.Entailment HeytingArithmetic Theoryᵢ Theoryᵢ.Presentation

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1]

/-- The formalized deduction theorem.

- [Fef60] -/
theorem provable_standardProvability_insert_iff (σ φ : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ (Insert.insert σ T : ArithmeticTheoryᵢ).standardProvability φ 🡘
      T.standardProvability (σ 🡒 φ) := by
  let A := fefermanProvabilityPredᵢ (formula (Insert.insert σ T : ArithmeticTheoryᵢ)).val φ
  let B := fefermanProvabilityPredᵢ (formula T).val (σ 🡒 φ)
  have h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔], V↓[ℒₒᵣ] ⊧ A ↔ V↓[ℒₒᵣ] ⊧ B := by
    intro V _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ 𝗣𝗔 inferInstance
    simpa [A, B] using FefermanProvableᵢ.insert_iff (V := V) (q := ⌜φ⌝)
      (Bootstrapping.IsSentenceᵢ.quote σ) fun _ ↦ models_formula_insert_iff σ
  have h₁ : 𝗛𝗔 ⊢ Aⁱ 🡒 Bⁱ := by
    apply provable_imp_of_peano (k := 0) (hierarchy_fefermanProvabilityPredᵢ T (σ 🡒 φ))
    apply complete 𝗣𝗔 _
    intro (V : Type) _ _
    simpa [models_iff, A, B] using (h V).mp
  have h₂ : 𝗛𝗔 ⊢ Bⁱ 🡒 Aⁱ := by
    apply provable_imp_of_peano (k := 0)
      (hierarchy_fefermanProvabilityPredᵢ (Insert.insert σ T) φ)
    apply complete 𝗣𝗔 _
    intro (V : Type) _ _
    simpa [models_iff, A, B] using (h V).mpr
  change 𝗛𝗔 ⊢ fefermanProvability _ φ 🡘 fefermanProvability _ (σ 🡒 φ)
  rw [fefermanProvability_apply, fefermanProvability_apply]
  exact K_intro h₁ h₂

end FFL.FirstOrder.Arithmetic.Bootstrapping
