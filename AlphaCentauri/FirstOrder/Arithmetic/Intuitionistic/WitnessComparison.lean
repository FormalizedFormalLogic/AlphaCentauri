module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.StandardProvability
public import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex
public import Foundation.ProvabilityLogic.Arithmetic.ModifiedSolovaySentences

@[expose] public section
/-!
# Witness comparisons

Properties of the witness comparisons `WitnessLE` and `WitnessLT` of two predicates in a model of
arithmetic, and the reduction principle for `𝚺ᴬ₁` formulas in `𝗛𝗔`.
-/

namespace FFL.FirstOrder.Arithmetic.Bootstrapping.ModifiedSolovaySentences

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] {P Q : V → Prop}

@[grind →]
lemma not_witnessLT_of_witnessLE [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (h : WitnessLE P Q) : ¬WitnessLT Q P := by
  rintro ⟨w, hw, hP⟩
  obtain ⟨v, hv, hQ⟩ := h
  rcases lt_or_ge w v with h | h
  · exact hQ w h hw
  · exact hP v h hv

lemma witnessLE_or_witnessLT [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (hP : 𝚺ᴬ₁-Predicate P) (hQ : 𝚺ᴬ₁-Predicate Q)
    (h : (∃ w, P w) ∨ ∃ w, Q w) : WitnessLE P Q ∨ WitnessLT Q P := by
  obtain ⟨j, h₁, h₂⟩ := exists_cheapest (fun b : Bool ↦ bif b then Q else P)
    (by rintro (_ | _) <;> assumption) Bool.toNat <| by
    rcases h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  cases j
  · exact .inl <| h₂ true (by simp)
  · exact .inr <| h₁ false (by simp)

end FFL.FirstOrder.Arithmetic.Bootstrapping.ModifiedSolovaySentences

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open ProvabilityAbstraction Bootstrapping Bootstrapping.ModifiedSolovaySentences

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The reduction principle for `𝚺ᴬ₁` formulas in `𝗛𝗔`: there are `𝚺ᴬ₁` formulas `α` and `β` that
exclude each other and imply `φ` and `ψ`, respectively, such that `φ ⋎ ψ` implies `α ⋎ β`. -/
theorem exists_sigma1_reduction {k : ℕ} {φ ψ : ArithmeticSemisentence k}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) :
    ∃ α β : 𝚺ᴬ₁.Semisentence k, 𝗛𝗔 ⊢ ∀¹* (α.valⁱ 🡒 φⁱ) ∧ 𝗛𝗔 ⊢ ∀¹* (β.valⁱ 🡒 ψⁱ) ∧
      𝗛𝗔 ⊢ ∀¹* (α.valⁱ ⋏ β.valⁱ 🡒 ⊥) ∧ 𝗛𝗔 ⊢ ∀¹* (φⁱ ⋎ ψⁱ 🡒 α.valⁱ ⋎ β.valⁱ) := by
  obtain ⟨θ, hθ⟩ := ISigma1.exists_matrix_provable hφ
  obtain ⟨χ, hχ⟩ := ISigma1.exists_matrix_provable hψ
  let α : 𝚺ᴬ₁.Semisentence k := .mkSigma
    (∃¹ (θ.val ⋏ “w. ∀ v < w, ¬!χ.val v ⋯”)) (by simp)
  let β : 𝚺ᴬ₁.Semisentence k := .mkSigma
    (∃¹ (χ.val ⋏ “w. ∀ v <⁺ w, ¬!θ.val v ⋯”)) (by simp)
  have hα (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : Fin k → V) : V ⊧/x α.val ↔
      WitnessLE (fun w ↦ V ⊧/(w :> x) θ.val) (fun w ↦ V ⊧/(w :> x) χ.val) := by
    simp [α, WitnessLE, Matrix.comp_vecCons', Function.comp_def]
  have hβ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : Fin k → V) : V ⊧/x β.val ↔
      WitnessLT (fun w ↦ V ⊧/(w :> x) χ.val) (fun w ↦ V ⊧/(w :> x) θ.val) := by
    simp [β, WitnessLT, Matrix.comp_vecCons', Function.comp_def]
  have hP (ζ : ℬ[<, ℒₒᵣ].Semisentence (k + 1)) (V : Type) [ORingStructure V]
      [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : Fin k → V) : 𝚺ᴬ₁-Predicate fun w ↦ V ⊧/(w :> x) ζ.val :=
    .mkPolarity (Γ := 𝚺) ((Rewriting.emb ζ.val : ArithmeticSemiformula V (k + 1)) ⇜
      (#0 :> fun i ↦ &(x i))) (by simp) fun v ↦ by
        simp [Semiformula.eval_substs, Semiformula.eval_emb, Matrix.comp_vecCons',
          Function.comp_def]
  use α, β
  and_intros
  · apply provable_imp_of_models hφ
    intro V _ _ x h
    obtain ⟨w, hw, -⟩ := (hα V x).mp h
    exact (models_iff_of_provable_iff hθ V x).mpr <| by simpa using ⟨w, hw⟩
  · apply provable_imp_of_models hψ
    intro V _ _ x h
    obtain ⟨w, hw, -⟩ := (hβ V x).mp h
    exact (models_iff_of_provable_iff hχ V x).mpr <| by simpa using ⟨w, hw⟩
  · suffices 𝗛𝗔 ⊢ ∀¹* ((α.val ⋏ β.val)ⁱ 🡒 ⊥ⁱ) by simpa using this
    apply provable_imp_of_models (by simp)
    intro V _ _ x h
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_provably_subtheory V 𝗣𝗔⁻ 𝗜𝚺₁ inferInstance
    have h : V ⊧/x α.val ∧ V ⊧/x β.val := by simpa using h
    rw [hα, hβ] at h
    exact absurd h.2 (not_witnessLT_of_witnessLE h.1)
  · suffices 𝗛𝗔 ⊢ ∀¹* ((φ ⋎ ψ)ⁱ 🡒 (α.val ⋎ β.val)ⁱ) by simpa using this
    apply provable_imp_of_models (by simp)
    intro V _ _ x h
    have h : V ⊧/x φ ∨ V ⊧/x ψ := by simpa using h
    rw [models_iff_of_provable_iff hθ, models_iff_of_provable_iff hχ] at h
    simpa [hα, hβ] using witnessLE_or_witnessLT (hP θ V x) (hP χ V x) <| by simpa using h

/-- The reduction principle for `𝔅[T] τ ⋎ πⁱ` and `𝔅[T] σ`, uniformly in the codes of `σ` and `τ`,
where `π` is a `𝚺ᴬ₁` sentence. -/
lemma exists_sigma1_comparison_or (T : ArithmeticTheoryᵢ) [T.Presentation 𝚺 1]
    {π : ArithmeticSentence} (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 π) :
    ∃ α β : 𝚺ᴬ₁.Semisentence 2, ∀ σ τ : Sentenceᵢ ℒₒᵣ,
      𝗛𝗔 ⊢ (α.val/[⌜σ⌝, ⌜τ⌝])ⁱ 🡒 𝔅[T] τ ⋎ πⁱ ∧
      𝗛𝗔 ⊢ (β.val/[⌜σ⌝, ⌜τ⌝])ⁱ 🡒 𝔅[T] σ ∧
      𝗛𝗔 ⊢ ∼((α.val/[⌜σ⌝, ⌜τ⌝])ⁱ ⋏ (β.val/[⌜σ⌝, ⌜τ⌝])ⁱ) ∧
      𝗛𝗔 ⊢ (𝔅[T] τ ⋎ πⁱ) ⋎ 𝔅[T] σ 🡒
        (α.val/[⌜σ⌝, ⌜τ⌝])ⁱ ⋎ (β.val/[⌜σ⌝, ⌜τ⌝])ⁱ := by
  let θ : ArithmeticSemisentence 1 := fefermanProvableᵢ (Theoryᵢ.Presentation.formula T).val
  have hθ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 θ :=
    hierarchy_fefermanProvableᵢ (Theoryᵢ.Presentation.formula T).sigma_prop
  obtain ⟨α, β, h₁, h₂, h₃, h₄⟩ := exists_sigma1_reduction (k := 2)
    (φ := θ/[#1] ⋎ π/[]) (ψ := θ/[#0]) (by simp [hθ, hπ]) (by simp [hθ])
  use α, β
  intro σ τ
  have eσ : (θ/[#0])ⁱ/[⌜σ⌝, ⌜τ⌝] = 𝔅[T] σ := by
    simp [θ, fefermanProvability, Provabilityᵢ.pr, Rewriting.subst,
      Semiformula.toIntuitionistic_rew, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst]
  have eτ : (θ/[#1])ⁱ/[⌜σ⌝, ⌜τ⌝] = 𝔅[T] τ := by
    simp [θ, fefermanProvability, Provabilityᵢ.pr, Rewriting.subst,
      Semiformula.toIntuitionistic_rew, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst]
  have eπ : (π/[])ⁱ/[⌜σ⌝, ⌜τ⌝] = πⁱ := by
    simp [Rewriting.subst, Semiformula.toIntuitionistic_rew, ← TransitiveRewriting.comp_app,
      Rew.subst_comp_subst]
  have e (χ : ArithmeticSemisentence 2) :
      (χ/[⌜σ⌝, ⌜τ⌝] : ArithmeticSentence)ⁱ = χⁱ/[⌜σ⌝, ⌜τ⌝] :=
    Semiformula.toIntuitionistic_rew _ _
  have h {φ : Semisentenceᵢ ℒₒᵣ 2} (h : 𝗛𝗔 ⊢ ∀¹* φ) : 𝗛𝗔 ⊢ φ/[⌜σ⌝, ⌜τ⌝] :=
    Theoryᵢ.provable_subst_of_provable_allClosure h _
  and_intros
  · simpa [e, eσ, eτ, eπ] using h h₁
  · simpa [e, eσ, eτ, eπ] using h h₂
  · simpa [e, Semiformulaᵢ.neg_def] using h h₃
  · simpa [e, eσ, eτ, eπ] using h h₄

open FFL.Entailment in
/-- The reduction principle for `𝔅[T] τ` and `𝔅[T] σ`, uniformly in the codes of `σ` and `τ`. -/
lemma exists_sigma1_comparison (T : ArithmeticTheoryᵢ) [T.Presentation 𝚺 1] :
    ∃ α β : 𝚺ᴬ₁.Semisentence 2, ∀ σ τ : Sentenceᵢ ℒₒᵣ,
      𝗛𝗔 ⊢ (α.val/[⌜σ⌝, ⌜τ⌝])ⁱ 🡒 𝔅[T] τ ∧
      𝗛𝗔 ⊢ (β.val/[⌜σ⌝, ⌜τ⌝])ⁱ 🡒 𝔅[T] σ ∧
      𝗛𝗔 ⊢ ∼((α.val/[⌜σ⌝, ⌜τ⌝])ⁱ ⋏ (β.val/[⌜σ⌝, ⌜τ⌝])ⁱ) ∧
      𝗛𝗔 ⊢ 𝔅[T] τ ⋎ 𝔅[T] σ 🡒 (α.val/[⌜σ⌝, ⌜τ⌝])ⁱ ⋎ (β.val/[⌜σ⌝, ⌜τ⌝])ⁱ := by
  obtain ⟨α, β, h⟩ := exists_sigma1_comparison_or T (π := ⊥) (by simp)
  use α, β
  intro σ τ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h σ τ
  simp only [Semiformula.toIntuitionistic_falsum] at h₁ h₄
  exact ⟨C_trans h₁ <| CA_of_C_of_C C_id efq, h₂, h₃,
    C_trans (CA_of_C_of_C (C_trans or₁ or₁) or₂) h₄⟩

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
