module

public import AlphaCentauri.FirstOrder.Arithmetic.WitnessComparison
public import AlphaCentauri.FirstOrder.Incompleteness.Intuitionistic.Second

@[expose] public section
/-!
# Unprovability of the formalized disjunction property

No theory containing `𝗛𝗔` with a `𝚺ᴬ₁`-presentation proves the disjunction property of its
provability predicate, unless it proves its own inconsistency.

- [Vis02]
-/

namespace FFL.FirstOrder

open FFL.Entailment ProvabilityAbstraction Arithmetic Bootstrapping ModifiedSolovaySentences

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

-- Not inlined: for concrete matrices the kernel rejects a too large `Nat` numeral.
private lemma exists_fixedpoint_pair (φ ψ : ArithmeticSemisentence 2) :
    ∃ σ τ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ 🡘 (φ/[⌜σ⌝, ⌜τ⌝])ⁱ ∧ 𝗛𝗔 ⊢ τ 🡘 (ψ/[⌜σ⌝, ⌜τ⌝])ⁱ := by
  let χ : Fin 2 → Semisentenceᵢ ℒₒᵣ 2 := ![φⁱ, ψⁱ]
  have e : (fun j ↦ (⌜HeytingArithmetic.multifixedpoint χ j⌝ : ClosedSemiterm ℒₒᵣ 0)) =
      ![⌜HeytingArithmetic.multifixedpoint χ 0⌝, ⌜HeytingArithmetic.multifixedpoint χ 1⌝] :=
    Matrix.fun_eq_vec_two _
  use HeytingArithmetic.multifixedpoint χ 0, HeytingArithmetic.multifixedpoint χ 1
  constructor <;> rw [Semiformula.toIntuitionistic_rew, ← e] <;>
    exact HeytingArithmetic.multidiagonal χ _

private lemma exists_matrix_fefermanProvabilityPredᵢ (T : ArithmeticTheoryᵢ) [T.Presentation 𝚺 1] :
    ∃ θ : ℬ[<, ℒₒᵣ].Semisentence 2, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
      (σ : Sentenceᵢ ℒₒᵣ),
      V↓[ℒₒᵣ] ⊧ fefermanProvabilityPredᵢ (Theoryᵢ.Presentation.formula T).val σ ↔
        ∃ w, V ⊧/![w, ⌜σ⌝] θ.val := by
  obtain ⟨θ, hθ⟩ := ISigma1.exists_matrix_provable
    (φ := fefermanProvableᵢ (Theoryᵢ.Presentation.formula T).val)
    (hierarchy_fefermanProvableᵢ (Theoryᵢ.Presentation.formula T).sigma_prop)
  use θ
  intro V _ _ σ
  have h := models_of_provable (M := V) inferInstance hθ
  simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
    Semiformula.eval_ex, LogicalConnective.Prop.iff_eq] at h
  apply Iff.trans _ (h ![⌜σ⌝])
  simp [fefermanProvabilityPredᵢ, models_iff, Semiformula.eval_substs]

open Arithmetic.HeytingArithmetic in
private lemma exists_witness_comparison_pair (T : ArithmeticTheoryᵢ) [𝗛𝗔 ⪯ T]
    [T.Presentation 𝚺 1] :
    ∃ σ τ : Sentenceᵢ ℒₒᵣ,
      T.standardProvability.FormalizedCompleteOn σ ∧
      T.standardProvability.FormalizedCompleteOn τ ∧
      𝗛𝗔 ⊢ σ 🡒 T.standardProvability τ ∧ 𝗛𝗔 ⊢ τ 🡒 T.standardProvability σ ∧ 𝗛𝗔 ⊢ ∼(σ ⋏ τ) ∧
      𝗛𝗔 ⊢ T.standardProvability σ ⋎ T.standardProvability τ 🡒 σ ⋎ τ := by
  obtain ⟨θ, hθ⟩ := exists_matrix_fefermanProvabilityPredᵢ T
  let φ : 𝚺ᴬ₁.Semisentence 2 := .mkSigma θ.val (by simp)
  let ψ : 𝚷ᴬ₁.Semisentence 2 := .mkPi θ.val (by simp)
  obtain ⟨σ, τ, eσ, eτ⟩ := exists_fixedpoint_pair
    ((cmpLE φ ψ).val ⇜ ![#1, #0]) ((cmpLT φ ψ).val ⇜ ![#0, #1])
  let α : ArithmeticSentence := ((cmpLE φ ψ).val ⇜ ![#1, #0])/[⌜σ⌝, ⌜τ⌝]
  let β : ArithmeticSentence := ((cmpLT φ ψ).val ⇜ ![#0, #1])/[⌜σ⌝, ⌜τ⌝]
  have hP (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
      𝚺ᴬ₁-Predicate fun w ↦ V ⊧/![w, x] θ.val :=
    .mkPolarity (Γ := 𝚺) ((Rewriting.emb θ.val : ArithmeticSemiformula V 2) ⇜ ![#0, &x]) (by simp)
      fun v ↦ by simp [Semiformula.eval_substs, Semiformula.eval_emb]
  -- the comparisons in a model of `𝗜𝚺₁`, then their properties in `𝗛𝗔`
  have hα (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
      V↓[ℒₒᵣ] ⊧ α ↔ WitnessLE (fun w ↦ V ⊧/![w, ⌜τ⌝] θ.val) (fun w ↦ V ⊧/![w, ⌜σ⌝] θ.val) := by
    simp [α, φ, ψ, models_iff, Semiformula.eval_substs]
  have hβ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
      V↓[ℒₒᵣ] ⊧ β ↔ WitnessLT (fun w ↦ V ⊧/![w, ⌜σ⌝] θ.val) (fun w ↦ V ⊧/![w, ⌜τ⌝] θ.val) := by
    simp [β, φ, ψ, models_iff, Semiformula.eval_substs]
  have hα₁ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 α := ((cmpLE φ ψ).sigma_prop.rew _).rew _
  have hβ₁ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 β := ((cmpLT φ ψ).sigma_prop.rew _).rew _
  have hHA {χ ξ : ArithmeticSentence} (hξ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ξ)
      (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], V↓[ℒₒᵣ] ⊧ χ → V↓[ℒₒᵣ] ⊧ ξ) :
      𝗛𝗔 ⊢ χⁱ 🡒 ξⁱ := by
    have h : 𝗜𝚺₁ ⊢ χ 🡒 ξ :=
      Arithmetic.complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by simpa using h V
    exact provable_imp_of_peano (k := 0) hξ <| WeakerThan.pbl (𝓢 := 𝗜𝚺₁) h
  have h𝔅 (χ : Sentenceᵢ ℒₒᵣ) : T.standardProvability χ =
      (fefermanProvabilityPredᵢ (Theoryᵢ.Presentation.formula T).val χ)ⁱ :=
    fefermanProvability_apply _
  have hcomplete {χ : Sentenceᵢ ℒₒᵣ} {ξ : ArithmeticSentence} (hξ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ξ)
      (e : 𝗛𝗔 ⊢ χ 🡘 ξⁱ) : T.standardProvability.FormalizedCompleteOn χ :=
    ⟨C_trans (K_left e) <| C_trans (provable_imp_fefermanProvability _ hξ) <|
      Provabilityᵢ.mono <| WeakerThan.pbl (K_right e)⟩
  use σ, τ, hcomplete hα₁ eσ, hcomplete hβ₁ eτ
  and_intros
  · rw [h𝔅]
    apply C_trans (K_left eσ)
    apply hHA (hierarchy_fefermanProvabilityPredᵢ T τ)
    intro V _ _ h
    obtain ⟨w, hw, -⟩ := (hα V).mp h
    exact (hθ V τ).mpr ⟨w, hw⟩
  · rw [h𝔅]
    apply C_trans (K_left eτ)
    apply hHA (hierarchy_fefermanProvabilityPredᵢ T σ)
    intro V _ _ h
    obtain ⟨w, hw, -⟩ := (hβ V).mp h
    exact (hθ V σ).mpr ⟨w, hw⟩
  · have h : 𝗛𝗔 ⊢ αⁱ ⋏ βⁱ 🡒 ⊥ := by
      simpa using hHA (χ := α ⋏ β) (ξ := ⊥) (by simp) fun V _ _ h ↦ by
        have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_provably_subtheory V 𝗣𝗔⁻ 𝗜𝚺₁ inferInstance
        obtain ⟨h₁, h₂⟩ : V↓[ℒₒᵣ] ⊧ α ∧ V↓[ℒₒᵣ] ⊧ β := by simpa using h
        exact absurd ((hβ V).mp h₂) (not_witnessLT_of_witnessLE ((hα V).mp h₁))
    exact C_trans (CKK_of_C_of_C (K_left eσ) (K_left eτ)) h
  · rw [h𝔅, h𝔅]
    have h := hHA (χ := fefermanProvabilityPredᵢ (Theoryᵢ.Presentation.formula T).val σ ⋎
      fefermanProvabilityPredᵢ (Theoryᵢ.Presentation.formula T).val τ) (ξ := α ⋎ β)
      (by simp [hα₁, hβ₁]) fun V _ _ h ↦ by
        have h : (∃ w, V ⊧/![w, ⌜τ⌝] θ.val) ∨ ∃ w, V ⊧/![w, ⌜σ⌝] θ.val := by
          rw [← hθ, ← hθ, or_comm]
          simpa using h
        simpa [hα, hβ] using witnessLE_or_witnessLT (hP V _) (hP V _) h
    exact C_trans h <| CA_of_C_of_C (C_trans (K_right eσ) or₁) (C_trans (K_right eτ) or₂)

/-- `T ⊬ □ (σ ⋎ τ) 🡒 □ σ ⋎ □ τ` for some sentences `σ` and `τ` if and only if `T ⊬ □ ⊥`.

- [Vis02]
-/
theorem Theoryᵢ.exists_unprovable_formalized_disjunction_iff (T : ArithmeticTheoryᵢ) [𝗛𝗔 ⪯ T]
    [T.Presentation 𝚺 1] :
    (∃ σ τ : Sentenceᵢ ℒₒᵣ, T ⊬ T.standardProvability (σ ⋎ τ) 🡒
      T.standardProvability σ ⋎ T.standardProvability τ) ↔ T ⊬ T.standardProvability ⊥ := by
  constructor
  · rintro ⟨σ, τ, h⟩ hb
    have h₁ : T ⊢ T.standardProvability ⊥ 🡒 T.standardProvability σ :=
      WeakerThan.pbl (𝓢 := 𝗛𝗔) <| Provabilityᵢ.mono efq
    exact h <| C_of_conseq <| or₁ ⨀ (h₁ ⨀ hb)
  · intro h
    obtain ⟨σ, τ, _, _, hστ, hτσ, hn, hor⟩ := exists_witness_comparison_pair T
    exact ⟨σ, τ, Provabilityᵢ.unprovable_formalized_disjunction hστ hτσ hn hor h⟩

/-- `𝗛𝗔` does not prove the formalized disjunction property of its provability predicate.

- [AM18]
- [Fri75]
- [Myh73]
-/
theorem Arithmetic.HeytingArithmetic.exists_unprovable_formalized_disjunction :
    ∃ σ τ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊬ 𝗛𝗔.standardProvability (σ ⋎ τ) 🡒
      𝗛𝗔.standardProvability σ ⋎ 𝗛𝗔.standardProvability τ := by
  apply (Theoryᵢ.exists_unprovable_formalized_disjunction_iff 𝗛𝗔).mpr
  by_contra h
  exact inconsistent_unprovable <| dni' h

end FFL.FirstOrder
