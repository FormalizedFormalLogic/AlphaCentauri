module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Decidable
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.FixedPoint
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.WitnessComparison
public import AlphaCentauri.FirstOrder.Kripke.Completeness

@[expose] public section
/-!
# The existence property of intuitionistic theories with the disjunction property

A theory containing `𝗛𝗔` with a `𝚺ᴬ₁`-presentation and the disjunction property has the numerical
existence property.
-/

namespace FFL.FirstOrder

open FFL.Entailment ProvabilityAbstraction Arithmetic Bootstrapping HeytingArithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Theoryᵢ

variable {T : ArithmeticTheoryᵢ} [𝗛𝗔 ⪯ T]

private lemma exists_provable_subst_numeral_of_imp_lt [Disjunctive T] {φ χ : Semisentenceᵢ ℒₒᵣ 1}
    {m : ℕ} (h : T ⊢ ∃¹ (φ ⋏ χ)) (hχ : T ⊢ ∀¹* (χ 🡒 (“x. x < ↑m” : ArithmeticSemisentence 1)ⁱ)) :
    ∃ n : ℕ, T ⊢ φ/[↑n] := by
  induction m generalizing χ with
  | zero =>
    have h₁ : T ⊢ ∀¹* ((“x. x < ↑0” : ArithmeticSemisentence 1)ⁱ 🡒 ⊥) := by
      apply WeakerThan.pbl (𝓢 := 𝗛𝗔)
      simpa using provable_imp_of_models (k := 1) (φ := “x. x < ↑0”) (ψ := ⊥) (by simp)
        fun V _ _ x h ↦ by simp at h
    have h₂ : T ⊢ ⊥ := by
      apply complete
      intro K hK x
      obtain ⟨a, ha, -, h⟩ := K.sound_theory h hK x
      have hb : ∀ i, ![a] i ∈ K.Domain x := by simpa using ha
      exact provable_allClosure_imp_iff_kripke.mp h₁ K hK x _ hb <|
        provable_allClosure_imp_iff_kripke.mp hχ K hK x _ hb h
    exact ⟨0, of_O h₂⟩
  | succ m ih =>
    have h₁ : T ⊢ ∀¹* ((“x. x < ↑(m + 1)” : ArithmeticSemisentence 1)ⁱ 🡒
        (“x. x < ↑m” : ArithmeticSemisentence 1)ⁱ ⋎ (“x. x = ↑m” : ArithmeticSemisentence 1)ⁱ) := by
      apply WeakerThan.pbl (𝓢 := 𝗛𝗔)
      simpa using provable_imp_of_models (k := 1) (φ := “x. x < ↑(m + 1)”)
        (ψ := “x. x < ↑m ∨ x = ↑m”) (by simp) fun V _ _ x h ↦ by
          have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_provably_subtheory V 𝗣𝗔⁻ 𝗜𝚺₁ inferInstance
          simpa [le_iff_lt_or_eq] using h
    have h₂ := WeakerThan.pbl (𝓣 := T) <| provable_allClosure_eq_imp_subst_iff (T := 𝗛𝗔)
      (fun σ h ↦ .inl (.equal σ h)) φ (m := 1) ![#0] ![↑m]
    have e₁ : φ/[#0] = φ := by simp [Rewriting.subst]
    have e₂ : (φ/[↑m] : Semisentenceᵢ ℒₒᵣ 1) = (φ/[↑m] : Sentenceᵢ ℒₒᵣ)/[] := by
      simp [Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst]
    rw [e₁, e₂] at h₂
    have h₃ : T ⊢ (∃¹ (φ ⋏ (“x. x < ↑m” : ArithmeticSemisentence 1)ⁱ)) ⋎ φ/[↑m] := by
      apply complete
      intro K hK x
      obtain ⟨a, ha, hφ, h⟩ := K.sound_theory h hK x
      have hb : ∀ i, ![a] i ∈ K.Domain x := by simpa using ha
      have h := provable_allClosure_imp_iff_kripke.mp h₁ K hK x _ hb <|
        provable_allClosure_imp_iff_kripke.mp hχ K hK x _ hb h
      rcases h with h | h
      · exact .inl ⟨a, ha, hφ, h⟩
      · right
        have h := provable_allClosure_imp_iff_kripke.mp h₂ K hK x _ hb <| by
          simpa [Semiformula.Operator.eq_def] using h
        simpa using (Kripke.Structure.Forces.iff.mp h x (K.rel_refl x)).mp hφ
    rcases disjunctive h₃ with h | h
    · exact ih h <| WeakerThan.pbl <| provable_imp_of_models (by simp) fun _ _ _ _ h ↦ h
    · exact ⟨m, h⟩

variable (T) [T.Presentation 𝚺 1] [Disjunctive T]

/-- A consistent theory with the disjunction property is sound for `𝚺ᴬ₁` sentences. -/
theorem hierarchyClassicalSoundOn_sigma1_of_disjunctive [Consistent T] :
    T.HierarchyClassicalSoundOn 𝚺 1 where
  sound {π} h hπ := by
    obtain ⟨α, β, h'⟩ := exists_sigma1_comparison_or T hπ
    obtain ⟨σ, τ, eσ, eτ⟩ := exists_fixedpoint_pair α.valⁱ β.valⁱ
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h' σ τ
    simp only [Rewriting.subst, ← Semiformula.toIntuitionistic_rew] at eσ eτ h₁ h₂ h₃ h₄
    generalize (Rew.subst ![⌜σ⌝, ⌜τ⌝] ▹ α.val)ⁱ = φ at *
    generalize (Rew.subst ![⌜σ⌝, ⌜τ⌝] ▹ β.val)ⁱ = ψ at *
    have hc (hφ : T ⊢ φ) (hψ : T ⊢ ψ) : False :=
      unprovable_bot <| WeakerThan.pbl h₃ ⨀ K_intro hφ hψ
    have h₅ : T ⊢ φ ⋎ ψ := WeakerThan.pbl h₄ ⨀ (or₁ ⨀ (or₂ ⨀ h))
    rcases disjunctive h₅ with hφ | hψ
    · have h₆ : 𝗛𝗔 ⊢ 𝔅[T] σ :=
        provable_standardProvability_iff.mpr <| WeakerThan.pbl (K_right eσ) ⨀ hφ
      rcases disjunctive (h₄ ⨀ (or₂ ⨀ h₆)) with h₇ | h₇
      · rcases disjunctive (h₁ ⨀ h₇) with h₈ | h₈
        · have hτ : T ⊢ τ := provable_standardProvability_iff.mp h₈
          exact (hc hφ <| WeakerThan.pbl (K_left eτ) ⨀ hτ).elim
        · exact ArithmeticTheoryᵢ.ClassicalSoundOn.sound h₈ hπ
      · exact (hc hφ <| WeakerThan.pbl h₇).elim
    · have h₆ : 𝗛𝗔 ⊢ 𝔅[T] τ :=
        provable_standardProvability_iff.mpr <| WeakerThan.pbl (K_right eτ) ⨀ hψ
      rcases disjunctive (h₄ ⨀ (or₁ ⨀ (or₁ ⨀ h₆))) with h₇ | h₇
      · exact (hc (WeakerThan.pbl h₇) hψ).elim
      · have hσ : T ⊢ σ := provable_standardProvability_iff.mp <| h₂ ⨀ h₇
        exact (hc (WeakerThan.pbl (K_left eσ) ⨀ hσ) hψ).elim

omit [𝗛𝗔 ⪯ T] [Disjunctive T] in
private lemma exists_fixedpoint_bounded (φ : Semisentenceᵢ ℒₒᵣ 1) :
    ∃ (σ : Sentenceᵢ ℒₒᵣ) (δ : ArithmeticSemisentence 1), ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 δ ∧
      𝗛𝗔 ⊢ σ 🡘 ∃¹ (φ ⋏ (∼δ)ⁱ) ∧ 𝗛𝗔 ⊢ ∀¹* (δⁱ 🡒 (𝔅[T] σ)/[]) ∧
      (T ⊢ σ → ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* ((∼δ)ⁱ 🡒 (“x. x < ↑m” : ArithmeticSemisentence 1)ⁱ)) := by
  let π : ArithmeticSemisentence 1 := fefermanProvableᵢ (Presentation.formula T).val
  obtain ⟨θ, hθ⟩ := ISigma1.exists_matrix_provable (φ := π)
    (hierarchy_fefermanProvableᵢ (Presentation.formula T).sigma_prop)
  let δ : ArithmeticSemisentence 2 := “x c. ∃ w <⁺ x, !θ.val w c”
  let χ : Semisentenceᵢ ℒₒᵣ 1 := ∃¹ (φ/[#0] ⋏ (∼δ)ⁱ)
  let σ := fixedpoint χ
  have hM (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
      FefermanProvableᵢ (Presentation.formula T).val (⌜σ⌝ : V) ↔ ∃ w, V ⊧/![w, ⌜σ⌝] θ.val := by
    simpa [π] using models_iff_of_provable_iff hθ V ![⌜σ⌝]
  let δ₁ : ArithmeticSemisentence 1 := δ/[#0, ⌜σ⌝]
  use σ, δ₁
  and_intros
  · simp [δ₁, δ]
  · have h := diagonal χ
    have e₁ : (Rew.subst ![⌜σ⌝] : Rew ℒₒᵣ Empty 1 Empty 0).q = Rew.subst ![#0, ⌜σ⌝] := by
      simp [Rew.q_subst, Matrix.fun_eq_vec_two]
    have e₂ : (Rew.subst ![#0, ⌜σ⌝] : Rew ℒₒᵣ Empty 2 Empty 1).comp (Rew.subst ![#0]) =
        Rew.id := by
      ext x
      · simp [Rew.comp_app]
      · exact x.elim
    have e₃ : Rew.subst ![#0, ⌜σ⌝] ▹ (∼δ)ⁱ = (∼δ₁)ⁱ := by
      rw [← Semiformula.toIntuitionistic_rew, LogicalConnective.HomClass.map_neg]
    have e : χ/[⌜σ⌝] = ∃¹ (φ ⋏ (∼δ₁)ⁱ) := by
      simp [χ, Rewriting.subst, e₁, e₂, e₃, ← TransitiveRewriting.comp_app]
    rwa [← e]
  · have h := provable_imp_of_models (φ := δ₁) (ψ := π/[⌜σ⌝])
      (by simp [π, hierarchy_fefermanProvableᵢ (Presentation.formula T).sigma_prop])
      fun V _ _ x h ↦ by
        have h : ∃ w ≤ x 0, V ⊧/![w, ⌜σ⌝] θ.val := by simpa [δ₁, δ] using h
        obtain ⟨w, -, h⟩ := h
        simpa [π] using (hM V).mpr ⟨w, h⟩
    have e : (𝔅[T] σ)/[] = (π/[⌜σ⌝] : ArithmeticSemisentence 1)ⁱ := by
      simp [π, fefermanProvability, Provabilityᵢ.pr, Rewriting.subst,
        Semiformula.toIntuitionistic_rew, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst]
    rwa [e]
  · intro h
    obtain ⟨m, hm⟩ := (hM ℕ).mp <| fefermanProvableᵢ_formula_iff.mpr h
    use m
    apply provable_imp_of_models (by simp)
    intro V _ _ x h
    have h : ∀ w ≤ x 0, ¬V ⊧/![w, ⌜σ⌝] θ.val := by simpa [δ₁, δ] using h
    have h₁ : V↓[ℒₒᵣ] ⊧ θ.val/[↑m, ⌜σ⌝] :=
      nat_extention_sigmaOne V (by simp) <| by simpa [models_iff] using hm
    have h₂ : V ⊧/![↑m, ⌜σ⌝] θ.val := by simpa [models_iff] using h₁
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ModelsTheory.of_provably_subtheory V 𝗣𝗔⁻ 𝗜𝚺₁ inferInstance
    suffices x 0 < ↑m by simpa using this
    by_contra! hx
    exact h _ hx h₂

/-- The numerical existence property of theories with the disjunction property. No soundness is
assumed.

- [Fri75] -/
theorem exists_provable_subst_numeral_of_disjunctive {φ : Semisentenceᵢ ℒₒᵣ 1} (h : T ⊢ ∃¹ φ) :
    ∃ n : ℕ, T ⊢ φ/[↑n] := by
  by_cases hT : T ⊢ ⊥
  · exact ⟨0, of_O hT⟩
  have : Consistent T := consistent_iff_unprovable_bot.mpr hT
  have := hierarchyClassicalSoundOn_sigma1_of_disjunctive T
  obtain ⟨σ, δ, hδ, hσ, h₁, h₂⟩ := exists_fixedpoint_bounded T φ
  have h₃ : T ⊢ ∀¹* (δⁱ ⋎ (∼δ)ⁱ) := WeakerThan.pbl <| provable_toIntuitionistic_or_neg hδ
  have h₄ : T ⊢ 𝔅[T] σ ⋎ (∃¹ (φ ⋏ (∼δ)ⁱ)) := by
    apply complete
    intro K hK x
    obtain ⟨a, ha, hφ⟩ := K.sound_theory h hK x
    have hb : ∀ i, ![a] i ∈ K.Domain x := by simpa using ha
    rcases provable_allClosure_iff_kripke.mp h₃ K hK x _ hb with h | h
    · left
      simpa using provable_allClosure_imp_iff_kripke.mp (WeakerThan.pbl h₁) K hK x _ hb h
    · exact .inr ⟨a, ha, hφ, h⟩
  have h₅ : T ⊢ σ := by
    rcases disjunctive h₄ with h | h
    · exact Provabilityᵢ.Reflection.refl (𝔅 := 𝔅[T]) h
    · exact WeakerThan.pbl (K_right hσ) ⨀ h
  obtain ⟨m, hm⟩ := h₂ h₅
  have h₆ : T ⊢ ∃¹ (φ ⋏ (∼δ)ⁱ) := WeakerThan.pbl (K_left hσ) ⨀ h₅
  exact exists_provable_subst_numeral_of_imp_lt h₆ <| WeakerThan.pbl hm

end Theoryᵢ

end FFL.FirstOrder
