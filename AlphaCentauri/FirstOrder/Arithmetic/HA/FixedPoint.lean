module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Coding
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Conservativity
public import AlphaCentauri.FirstOrder.Incompleteness.ProvabilityAbstraction.Intuitionistic.Basic

@[expose] public section
/-!
# The diagonal lemma for `𝗛𝗔`

Every intuitionistic formula with one variable has a fixed point in `𝗛𝗔`.
-/

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open ProvabilityAbstraction Bootstrapping Bootstrapping.Arithmetic

noncomputable def diag (θ : Semisentenceᵢ ℒₒᵣ 1) : Semisentenceᵢ ℒₒᵣ 1 :=
  ∀¹ ((ssnumᵢ.val ⇜ ![#0, #1, #1])ⁱ 🡒 θ ⇜ ![#0])

noncomputable def fixedpoint (θ : Semisentenceᵢ ℒₒᵣ 1) : Sentenceᵢ ℒₒᵣ :=
  (diag θ)/[⌜diag θ⌝]

private lemma diag_subst (φ : ArithmeticSemisentence 3) (θ : Semisentenceᵢ ℒₒᵣ 1)
    (t : ClosedSemiterm ℒₒᵣ 0) :
    (∀¹ ((φ ⇜ ![#0, #1, #1])ⁱ 🡒 θ ⇜ ![#0]))/[t] =
      ∀¹ ((φ ⇜ ![#0, Rew.bShift t, Rew.bShift t])ⁱ 🡒 θ) := by
  have h₀ : (Rew.subst ![t]).q #1 = Rew.bShift t := Rew.q_bvar_succ (Rew.subst ![t]) 0
  have h₁ : (Rew.subst ![t]).q.comp (Rew.subst ![#0, #1, #1]) =
      Rew.subst ![#0, Rew.bShift t, Rew.bShift t] := by
    ext x
    · match x with
      | 0 => simp [Rew.comp_app]
      | 1 | 2 => simpa [Rew.comp_app] using h₀
    · exact x.elim
  have h₂ : (Rew.subst ![t]).q.comp (Rew.subst ![#0]) = Rew.id := by
    ext x
    · cases x using Fin.cases <;> simp [Rew.comp_app]
    · exact x.elim
  simp [Rewriting.subst, Semiformula.toIntuitionistic_rew, ← TransitiveRewriting.comp_app, h₁, h₂]

/-- The diagonal lemma.

- [Vis82] -/
theorem diagonal (θ : Semisentenceᵢ ℒₒᵣ 1) : 𝗛𝗔 ⊢ fixedpoint θ 🡘 θ/[⌜fixedpoint θ⌝] := by
  let γ : ArithmeticSemisentence 1 :=
    ssnumᵢ.val ⇜ ![#0, Rew.bShift ⌜diag θ⌝, Rew.bShift ⌜diag θ⌝]
  have hγ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (y : V) :
      V ⊧/![y] γ ↔ y = ⌜fixedpoint θ⌝ := by
    simp [γ, fixedpoint, substNumeralᵢ_app_quote]
  have e : fixedpoint θ = ∀¹ (γⁱ 🡒 θ) := diag_subst _ _ _
  nth_rewrite 1 [e]
  have hEQ : 𝗘𝗤ᵢ ℒₒᵣ ⊆ (𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]).theory := fun σ h ↦ .equal σ h
  apply provable_iff.mpr
  apply InductionCalculus.provable_all_imply_iff hEQ <;> apply provable_iff.mp
  · have h : 𝗛𝗔 ⊢ (γ/[⌜fixedpoint θ⌝])ⁱ :=
      provable_of_models_sigma1 (by simp [γ]) (by simp [models_iff, hγ])
    simpa [Rewriting.subst, Semiformula.toIntuitionistic_rew] using h
  · have h : 𝗣𝗔 ⊢ ∀¹* (γ 🡒 “x. x = !!(⌜fixedpoint θ⌝)”) :=
      complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ by
        have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ 𝗣𝗔 inferInstance
        simp [models_iff, hγ, allClosure_succ]
    simpa [allClosure_succ, Semiformula.Operator.eq_def] using
      provable_imp_of_peano (k := 1) (by simp) h

noncomputable instance : Diagonalizationᵢ 𝗛𝗔 where
  fixedpoint := fixedpoint
  diag := diagonal

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
