module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Conservativity
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Slash
public import Foundation.Meta.IntProver

@[expose] public section
/-!
# The `Σ₁` sentences decided by `𝗛𝗔`

For a `Σ₁` sentence `σ`, `𝗛𝗔` proves that the Friedman translation of `σⁱ` by `A` is equivalent to
`σⁱ ⋎ A`. Hence `𝗛𝗔` proves `σⁱ ⋎ ∼σⁱ` if and only if it proves `∼∼σⁱ 🡒 σⁱ`, if and only if `𝗣𝗔`
proves `σ` or `∼σ`.
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting Theoryᵢ

namespace HeytingArithmetic

private lemma derivable_friedman_ball_imp_or {θ X : Semipropositionᵢ ℒₒᵣ 1}
    {A : Propositionᵢ ℒₒᵣ} {s : SyntacticTerm ℒₒᵣ}
    (h : ⦃(free X)⦄ ⊢ᴵ[𝗛𝗔] some (free θ ⋎ shift A)) :
    ⦃∀¹ (((ᵢ“x. x < !!(Rew.bShift s)” ⋎ Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) ⋎ X)⦄
      ⊢ᴵ[𝗛𝗔] some ((∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ)) ⋎ A) := by
  set χ : Propositionᵢ ℒₒᵣ :=
    ∀¹ (((ᵢ“x. x < !!(Rew.bShift s)” ⋎ Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) ⋎ X) with hχ
  set B : Propositionᵢ ℒₒᵣ := ∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ) with hB
  have hH : ⦃χ⦄ ⊢ᴵ[𝗛𝗔] some (ballDNHyp θ (B ⋎ A) s) := by
    apply Derivable.all_intro
    rw [free_ballMatrix]
    simp only [LogicalConnective.HomClass.map_imply, free_bShift]
    apply Derivable.imply_intro
    apply Derivable.imply_intro
    set Δ : LJ.Sequent ℒₒᵣ :=
      ⦃χ⦄⁺ + ⦃ᵢ“&0 < !!(Rew.shift s)”⦄ + ⦃free θ 🡒 shift (B ⋎ A)⦄ with hΔ
    have hχ' : Δ ⊢ᴵ[𝗛𝗔] some (shift χ) :=
      .of_mem (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
        (Multiset.mem_map_of_mem _ (by simp))))))
    rw [hχ, Rewriting.app_all, Rew.q_shift] at hχ'
    have hbody := hχ'.all_elim &0
    rw [app_subst_fbar_zero_comp_shift_eq_free] at hbody
    have e : (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0) (Rew.bShift s) = Rew.shift s := by
      rw [← Rew.comp_app, Rew.bShift_free_eq_shift]
    simp only [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_or,
      free_bShift] at hbody
    apply hbody.or_elim
    · rw [show shift (B ⋎ A) = shift B ⋎ shift A by simp]
      apply Derivable.or_intro_right
      apply Derivable.mp (.assumption _ _)
      apply Derivable.or_intro_left
      apply Derivable.of_mem
      simp [hΔ, rew_rel, Matrix.fun_eq_vec_two, e]
    · apply Derivable.or_elim ((Derivable.assumption _ _).cutOne h)
      · exact .mp (φ := free θ) (.of_mem (by simp [hΔ])) (.assumption _ _)
      · rw [show shift (B ⋎ A) = shift B ⋎ shift A by simp]
        exact .or_intro_right (.assumption _ _)
  apply (hH.cutOne (derivable_ball_dn θ (B ⋎ A) s)).mp
  apply Derivable.imply_intro
  exact .or_intro_left (derivable_all_not_lt_or (.assumption _ _))

private lemma derivable_friedman_exs_imp_or {θ X : Semipropositionᵢ ℒₒᵣ 1}
    {A : Propositionᵢ ℒₒᵣ}
    (h : ⦃(free X)⦄ ⊢ᴵ[𝗛𝗔] some (free θ ⋎ shift A)) :
    ⦃∃¹ X⦄ ⊢ᴵ[𝗛𝗔] some ((∃¹ θ) ⋎ A) := by
  have hE : ⦃∃¹ X⦄ ⊢ᴵ[𝗛𝗔] some (∃¹ X) := .of_mem (by simp)
  apply (hE.trans_lj (LJ.Derivation.exsImp X ((∃¹ θ) ⋎ A))).mp
  apply Derivable.all_intro
  simp only [LogicalConnective.HomClass.map_imply, free_bShift]
  apply Derivable.imply_intro
  apply Derivable.or_elim ((Derivable.assumption _ _).cutOne h)
  · rw [show shift ((∃¹ θ) ⋎ A) = shift (∃¹ θ) ⋎ shift A by simp]
    apply Derivable.or_intro_left
    rw [Rewriting.app_exs, Rew.q_shift]
    apply Derivable.exs_intro &0
    rw [app_subst_fbar_zero_comp_shift_eq_free]
    exact .assumption _ _
  · rw [show shift ((∃¹ θ) ⋎ A) = shift (∃¹ θ) ⋎ shift A by simp]
    exact .or_intro_right (.assumption _ _)

private lemma derivable_friedman_imp_or_of_rew {n : ℕ} {φ : ArithmeticSemiproposition n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (ω : Rew ℒₒᵣ ℕ n ℕ 0) (A : Propositionᵢ ℒₒᵣ) :
    ⦃((ω ▹ φ)ⁱ)^[A]⦄ ⊢ᴵ[𝗛𝗔] some ((ω ▹ φ)ⁱ ⋎ A) := by
  revert ω A
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum n =>
    intro ω A
    apply Derivable.or_intro_left
    simp only [LogicalConnective.HomClass.map_top, Semiformula.toIntuitionistic_verum]
    exact .imply_intro (.of_mem (by simp))
  | falsum n =>
    intro ω A
    exact .or_intro_right (.of_mem (by simp))
  | rel n k r v =>
    intro ω A
    exact .of_mem (by simp)
  | nrel n k r v =>
    intro ω A
    simp only [Semiformula.rew_nrel, Semiformula.toIntuitionistic_nrel, neg_def,
      friedmanTranslation_imp, friedmanTranslation_rel, friedmanTranslation_falsum]
    apply Derivable.or_elim (derivable_rel_or_not_rel r (fun i ↦ ω (v i)) _)
    · apply Derivable.or_intro_right
      apply Derivable.mp (φ := rel r (fun i ↦ ω (v i)) ⋎ A) (.of_mem (by simp))
      exact .or_intro_left (.assumption _ _)
    · exact .or_intro_left (.of_mem (by simp [neg_def]))
  | and n φ ψ _ _ ihφ ihψ =>
    intro ω A
    simp only [LogicalConnective.HomClass.map_and, Semiformula.toIntuitionistic_and,
      friedmanTranslation_and]
    have h : ⦃((ω ▹ φ)ⁱ)^[A] ⋏ ((ω ▹ ψ)ⁱ)^[A]⦄ ⊢ᴵ[𝗛𝗔]
        some (((ω ▹ φ)ⁱ ⋎ A) ⋏ ((ω ▹ ψ)ⁱ ⋎ A)) :=
      have hX : ⦃((ω ▹ φ)ⁱ)^[A] ⋏ ((ω ▹ ψ)ⁱ)^[A]⦄ ⊢ᴵ[𝗛𝗔]
          some (((ω ▹ φ)ⁱ)^[A] ⋏ ((ω ▹ ψ)ⁱ)^[A]) := .of_mem (by simp)
      .and_intro (hX.and_left.cutOne (ihφ ω A)) (hX.and_right.cutOne (ihψ ω A))
    exact h.trans_lj (LJ.Derivation.andOrDistrib _ _ _)
  | or n φ ψ _ _ ihφ ihψ =>
    intro ω A
    simp only [LogicalConnective.HomClass.map_or, Semiformula.toIntuitionistic_or,
      friedmanTranslation_or]
    have h : ⦃((ω ▹ φ)ⁱ)^[A] ⋎ ((ω ▹ ψ)ⁱ)^[A]⦄ ⊢ᴵ[𝗛𝗔]
        some (((ω ▹ φ)ⁱ ⋎ A) ⋎ ((ω ▹ ψ)ⁱ ⋎ A)) := by
      apply Derivable.or_elim (φ := ((ω ▹ φ)ⁱ)^[A]) (ψ := ((ω ▹ ψ)ⁱ)^[A]) (.of_mem (by simp))
      · exact .or_intro_left ((Derivable.assumption _ _).cutOne (ihφ ω A))
      · exact .or_intro_right ((Derivable.assumption _ _).cutOne (ihψ ω A))
    exact h.trans_lj (LJ.Derivation.orOrCollapse _ _ _)
  | ball R hR n t φ _ ih =>
    intro ω A
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    have h := derivable_friedman_ball_imp_or (θ := (ω.q ▹ φ)ⁱ)
      (X := ((ω.q ▹ φ)ⁱ)^[Rew.bShift ▹ A]) (A := A) (s := ω t) <| by
        simpa [free, ← TransitiveRewriting.comp_app, free_friedmanTranslation,
          Semiformula.toIntuitionistic_rew, Rew.bShift_free_eq_shift,
          Semiformulaᵢ.rew_friedmanTranslation] using ih (Rew.free.comp ω.q) (shift A)
    simpa [Semiformula.ball_eq, Semiformula.imp_eq, Semiformula.Operator.lt_def,
      Semiformula.rew_rel, Semiformula.rew_nrel, Matrix.fun_eq_vec_two, neg_def] using h
  | exs n φ _ ih =>
    intro ω A
    have h := derivable_friedman_exs_imp_or (θ := (ω.q ▹ φ)ⁱ)
      (X := ((ω.q ▹ φ)ⁱ)^[Rew.bShift ▹ A]) (A := A) <| by
        simpa [free, ← TransitiveRewriting.comp_app, free_friedmanTranslation,
          Semiformula.toIntuitionistic_rew, Rew.bShift_free_eq_shift,
          Semiformulaᵢ.rew_friedmanTranslation] using ih (Rew.free.comp ω.q) (shift A)
    simpa using h
  | operator R hR n t =>
    intro ω A
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    exact .of_mem (by simp [Semiformula.Operator.lt_def])

/-- For a `𝚺ᴬ₁` formula `φ`, `𝗛𝗔` proves that the Friedman translation of `φⁱ` by `A` is equivalent
to `φⁱ ⋎ A`, where `φ` and `A` may share free variables.

- [Vis82] -/
theorem provable_allClosure_friedmanTranslation_toIntuitionistic_iff {n : ℕ}
    {φ : ArithmeticSemisentence n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (A : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (φⁱ^[A] 🡘 φⁱ ⋎ A) := by
  rw [provable_allClosure_iff]
  simp only [Rewriting.emb, Rewriting.subst, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or, LogicalConnective.iff,
    Semiformulaᵢ.rew_friedmanTranslation, ← Semiformula.toIntuitionistic_rew]
  apply Derivable.and_intro <;> apply Derivable.imply_intro <;> rw [zero_add]
  · exact derivable_friedman_imp_or_of_rew (φ := Rewriting.emb φ) (by simpa using hφ) _ _
  · apply Derivable.or_elim (.of_mem (Multiset.mem_singleton_self _))
    · exact (Derivable.assumption _ _).trans_lj
        (LJ.Derivation.friedmanTranslationOfHasCoherentAntecedents _ _ (by simp))
    · exact (Derivable.assumption _ _).trans_lj (LJ.Derivation.friedmanTranslationIntro _ _)

variable {σ : ArithmeticSentence}

/-- For a `Σ₁` sentence `σ`, `𝗛𝗔` proves that the Friedman translation of `σⁱ` by `A` is equivalent
to `σⁱ ⋎ A`.

- [Vis82] -/
@[grind .]
theorem provable_friedmanTranslation_toIntuitionistic_iff (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ)
    (A : Sentenceᵢ ℒₒᵣ) : 𝗛𝗔 ⊢ (σⁱ)^[A] 🡘 σⁱ ⋎ A :=
  provable_allClosure_friedmanTranslation_toIntuitionistic_iff hσ A

/-- `σ` is equivalent in `𝗛𝗔` to the intuitionistic reading of a `𝚺ᴬ₁` sentence. The class is that
of `Hierarchy`, which contains the sentences with bounded quantifiers. -/
def IsSigma1 (σ : Sentenceᵢ ℒₒᵣ) : Prop :=
  ∃ ρ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ ∧ 𝗛𝗔 ⊢ σ 🡘 ρⁱ

@[simp, grind .]
lemma isSigma1_toIntuitionistic (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) : IsSigma1 σⁱ :=
  ⟨σ, hσ, Entailment.E_id⟩

@[simp, grind .]
lemma isSigma1_bot : IsSigma1 ⊥ := isSigma1_toIntuitionistic (σ := ⊥) (by simp)

namespace IsSigma1

variable {σ τ : Sentenceᵢ ℒₒᵣ}

@[grind →]
lemma of_provable_iff (h : 𝗛𝗔 ⊢ σ 🡘 τ) (hτ : IsSigma1 τ) : IsSigma1 σ :=
  have ⟨ρ, hρ, hτ⟩ := hτ
  ⟨ρ, hρ, Entailment.E_trans h hτ⟩

@[simp, grind .]
lemma and (hσ : IsSigma1 σ) (hτ : IsSigma1 τ) : IsSigma1 (σ ⋏ τ) :=
  have ⟨ρ₁, h₁, hσ⟩ := hσ
  have ⟨ρ₂, h₂, hτ⟩ := hτ
  ⟨ρ₁ ⋏ ρ₂, by simp [h₁, h₂], Entailment.EKK_of_E_of_E hσ hτ⟩

@[simp, grind .]
lemma or (hσ : IsSigma1 σ) (hτ : IsSigma1 τ) : IsSigma1 (σ ⋎ τ) :=
  have ⟨ρ₁, h₁, hσ⟩ := hσ
  have ⟨ρ₂, h₂, hτ⟩ := hτ
  ⟨ρ₁ ⋎ ρ₂, by simp [h₁, h₂], Entailment.EAA_of_E_of_E hσ hτ⟩

end IsSigma1

lemma provable_lem_of_provable_dne_sigma1 (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ)
    (h : 𝗛𝗔 ⊢ ∼∼σⁱ 🡒 σⁱ) : 𝗛𝗔 ⊢ σⁱ ⋎ ∼σⁱ := by
  have hF : 𝗛𝗔 ⊢ (((σⁱ)^[∼σⁱ] 🡒 ∼σⁱ) 🡒 ∼σⁱ) 🡒 (σⁱ)^[∼σⁱ] :=
    provable_friedmanTranslation (∼σⁱ) h
  have e := provable_friedmanTranslation_toIntuitionistic_iff hσ (∼σⁱ)
  have hA : 𝗛𝗔 ⊢ ((σⁱ)^[∼σⁱ] 🡒 ∼σⁱ) 🡒 ∼σⁱ := by int_prover [e]
  exact Entailment.K_left e ⨀ (hF ⨀ hA)

/-- For a `Σ₁` sentence `σ`, `𝗛𝗔` decides `σⁱ` if and only if it proves Markov's principle for `σⁱ`,
if and only if `𝗣𝗔` decides `σ`.

- [Tro73]
- [Vis82] -/
theorem provable_lem_sigma1_TFAE (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    [𝗛𝗔 ⊢ σⁱ ⋎ ∼σⁱ, 𝗛𝗔 ⊢ ∼∼σⁱ 🡒 σⁱ, 𝗣𝗔 ⊢ σ ∨ 𝗣𝗔 ⊢ ∼σ].TFAE := by
  tfae_have 1 → 2 := by
    intro h
    int_prover [h]
  tfae_have 2 → 1 := provable_lem_of_provable_dne_sigma1 hσ
  tfae_have 1 → 3 := by
    intro h
    rcases Entailment.Disjunctive.disjunctive h with h | h
    · left
      apply Theory.Proof.small_complete
      apply consequence_iff.mpr
      intro M _ _ hM
      simpa using models_toClassical_of_provable h hM
    · right
      apply Theory.Proof.small_complete
      apply consequence_iff.mpr
      intro M _ _ hM
      simpa [Semiformulaᵢ.neg_def] using models_toClassical_of_provable h hM
  tfae_have 3 → 1 := by
    rintro (h | h)
    · exact Entailment.A_intro_left (provable_of_peano_pi2 (k := 0) hσ h)
    · have h' : 𝗣𝗔 ⊢ σ 🡒 ⊥ := Entailment.N_iff_CO.mp h
      have hN := provable_imp_of_peano (k := 0) (φ := σ) (ψ := ⊥) (by simp) h'
      exact Entailment.A_intro_right hN
  tfae_finish

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
