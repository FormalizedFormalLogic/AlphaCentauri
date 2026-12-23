module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.BoundedQuantifier
public import AlphaCentauri.FirstOrder.Kripke.Completeness
public import AlphaCentauri.FirstOrder.Kripke.Truth
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Friedman
public import Foundation.FirstOrder.Arithmetic.Basic.Hierarchy

@[expose] public section
/-!
# Decidability of bounded formulas in `𝗛𝗔`

For a bounded formula `δ`, `𝗛𝗔` proves `δⁱ ⋎ (∼δ)ⁱ`, where `∼δ` is the classical negation of `δ`,
and `δⁱ ⋎ ∼δⁱ`, where `∼δⁱ` is the intuitionistic negation of `δⁱ`.
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting InductionCalculus

namespace HeytingArithmetic

private lemma derivable_ball_or_bexs {θ θ' : Semipropositionᵢ ℒₒᵣ 1} {s : SyntacticTerm ℒₒᵣ}
    (h : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (free θ ⋎ free θ')) :
    0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ)) ⋎
      (∃¹ (ᵢ“x. x < !!(Rew.bShift s)” ⋏ θ'))) := by
  set D : Propositionᵢ ℒₒᵣ := (∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ)) ⋎
    (∃¹ (ᵢ“x. x < !!(Rew.bShift s)” ⋏ θ')) with hD
  have h₁ : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDNHyp θ D s) := by
    apply Derivable.all_intro
    rw [free_ballMatrix]
    simp only [LogicalConnective.HomClass.map_imply, free_bShift]
    apply Derivable.imply_intro
    apply Derivable.imply_intro
    apply Derivable.or_elim (h.of_empty _)
    · exact .mp (φ := free θ) (.of_mem (by simp)) (.assumption _ _)
    · rw [hD]
      simp only [LogicalConnective.HomClass.map_or, Rewriting.app_exs, Rew.q_shift]
      apply Derivable.or_intro_right
      apply Derivable.exs_intro &0
      rw [app_subst_fbar_zero_comp_shift_eq_free]
      have e : (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0) (Rew.bShift s) = Rew.shift s := by
        rw [← Rew.comp_app, Rew.bShift_free_eq_shift]
      simp only [LogicalConnective.HomClass.map_and]
      apply Derivable.and_intro _ (.assumption _ _)
      apply Derivable.of_mem
      simp [rew_rel, Matrix.fun_eq_vec_two, e]
  apply (h₁.cutOne (derivable_ball_dn θ D s)).mp
  apply Derivable.imply_intro
  exact .or_intro_left (derivable_all_not_lt_or (.assumption _ _))

private lemma toIntuitionistic_rew_free_comp {n : ℕ} (ω : Rew ℒₒᵣ ℕ n ℕ 0)
    (χ : ArithmeticSemiproposition (n + 1)) :
    ((Rew.free.comp ω.q) ▹ χ)ⁱ = free (ω.q ▹ χ)ⁱ := by
  rw [TransitiveRewriting.comp_app, ← Semiformula.toIntuitionistic_free]

private lemma derivable_or_neg_of_rew {n : ℕ} {φ : ArithmeticSemiproposition n}
    (hφ : ℬ[<, ℒₒᵣ].Closure φ) (ω : Rew ℒₒᵣ ℕ n ℕ 0) :
    0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((ω ▹ φ)ⁱ ⋎ (ω ▹ ∼φ)ⁱ) := by
  revert ω
  induction hφ with
  | verum n =>
    intro ω
    apply Derivable.or_intro_left
    simp only [LogicalConnective.HomClass.map_top, Semiformula.toIntuitionistic_verum]
    exact ⟨.verum⟩
  | falsum n =>
    intro ω
    apply Derivable.or_intro_right
    simp only [LogicalNeutral.DeMorgan.falsum, LogicalConnective.HomClass.map_top,
      Semiformula.toIntuitionistic_verum]
    exact ⟨.verum⟩
  | rel r v =>
    intro ω
    simp
  | nrel r v =>
    intro ω
    apply Derivable.or_elim (derivable_rel_or_not_rel r (ω ∘ v) 0)
    · exact .or_intro_right (.of_mem (by simp))
    · exact .or_intro_left (.of_mem (by simp))
  | @and n φ ψ _ _ ihφ ihψ =>
    intro ω
    simp only [LogicalConnective.DeMorgan.and, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, Semiformula.toIntuitionistic_and,
      Semiformula.toIntuitionistic_or]
    apply Derivable.or_elim (ihφ ω)
    · apply Derivable.or_elim ((ihψ ω).of_empty _)
      · exact .or_intro_left (.and_intro (.of_mem (by simp)) (.assumption _ _))
      · exact .or_intro_right (.or_intro_right (.assumption _ _))
    · exact .or_intro_right (.or_intro_left (.assumption _ _))
  | @or n φ ψ _ _ ihφ ihψ =>
    intro ω
    simp only [LogicalConnective.DeMorgan.or, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, Semiformula.toIntuitionistic_and,
      Semiformula.toIntuitionistic_or]
    apply Derivable.or_elim (ihφ ω)
    · exact .or_intro_left (.or_intro_left (.assumption _ _))
    · apply Derivable.or_elim ((ihψ ω).of_empty _)
      · exact .or_intro_left (.or_intro_right (.assumption _ _))
      · exact .or_intro_right (.and_intro (.of_mem (by simp)) (.assumption _ _))
  | @ball n R φ t hR ht _ ih =>
    intro ω
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    have h := derivable_ball_or_bexs (θ := (ω.q ▹ φ)ⁱ) (θ' := (ω.q ▹ ∼φ)ⁱ) (s := ω t) <| by
      simpa only [toIntuitionistic_rew_free_comp] using ih (Rew.free.comp ω.q)
    simpa [Semiformula.ball_eq, Semiformula.bexs_eq, Semiformula.imp_eq,
      Semiformula.Operator.lt_def, Semiformula.rew_rel, Semiformula.rew_nrel,
      Matrix.fun_eq_vec_two, neg_def] using h
  | @bexs n R φ t hR ht _ ih =>
    intro ω
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    have h := derivable_ball_or_bexs (θ := (ω.q ▹ ∼φ)ⁱ) (θ' := (ω.q ▹ φ)ⁱ) (s := ω t) <| by
      have h : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
          some (free (ω.q ▹ φ)ⁱ ⋎ free (ω.q ▹ ∼φ)ⁱ) := by
        simpa only [toIntuitionistic_rew_free_comp] using ih (Rew.free.comp ω.q)
      apply Derivable.or_elim h
      · exact .or_intro_right (.assumption _ _)
      · exact .or_intro_left (.assumption _ _)
    apply Derivable.or_elim h
    · apply Derivable.or_intro_right
      apply Derivable.of_mem
      simp [Semiformula.bexs_eq, Semiformula.Operator.lt_def, Matrix.fun_eq_vec_two, neg_def]
    · apply Derivable.or_intro_left
      apply Derivable.of_mem
      simp [Semiformula.bexs_eq, Semiformula.Operator.lt_def, Matrix.fun_eq_vec_two]

variable {Γ : Polarity} {k : ℕ} {δ : ArithmeticSemisentence k}

/-- `𝗛𝗔` proves that a bounded formula or its classical negation holds. -/
@[grind .]
theorem provable_toIntuitionistic_or_neg (hδ : ℬ[<, ℒₒᵣ].Hierarchy Γ 0 δ) :
    𝗛𝗔 ⊢ ∀¹* (δⁱ ⋎ (∼δ)ⁱ) := by
  apply provable_allClosure_of_derivable
  have h := derivable_or_neg_of_rew (φ := (Rewriting.emb δ : ArithmeticSemiproposition k))
    (Bounding.Closure.rew _ (Bounding.Hierarchy.zero_iff_bounded.mp hδ))
    (Rew.subst fun i ↦ &(i : ℕ))
  rw [← LogicalConnective.HomClass.map_neg] at h
  simpa only [Rewriting.subst, LogicalConnective.HomClass.map_or,
    Semiformula.toIntuitionistic_rew, Semiformula.toIntuitionistic_emb] using h

/-- Bounded formulas are decidable in `𝗛𝗔`. -/
@[grind .]
theorem provable_toIntuitionistic_or_not (hδ : ℬ[<, ℒₒᵣ].Hierarchy Γ 0 δ) :
    𝗛𝗔 ⊢ ∀¹* (δⁱ ⋎ ∼δⁱ) := by
  apply Theoryᵢ.complete
  intro K hK w
  apply Kripke.Structure.Forces.allClosure
  intro v _ bv hbv
  have h := Kripke.Structure.Forces.of_allClosure
    (K.sound_theory (provable_toIntuitionistic_or_neg hδ) hK v) hbv
  rcases h with h | h
  · exact .inl h
  · right
    intro u hu h'
    apply Kripke.Structure.Forces.not_toIntuitionistic_neg
      (bv := fun i ↦ ⟨bv i, K.domain_antimonotone hu (hbv i)⟩) (fv := Empty.elim) (φ := δ)
    · convert h'
    · convert h.monotone hbv (by simp) hu

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
