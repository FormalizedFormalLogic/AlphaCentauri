module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.BoundedQuantifier
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Friedman
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.NegativeTranslation
public import AlphaCentauri.FirstOrder.LJ.GödelGentzen
public import Foundation.FirstOrder.Arithmetic.R0.Basic
public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Friedman
public import Foundation.FirstOrder.Arithmetic.Basic.Hierarchy
public import Foundation.FirstOrder.LJ.GoedelGentzen

@[expose] public section
/-!
# Conservativity of `𝗣𝗔` over `𝗛𝗔`

If `𝗣𝗔` proves `∀ x, φ x → ψ x` for a `Σ₁` formula `ψ`, then `𝗛𝗔` proves the intuitionistic
reading of it. Hence `𝗣𝗔` is `Π₂`-conservative over `𝗛𝗔`, `𝗛𝗔` proves every true
`Σ₁` sentence, and `𝗛𝗔` is closed under Markov's rule for `Σ₁` formulas.
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting Theoryᵢ

namespace HeytingArithmetic

/-! ## `Σ₁` formulas -/

private lemma derivable_dn_of_friedman_rel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (v : Fin k → SyntacticTerm ℒₒᵣ) (A : Propositionᵢ ℒₒᵣ) :
    ⦃((rel r v ⋎ A) 🡒 A) 🡒 A⦄ ⊢ᴵ[𝗛𝗔] some ((rel r v 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  apply Derivable.mp (φ := (rel r v ⋎ A) 🡒 A) (.of_mem (Multiset.mem_add.mpr (.inl (by simp))))
  apply Derivable.imply_intro
  apply Derivable.or_elim
    (.of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)))) _ (.assumption _ _)
  exact .mp (φ := rel r v) (.of_mem (by simp)) (.assumption _ _)

private lemma derivable_dn_of_friedman_nrel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (v : Fin k → SyntacticTerm ℒₒᵣ) (A : Propositionᵢ ℒₒᵣ) :
    ⦃(rel r v ⋎ A) 🡒 A⦄ ⊢ᴵ[𝗛𝗔] some ((∼rel r v 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  apply Derivable.or_elim (derivable_rel_or_not_rel r v _)
  · exact .mp (φ := rel r v ⋎ A) (.of_mem (by simp)) (.or_intro_left (.assumption _ _))
  · exact .mp (φ := ∼rel r v) (.of_mem (by simp)) (.assumption _ _)

private lemma derivable_dn_of_friedman_and {X Y φ ψ A : Propositionᵢ ℒₒᵣ}
    (hφ : ⦃X⦄ ⊢ᴵ[𝗛𝗔] some ((φ 🡒 A) 🡒 A))
    (hψ : ⦃Y⦄ ⊢ᴵ[𝗛𝗔] some ((ψ 🡒 A) 🡒 A)) :
    ⦃X ⋏ Y⦄ ⊢ᴵ[𝗛𝗔] some ((φ ⋏ ψ 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  have hX : ⦃X ⋏ Y⦄ + ⦃φ ⋏ ψ 🡒 A⦄ ⊢ᴵ[𝗛𝗔] some (X ⋏ Y) :=
    .of_mem (Multiset.mem_add.mpr (.inl (by simp)))
  apply Derivable.mp (hX.and_left.cutOne hφ)
  apply Derivable.imply_intro
  apply Derivable.mp ((hX.and_right.weaken _).cutOne hψ)
  apply Derivable.imply_intro
  exact .mp (φ := φ ⋏ ψ) (.of_mem (by simp)) <| .and_intro (.of_mem (by simp)) (.assumption _ _)

private lemma derivable_dn_of_friedman_or {X Y φ ψ A : Propositionᵢ ℒₒᵣ}
    (hφ : ⦃X⦄ ⊢ᴵ[𝗛𝗔] some ((φ 🡒 A) 🡒 A))
    (hψ : ⦃Y⦄ ⊢ᴵ[𝗛𝗔] some ((ψ 🡒 A) 🡒 A)) :
    ⦃(X 🡒 A) ⋏ (Y 🡒 A) 🡒 A⦄ ⊢ᴵ[𝗛𝗔] some ((φ ⋎ ψ 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  apply Derivable.mp (φ := (X 🡒 A) ⋏ (Y 🡒 A)) (.of_mem (Multiset.mem_add.mpr (.inl (by simp))))
  apply Derivable.and_intro
  · apply Derivable.imply_intro
    apply Derivable.mp ((Derivable.assumption _ _).cutOne hφ)
    apply Derivable.imply_intro
    exact .mp (φ := φ ⋎ ψ) (.of_mem (by simp)) (.or_intro_left (.assumption _ _))
  · apply Derivable.imply_intro
    apply Derivable.mp ((Derivable.assumption _ _).cutOne hψ)
    apply Derivable.imply_intro
    exact .mp (φ := φ ⋎ ψ) (.of_mem (by simp)) (.or_intro_right (.assumption _ _))

private lemma derivable_dn_of_friedman_exs {φ : Semipropositionᵢ ℒₒᵣ 1}
    {X : Semipropositionᵢ ℒₒᵣ 1} {A : Propositionᵢ ℒₒᵣ}
    (h : ⦃(free X)⦄ ⊢ᴵ[𝗛𝗔] some ((free φ 🡒 shift A) 🡒 shift A)) :
    ⦃∀¹ (X 🡒 Rew.bShift ▹ A) 🡒 A⦄ ⊢ᴵ[𝗛𝗔] some ((∃¹ φ 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  apply Derivable.mp (φ := ∀¹ (X 🡒 Rew.bShift ▹ A))
    (.of_mem (Multiset.mem_add.mpr (.inl (by simp))))
  apply Derivable.all_intro
  simp only [LogicalConnective.HomClass.map_imply, free_bShift]
  apply Derivable.imply_intro
  apply Derivable.mp ((Derivable.assumption _ _).cutOne h)
  apply Derivable.imply_intro
  apply Derivable.mp (φ := shift (∃¹ φ))
  · exact .of_mem <| Multiset.mem_add.mpr <| .inl <| Multiset.mem_add.mpr <| .inl <|
      Multiset.mem_map.mpr ⟨∃¹ φ 🡒 A, by simp, by simp⟩
  · rw [Rewriting.app_exs, Rew.q_shift]
    apply Derivable.exs_intro &0
    rw [app_subst_fbar_zero_comp_shift_eq_free]
    exact .assumption _ _

private lemma derivable_dn_of_friedman_ball {θ X : Semipropositionᵢ ℒₒᵣ 1}
    {A : Propositionᵢ ℒₒᵣ} {s : SyntacticTerm ℒₒᵣ}
    (h : ⦃(free X)⦄ ⊢ᴵ[𝗛𝗔] some ((free θ 🡒 shift A) 🡒 shift A)) :
    ⦃∀¹ ((((ᵢ“x. x < !!(Rew.bShift s)” ⋎ Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) ⋏
      (X 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A)⦄ ⊢ᴵ[𝗛𝗔]
        some ((∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ) 🡒 A) 🡒 A) := by
  set χ : Propositionᵢ ℒₒᵣ :=
    ∀¹ ((((ᵢ“x. x < !!(Rew.bShift s)” ⋎ Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) ⋏
      (X 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) with hχ
  apply Derivable.imply_intro
  set Γ : LJ.Sequent ℒₒᵣ := ⦃χ⦄ + ⦃∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ) 🡒 A⦄ with hΓ
  have hH : Γ ⊢ᴵ[𝗛𝗔] some (ballDNHyp θ A s) := by
    apply Derivable.all_intro
    rw [free_ballMatrix]
    simp only [LogicalConnective.HomClass.map_imply, free_bShift]
    apply Derivable.imply_intro
    apply Derivable.imply_intro
    set Δ : LJ.Sequent ℒₒᵣ :=
      Γ⁺ + ⦃ᵢ“&0 < !!(Rew.shift s)”⦄ + ⦃free θ 🡒 shift A⦄ with hΔ
    have hχ' : Δ ⊢ᴵ[𝗛𝗔] some (shift χ) :=
      .of_mem (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
        (Multiset.mem_map_of_mem _ (by simp [hΓ]))))))
    rw [hχ, Rewriting.app_all, Rew.q_shift] at hχ'
    have hbody := hχ'.all_elim &0
    rw [app_subst_fbar_zero_comp_shift_eq_free] at hbody
    have e : (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0) (Rew.bShift s) = Rew.shift s := by
      rw [← Rew.comp_app, Rew.bShift_free_eq_shift]
    simp only [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, free_bShift] at hbody
    apply hbody.mp
    apply Derivable.and_intro <;> apply Derivable.imply_intro
    · apply Derivable.mp (.assumption _ _)
      apply Derivable.or_intro_left
      apply Derivable.of_mem
      simp [hΔ, rew_rel, Matrix.fun_eq_vec_two, e]
    · apply Derivable.mp ((Derivable.assumption _ _).cutOne h)
      exact .of_mem (by simp [hΔ])
  have hL : Γ ⊢ᴵ[𝗛𝗔] some ((∀¹ ballMatrix s θ 🡒 A) 🡒 A) :=
    hH.cutOne (derivable_ball_dn θ A s)
  apply hL.mp
  apply Derivable.imply_intro
  apply Derivable.mp (φ := ∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ))
    (.of_mem (Multiset.mem_add.mpr (.inl (by simp [hΓ]))))
  exact derivable_all_not_lt_or (.assumption _ _)

private lemma derivable_dn_of_friedman_rew {n : ℕ} {φ : ArithmeticSemiproposition n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (ω : Rew ℒₒᵣ ℕ n ℕ 0) (A : Propositionᵢ ℒₒᵣ) :
    ⦃(ω ▹ φ)ᴺ^[A]⦄ ⊢ᴵ[𝗛𝗔] some (((ω ▹ φ)ⁱ 🡒 A) 🡒 A) := by
  revert ω A
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum n =>
    intro ω A
    exact .imply_intro <| .mp (φ := ⊤) (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
      ((Derivable.of_lj .verum).of_empty _)
  | falsum n =>
    intro ω A
    exact .imply_intro <| .of_mem (Multiset.mem_add.mpr (.inl (by simp)))
  | rel n k r v =>
    intro ω A
    simpa [Semiformula.rew_rel, neg_def] using derivable_dn_of_friedman_rel r (ω ∘ v) A
  | nrel n k r v =>
    intro ω A
    simpa [Semiformula.rew_nrel, neg_def] using derivable_dn_of_friedman_nrel r (ω ∘ v) A
  | and n φ ψ _ _ ihφ ihψ =>
    intro ω A
    simpa using derivable_dn_of_friedman_and (ihφ ω A) (ihψ ω A)
  | or n φ ψ _ _ ihφ ihψ =>
    intro ω A
    simpa [neg_def] using derivable_dn_of_friedman_or (ihφ ω A) (ihψ ω A)
  | ball R hR n t φ _ ih =>
    intro ω A
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    have h := derivable_dn_of_friedman_ball (θ := (ω.q ▹ φ)ⁱ)
      (X := (ω.q ▹ φ)ᴺ^[Rew.bShift ▹ A]) (A := A) (s := ω t) <| by
        simpa [free, ← TransitiveRewriting.comp_app, free_friedmanTranslation,
          Semiformula.toIntuitionistic_rew, Rew.bShift_free_eq_shift,
          Semiformulaᵢ.rew_friedmanTranslation] using ih (Rew.free.comp ω.q) (shift A)
    simpa [Semiformula.ball_eq, Semiformula.imp_eq, Semiformula.Operator.lt_def,
      Semiformula.rew_rel, Semiformula.rew_nrel, Matrix.fun_eq_vec_two, neg_def] using h
  | exs n φ _ ih =>
    intro ω A
    have h := derivable_dn_of_friedman_exs (φ := (ω.q ▹ φ)ⁱ)
      (X := (ω.q ▹ φ)ᴺ^[Rew.bShift ▹ A]) (A := A) <| by
        simpa [free, ← TransitiveRewriting.comp_app, free_friedmanTranslation,
          Semiformula.toIntuitionistic_rew, Rew.bShift_free_eq_shift,
          Semiformulaᵢ.rew_friedmanTranslation] using ih (Rew.free.comp ω.q) (shift A)
    simpa [neg_def] using h
  | operator R hR n t =>
    intro ω A
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    simpa [Semiformula.Operator.lt_def, Semiformula.rew_rel, neg_def]
      using derivable_dn_of_friedman_rel Language.LT.lt (ω ∘ ![#0, Rew.bShift t]) A

/-! ## Theorems of `𝗛𝗔` -/

/-! ## Conservativity of `𝗣𝗔` -/

private lemma derivable_toIntuitionistic_of_friedmanTranslation {ψ : ArithmeticProposition}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) : 0 ⊢ᴵ[𝗛𝗔] some (ψᴺ^[ψⁱ] 🡒 ψⁱ) := by
  apply Derivable.imply_intro
  rw [zero_add]
  have h := derivable_dn_of_friedman_rew hψ Rew.id ψⁱ
  rw [ReflectiveRewriting.id_app] at h
  apply h.mp
  apply Derivable.imply_intro
  exact .assumption _ _

private lemma derivable_toIntuitionistic_imp_of_friedmanTranslation {φ ψ : ArithmeticProposition}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) :
    0 ⊢ᴵ[𝗛𝗔] some ((φ 🡒 ψ)ᴺ^[ψⁱ] 🡒 φⁱ 🡒 ψⁱ) := by
  have h₁ : ⦃(φ 🡒 ψ)ᴺ⦄ + ⦃φᴺ⦄ + ⦃∼ψᴺ⦄ ⊢ᴵ[𝗛𝗔] some ⊥ := by
    have h := (Derivable.doubleNegation_imply_iff (L := ℒₒᵣ)).mp
      (.assumption (T := 𝗛𝗔) 0 (φ 🡒 ψ)ᴺ)
    apply Derivable.mp (φ := ψᴺ) (.of_mem (by simp [neg_def]))
    exact (h.of_subset (by simp)).mp (.of_mem (by simp))
  have h₂ : ⦃(φ 🡒 ψ)ᴺ^[ψⁱ]⦄ + ⦃φᴺ^[ψⁱ]⦄ + ⦃ψᴺ^[ψⁱ] 🡒 ψⁱ⦄ ⊢ᴵ[𝗛𝗔] some ψⁱ := by
    simpa [neg_def] using derivable_friedmanTranslation h₁ ψⁱ
  have h₃ : ⦃φⁱ⦄ ⊢ᴵ[𝗛𝗔] some (φᴺ^[ψⁱ]) :=
    .of_lj (LJ.Derivation.friedmanOfToIntuitionistic φ ψⁱ)
  have h₄ : ⦃(φ 🡒 ψ)ᴺ^[ψⁱ]⦄ ⊢ᴵ[𝗛𝗔] some (φᴺ^[ψⁱ] 🡒 ψⁱ) :=
    .imply_intro <| h₂.imply_intro.mp <|
      (derivable_toIntuitionistic_of_friedmanTranslation hψ).of_empty _
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  rw [zero_add]
  exact (h₄.weaken _).mp <| h₃.of_subset (by simp)

@[grind .]
lemma provable_toIntuitionistic_of_friedmanTranslation {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) : 𝗛𝗔 ⊢ σᴺ^[σⁱ] 🡒 σⁱ := by
  apply derivable_zero_iff.mp
  simpa [Rewriting.emb, Semiformulaᵢ.rew_friedmanTranslation, Semiformula.rew_doubleNegation,
    Semiformula.toIntuitionistic_rew] using
    derivable_toIntuitionistic_of_friedmanTranslation (ψ := Rewriting.emb σ) (by simpa using hσ)

@[grind .]
lemma provable_toIntuitionistic_imp_of_friedmanTranslation {φ ψ : ArithmeticSentence}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) : 𝗛𝗔 ⊢ (φ 🡒 ψ)ᴺ^[ψⁱ] 🡒 φⁱ 🡒 ψⁱ := by
  apply derivable_zero_iff.mp
  simpa [Rewriting.emb, Semiformulaᵢ.rew_friedmanTranslation, Semiformula.rew_doubleNegation,
    Semiformula.toIntuitionistic_rew] using
    derivable_toIntuitionistic_imp_of_friedmanTranslation (φ := Rewriting.emb φ)
      (ψ := Rewriting.emb ψ) (by simpa using hψ)

/-- If `𝗣𝗔` proves `∀ x, φ x → ψ x` for a `Σ₁` formula `ψ`, then `𝗛𝗔` proves
`∀ x, φⁱ x 🡒 ψⁱ x`.

- [Fri78]
- [TvD88]
- [Vis82] -/
theorem provable_imp_of_peano {k : ℕ} {φ ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (h : 𝗣𝗔 ⊢ ∀¹* (φ 🡒 ψ)) : 𝗛𝗔 ⊢ ∀¹* (φⁱ 🡒 ψⁱ) := by
  have hN := Peano.provable_iff_doubleNegation_heytingArithmetic.mp h
  rw [Semiformula.doubleNegation_allClosure] at hN
  have hs := provable_allClosure_iff.mp hN
  rw [Semiformula.emb_doubleNegation, Rewriting.subst, Semiformula.rew_doubleNegation] at hs
  simp only [LogicalConnective.HomClass.map_imply] at hs
  apply provable_allClosure_iff.mpr
  simp only [LogicalConnective.HomClass.map_imply]
  simpa [Rewriting.subst, Semiformula.toIntuitionistic_rew] using
    (derivable_toIntuitionistic_imp_of_friedmanTranslation (by simpa using hψ)).mp
      (derivable_friedmanTranslation hs _)

/-- `𝗣𝗔` is `Π₂`-conservative over `𝗛𝗔`. -/
theorem provable_of_peano_pi2 {k : ℕ} {ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (h : 𝗣𝗔 ⊢ ∀¹* ψ) : 𝗛𝗔 ⊢ ∀¹* ψⁱ := by
  have h' : 𝗣𝗔 ⊢ ∀¹* (⊤ 🡒 ψ) := by
    apply Theory.Proof.small_complete
    apply consequence_iff.mpr
    intro M _ _ hM
    simpa using models_of_provable hM h
  have himp := provable_allClosure_iff.mp (provable_imp_of_peano hψ h')
  simp only [LogicalConnective.HomClass.map_imply, Semiformula.toIntuitionistic_verum,
    LogicalConnective.HomClass.map_top] at himp
  apply provable_allClosure_iff.mpr
  exact himp.mp (.of_lj .verum)

lemma provable_of_models {k : ℕ} {ψ : ArithmeticSemisentence k} (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin k → M), M ⊧/v ψ) :
    𝗛𝗔 ⊢ ∀¹* ψⁱ :=
  provable_of_peano_pi2 hψ <| complete 𝗣𝗔 _ fun (M : Type) _ _ ↦ by
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁ 𝗣𝗔 inferInstance
    simpa using h M

lemma provable_imp_of_models {k : ℕ} {φ ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin k → M), M ⊧/v φ → M ⊧/v ψ) :
    𝗛𝗔 ⊢ ∀¹* (φⁱ 🡒 ψⁱ) :=
  provable_imp_of_peano hψ <| complete 𝗣𝗔 _ fun (M : Type) _ _ ↦ by
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁ 𝗣𝗔 inferInstance
    simpa using h M

lemma provable_iff_of_models {k : ℕ} {φ ψ : ArithmeticSemisentence k}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin k → M), M ⊧/v φ ↔ M ⊧/v ψ) :
    𝗛𝗔 ⊢ ∀¹* (φⁱ 🡘 ψⁱ) :=
  provable_allClosure_and_iff.mpr
    ⟨provable_imp_of_models hψ fun M _ _ v ↦ (h M v).mp,
      provable_imp_of_models hφ fun M _ _ v ↦ (h M v).mpr⟩

/-- `𝗛𝗔` proves every true `Σ₁` sentence. -/
theorem provable_of_models_sigma1 {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) (h : ℕ↓[ℒₒᵣ] ⊧ σ) : 𝗛𝗔 ⊢ σⁱ :=
  provable_of_peano_pi2 (k := 0) hσ (sigma_one_completeness hσ h)

/-- Markov's rule: if `𝗛𝗔` proves `∀ x, ¬¬ψⁱ x` for a `Σ₁` formula `ψ`, then it proves
`∀ x, ψⁱ x`. -/
theorem provable_of_provable_dneg {k : ℕ} {ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (h : 𝗛𝗔 ⊢ ∀¹* (∼∼ψⁱ)) : 𝗛𝗔 ⊢ ∀¹* ψⁱ := by
  apply provable_of_peano_pi2 hψ
  apply Theory.Proof.small_complete
  apply consequence_iff.mpr
  intro M _ _ hM
  simpa [Semiformulaᵢ.neg_def] using models_toClassical_of_provable h hM

instance : 𝗛𝗔.HierarchyClassicalDNERuleOn 𝚺 1 where
  dne h hσ := provable_of_provable_dneg (k := 0) hσ h

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
