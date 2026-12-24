module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.BoundedQuantifier
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Friedman
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.GödelGentzen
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

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting InductionCalculus

namespace HeytingArithmetic

/-! ## `Σ₁` formulas -/

private lemma derivable_dn_of_friedman_rel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (v : Fin k → SyntacticTerm ℒₒᵣ) (A : Propositionᵢ ℒₒᵣ) :
    ⦃((rel r v ⋎ A) 🡒 A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((rel r v 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  apply Derivable.mp (φ := (rel r v ⋎ A) 🡒 A) (.of_mem (Multiset.mem_add.mpr (.inl (by simp))))
  apply Derivable.imply_intro
  apply Derivable.or_elim
    (.of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)))) _ (.assumption _ _)
  exact .mp (φ := rel r v) (.of_mem (by simp)) (.assumption _ _)

private lemma derivable_dn_of_friedman_nrel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (v : Fin k → SyntacticTerm ℒₒᵣ) (A : Propositionᵢ ℒₒᵣ) :
    ⦃(rel r v ⋎ A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((∼rel r v 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  apply Derivable.or_elim (derivable_rel_or_not_rel r v _)
  · exact .mp (φ := rel r v ⋎ A) (.of_mem (by simp)) (.or_intro_left (.assumption _ _))
  · exact .mp (φ := ∼rel r v) (.of_mem (by simp)) (.assumption _ _)

private lemma derivable_dn_of_friedman_and {X Y φ ψ A : Propositionᵢ ℒₒᵣ}
    (hφ : ⦃X⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ 🡒 A) 🡒 A))
    (hψ : ⦃Y⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((ψ 🡒 A) 🡒 A)) :
    ⦃X ⋏ Y⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ ⋏ ψ 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  have hX : ⦃X ⋏ Y⦄ + ⦃φ ⋏ ψ 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (X ⋏ Y) :=
    .of_mem (Multiset.mem_add.mpr (.inl (by simp)))
  apply Derivable.mp (hX.and_left.cutOne hφ)
  apply Derivable.imply_intro
  apply Derivable.mp ((hX.and_right.weaken _).cutOne hψ)
  apply Derivable.imply_intro
  exact .mp (φ := φ ⋏ ψ) (.of_mem (by simp)) <| .and_intro (.of_mem (by simp)) (.assumption _ _)

private lemma derivable_dn_of_friedman_or {X Y φ ψ A : Propositionᵢ ℒₒᵣ}
    (hφ : ⦃X⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ 🡒 A) 🡒 A))
    (hψ : ⦃Y⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((ψ 🡒 A) 🡒 A)) :
    ⦃(X 🡒 A) ⋏ (Y 🡒 A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ ⋎ ψ 🡒 A) 🡒 A) := by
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
    (h : ⦃(free X)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((free φ 🡒 shift A) 🡒 shift A)) :
    ⦃∀¹ (X 🡒 Rew.bShift ▹ A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((∃¹ φ 🡒 A) 🡒 A) := by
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
    (h : ⦃(free X)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((free θ 🡒 shift A) 🡒 shift A)) :
    ⦃∀¹ ((((ᵢ“x. x < !!(Rew.bShift s)” ⋎ Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) ⋏
      (X 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some ((∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ) 🡒 A) 🡒 A) := by
  set χ : Propositionᵢ ℒₒᵣ :=
    ∀¹ ((((ᵢ“x. x < !!(Rew.bShift s)” ⋎ Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) ⋏
      (X 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) with hχ
  apply Derivable.imply_intro
  set Γ : LJ.Sequent ℒₒᵣ := ⦃χ⦄ + ⦃∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ) 🡒 A⦄ with hΓ
  have hH : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDNHyp θ A s) := by
    apply Derivable.all_intro
    rw [free_ballMatrix]
    simp only [LogicalConnective.HomClass.map_imply, free_bShift]
    apply Derivable.imply_intro
    apply Derivable.imply_intro
    set Δ : LJ.Sequent ℒₒᵣ :=
      Γ⁺ + ⦃ᵢ“&0 < !!(Rew.shift s)”⦄ + ⦃free θ 🡒 shift A⦄ with hΔ
    have hχ' : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (shift χ) :=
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
  have hL : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((∀¹ ballMatrix s θ 🡒 A) 🡒 A) :=
    hH.cutOne (derivable_ball_dn θ A s)
  apply hL.mp
  apply Derivable.imply_intro
  apply Derivable.mp (φ := ∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ))
    (.of_mem (Multiset.mem_add.mpr (.inl (by simp [hΓ]))))
  exact derivable_all_not_lt_or (.assumption _ _)

private lemma derivable_dn_of_friedman_rew {n : ℕ} {φ : ArithmeticSemiproposition n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (ω : Rew ℒₒᵣ ℕ n ℕ 0) (A : Propositionᵢ ℒₒᵣ) :
    ⦃(ω ▹ φ)ᴺ^[A]⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (((ω ▹ φ)ⁱ 🡒 A) 🡒 A) := by
  revert ω A
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum n =>
    intro ω A
    exact .imply_intro <| .mp (φ := ⊤) (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
      (.of_empty ⟨.verum⟩ _)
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
          Semiformula.rew_doubleNegation, Semiformula.toIntuitionistic_rew,
          Rew.bShift_free_eq_shift, Semiformulaᵢ.rew_friedmanTranslation]
          using ih (Rew.free.comp ω.q) (shift A)
    simpa [Semiformula.ball_eq, Semiformula.imp_eq, Semiformula.Operator.lt_def,
      Semiformula.rew_rel, Semiformula.rew_nrel, Matrix.fun_eq_vec_two, neg_def] using h
  | exs n φ _ ih =>
    intro ω A
    have h := derivable_dn_of_friedman_exs (φ := (ω.q ▹ φ)ⁱ)
      (X := (ω.q ▹ φ)ᴺ^[Rew.bShift ▹ A]) (A := A) <| by
        simpa [free, ← TransitiveRewriting.comp_app, free_friedmanTranslation,
          Semiformula.rew_doubleNegation, Semiformula.toIntuitionistic_rew,
          Rew.bShift_free_eq_shift, Semiformulaᵢ.rew_friedmanTranslation]
          using ih (Rew.free.comp ω.q) (shift A)
    simpa [neg_def] using h
  | operator R hR n t =>
    intro ω A
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    simpa [Semiformula.Operator.lt_def, Semiformula.rew_rel, neg_def]
      using derivable_dn_of_friedman_rel Language.LT.lt (ω ∘ ![#0, Rew.bShift t]) A

/-! ## Theorems of `𝗛𝗔` -/

private lemma derivable_of_provable_allClosure_heyting {k : ℕ} {χ : Semisentenceᵢ ℒₒᵣ k}
    (h : 𝗛𝗔 ⊢ ∀¹* χ) (w : Fin k → SyntacticTerm ℒₒᵣ) :
    0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((Rewriting.emb χ : Semipropositionᵢ ℒₒᵣ k) ⇜ w) := by
  have h := InductionCalculus.provable_iff_derivable.mp (provable_iff.mp h)
  rw [Rewriting.emb_allClosure] at h
  exact h.subst_of_allClosure w

/-! ## Conservativity of `𝗣𝗔` -/

private lemma derivable_toIntuitionistic_of_doubleNegation_imp {k : ℕ}
    {φ ψ : ArithmeticProposition} {χ : ArithmeticSemiproposition k}
    (hχ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 χ) (ω : Rew ℒₒᵣ ℕ k ℕ 0) (e : ω ▹ χ = ψ)
    (h : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ 🡒 ψ)ᴺ)) :
    ⦃φⁱ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ψⁱ := by
  have hneg : ⦃φᴺ⦄ + ⦃∼ψᴺ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ⊥ := by
    rw [Semiformula.doubleNegation_imply] at h
    apply Derivable.mp (h.of_empty _)
    apply Derivable.and_intro _ (.assumption _ _)
    exact (Derivable.of_mem (Multiset.mem_add.mpr (.inl (by simp)))).trans_lj
      (LJ.Derivation.negDoubleNegation' φ).2
  have hψ : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ψᴺ^[ψⁱ] 🡒 ψⁱ) := by
    apply Derivable.imply_intro
    rw [zero_add]
    have h := derivable_dn_of_friedman_rew hχ ω ψⁱ
    rw [e] at h
    apply h.mp
    apply Derivable.imply_intro
    exact .assumption _ _
  have hF : ⦃φᴺ^[ψⁱ]⦄ + ⦃ψᴺ^[ψⁱ] 🡒 ψⁱ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ψⁱ := by
    simpa [neg_def] using derivable_friedmanTranslation hneg ψⁱ
  have hφ : ⦃φᴺ^[ψⁱ]⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ψⁱ := (hψ.of_empty _).cut hF
  have hi : ⦃φⁱ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (φᴺ^[ψⁱ]) :=
    ⟨.ofLJ (LJ.Derivation.friedmanOfToIntuitionistic φ ψⁱ)⟩
  exact hi.cutOne hφ

/-- If `𝗣𝗔` proves `∀ x, φ x → ψ x` for a `Σ₁` formula `ψ`, then `𝗛𝗔` proves
`∀ x, φⁱ x 🡒 ψⁱ x`.

- [Fri78]
- [TvD88]
- [Vis82] -/
theorem provable_imp_of_peano {k : ℕ} {φ ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (h : 𝗣𝗔 ⊢ ∀¹* (φ 🡒 ψ)) : 𝗛𝗔 ⊢ ∀¹* (φⁱ 🡒 ψⁱ) := by
  have hN := Peano.provable_iff_doubleNegation_heytingArithmetic.mp h
  rw [Semiformula.doubleNegation_allClosure] at hN
  have hs := derivable_of_provable_allClosure_heyting hN fun i ↦ &(i : ℕ)
  rw [Semiformula.emb_doubleNegation, Rewriting.subst, Semiformula.rew_doubleNegation] at hs
  simp only [LogicalConnective.HomClass.map_imply] at hs
  apply provable_allClosure_of_derivable
  simp only [LogicalConnective.HomClass.map_imply]
  apply Derivable.imply_intro
  rw [zero_add]
  simpa [Rewriting.subst, Semiformula.toIntuitionistic_rew] using
    derivable_toIntuitionistic_of_doubleNegation_imp
      (χ := (Rewriting.emb ψ : ArithmeticSemiproposition k)) (by simpa using hψ)
      (Rew.subst fun i ↦ &(i : ℕ)) rfl hs

/-- `𝗣𝗔` is `Π₂`-conservative over `𝗛𝗔`. -/
theorem provable_of_peano_pi2 {k : ℕ} {ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (h : 𝗣𝗔 ⊢ ∀¹* ψ) : 𝗛𝗔 ⊢ ∀¹* ψⁱ := by
  have h' : 𝗣𝗔 ⊢ ∀¹* (⊤ 🡒 ψ) := by
    apply Theory.Proof.small_complete
    apply consequence_iff.mpr
    intro M _ _ hM
    simpa [models_iff] using models_of_provable hM h
  have himp := derivable_of_provable_allClosure_heyting
    (provable_imp_of_peano hψ h') fun i ↦ &(i : ℕ)
  simp only [LogicalConnective.HomClass.map_imply, Semiformula.toIntuitionistic_verum,
    LogicalConnective.HomClass.map_top] at himp
  apply provable_allClosure_of_derivable
  exact himp.mp ⟨.ofLJ LJ.Derivation.verum⟩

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
  simpa [models_iff, Semiformulaᵢ.neg_def] using models_toClassical_of_provable h hM

instance : 𝗛𝗔.HierarchyClassicalDNERuleOn 𝚺 1 where
  dne h hσ := provable_of_provable_dneg (k := 0) hσ h

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
