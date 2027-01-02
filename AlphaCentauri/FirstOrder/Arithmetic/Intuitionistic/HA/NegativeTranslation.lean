module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.iPeanoMinus.NegativeTranslation
public import Foundation.FirstOrder.Arithmetic.Schemata

@[expose] public section
/-!
# Negative translation of `𝗣𝗔`

`𝗣𝗔` proves `σ` if and only if `𝗛𝗔` proves `σᴺ`.
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting Theoryᵢ

namespace HeytingArithmetic

private lemma provable_doubleNegation_toClassical {π : Sentenceᵢ ℒₒᵣ} (hπ : π ∈ 𝗛𝗔) :
    𝗛𝗔 ⊢ (πᶜ)ᴺ := by
  rcases hπ with hπ | ⟨φ, _, rfl⟩
  · exact Entailment.WeakerThan.pbl <| Theoryᵢ.provable_doubleNegation_toClassical hπ
        (IntuitionisticPeanoMinus.hasCoherentAntecedents π hπ)
  · have h : 0 ⊢ᴵ[𝗛𝗔] some (((succIndᵢ φ)ᶜ)ᴺ) := by
      simp only [succIndᵢ_eq, toClassical_imp, toClassical_and, toClassical_all, toClassical_subst]
      apply (Derivable.doubleNegation_imply_iff (L := ℒₒᵣ)).mpr
      apply Derivable.imply_intro
      rw [zero_add]
      have hA := Derivable.assumption (T := 𝗛𝗔) 0
        ((((φᶜ)/[‘0’]) ⋏ (∀¹ (φᶜ 🡒 φᶜ/[‘#0 + 1’])))ᴺ)
      rw [zero_add] at hA
      have step : ⦃(((φᶜ)/[‘0’]) ⋏ (∀¹ (φᶜ 🡒 φᶜ/[‘#0 + 1’])))ᴺ⦄ ⊢ᴵ[𝗛𝗔]
          some (∀¹ ((φᶜ)ᴺ 🡒 (φᶜ)ᴺ/[‘#0 + 1’])) := by
        apply Derivable.all_intro
        have h := hA.and_right.all_free
        rw [Rewriting.free, Semiformula.rew_doubleNegation] at h
        rw [Semiformula.subst_doubleNegation, Rewriting.free, LogicalConnective.HomClass.map_imply,
          Semiformula.rew_doubleNegation, Semiformula.rew_doubleNegation]
        rw [LogicalConnective.HomClass.map_imply] at h
        exact (Derivable.doubleNegation_imply_iff (L := ℒₒᵣ)).mp h
      have h₀ := hA.and_left
      rw [← Semiformula.subst_doubleNegation] at h₀
      have hind := (derivable_succInd (T := 𝗛𝗔) (D := fun _ ↦ True) Set.subset_union_right
        (φ := (φᶜ)ᴺ) trivial).of_empty
        ⦃(((φᶜ)/[‘0’]) ⋏ (∀¹ (φᶜ 🡒 φᶜ/[‘#0 + 1’])))ᴺ⦄
      rw [succIndᵢ_eq] at hind
      exact hind.mp (h₀.and_intro step)
    apply derivable_zero_iff.mp
    rw [Semiformula.emb_doubleNegation, ← toClassical_emb, emb_univCl, toClassical_allClosure,
      toClassical_rew, Semiformula.doubleNegation_allClosure, ← Semiformula.rew_doubleNegation]
    exact Derivable.derivable_allClosure_fixitr h _

private lemma models_iff_toClassical {M : Type*} [Nonempty M] [Tarski.Structure ℒₒᵣ M] :
    M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ↔ M↓[ℒₒᵣ] ⊧* 𝗛𝗔.toClassical := by
  rw [Theoryᵢ.models_toClassical_iff]
  constructor
  · intro h π hπ
    rcases hπ with hπ | ⟨φ, _, rfl⟩
    · have hPA : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
        models_theory_iff.mpr fun τ hτ ↦ models_theory_iff.mp h τ (.inl hτ)
      exact Theoryᵢ.models_toClassical_iff.mp (PeanoMinus.models_iff_toClassical.mp hPA) π hπ
    · have := models_theory_iff.mp h _ (.inr ⟨φᶜ, trivial, rfl⟩)
      rw [models_toClassical_univCl, models_iff, Semiformula.eval_univCl]
      rw [models_iff, Semiformula.eval_univCl] at this
      simpa [succInd, succIndᵢ_eq, Semiformula.eval_substs] using this
  · intro h
    apply models_theory_iff.mpr
    rintro σ (hσ | ⟨φ, _, rfl⟩)
    · have hPA : M↓[ℒₒᵣ] ⊧* 𝗶𝗣𝗔⁻.toClassical :=
        Theoryᵢ.models_toClassical_iff.mpr fun π hπ ↦ h π (.inl hπ)
      exact models_theory_iff.mp (PeanoMinus.models_iff_toClassical.mpr hPA) σ hσ
    · have := h _ (.inr ⟨φⁱ, trivial, rfl⟩)
      rw [models_toClassical_univCl, models_iff, Semiformula.eval_univCl] at this
      rw [models_iff, Semiformula.eval_univCl]
      simpa [succInd, succIndᵢ_eq, Semiformula.eval_substs] using this

/-- The classical reading of a theorem of Heyting arithmetic is true in every model of `𝗣𝗔`. -/
@[grind →]
lemma models_toClassical_of_provable {σ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ⊢ σ) {M : Type*} [Nonempty M]
    [Tarski.Structure ℒₒᵣ M] (hM : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) : M↓[ℒₒᵣ] ⊧ σᶜ :=
  Theoryᵢ.models_toClassical_of_provable h (models_iff_toClassical.mp hM)

end HeytingArithmetic

namespace Peano

variable {σ : ArithmeticSentence}

/-- `𝗣𝗔` proves `σ` if and only if Heyting arithmetic proves `σᴺ`. -/
@[grind =]
theorem provable_iff_doubleNegation_heytingArithmetic : 𝗣𝗔 ⊢ σ ↔ 𝗛𝗔 ⊢ σᴺ :=
  provable_iff_doubleNegation_of_models
    (fun _ ↦ HeytingArithmetic.provable_doubleNegation_toClassical)
    fun _ _ _ ↦ HeytingArithmetic.models_iff_toClassical

/-- `𝗣𝗔` is consistent if and only if Heyting arithmetic is. -/
@[grind =]
theorem unprovable_falsum_iff_heytingArithmetic : 𝗣𝗔 ⊬ ⊥ ↔ 𝗛𝗔 ⊬ ⊥ :=
  (provable_iff_doubleNegation_heytingArithmetic (σ := ⊥)).not

end Peano

end FFL.FirstOrder.Arithmetic
