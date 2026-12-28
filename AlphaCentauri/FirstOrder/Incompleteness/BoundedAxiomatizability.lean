module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.ISigma

/-!
# Axiomatizability by sentences of bounded complexity

No consistent extension of `𝗣𝗔` is axiomatized by prenex sentences of bounded complexity, and no
consistent extension of `𝗜𝚺 (k + 1)` by prenex `𝚺ᴬ_[k + 3]` sentences.

- [HP98]
- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment

variable {T : ArithmeticTheory} [Consistent T]

/-- No consistent extension of `𝗜𝚺 (k + 1)` is axiomatized by prenex `𝚺ᴬ_[k + 3]` sentences.
- [HP98, Theorem III.2.36] -/
theorem not_axiomatizable_prenexHierarchy_sigma {k : ℕ} [𝗜𝚺(k + 1) ⪯ T] :
    ¬Axiomatizable (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (k + 3)) T := by
  rintro ⟨U, hU, e⟩
  have ek := ISigma.finiteAxiomatizableBy k
  obtain ⟨F, hFU, hF, hkF⟩ := Theory.exists_finite_subset_weakerThan ek.finite <|
    (ek.equiv.symm.le.trans inferInstance).trans e.le
  obtain ⟨θ, hθ⟩ := exists_prenex_models_iff_of_finite.{0} hF fun σ hσ ↦ hU σ (hFU hσ)
  have h₀ : 𝗜𝚺₀ ⪯ insert θ.val 𝗜𝚺₀ := WeakerThan.ofSubset (Set.subset_insert _ _)
  have hle : 𝗜𝚺 (k + 1) ⪯ insert θ.val 𝗜𝚺₀ := by
    have : 𝗘𝗤 ℒₒᵣ ⪯ insert θ.val 𝗜𝚺₀ := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₀).trans h₀
    apply weakerThan_of_models.{0}
    intro V _ hV
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory hV
    have : V↓[ℒₒᵣ] ⊧* F := (hθ V).mp (hV.models_set (Set.mem_insert _ _))
    exact ModelsTheory.of_provably_subtheory V _ F (le := ek.equiv.le.trans hkF) this
  have : 𝗜𝚺₁ ⪯ insert θ.val 𝗜𝚺₀ :=
    (InductionOnPrenexHierarchy_weakerThan_of_le (by omega)).trans hle
  have hI : Inconsistent (insert θ.val 𝗜𝚺₀) := inconsistent_insert_of_provable_refl_neg <|
    hle.pbl <| ISigma.provable_localReflectionOn_Pi (Nat.zero_le k) le_rfl <|
      ⟨∼θ.val, θ.val_prenexHierarchy.neg, rfl⟩
  apply hI.not_con
  have h₀T : 𝗜𝚺₀ ⪯ T :=
    (InductionOnPrenexHierarchy_weakerThan_of_le (Nat.zero_le (k + 1))).trans inferInstance
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₀).trans h₀T
  apply Consistent.of_le (𝓢 := T) inferInstance
  apply weakerThan_of_models.{0}
  intro V _ hV
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory hV
  have hF : V↓[ℒₒᵣ] ⊧* F := ModelsTheory.of_provably_subtheory V F T
    (le := (WeakerThan.ofSubset hFU).trans e.symm.le) hV
  exact Semantics.ModelsSet.insert_iff.mpr ⟨(hθ V).mpr hF, this⟩

/-- `not_axiomatizable_prenexHierarchy_sigma` for every prenex class of level `s < k + 3`. -/
theorem not_axiomatizable_prenexHierarchy_of_lt {k s : ℕ} [𝗜𝚺(k + 1) ⪯ T] (Γ) (hs : s < k + 3) :
    ¬Axiomatizable (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s) T := by
  rintro ⟨U, hU, e⟩
  apply not_axiomatizable_prenexHierarchy_sigma (T := T) (k := k)
  apply Axiomatizable.of_provable_iff ⟨U, hU, e⟩
  intro σ hσ
  obtain ⟨τ, hτ, h⟩ := hσ.exists_eval_iff_of_lt.{_, 0} 𝚺 hs
  refine ⟨τ, hτ, Theory.Proof.small_complete ?_⟩
  apply consequence_iff.mpr
  intro M _ _ _
  simpa [models_iff] using h M ![] Empty.elim

/-- No consistent extension of `𝗣𝗔` is axiomatized by prenex `Γ s` sentences.
- [HP98, Theorem III.2.36]
- [Lin97, Corollary 4.1] -/
theorem not_axiomatizable_prenexHierarchy [𝗣𝗔 ⪯ T] (Γ : Polarity) (s : ℕ) :
    ¬Axiomatizable (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s) T := by
  have : 𝗜𝚺 (s + 1) ⪯ T := (inferInstance : 𝗜𝚺 (s + 1) ⪯ 𝗣𝗔).trans inferInstance
  exact not_axiomatizable_prenexHierarchy_of_lt Γ (by omega : s < s + 3)

end FFL.FirstOrder.Arithmetic
