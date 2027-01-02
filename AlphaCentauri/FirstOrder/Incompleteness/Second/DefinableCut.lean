module

public import AlphaCentauri.FirstOrder.Arithmetic.R0.FixedPoint
public import AlphaCentauri.FirstOrder.Incompleteness.Second.CutProvability
/-!
# The second incompleteness theorem on definable cuts

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.Entailment

variable {T : ArithmeticTheory}

/-- If `ρ` and `ρ'` satisfy the derivability conditions for a pair of provability predicates over a
consistent `T`, then for some `σ`, `T` does not prove that `ρ'` fails at one of `σ` and `∼σ`.
- [HP98]
-/
theorem exists_unprovable_neg_or_neg [𝗥₀ ⪯ T] [Consistent T] {ρ ρ' : ArithmeticSemisentence 1}
    (h₁ : ∀ σ : ArithmeticSentence, T ⊢ σ → T ⊢ ρ/[⌜σ⌝])
    (h₂ : ∀ σ : ArithmeticSentence, T ⊢ ρ/[⌜σ⌝] 🡒 ρ'/[⌜(ρ/[⌜σ⌝] : ArithmeticSentence)⌝])
    (h₃ : ∀ σ π : ArithmeticSentence, T ⊢ ρ/[⌜σ⌝] ⋏ ρ/[⌜σ 🡒 π⌝] 🡒 ρ'/[⌜π⌝]) :
    ∃ σ : ArithmeticSentence, T ⊬ ∼ρ'/[⌜σ⌝] ⋎ ∼ρ'/[⌜∼σ⌝] := by
  obtain ⟨ν, hν⟩ : ∃ ν : ArithmeticSentence, T ⊢ ν 🡘 ∼ρ/[⌜ν⌝] :=
    ⟨_, by simpa using WeakerThan.pbl (R0.diagonal (∼ρ) 𝚺)⟩
  use ρ/[⌜ν⌝]
  intro h
  have h₄ : T ⊢ ρ/[⌜ν 🡒 ∼ρ/[⌜ν⌝]⌝] := h₁ _ (K_left hν)
  have h₅ := h₂ ν
  have h₆ := h₃ ν (∼ρ/[⌜ν⌝])
  have h₇ : T ⊢ ν := by
    -- `cl_prover` would unfold the codes to compare these sentences.
    generalize ρ'/[⌜(ρ/[⌜ν⌝] : ArithmeticSentence)⌝] = a at *
    generalize ρ'/[⌜(∼ρ/[⌜ν⌝] : ArithmeticSentence)⌝] = b at *
    generalize ρ/[⌜ν 🡒 ∼ρ/[⌜ν⌝]⌝] = c at *
    generalize ρ/[⌜ν⌝] = d at *
    cl_prover [hν, h, h₄, h₅, h₆]
  exact Consistent.not_bot (𝓢 := T) <| N_iff_CO.mp (K_left hν ⨀ h₇) ⨀ h₁ ν h₇

variable [𝗜𝚺₀ ⪯ T] [T.Presentation 𝚺 1]

variable (T) in
/-- For some `n`, if `J` defines a closed cut in every model of `T`, then provability in `T` along
its `n`-th logarithm and along `J` satisfy the hypotheses of `exists_unprovable_neg_or_neg`.
- [HP98]
-/
lemma exists_derivabilityConditions_cutProvability : ∃ n : ℕ, ∀ J : ArithmeticSemisentence 1,
    (∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T],
      ∃ I : ClosedCut M, {x : M | M ⊧/![x] J} = I.carrier) →
    letI ρ := cutProvability T (logFormula^[n] J)
    letI ρ' := cutProvability T J
    (∀ σ : ArithmeticSentence, T ⊢ σ → T ⊢ ρ/[⌜σ⌝]) ∧
    (∀ σ : ArithmeticSentence, T ⊢ ρ/[⌜σ⌝] 🡒 ρ'/[⌜(ρ/[⌜σ⌝] : ArithmeticSentence)⌝]) ∧
    ∀ σ π : ArithmeticSentence, T ⊢ ρ/[⌜σ⌝] ⋏ ρ/[⌜σ 🡒 π⌝] 🡒 ρ'/[⌜π⌝] := by
  have : 𝗣𝗔⁻ ⪯ T := WeakerThan.trans (𝓣 := 𝗜𝚺₀) inferInstance inferInstance
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  obtain ⟨m₁, h₁⟩ := exists_provabilityMatrix_of_provable_cut (U := T)
  obtain ⟨m₂, h₂⟩ := exists_provabilityMatrix_modusPonens (U := T)
  use m₁ + m₂
  intro J hJ
  set J' := logFormula^[m₁ + m₂] J
  replace hJ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] : ∃ (_ : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀)
      (I : ClosedCut M), (∀ x, J.Evalb ![x] ↔ x ∈ I.carrier) ∧
        ∀ x, J'.Evalb ![x] ↔ x ∈ (ClosedCut.log^[m₁ + m₂] I).carrier := by
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* T)
    obtain ⟨I, hI⟩ := hJ M
    exact ⟨this, I, Set.ext_iff.mp hI, Set.ext_iff.mp (setOf_logFormula_iterate _ hI)⟩
  have hn (k : ℕ) : T ⊢ Rew.subst ![(↑k : ArithmeticSemiterm Empty 0)] ▹ J' := by
    apply Arithmetic.complete.{0}
    intro M _ _
    obtain ⟨_, I, -, hJ'⟩ := hJ M
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton, numeral_eq_natCast]
      using (hJ' k).mpr (ClosedCut.natCast_mem _ k)
  have hs : T ⊢ ∀¹ (J' 🡒 Rew.subst ![‘#0 + 1’] ▹ J') := by
    apply Arithmetic.complete.{0}
    intro M _ _
    obtain ⟨_, I, -, hJ'⟩ := hJ M
    have (x : M) (hx : J'.Evalb ![x]) : J'.Evalb ![x + 1] :=
      (hJ' _).mpr <| Cut.succ_mem _ <| (hJ' x).mp hx
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using this
  and_intros
  · intro σ hσ
    obtain ⟨v, hv⟩ := exists_provabilityMatrix_of_provable hσ
    apply Arithmetic.complete.{0}
    intro M _ _
    obtain ⟨_, I, -, hJ'⟩ := hJ M
    exact (models_cutProvability_iff _ _).mpr ⟨v, (hJ' _).mpr (ClosedCut.natCast_mem _ v), hv M⟩
  · intro σ
    apply Arithmetic.complete.{0}
    intro M _ _
    obtain ⟨_, I, hJ, hJ'⟩ := hJ M
    apply Semantics.Imp.models_imply.mpr
    intro hσ
    obtain ⟨v, hv, hvσ⟩ := (models_cutProvability_iff _ _).mp hσ
    obtain ⟨y, hy, hyσ⟩ := h₁ J' σ _ (hn 0) (hn 1) hs (provable_forall_imp_cutProvability J' σ) M I
      v (ClosedCut.log_iterate_subset I (by omega) ((hJ' v).mp hv)) hvσ
    exact (models_cutProvability_iff _ _).mpr ⟨y, (hJ y).mpr hy, hyσ⟩
  · intro σ π
    apply Arithmetic.complete.{0}
    intro M _ _
    obtain ⟨_, I, hJ, hJ'⟩ := hJ M
    apply Semantics.Imp.models_imply.mpr
    intro h
    obtain ⟨hσ, hσπ⟩ := Semantics.And.models_and.mp h
    obtain ⟨v, hv, hvσ⟩ := (models_cutProvability_iff _ _).mp hσ
    obtain ⟨u, hu, huσ⟩ := (models_cutProvability_iff _ _).mp hσπ
    obtain ⟨y, hy, hyπ⟩ := h₂ M I σ π u v
      (ClosedCut.log_iterate_subset I (by omega) ((hJ' u).mp hu))
      (ClosedCut.log_iterate_subset I (by omega) ((hJ' v).mp hv)) huσ hvσ
    exact (models_cutProvability_iff _ _).mpr ⟨y, (hJ y).mpr hy, hyπ⟩

variable [Consistent T] {J : ArithmeticSemisentence 1}

/-- If a consistent `T` proves that `J` contains `0` and is closed under the successor, as for a cut
defined by `J` in `T`, then `T` does not prove that `J` contains no proof of `⊥` from `T`.
- [HP98]
-/
theorem not_provable_forall_cut_not_proof (zero : T ⊢ “!J 0”)
    (succ : T ⊢ “∀ x, !J x → !J (x + 1)”) :
    T ⊬ “∀ d, !J d → ¬!(Bootstrapping.proof T).sigma d !!⌜(⊥ : ArithmeticSentence)⌝” := by
  intro h
  have : 𝗣𝗔⁻ ⪯ T := WeakerThan.trans (𝓣 := 𝗜𝚺₀) inferInstance inferInstance
  have : 𝗥₀ ⪯ T := WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  obtain ⟨n, h₁⟩ := exists_derivabilityConditions_cutProvability T
  obtain ⟨m₁, h₂⟩ := exists_provabilityMatrix_modusPonens (U := T)
  obtain ⟨m₂, h₃⟩ := exists_proof_of_provabilityMatrix T
  set J' := logFormula^[m₁ + m₁] (logFormula^[m₂] (cutClosureFormula J))
  have hJ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] : ∃ (_ : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀)
      (I : ClosedCut M), (∀ x ∈ I.carrier, J.Evalb ![x]) ∧
        {x : M | M ⊧/![x] J'} = (ClosedCut.log^[m₁ + m₁] (ClosedCut.log^[m₂] I)).carrier := by
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* T)
    have hi : IsInductive {x : M | J.Evalb ![x]} := by
      constructor
      · simpa [models_iff] using models_of_provable (M := M) inferInstance zero
      · simpa [models_iff] using models_of_provable (M := M) inferInstance succ
    exact ⟨this, closedCutOfInductive _ hi, closedCutOfInductive_subset hi,
      setOf_logFormula_iterate _ <| setOf_logFormula_iterate m₂ <| setOf_cutClosureFormula J⟩
  obtain ⟨hJ₁, hJ₂, hJ₃⟩ := h₁ J' <| by
    intro M _ _
    obtain ⟨_, I, -, hI⟩ := hJ M
    use ClosedCut.log^[m₁ + m₁] (ClosedCut.log^[m₂] I)
  obtain ⟨σ, hσ⟩ := exists_unprovable_neg_or_neg hJ₁ hJ₂ hJ₃
  obtain ⟨c, hc⟩ := exists_provabilityMatrix_of_provable (show T ⊢ σ 🡒 ∼σ 🡒 ⊥ by cl_prover)
  apply hσ
  apply Arithmetic.complete.{0}
  intro M _ _
  obtain ⟨_, I, hI, hJ'⟩ := hJ M
  suffices ¬(M↓[ℒₒᵣ] ⊧ (cutProvability T J')/[⌜σ⌝] ∧ M↓[ℒₒᵣ] ⊧ (cutProvability T J')/[⌜∼σ⌝]) by
    simpa [models_iff, imp_iff_not_or] using this
  rintro ⟨h₄, h₅⟩
  obtain ⟨v, hv, hvσ⟩ := (models_cutProvability_iff _ _).mp h₄
  obtain ⟨u, hu, huσ⟩ := (models_cutProvability_iff _ _).mp h₅
  replace hv := (Set.ext_iff.mp hJ' v).mp hv
  replace hu := (Set.ext_iff.mp hJ' u).mp hu
  rw [Function.iterate_add_apply] at hv hu
  obtain ⟨y, hy, hyσ⟩ := h₂ M _ σ (∼σ 🡒 ⊥) c v (ClosedCut.natCast_mem _ c) hv (hc M) hvσ
  obtain ⟨z, hz, hz'⟩ := h₂ M _ (∼σ) ⊥ y u hy (ClosedCut.log_iterate_subset _ m₁.zero_le hu)
    hyσ huσ
  obtain ⟨d, hd, hd'⟩ := h₃ M I z _ hz (ClosedCut.natCast_mem _ _) hz'
  have h₆ : ∀ d, J.Evalb ![d] → ¬(Bootstrapping.proof T).sigma.val.Evalb
      ![d, ((⌜(⊥ : ArithmeticSentence)⌝ : ℕ) : M)] := by
    simpa [models_iff, Arithmetic.gödelNumber'_eq_coe_encode, Sentence.quote_eq_encode_nat,
      numeral_eq_natCast, -Sentence.coe_quote] using models_of_provable (M := M) inferInstance h
  exact h₆ d (hI d hd) hd'

end FFL.FirstOrder.Arithmetic
