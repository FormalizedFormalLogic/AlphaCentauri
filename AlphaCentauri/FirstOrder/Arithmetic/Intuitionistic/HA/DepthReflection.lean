module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.PartialTruth.Reflection
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.PartialTruth

/-!
# Reflection for derivations of bounded depth in `𝗛𝗔`

`𝗛𝗔` proves of a derivation from its axioms in which every formula has depth at most `n` that it
preserves truth, and hence the reflection principle for these derivations.

- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.KripkeStructure

open Bootstrapping Kripke.Structure Language PeanoExtension Semiformulaᵢ

/-- The binary predicate symbol of `𝗛𝗔ˣ[2]`. -/
local notation "𝗫" => predicateAtom ℒₒᵣ 2

local notation "ℒₒᵣˣ[" k "]" => Language.add ℒₒᵣ (Language.predicate k)

/-- If `X` satisfies the clauses of truth at the formulas of depth at most `k`, then the derivations
from the axioms of `𝗛𝗔` in which every formula has depth at most `k` preserve truth in the sense of
`X`.

- [Vis02]
-/
theorem provable_sequentTruthᵢ_of_depthDerivableᵢ : 𝗛𝗔ˣ[2] ⊢ ∀¹ (truthClausesᵢ 𝗫 🡒 ∀¹ ∀¹ ∀¹ (
    liftᵢ ℒₒᵣˣ[2] “e r s k. !depthDerivableᵢ k s r” 🡒 sequentTruthᵢ 𝗫 ⇜ ![#0, #2, #1])) := by
  apply provable_predicate_of_peanoExtension
  intro K P hHA hEq hInd x
  apply forces_all_truthClausesᵢ_imply P
  intro y k hk h
  suffices ∀ z, y ≼ z → ∀ s ∈ K.Domain z, ∀ r ∈ K.Domain z, ∀ e ∈ K.Domain z,
      DepthDerivableᵢ (P.toModel z k) (P.toModel z s) (P.toModel z r) →
        ForcesSet 𝗫 P z e s → z ⊩[![e, r]|Empty.elim] 𝗫 from
    (forces_all_iff (by simpa using hk) fun y _ s h ↦ forces_all_iff h fun y _ r h ↦
      forces_all_iff h fun y _ e h ↦ forces_lift_imp_iff P h (by simp)
        (by intro z; simp [DepthDerivableᵢ.defined.df]) fun y hy ↦
          forces_sequentTruthᵢ_iff P fun i ↦ K.domain_monotone hy (h i)).mpr this
  intro z hz s hs r hr e he hsr H
  exact (h.mono hk hz).forces_of_depthDerivableᵢ hEq hInd (K.domain_monotone hz hk)
    (hHA.of_subset Set.subset_union_left) hs hr he hsr H

/-- `𝗛𝗔` proves the reflection principle for the derivations from its axioms in which every formula
has depth at most `n`.

- [Vis02]
-/
theorem provable_depthDerivabilityᵢ_imply (n : ℕ) (σ π : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ ((depthDerivabilityᵢ σ π).val/[↑n])ⁱ 🡒 σ 🡒 π := by
  apply Theoryᵢ.complete.{0}
  intro K hK x
  obtain ⟨P⟩ := exists_peanoExtension hK
  apply Forces.imply.mpr
  intro y _ hd
  apply Forces.imply.mpr
  intro z hz hσ
  have hbv : ∀ i, (![] : Fin 0 → K.Carrier) i ∈ K.Domain z := fun i ↦ i.elim0
  have hd : DepthDerivableᵢ (↑n : P.Model z) {⌜σ⌝} ⌜π⌝ := by
    have := (P.forces_iff (φ := (depthDerivabilityᵢ σ π).val/[↑n]) (by simp) hbv).mp <| by
      simpa only [ORing.embedding_oRing, lMap_id] using
        hd.monotone (fun i ↦ i.elim0) (fun i ↦ i.elim) hz
    simpa [(depthDerivabilityᵢ.defined σ π).df] using this
  obtain ⟨c, hc, hcn, h⟩ := exists_isTruthAt_partialTrueᵢ hK P z n
  have hσn : depthᵢ ℒₒᵣ (⌜σ⌝ : P.Model z) ≤ ↑n := hd.depthᵢ_antecedent_le _ (by simp)
  have hπn : depthᵢ ℒₒᵣ (⌜π⌝ : P.Model z) ≤ ↑n := hd.depthᵢ_succedent_le
  rw [← hcn] at hd hσn hπn
  have hquote (τ : Sentenceᵢ ℒₒᵣ) : ∃ p ∈ K.Domain z, P.toModel z p = ⌜τ⌝ := by
    simpa [Sentenceᵢ.quote_eq_encode] using P.exists_models (φ := “p. p = ↑(Encodable.encode τ)”)
      (by simp) hbv (by simp)
  obtain ⟨p, hp, hpσ⟩ := hquote σ
  obtain ⟨r, hr, hrπ⟩ := hquote π
  obtain ⟨s, hs, hsp⟩ := P.exists_forall_toModel_eq₁ (φ := “s p. !insertDef s p 0”)
    (f := fun _ p ↦ {p}) (by simp) (by simp [singleton_eq_insert, emptyset_def]) hp
  obtain ⟨e, he, he'⟩ := P.exists_models (φ := (assignmentOfDef 0).val) (by simp) hbv
    ⟨assignmentOf ![], by simp [Matrix.empty_eq]⟩
  replace he' : P.toModel z e = assignmentOf (P.toModel z ∘ ![]) := by
    simpa [Matrix.comp_vecCons'', Matrix.empty_eq] using he'
  have hEq := models_eqᵢ hK
  have hInd : K ⊧* InductionSchemeᵢ ℒₒᵣ fun _ ↦ True := hK.of_subset Set.subset_union_right
  have hPA := (models_lMap_embedding hK).of_subset Set.subset_union_left
  have hσ : z ⊩[![e, p]|Empty.elim] (partialTrueᵢ n) := by
    apply (h.forces_quote_iff hc σ (K.rel_refl z) hbv he hp he' hpσ (by rwa [hpσ])).mpr
    simpa only [ORing.embedding_oRing, lMap_id] using hσ
  have hπ := (h.forces_quote_iff hc π (K.rel_refl z) hbv he hr he' hrπ (by rwa [hrπ])).mp <|
    h.forces_of_depthDerivableᵢ hEq hInd hc hPA hs hr he
      (by rwa [hsp z (K.rel_refl z), hpσ, hrπ]) fun w hw q hq hqs ↦
        (forces_congr_right hEq (K.domain_monotone hw he) hq (K.domain_monotone hw hp)
          (by simpa [hsp w hw] using hqs)).mpr <|
            hσ.monotone (Fin.forall_fin_two.mpr ⟨he, hp⟩) (fun i ↦ i.elim) hw
  simpa only [ORing.embedding_oRing, lMap_id] using hπ

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
