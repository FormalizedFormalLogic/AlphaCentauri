module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DepthDerivabilityAt
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Coded
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Reflection
public import AlphaCentauri.FirstOrder.Arithmetic.Function.Basic

/-!
# Reflection for derivations of bounded depth in `𝗛𝗔`

`𝗛𝗔` proves of a derivation from its axioms in which every formula has depth at most `n` that it
preserves truth, and hence the reflection principle for these derivations. It also proves that for
every `n` it proves this principle, by a derivation whose depth a `𝚺ᴬ₁` function of `n` bounds.

- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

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

/-- If `X` satisfies the clauses of truth at the formulas of depth at most `k`, then the reflection
principle holds for the derivations from the axioms of `𝗛𝗔` in which every formula has depth at most
`k`. -/
theorem provable_depthDerivabilityᵢ_imply_of_truthClausesᵢ (σ π : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔ˣ[2] ⊢ ∀¹ (truthClausesᵢ 𝗫 🡒 ((depthDerivabilityᵢ σ π).valⁱ 🡒 Rew.bShift ▹ (σ 🡒 π)).lMap
      (ORing.embedding ℒₒᵣˣ[2])) := by
  apply provable_predicate_of_peanoExtension
  intro K P hHA hEq hInd x
  apply forces_all_truthClausesᵢ_imply P
  intro y k hk h
  rw [LogicalConnective.HomClass.map_imply]
  apply Forces.imply.mpr
  intro z hz hd
  rw [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_imply]
  apply Forces.imply.mpr
  intro w hw hσ
  have hv : ∀ i, (![] : Fin 0 → K.Carrier) i ∈ K.Domain w := fun i ↦ i.elim0
  have hkw := K.domain_monotone (K.rel_trans hz hw) hk
  replace h := h.mono hk (K.rel_trans hz hw)
  have hd : DepthDerivableᵢ (P.toModel w k) {⌜σ⌝} ⌜π⌝ := by
    have hkz := K.domain_monotone hz hk
    simpa [(depthDerivabilityᵢ.defined σ π).df] using
      P.models_mono hw (by simp) (by simpa using hkz) <|
        (P.forces_iff (by simp) (by simpa using hkz)).mp hd
  have hσk : depthᵢ ℒₒᵣ (⌜σ⌝ : P.Model w) ≤ P.toModel w k := hd.depthᵢ_antecedent_le _ (by simp)
  have hπk : depthᵢ ℒₒᵣ (⌜π⌝ : P.Model w) ≤ P.toModel w k := hd.depthᵢ_succedent_le
  have hquote (τ : Sentenceᵢ ℒₒᵣ) : ∃ p ∈ K.Domain w, P.toModel w p = ⌜τ⌝ := by
    simpa [Sentenceᵢ.quote_eq_encode] using P.exists_models (φ := “p. p = ↑(Encodable.encode τ)”)
      (by simp) hv (by simp)
  obtain ⟨p, hp, hpσ⟩ := hquote σ
  obtain ⟨r, hr, hrπ⟩ := hquote π
  obtain ⟨s, hs, hsp⟩ := P.exists_forall_toModel_eq₁ (φ := “s p. !insertDef s p 0”)
    (f := fun _ p ↦ {p}) (by simp) (by simp [singleton_eq_insert, emptyset_def]) hp
  obtain ⟨e, he, he'⟩ := P.exists_models (φ := (assignmentOfDef 0).val) (by simp) hv
    ⟨assignmentOf ![], by simp [Matrix.empty_eq]⟩
  replace he' : P.toModel w e = assignmentOf (P.toModel w ∘ ![]) := by
    simpa [Matrix.comp_vecCons'', Matrix.empty_eq] using he'
  have hw := K.rel_refl w
  have hσ : w ⊩[![e, p]|Empty.elim] 𝗫 :=
    (h.forces_quote_iff hkw σ hw hv he hp he' hpσ (by rwa [hpσ])).mpr <|
      (Forces.lMap _).mpr <| Forces.bShift.mp <| (Forces.lMap _).mp hσ
  apply (Forces.lMap _).mpr
  apply Forces.bShift.mpr
  apply (Forces.lMap _).mp
  apply (h.forces_quote_iff hkw π hw hv he hr he' hrπ (by rwa [hrπ])).mp
  apply h.forces_of_depthDerivableᵢ hEq hInd hkw (hHA.of_subset Set.subset_union_left) hs hr he
    (by rwa [hsp w hw, hpσ, hrπ])
  intro u hu q hq hqs
  exact (forces_congr_right hEq (K.domain_monotone hu he) hq (K.domain_monotone hu hp)
    (by simpa [hsp u hu] using hqs)).mpr <|
      hσ.monotone (Fin.forall_fin_two.mpr ⟨he, hp⟩) (fun i ↦ i.elim) hu

/-- `𝗛𝗔` proves the reflection principle for the derivations from its axioms in which every formula
has depth at most `n`.

- [Vis02]
-/
theorem provable_depthDerivabilityᵢ_imply (n : ℕ) (σ π : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ ((depthDerivabilityᵢ σ π).val/[↑n])ⁱ 🡒 σ 🡒 π := by
  have h := provable_substPredicate (partialTrueᵢ n)
    (provable_depthDerivabilityᵢ_imply_of_truthClausesᵢ σ π)
  rw [substRel_all, LogicalConnective.HomClass.map_imply, ORing.embedding_add,
    substPredicate_lMap_add₁, lMap_id, substPredicate_truthClausesᵢ,
    substPredicate_predicateAtom] at h
  replace h := Theoryᵢ.provable_subst_of_provable_all h ↑n
  simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply,
    ← TransitiveRewriting.comp_app, Rew.subst_comp_bShift_eq_id, ReflectiveRewriting.id_app] at h
  rw [Rewriting.subst, Semiformula.toIntuitionistic_rew]
  exact h ⨀ provable_truthClausesᵢ_partialTrueᵢ n

/-! ## Uniformity in the depth -/

/-- `𝗛𝗔` proves that for every `n` it proves the reflection principle for the derivations from its
axioms in which every formula has depth at most `n`.

- [Vis02]
- [AM18]
-/
theorem provable_all_standardProvabilityAt_depthDerivabilityᵢ_imply (σ π : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ ∀¹ 𝗛𝗔.standardProvabilityAt
      ((depthDerivabilityᵢ σ π).valⁱ 🡒 Rew.bShift ▹ (σ 🡒 π)) :=
  provable_of_models_pi2.{0} (hierarchy_fefermanProvableAtᵢ isAxiom.sigma_prop _) fun _ _ _ v ↦
    models_fefermanProvableAtᵢ_iff.mpr <| fefermanProvableAtᵢ_of_provable_truthClausesᵢ_imply
      (provable_depthDerivabilityᵢ_imply_of_truthClausesᵢ σ π) v

/-- `𝗛𝗔` proves that for every `n` it proves `π` from the assumption that `π` has a derivation from
the axioms of `𝗛𝗔` in which every formula has depth at most `n`. -/
theorem provable_all_standardProvabilityAt_depthDerivabilityᵢ_top_imply (π : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ ∀¹ 𝗛𝗔.standardProvabilityAt ((depthDerivabilityᵢ ⊤ π).valⁱ 🡒 Rew.bShift ▹ π) := by
  have h : 𝗛𝗔 ⊢ ∀¹* (((depthDerivabilityᵢ ⊤ π).valⁱ 🡒 Rew.bShift ▹ (⊤ 🡒 π)) 🡒
      ((depthDerivabilityᵢ ⊤ π).valⁱ 🡒 Rew.bShift ▹ π)) := by
    apply Theoryᵢ.provable_allClosure_imp_iff_kripke.mpr
    intro K _ x v _ h y hy hd
    replace h := h y hy hd
    rw [LogicalConnective.HomClass.map_imply] at h
    exact h y (K.rel_refl y) Forces.verum
  exact Theoryᵢ.provable_all_imply_all (Theoryᵢ.provable_standardProvabilityAt_mono h) ⨀
    provable_all_standardProvabilityAt_depthDerivabilityᵢ_imply ⊤ π

/-- `𝗛𝗔` proves that provability in `𝗛𝗔` of an implication is derivability of the succedent from
the antecedent by derivations of some bounded depth. -/
theorem provable_standardProvability_imply_iff_exs_depthDerivabilityᵢ (σ π : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (σ 🡒 π) 🡘 ∃¹ (depthDerivabilityᵢ σ π).valⁱ := by
  rw [fefermanProvability_apply, ← Semiformula.toIntuitionistic_exs]
  have h (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 0 → M) :
      M ⊧/v (fefermanProvabilityPredᵢ isAxiom.val (σ 🡒 π)) ↔
        M ⊧/v (∃¹ (depthDerivabilityᵢ σ π).val) := by
    simp [(depthDerivabilityᵢ.defined σ π).df, fefermanProvableᵢ_imp_iff_exists_depthDerivableᵢ]
  apply Entailment.E_intro
  · exact provable_imp_of_models (k := 0) (by simp) fun M _ _ v ↦ (h M v).mp
  · exact provable_imp_of_models (k := 0) (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 _)
      fun M _ _ v ↦ (h M v).mpr

/-- `𝗛𝗔` proves that provability in `𝗛𝗔` is derivability of some bounded depth. -/
theorem provable_standardProvability_iff_exs_depthDerivabilityᵢ (π : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability π 🡘 ∃¹ (depthDerivabilityᵢ ⊤ π).valⁱ := by
  have h : 𝗛𝗔 ⊢ π 🡘 (⊤ 🡒 π) := by
    apply Theoryᵢ.provable_allClosure_iff_iff_kripke (n := 0) |>.mpr
    intro K _ x v hv
    exact ⟨fun h ↦ Forces.imply.mpr fun _ hy _ ↦ h.monotone hv (fun i ↦ i.elim) hy,
      fun h ↦ h x (K.rel_refl x) Forces.verum⟩
  exact Entailment.E_trans (ProvabilityAbstraction.Provabilityᵢ.ext h) <|
    provable_standardProvability_imply_iff_exs_depthDerivabilityᵢ ⊤ π

/-! ## Reflection inside a model -/

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Inside a model of `𝗜𝚺₁`, and for every number `n` of it, `𝗛𝗔` proves the reflection principle
for the derivations from its axioms in which every formula has depth at most `n`.

- [Vis02]
-/
theorem fefermanProvableAtᵢ_depthDerivabilityAt_imply (σ π : Sentenceᵢ ℒₒᵣ) (v : Fin 1 → V) :
    FefermanProvableAtᵢ isAxiom.val (depthDerivabilityAt σ π 🡒 Rew.bShift ▹ (σ 🡒 π)) v := by
  have h₁ : 𝗛𝗔 ⊢ ∀¹* (((depthDerivabilityᵢ σ π).valⁱ 🡒 Rew.bShift ▹ (σ 🡒 π)) 🡒
      (depthDerivabilityAt σ π 🡒 Rew.bShift ▹ (σ 🡒 π))) := by
    have h := provable_depthDerivabilityAt_iff_depthDerivabilityᵢ σ π
    apply Theoryᵢ.provable_allClosure_imp_iff_kripke.mpr
    intro K hK x v hv h' y hy hd
    exact h' y hy <| (Theoryᵢ.provable_allClosure_iff_iff_kripke (n := 1).mp h K hK y v
      fun i ↦ K.domain_monotone hy (hv i)).mp hd
  exact (FefermanProvableAtᵢ.of_allClosure (.of_presentation h₁) v).mp <|
    fefermanProvableAtᵢ_of_provable_truthClausesᵢ_imply
      (provable_depthDerivabilityᵢ_imply_of_truthClausesᵢ σ π) v

variable (π : Sentenceᵢ ℒₒᵣ)

lemma fefermanProvableAtᵢ_depthDerivabilityAt_top_imply (v : Fin 1 → V) :
    FefermanProvableAtᵢ isAxiom.val (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π) v := by
  have h₁ : 𝗛𝗔 ⊢ ∀¹* (((depthDerivabilityᵢ ⊤ π).valⁱ 🡒 Rew.bShift ▹ (⊤ 🡒 π)) 🡒
      (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π)) := by
    have h := provable_depthDerivabilityAt_iff_depthDerivabilityᵢ ⊤ π
    apply Theoryᵢ.provable_allClosure_imp_iff_kripke.mpr
    intro K hK x v hv h' y hy hd
    have hd := (Theoryᵢ.provable_allClosure_iff_iff_kripke (n := 1).mp h K hK y v
      fun i ↦ K.domain_monotone hy (hv i)).mp hd
    have h' := h' y hy hd
    rw [LogicalConnective.HomClass.map_imply] at h'
    exact h' y (K.rel_refl y) Forces.verum
  exact (FefermanProvableAtᵢ.of_allClosure (.of_presentation h₁) v).mp <|
    fefermanProvableAtᵢ_of_provable_truthClausesᵢ_imply
      (provable_depthDerivabilityᵢ_imply_of_truthClausesᵢ ⊤ π) v

/-- `𝗛𝗔` proves that for every `n` it proves `π` from the assumption that `π` is derivable with
depth at most `n`.

- [AM18]
-/
theorem provable_all_standardProvabilityAt_depthDerivabilityAt_top_imply :
    𝗛𝗔 ⊢ ∀¹ 𝗛𝗔.standardProvabilityAt (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π) :=
  provable_of_models_pi2.{0} (k := 1) (hierarchy_fefermanProvableAtᵢ isAxiom.sigma_prop _)
    fun _ _ _ v ↦ models_fefermanProvableAtᵢ_iff.mpr <|
      fefermanProvableAtᵢ_depthDerivabilityAt_top_imply π v

end

/-! ## A bound for the depth of the reflection principle -/

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (π : Sentenceᵢ ℒₒᵣ)

lemma fefermanProvableAtᵢ_depthDerivabilityAt_top_imply (v : Fin 1 → V) :
    FefermanProvableAtᵢ isAxiom.val (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π) v := by
  have h₁ : 𝗛𝗔 ⊢ ∀¹* (((depthDerivabilityᵢ ⊤ π).valⁱ 🡒 Rew.bShift ▹ (⊤ 🡒 π)) 🡒
      (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π)) := by
    have h := provable_depthDerivabilityAt_iff_depthDerivabilityᵢ ⊤ π
    apply Theoryᵢ.provable_allClosure_imp_iff_kripke.mpr
    intro K hK x v hv h' y hy hd
    have hd := (Theoryᵢ.provable_allClosure_iff_iff_kripke (n := 1).mp h K hK y v
      fun i ↦ K.domain_monotone hy (hv i)).mp hd
    have h' := h' y hy hd
    rw [LogicalConnective.HomClass.map_imply] at h'
    exact h' y (K.rel_refl y) Forces.verum
  exact (FefermanProvableAtᵢ.of_allClosure (.of_presentation h₁) v).mp <|
    fefermanProvableAtᵢ_of_provable_truthClausesᵢ_imply
      (provable_depthDerivabilityᵢ_imply_of_truthClausesᵢ ⊤ π) v

/-- `𝗛𝗔` proves that for every `n` it proves `π` from the assumption that `π` is derivable with
depth at most `n`.

- [AM18]
-/
theorem provable_all_standardProvabilityAt_depthDerivabilityAt_top_imply :
    𝗛𝗔 ⊢ ∀¹ 𝗛𝗔.standardProvabilityAt (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π) :=
  provable_of_models (k := 1) (hierarchy_fefermanProvableAtᵢ isAxiom.sigma_prop _) fun _ _ _ v ↦
    models_fefermanProvableAtᵢ_iff.mpr <| fefermanProvableAtᵢ_depthDerivabilityAt_top_imply π v

/-- The graph of `depthReflectionBound π`. -/
noncomputable def depthReflectionBoundGraph : 𝚺ᴬ₁.Semisentence 2 := minimalGraph <| .mkSigma
  (“m n. n ≤ m” ⋏ depthDerivableAtᵢ ⊤ (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π) ⇜ ![#1, #0])
  (by simp [hierarchy_depthDerivableAtᵢ.rew])

variable {π} in
private lemma evalb_of_depthReflectionBoundGraph {m n : V}
    (h : (depthReflectionBoundGraph π).val.Evalb ![m, n]) :
    n ≤ m ∧ DepthDerivableAtᵢ ⊤ m (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π) ![n] := by
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗕𝚺₁ 𝗜𝚺₁ inferInstance
  simpa [Semiformula.eval_substs, Function.comp_def, Matrix.comp_vecCons',
    Matrix.constant_eq_singleton] using evalb_of_evalb_minimalGraph h

lemma existsUnique_depthReflectionBoundGraph (n : V) :
    ∃! m, (depthReflectionBoundGraph π).val.Evalb ![m, n] := by
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗕𝚺₁ 𝗜𝚺₁ inferInstance
  apply existsUnique_evalb_minimalGraph
  obtain ⟨d, h⟩ := fefermanProvableAtᵢ_iff_exists_depthDerivableAtᵢ.mp <|
    fefermanProvableAtᵢ_depthDerivabilityAt_top_imply π ![n]
  use max n d
  simpa [Semiformula.eval_substs, Function.comp_def, Matrix.comp_vecCons',
    Matrix.constant_eq_singleton] using h.mono (le_max_right n d)

/-- A bound for the depth of a derivation in `𝗛𝗔` of the reflection principle for the derivations
of `π` of depth at most `n`. -/
noncomputable def depthReflectionBound (n : V) : V :=
  Classical.choose! (existsUnique_depthReflectionBoundGraph π n)

instance depthReflectionBound.defined :
    𝚺ᴬ₁-Function₁ (depthReflectionBound π : V → V) via depthReflectionBoundGraph π := .mk fun v ↦ by
  have h := Classical.choose!_eq_iff_right (existsUnique_depthReflectionBoundGraph π (v 1))
    (x := v 0)
  rw [← Matrix.fun_eq_vec_two] at h
  exact h.symm

instance depthReflectionBound.definable :
    𝚺ᴬ₁-Function₁ (depthReflectionBound π : V → V) := (defined π).to_definable

@[simp, grind .]
lemma le_depthReflectionBound (n : V) : n ≤ depthReflectionBound π n :=
  (evalb_of_depthReflectionBoundGraph <|
    Classical.choose!_spec (existsUnique_depthReflectionBoundGraph π n)).1

/-- The reflection principle for the derivations of `π` of depth at most `n` has a derivation of
depth at most `depthReflectionBound π n`. -/
@[simp, grind .]
theorem depthDerivableAtᵢ_depthReflectionBound (n : V) :
    DepthDerivableAtᵢ ⊤ (depthReflectionBound π n)
      (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π) ![n] :=
  (evalb_of_depthReflectionBoundGraph <|
    Classical.choose!_spec (existsUnique_depthReflectionBoundGraph π n)).2

/-- `𝗛𝗔` proves that `depthReflectionBound π` is total. -/
lemma provable_all_exs_depthReflectionBoundGraph :
    𝗛𝗔 ⊢ ∀¹ ∃¹ (depthReflectionBoundGraph π).valⁱ :=
  provable_of_models (k := 1) (ψ := ∃¹ (depthReflectionBoundGraph π).val) (by simp)
    fun M _ _ v ↦ by simp [(depthReflectionBound.defined π).df]

/-- `𝗛𝗔` proves that `depthReflectionBound π` is single-valued. -/
lemma provable_depthReflectionBoundGraph_unique :
    𝗛𝗔 ⊢ ∀¹* ((depthReflectionBoundGraph π).valⁱ ⇜ ![#0, #2] ⋏
      (depthReflectionBoundGraph π).valⁱ ⇜ ![#1, #2] 🡒 ᵢ“#0 = #1” : Semisentenceᵢ ℒₒᵣ 3) := by
  have h := provable_imp_of_models (k := 3)
    (φ := (depthReflectionBoundGraph π).val ⇜ ![#0, #2] ⋏
      (depthReflectionBoundGraph π).val ⇜ ![#1, #2])
    (ψ := “#0 = #1”) (by simp) fun M _ _ v ↦ by
      simp [(depthReflectionBound.defined π).df, Semiformula.eval_substs]
      grind
  simpa [Semiformula.toIntuitionistic_rew, Semiformula.Operator.eq_def] using h

/-- `𝗛𝗔` proves of the value `m` of `depthReflectionBound π` at `n` that `n ≤ m`, and that the
reflection principle for the derivations of `π` of depth at most `n` has a derivation of depth at
most `m`.

- [AM18]
-/
theorem provable_depthReflectionBoundGraph_imp :
    𝗛𝗔 ⊢ ∀¹* ((depthReflectionBoundGraph π).valⁱ 🡒 ᵢ“#1 ≤ #0” ⋏
      depthDerivabilityAt ⊤ (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π) ⇜ ![#1, #0]) := by
  have h := provable_imp_of_models (k := 2) (φ := (depthReflectionBoundGraph π).val)
    (ψ := “#1 ≤ #0” ⋏
      depthDerivableAtᵢ ⊤ (depthDerivabilityAt ⊤ π 🡒 Rew.bShift ▹ π) ⇜ ![#1, #0])
    (by simp [hierarchy_depthDerivableAtᵢ.rew]) fun M _ _ v h ↦ by
      obtain ⟨h, h'⟩ := evalb_of_depthReflectionBoundGraph (m := v 0) (n := v 1) <| by
        rwa [← Matrix.fun_eq_vec_two]
      simpa [Semiformula.eval_substs, Function.comp_def, Matrix.comp_vecCons',
        Matrix.constant_eq_singleton] using And.intro h h'
  simpa [Semiformula.toIntuitionistic_rew, Semiformula.Operator.le_def, depthDerivabilityAt]
    using h

end

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
