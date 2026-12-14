module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform
public import Foundation.FirstOrder.Incompleteness.Reflection.Unboundedness

/-!
# Unboundedness of local `𝚺` reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping

variable (T : ArithmeticTheory) [T.Δ₁] (m : ℕ)

private noncomputable def sigmaTrueWitness : ℬ[<, ℒₒᵣ].Prenex 𝚷 m Empty 2 :=
  (partialTrue 𝚺 (m + 1)).sigma_prop.prenex.sigmaInv

private noncomputable def boundedReflectionBody : 𝚷ᴬ_[m + 1].Semisentence 2 := .mkPi
  “y v. ∃ x < y, (∀ w, !(negGraph ℒₒᵣ) w v → !(proof T).pi.val x w) ∧
    ∀ z < x, (!(isSentence ℒₒᵣ).sigma.val z ∧ !(isPrenexHierarchy 𝚺 (m + 1)).sigma.val z ∧
      !(provable T) z) → ∃ w < y, !(sigmaTrueWitness m).val w z”
  (by
    have h : 1 ≤ m + 1 := Nat.le_add_left 1 m
    simp [(negGraph ℒₒᵣ).sigma_prop.mono h, (proof T).pi.pi_prop.mono h,
      (isSentence ℒₒᵣ).sigma.sigma_prop.mono h,
      (isPrenexHierarchy 𝚺 (m + 1)).sigma.sigma_prop.mono h,
      (provable T).sigma_prop.mono h, (sigmaTrueWitness m).val_hierarchy.mono (Nat.le_succ m)])

private noncomputable def boundedReflectionFormula : ℬ[<, ℒₒᵣ].Prenex 𝚺 (m + 2) Empty 1 :=
  (boundedReflectionBody T m).pi_prop.prenex.sigma

private noncomputable def boundedReflectionFixedpoint : ArithmeticSentence :=
  fixedpoint (boundedReflectionFormula T m).val

private noncomputable def boundedReflectionSentence : ℬ[<, ℒₒᵣ].Prenex 𝚺 (m + 2) Empty 0 :=
  (boundedReflectionFormula T m).rew (Rew.subst ![⌜boundedReflectionFixedpoint T m⌝])

variable {T m}

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma exists_bound_of_forall_lt (P : ℕ → V → Prop) :
    ∀ N : ℕ, (∀ i < N, ∃ w, P i w) → ∃ c : V, ∀ i < N, ∃ w < c, P i w
  | 0, _ => by simp
  | N + 1, h => by
    obtain ⟨c, hc⟩ := exists_bound_of_forall_lt P N fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    obtain ⟨w₀, hw₀⟩ := h N (Nat.lt_succ_self N)
    use max c (w₀ + 1)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · obtain ⟨w, hw, hP⟩ := hc i hi
      exact ⟨w, lt_max_of_lt_left hw, hP⟩
    · exact ⟨w₀, lt_max_of_lt_right (lt_add_one w₀), hw₀⟩

variable [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(m + 1)]

private lemma exists_sigmaTrueWitness_iff (z : V) :
    (∃ w, V ⊧/![w, z] (sigmaTrueWitness m).val) ↔ PartialTrue 𝚺 (m + 1) z := by
  have h := models_of_provable (M := V) inferInstance
    ((partialTrue 𝚺 (m + 1)).sigma_prop.provable_prenex (𝗕𝚺 (m + 1)))
  simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq] at h
  have h' := h ![z]
  rw [Bounding.Prenex.models_sigmaInv] at h'
  simpa [sigmaTrueWitness, (PartialTrue.sigma_defined (V := V) (m + 1)).df,
    -Bounding.Prenex.val_piInv, -Bounding.Prenex.val_sigmaInv] using h'.symm

private lemma models_boundedReflectionSentence_iff :
    V↓[ℒₒᵣ] ⊧ (boundedReflectionSentence T m).val ↔
      ∃ y : V, ∃ x < y, Proof T x (neg ℒₒᵣ ⌜boundedReflectionFixedpoint T m⌝) ∧
        ∀ z < x, Language.IsSentence ℒₒᵣ z → IsPrenexHierarchy 𝚺 (m + 1) z → Provable T z →
          ∃ w < y, V ⊧/![w, z] (sigmaTrueWitness m).val := by
  have h := models_of_provable (M := V) inferInstance
    ((boundedReflectionBody T m).pi_prop.provable_prenex (𝗕𝚺 (m + 1)))
  simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq] at h
  have e : V↓[ℒₒᵣ] ⊧ (boundedReflectionSentence T m).val ↔
      ∃ y : V, V ⊧/![y, ⌜boundedReflectionFixedpoint T m⌝] (boundedReflectionBody T m).val := by
    rw [boundedReflectionSentence, Bounding.Prenex.val_rew]
    change V↓[ℒₒᵣ] ⊧ (boundedReflectionFormula T m).val/[⌜boundedReflectionFixedpoint T m⌝] ↔ _
    have e' : V↓[ℒₒᵣ] ⊧ (boundedReflectionFormula T m).val/[⌜boundedReflectionFixedpoint T m⌝] ↔
        V ⊧/![⌜boundedReflectionFixedpoint T m⌝] (boundedReflectionFormula T m).val := by
      simp [models_iff, -Bounding.Prenex.val_piInv, -Bounding.Prenex.val_sigmaInv]
    rw [e', boundedReflectionFormula, Bounding.Prenex.models_sigma]
    simp [h]
  rw [e]
  simp [boundedReflectionBody]

end

section

variable [𝗜𝚺₁ ⪯ T] [𝗕𝚺(m + 1) ⪯ T]

private lemma provable_localReflectionOn_of_unprovable (h : T ⊬ ∼boundedReflectionFixedpoint T m) :
    insert (boundedReflectionSentence T m).val T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (m + 1)] T := by
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  have hI : 𝗜𝚺₁ ⪯ insert (boundedReflectionSentence T m).val T :=
    (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset (Set.subset_insert _ _))
  have : 𝗘𝗤 ℒₒᵣ ⪯ insert (boundedReflectionSentence T m).val T :=
    (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans hI
  apply Arithmetic.complete.{0}
  intro M _ hM
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁ _ (le := hI) hM
  have : M↓[ℒₒᵣ] ⊧* 𝗕𝚺(m + 1) := ModelsTheory.of_provably_subtheory M (𝗕𝚺(m + 1)) _
    (le := (inferInstance : 𝗕𝚺(m + 1) ⪯ T).trans (WeakerThan.ofSubset (Set.subset_insert _ _)))
    hM
  obtain ⟨y, x, -, hx, H⟩ :=
    models_boundedReflectionSentence_iff.mp (hM.models_set (Set.mem_insert _ _))
  have hlt : (⌜σ.val⌝ : M) < x := by
    by_contra! hle
    rw [← Sentence.coe_quote_eq_quote] at hle
    obtain ⟨j, rfl⟩ := eq_nat_of_le_nat hle
    apply h
    apply provable_of_standard_proof (V := M) (n := j)
    simpa [Sentence.quote_eq] using hx
  apply Semantics.Imp.models_imply.mpr
  intro hpr
  obtain ⟨w, -, hw⟩ := H _ hlt (Language.IsSentence.quote (L := ℒₒᵣ) _)
    ((isPrenexHierarchy_quote_iff _).mpr ⟨σ, rfl⟩)
    (by simpa [models_iff, Arithmetic.standardProvability_def] using hpr)
  exact (partialTrue_quote_iff σ).mp ((exists_sigmaTrueWitness_iff _).mp ⟨w, hw⟩)

private lemma provable_boundedReflectionSentence_of_provable
    (h : T ⊢ ∼boundedReflectionFixedpoint T m) :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1)] T ⊢ (boundedReflectionSentence T m).val := by
  obtain ⟨d⟩ := h
  apply Arithmetic.complete.{0}
  intro M _ _
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁
    (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1)] T)
    (le := (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left))
    inferInstance
  have : M↓[ℒₒᵣ] ⊧* 𝗕𝚺(m + 1) := ModelsTheory.of_provably_subtheory M (𝗕𝚺(m + 1))
    (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1)] T)
    (le := (inferInstance : 𝗕𝚺(m + 1) ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left))
    inferInstance
  have hR : M↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1)] T :=
    .of_subset' (Set.subset_union_right (s := T))
  obtain ⟨c, hc⟩ := exists_bound_of_forall_lt (V := M)
    (fun i w ↦ Language.IsSentence ℒₒᵣ (i : M) → IsPrenexHierarchy 𝚺 (m + 1) (i : M) →
      Provable T (i : M) → M ⊧/![w, (i : M)] (sigmaTrueWitness m).val)
    ⌜d⌝ fun i _ ↦ by
      by_cases hi : Language.IsSentence ℒₒᵣ (i : M) ∧ IsPrenexHierarchy 𝚺 (m + 1) (i : M) ∧
          Provable T (i : M)
      · obtain ⟨hsen, hpre, hpr⟩ := hi
        obtain ⟨σ, rfl⟩ := Language.IsSemisentence.sound_natCast (n := 0) (by simpa using hsen)
        rw [Sentence.coe_quote_eq_quote] at hpre hpr
        obtain ⟨σ, rfl⟩ := (isPrenexHierarchy_quote_iff σ).mp hpre
        have hrefl : M↓[ℒₒᵣ] ⊧ T.standardProvability.refl σ.val :=
          hR.models_set ⟨σ.val, Bounding.Prenex.val_hierarchy, rfl⟩
        obtain ⟨w, hw⟩ := (exists_sigmaTrueWitness_iff _).mpr <| (partialTrue_quote_iff σ).mpr <|
          Semantics.Imp.models_imply.mp hrefl
            (by simpa [models_iff, Arithmetic.standardProvability_def] using hpr)
        use w
        intro _ _ _
        rwa [Sentence.coe_quote_eq_quote]
      · use 0
        intro hsen hpre hpr
        exact absurd ⟨hsen, hpre, hpr⟩ hi
  apply models_boundedReflectionSentence_iff.mpr
  use max c ((⌜d⌝ : ℕ) + 1), (⌜d⌝ : ℕ)
  constructor
  · exact lt_max_of_lt_right (lt_add_one _)
  constructor
  · have hp : Proof T ((⌜d⌝ : ℕ) : M) ⌜∼boundedReflectionFixedpoint T m⌝ := by
      simp [coe_quote_proof_eq]
    simpa [Sentence.quote_eq] using hp
  · intro z hz hsen hpre hpr
    obtain ⟨i, rfl⟩ := eq_nat_of_lt_nat hz
    obtain ⟨w, hw, hW⟩ := hc i (by exact_mod_cast hz)
    exact ⟨w, lt_max_of_lt_left hw, hW hsen hpre hpr⟩

private lemma not_provable_localReflectionOn_Pi_succ_succ_of_Sigma_succ
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1)] T)) :
    ¬T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1)] T ⊢*
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (m + 2)] T := by
  intro hR
  have e : T ⊢ boundedReflectionFixedpoint T m 🡘 (boundedReflectionSentence T m).val := by
    rw [boundedReflectionSentence, Bounding.Prenex.val_rew]
    exact (inferInstance : 𝗜𝚺₁ ⪯ T).pbl (diagonal _)
  set θ := boundedReflectionSentence T m
  by_cases hθ : T ⊢ ∼θ.val
  · have h₁ := provable_boundedReflectionSentence_of_provable (T := T) (m := m) <| by
      cl_prover [hθ, e]
    have h₂ : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1)] T ⊢ ∼θ.val :=
      (WeakerThan.ofSubset Set.subset_union_left).pbl hθ
    exact (inconsistent_iff_provable_bot.mpr (by cl_prover [h₁, h₂])).not_con hC
  · have hA : insert θ.val T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1)] T :=
      provable_localReflectionOn_hierarchy_of_prenexHierarchy_of_BSigma
        (WeakerThan.ofSubset (Set.subset_insert _ _))
        (provable_localReflectionOn_of_unprovable fun h ↦ hθ (by cl_prover [h, e]))
    have hle : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1)] T ⪯ insert θ.val T := by
      apply WeakerThan.ofAxm!
      rintro σ (hσ | hσ)
      · exact by_axm (Set.mem_insert_of_mem _ hσ)
      · exact hA hσ
    have h₁ : T ⊢ θ.val 🡒 T.standardProvability.refl (∼θ.val) :=
      deduction_iff.mp <| hle.pbl <| hR <|
        T.standardProvability.mem_localReflectionOn_iff.mpr
          ⟨_, ⟨∼θ, (Bounding.Prenex.val_neg θ).symm⟩, rfl⟩
    exact hθ <| ProvabilityAbstraction.löb_theorem (𝔅 := T.standardProvability) <| by
      cl_prover [h₁]

variable {n : ℕ} [NeZero n]

/-- If `T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n] T` is consistent, it does not prove local reflection for
prenex `𝚷ᴬ_[n + 1]` sentences.
- [Bek05, Corollary 2.22] -/
theorem not_provable_localReflectionOn_Pi_succ_of_Sigma [𝗕𝚺n ⪯ T]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n] T)) :
    ¬T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n] T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact not_provable_localReflectionOn_Pi_succ_succ_of_Sigma_succ hC

end

section PrenexPi

variable (T m)

private noncomputable def piReflectionGuard : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p v. ∃ x, !(qqToPrenexDef 𝚷 (m + 1)) x p ∧ !(isSemiformula ℒₒᵣ).sigma 0 x ∧
    !(shiftGraph ℒₒᵣ) x x ∧ !(isPrenexHierarchy 𝚷 (m + 1)).sigma x ∧ !(provable T) x ∧
    ∃ w, !(negGraph ℒₒᵣ) w v ∧ ∀ u < x, ¬!(proof T).pi u w”

private lemma hierarchy_neg_piReflectionGuard :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 (∼(piReflectionGuard T m).val) :=
  (piReflectionGuard T m).sigma_prop.neg

private noncomputable def piReflectionFormula : ℬ[<, ℒₒᵣ].Prenex 𝚷 (m + 1) Empty 1 :=
  Bounding.Prenex.pairAll <| Bounding.Prenex.pairOr
    ((hierarchy_neg_piReflectionGuard T m).prenex.raise (Nat.le_add_left 1 m))
    ((prenexSatisfiedPrenex 𝚷 m).rew (Rew.subst ![‘0’, #0]))

private noncomputable def piReflectionFixedpoint : ArithmeticSentence :=
  fixedpoint (piReflectionFormula T m).val

private noncomputable def piReflectionSentence : ℬ[<, ℒₒᵣ].Prenex 𝚷 (m + 1) Empty 0 :=
  (piReflectionFormula T m).rew (Rew.subst ![⌜piReflectionFixedpoint T m⌝])

variable {T m}

private lemma models_piReflectionSentence_iff {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    V↓[ℒₒᵣ] ⊧ (piReflectionSentence T m).val ↔
      ∀ p : V, (∃ x, x = qqToPrenex 𝚷 (m + 1) p ∧ IsSemiformula ℒₒᵣ 0 x ∧ shift ℒₒᵣ x = x ∧
        IsPrenexHierarchy 𝚷 (m + 1) x ∧ Provable T x ∧
          ∀ u < x, ¬Proof T u (neg ℒₒᵣ ⌜piReflectionFixedpoint T m⌝)) →
        PrenexSatisfied 𝚷 (m + 1) 0 p := by
  have hG := models_of_provable (M := V) inferInstance
    ((hierarchy_neg_piReflectionGuard T m).provable_prenex (𝗕𝚺 1))
  simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq] at hG
  have e : V↓[ℒₒᵣ] ⊧ (piReflectionSentence T m).val ↔
      V ⊧/![⌜piReflectionFixedpoint T m⌝] (piReflectionFormula T m).val := by
    simp [piReflectionSentence, models_iff, -Bounding.Prenex.val_piInv,
      -Bounding.Prenex.val_sigmaInv]
  rw [e, piReflectionFormula, Semiformula.Evalb, Bounding.Prenex.eval_pairAll]
  apply forall_congr'
  intro p
  rw [Bounding.Prenex.eval_pairOr, Bounding.Prenex.models_raise, ← hG, imp_iff_not_or]
  apply or_congr
  · rw [LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq]
    apply not_congr
    simp [piReflectionGuard, eq_comm]
  · have h := eval_prenexSatisfiedPrenex (V := V) 𝚷 m 0 p
    simp only [Semiformula.Evalb] at h
    rw [← h, Bounding.Prenex.val_rew, Semiformula.eval_rew]
    apply iff_of_eq
    congr 2
    funext i
    match i with
    | 0 => simp
    | 1 => simp

variable [𝗜𝚺₁ ⪯ T]

private lemma provable_localReflectionOn_Pi_of_unprovable (h : T ⊬ ∼piReflectionFixedpoint T m) :
    insert (piReflectionSentence T m).val T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (m + 1)] T := by
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  have hI : 𝗜𝚺₁ ⪯ insert (piReflectionSentence T m).val T :=
    (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset (Set.subset_insert _ _))
  have : 𝗘𝗤 ℒₒᵣ ⪯ insert (piReflectionSentence T m).val T :=
    (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans hI
  apply Arithmetic.complete.{0}
  intro M _ hM
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁ _ (le := hI) hM
  have hθ := models_piReflectionSentence_iff.mp (hM.models_set (Set.mem_insert _ _))
  apply Semantics.Imp.models_imply.mpr
  intro hpr
  have hφ := (prenexSatisfied_quote_iff (V := M) φ ![]).mp <| by
    rw [matrixToVec_nil]
    apply hθ
    use ⌜φ.val⌝
    and_intros
    · simp [Bounding.Prenex.val, quote_toPrenex]
    · simp
    · simp
    · exact (isPrenexHierarchy_quote_iff _).mpr ⟨φ, rfl⟩
    · simpa [models_iff, Arithmetic.standardProvability_def] using hpr
    · intro u hu hp
      rw [← Sentence.coe_quote_eq_quote] at hu
      obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hu
      apply h
      apply provable_of_standard_proof (V := M) (n := j)
      simpa [Sentence.quote_eq] using hp
  simpa [models_iff] using hφ

private lemma provable_piReflectionSentence_of_provable (h : T ⊢ ∼piReflectionFixedpoint T m) :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (m + 1)] T ⊢ (piReflectionSentence T m).val := by
  obtain ⟨d⟩ := h
  apply Arithmetic.complete.{0}
  intro M _ _
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁
    (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (m + 1)] T)
    (le := (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left))
    inferInstance
  have hR : M↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (m + 1)] T :=
    .of_subset' (Set.subset_union_right (s := T))
  apply models_piReflectionSentence_iff.mpr
  rintro p ⟨x, hxp, hsemi, hshift, hpre, hpr, hx⟩
  have hd : Proof T ((⌜d⌝ : ℕ) : M) (neg ℒₒᵣ ⌜piReflectionFixedpoint T m⌝) := by
    have hp : Proof T ((⌜d⌝ : ℕ) : M) ⌜∼piReflectionFixedpoint T m⌝ := by
      simp [coe_quote_proof_eq]
    simpa [Sentence.quote_eq] using hp
  obtain ⟨k, rfl⟩ := eq_nat_of_le_nat <| not_lt.mp fun hlt ↦ hx _ hlt hd
  obtain ⟨F, hF⟩ := IsSemiformula.sound <| isSemiformula_natCast_iff.mpr hsemi
  have hshiftN : shift ℒₒᵣ k = k := by
    have h := DefinedFunction.shigmaOne_absolute_func M
      shift.defined (shift.defined (L := ℒₒᵣ) (V := M)) ![k]
    simp only [Matrix.cons_val_zero, Function.comp_apply] at h
    exact_mod_cast h.trans hshift
  have hF' : Rewriting.shift F = F := by
    apply (Semiformula.quote_inj_iff (V := ℕ)).mp
    rw [Semiformula.quote_shift, hF, hshiftN]
  obtain ⟨σ, rfl⟩ : ∃ σ : ArithmeticSentence, ⌜σ⌝ = k :=
    ⟨F.toEmpty (Semiformula.freeVariables_eq_empty_of_shift_eq hF'),
      by simp [Sentence.quote_def, hF]⟩
  rw [Sentence.coe_quote_eq_quote] at hpre hpr hxp
  obtain ⟨φ, rfl⟩ := (isPrenexHierarchy_quote_iff σ).mp hpre
  obtain rfl : p = ⌜φ.matrix.val⌝ := by
    rw [Bounding.Prenex.val, quote_toPrenex, qqToPrenex_inj] at hxp
    exact hxp.symm
  have hrefl : M↓[ℒₒᵣ] ⊧ T.standardProvability.refl φ.val :=
    hR.models_set ⟨φ.val, ⟨φ, rfl⟩, rfl⟩
  have hφ : M↓[ℒₒᵣ] ⊧ φ.val := Semantics.Imp.models_imply.mp hrefl
    (by simpa [models_iff, Arithmetic.standardProvability_def] using hpr)
  simpa [models_iff] using (prenexSatisfied_quote_iff (V := M) φ ![]).mpr hφ

variable {n : ℕ} [NeZero n]

/-- If `T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n] T` is consistent, it does not prove local
reflection for prenex `𝚺ᴬ_[n]` sentences.
- [Bek05, proof of Proposition 2.25] -/
theorem not_provable_localReflectionOn_Sigma_of_Pi
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n] T)) :
    ¬T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n] T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  intro hR
  have e : T ⊢ piReflectionFixedpoint T m 🡘 (piReflectionSentence T m).val := by
    rw [piReflectionSentence, Bounding.Prenex.val_rew]
    exact (inferInstance : 𝗜𝚺₁ ⪯ T).pbl (diagonal _)
  set θ := piReflectionSentence T m
  by_cases hθ : T ⊢ ∼θ.val
  · have h₁ := provable_piReflectionSentence_of_provable (T := T) (m := m) <| by
      cl_prover [hθ, e]
    have h₂ : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (m + 1)] T ⊢ ∼θ.val :=
      (WeakerThan.ofSubset Set.subset_union_left).pbl hθ
    exact (inconsistent_iff_provable_bot.mpr (by cl_prover [h₁, h₂])).not_con hC
  · have hA : insert θ.val T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (m + 1)] T :=
      provable_localReflectionOn_Pi_of_unprovable fun h ↦ hθ (by cl_prover [h, e])
    have hle : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (m + 1)] T ⪯ insert θ.val T := by
      apply WeakerThan.ofAxm!
      rintro σ (hσ | hσ)
      · exact by_axm (Set.mem_insert_of_mem _ hσ)
      · exact hA hσ
    have hI : Inconsistent (insert θ.val T) :=
      T.standardProvability.inconsistent_of_provable_localReflectionOn_insert
        (Γ' := ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (m + 1)) (fun _ hσ ↦ hσ.neg) θ.val_prenexHierarchy
        fun hσ ↦ hle.pbl (hR hσ)
    have h₁ : T ⊢ θ.val 🡒 ⊥ := deduction_iff.mp (inconsistent_iff_provable_bot.mp hI)
    exact hθ (by cl_prover [h₁])

end PrenexPi

section Insert

variable {n : ℕ} {π : ArithmeticSentence}

/-- A consistent extension of `T` by a `𝚷ᴬ_[n]` sentence does not prove local reflection for
prenex `𝚺ᴬ_[n]` sentences. -/
theorem not_provable_localReflectionOn_Sigma_insert [𝗜𝚺₁ ⪯ T] [𝗕𝚺n ⪯ T]
    (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 n π) [Consistent (insert π T)] :
    ¬insert π T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] T := by
  intro h
  have e : T ⊢ π 🡘 hπ.prenex.val := by simpa using hπ.provable_prenex T
  have hle : insert π T ⪯ insert hπ.prenex.val T := by
    apply WeakerThan.ofAxm!
    rintro σ (rfl | hσ)
    · exact (WeakerThan.ofSubset (Set.subset_insert _ _)).pbl (K_right e) ⨀
        by_axm (Set.mem_insert _ _)
    · exact by_axm (Set.mem_insert_of_mem _ hσ)
  have hI : Inconsistent (insert hπ.prenex.val T) :=
    T.standardProvability.inconsistent_of_provable_localReflectionOn_insert
      (Γ' := ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n) (fun _ hσ ↦ hσ.neg) hπ.prenex.val_prenexHierarchy
      fun hσ ↦ hle.pbl (h hσ)
  have h₁ : T ⊢ hπ.prenex.val 🡒 ⊥ := deduction_iff.mp (inconsistent_iff_provable_bot.mp hI)
  have h₂ : T ⊢ π 🡒 ⊥ := C_trans (K_left e) h₁
  exact (inconsistent_iff_provable_bot.mpr (deduction_iff.mpr h₂)).not_con inferInstance

theorem Peano_not_provable_localReflectionOn_Sigma_insert (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 n π)
    [Consistent (insert π 𝗣𝗔)] :
    ¬insert π 𝗣𝗔 ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] 𝗣𝗔 :=
  have : 𝗕𝚺n ⪯ 𝗣𝗔 := BSigma_weakerThan_Peano
  not_provable_localReflectionOn_Sigma_insert hπ

end Insert

end FFL.FirstOrder.Arithmetic
