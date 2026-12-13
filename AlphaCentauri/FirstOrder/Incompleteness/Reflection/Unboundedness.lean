module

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

end FFL.FirstOrder.Arithmetic
