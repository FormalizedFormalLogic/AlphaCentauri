module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import Foundation.FirstOrder.Incompleteness.Reflection.Unboundedness

/-!
# Unboundedness of local `𝚺ᴬ₁` reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping

private noncomputable def sigma1TrueMatrix : ℬ[<, ℒₒᵣ].Semisentence 2 :=
  (ISigma1.exists_matrix_provable (φ := (partialTrue 𝚺 1).val) (partialTrue 𝚺 1).sigma_prop).choose

variable (T : ArithmeticTheory) [T.Δ₁]

private noncomputable def boundedReflectionBody : 𝚷ᴬ₁.Semisentence 2 := .mkPi
  “y v. ∃ x < y, (∀ w, !(negGraph ℒₒᵣ) w v → !(proof T).pi.val x w) ∧
    ∀ z < x, (!(isSentence ℒₒᵣ).sigma.val z ∧ !(isPrenexHierarchy 𝚺 1).sigma.val z ∧
      !(provable T) z) → ∃ w < y, !sigma1TrueMatrix.val w z”
  (by simp)

private noncomputable def boundedReflectionFormula : ℬ[<, ℒₒᵣ].Prenex 𝚺 2 Empty 1 :=
  (boundedReflectionBody T).pi_prop.prenex.sigma

private noncomputable def boundedReflectionFixedpoint : ArithmeticSentence :=
  fixedpoint (boundedReflectionFormula T).val

private noncomputable def boundedReflectionSentence : ℬ[<, ℒₒᵣ].Prenex 𝚺 2 Empty 0 :=
  (boundedReflectionFormula T).rew (Rew.subst ![⌜boundedReflectionFixedpoint T⌝])

variable {T}

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma exists_sigma1TrueMatrix_iff (z : V) :
    (∃ w, V ⊧/![w, z] sigma1TrueMatrix.val) ↔ PartialTrue 𝚺 1 z := by
  have h := models_of_provable (M := V) inferInstance
    (ISigma1.exists_matrix_provable (φ := (partialTrue 𝚺 1).val)
      (partialTrue 𝚺 1).sigma_prop).choose_spec
  simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
    Semiformula.eval_ex, LogicalConnective.Prop.iff_eq] at h
  simpa [sigma1TrueMatrix, (PartialTrue.sigma_defined (V := V) 1).df] using (h ![z]).symm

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

private lemma models_boundedReflectionSentence_iff :
    V↓[ℒₒᵣ] ⊧ (boundedReflectionSentence T).val ↔
      ∃ y : V, ∃ x < y, Proof T x (neg ℒₒᵣ ⌜boundedReflectionFixedpoint T⌝) ∧
        ∀ z < x, Language.IsSentence ℒₒᵣ z → IsPrenexHierarchy 𝚺 1 z → Provable T z →
          ∃ w < y, V ⊧/![w, z] sigma1TrueMatrix.val := by
  have h := models_of_provable (M := V) inferInstance
    ((boundedReflectionBody T).pi_prop.provable_prenex 𝗜𝚺₁)
  simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq] at h
  have e : V↓[ℒₒᵣ] ⊧ (boundedReflectionSentence T).val ↔
      ∃ y : V, V ⊧/![y, ⌜boundedReflectionFixedpoint T⌝] (boundedReflectionBody T).val := by
    rw [boundedReflectionSentence, Bounding.Prenex.val_rew]
    change V↓[ℒₒᵣ] ⊧ (boundedReflectionFormula T).val/[⌜boundedReflectionFixedpoint T⌝] ↔ _
    have e' : V↓[ℒₒᵣ] ⊧ (boundedReflectionFormula T).val/[⌜boundedReflectionFixedpoint T⌝] ↔
        V ⊧/![⌜boundedReflectionFixedpoint T⌝] (boundedReflectionFormula T).val := by
      simp [models_iff, -Bounding.Prenex.val_piInv, -Bounding.Prenex.val_sigmaInv]
    rw [e', boundedReflectionFormula, Bounding.Prenex.models_sigma]
    simp [h]
  rw [e]
  simp [boundedReflectionBody]

end

variable [𝗜𝚺₁ ⪯ T]

private lemma provable_localReflectionOn_of_unprovable (h : T ⊬ ∼boundedReflectionFixedpoint T) :
    insert (boundedReflectionSentence T).val T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] T := by
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  have hI : 𝗜𝚺₁ ⪯ insert (boundedReflectionSentence T).val T :=
    (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset (Set.subset_insert _ _))
  have : 𝗘𝗤 ℒₒᵣ ⪯ insert (boundedReflectionSentence T).val T :=
    (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans hI
  apply Arithmetic.complete.{0}
  intro M _ hM
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁ _ (le := hI) hM
  obtain ⟨y, x, -, hx, H⟩ :=
    models_boundedReflectionSentence_iff.mp (hM.models_set (Set.mem_insert _ _))
  have hlt : (⌜φ.val⌝ : M) < x := by
    by_contra! hle
    rw [← Sentence.coe_quote_eq_quote] at hle
    obtain ⟨j, rfl⟩ := eq_nat_of_le_nat hle
    apply h
    apply provable_of_standard_proof (V := M) (n := j)
    simpa [Sentence.quote_eq] using hx
  apply Semantics.Imp.models_imply.mpr
  intro hpr
  obtain ⟨w, -, hw⟩ := H _ hlt (Language.IsSentence.quote (L := ℒₒᵣ) _)
    ((isPrenexHierarchy_quote_iff _).mpr ⟨φ, rfl⟩)
    (by simpa [models_iff, Arithmetic.standardProvability_def] using hpr)
  exact (partialTrue_quote_iff φ).mp ((exists_sigma1TrueMatrix_iff _).mp ⟨w, hw⟩)

private lemma provable_boundedReflectionSentence_of_provable
    (h : T ⊢ ∼boundedReflectionFixedpoint T) :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T ⊢ (boundedReflectionSentence T).val := by
  obtain ⟨d⟩ := h
  apply Arithmetic.complete.{0}
  intro M _ _
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁
    (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)
    (le := (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left))
    inferInstance
  have hR : M↓[ℒₒᵣ] ⊧* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T :=
    .of_subset' (Set.subset_union_right (s := T))
  obtain ⟨c, hc⟩ := exists_bound_of_forall_lt (V := M)
    (fun i w ↦ Language.IsSentence ℒₒᵣ (i : M) → IsPrenexHierarchy 𝚺 1 (i : M) →
      Provable T (i : M) → M ⊧/![w, (i : M)] sigma1TrueMatrix.val)
    ⌜d⌝ fun i _ ↦ by
      by_cases hi : Language.IsSentence ℒₒᵣ (i : M) ∧ IsPrenexHierarchy 𝚺 1 (i : M) ∧
          Provable T (i : M)
      · obtain ⟨hsen, hpre, hpr⟩ := hi
        obtain ⟨σ, rfl⟩ := Language.IsSemisentence.sound_natCast (n := 0) (by simpa using hsen)
        rw [Sentence.coe_quote_eq_quote] at hpre hpr
        obtain ⟨φ, rfl⟩ := (isPrenexHierarchy_quote_iff σ).mp hpre
        have hrefl : M↓[ℒₒᵣ] ⊧ T.standardProvability.refl φ.val :=
          hR.models_set ⟨φ.val, Bounding.Prenex.val_hierarchy, rfl⟩
        obtain ⟨w, hw⟩ := (exists_sigma1TrueMatrix_iff _).mpr <| (partialTrue_quote_iff φ).mpr <|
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
  · have hp : Proof T ((⌜d⌝ : ℕ) : M) ⌜∼boundedReflectionFixedpoint T⌝ := by
      simp [coe_quote_proof_eq]
    simpa [Sentence.quote_eq] using hp
  · intro z hz hsen hpre hpr
    obtain ⟨i, rfl⟩ := eq_nat_of_lt_nat hz
    obtain ⟨w, hw, hW⟩ := hc i (by exact_mod_cast hz)
    exact ⟨w, lt_max_of_lt_left hw, hW hsen hpre hpr⟩

private lemma provable_boundedReflectionFixedpoint_iff :
    T ⊢ boundedReflectionFixedpoint T 🡘 (boundedReflectionSentence T).val := by
  rw [boundedReflectionSentence, Bounding.Prenex.val_rew]
  exact (inferInstance : 𝗜𝚺₁ ⪯ T).pbl (diagonal _)

/-- If `T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T` is consistent, it does not prove local reflection for
prenex `𝚷ᴬ₂` sentences.
- [Bek05, Corollary 2.22] -/
theorem not_provable_localReflectionOn_Pi2_of_Sigma1
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)) :
    ¬T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] T := by
  intro hR
  set θ := boundedReflectionSentence T
  have e := provable_boundedReflectionFixedpoint_iff (T := T)
  by_cases hθ : T ⊢ ∼θ.val
  · have h₁ := provable_boundedReflectionSentence_of_provable (T := T) (by cl_prover [hθ, e])
    have h₂ : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T ⊢ ∼θ.val :=
      (WeakerThan.ofSubset Set.subset_union_left).pbl hθ
    exact (inconsistent_iff_provable_bot.mpr (by cl_prover [h₁, h₂])).not_con hC
  · have hA : insert θ.val T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T :=
      provable_localReflectionOn_hierarchy_of_prenexHierarchy
        (WeakerThan.ofSubset (Set.subset_insert _ _))
        (provable_localReflectionOn_of_unprovable fun h ↦ hθ (by cl_prover [h, e]))
    have hle : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T ⪯ insert θ.val T := by
      apply WeakerThan.ofAxm!
      rintro φ (hφ | hφ)
      · exact by_axm (Set.mem_insert_of_mem _ hφ)
      · exact hA hφ
    have h₁ : T ⊢ θ.val 🡒 T.standardProvability.refl (∼θ.val) :=
      deduction_iff.mp <| hle.pbl <| hR <|
        T.standardProvability.mem_localReflectionOn_iff.mpr
          ⟨_, ⟨∼θ, (Bounding.Prenex.val_neg θ).symm⟩, rfl⟩
    exact hθ <| ProvabilityAbstraction.löb_theorem (𝔅 := T.standardProvability) (by cl_prover [h₁])

end FFL.FirstOrder.Arithmetic
