module

public meta import AlphaCentauri.Zoo.Attribute
public import Foundation.FirstOrder.Incompleteness.Reflection.SigmaReflection
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Unboundedness

/-!
# Hierarchies of local reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1]

/-- `𝗧𝗔` proves local reflection of `T` for a class of sentences if and only if `T` is sound for the
class. -/
lemma TA_provable_localReflectionOn_iff {Γ : Polarity} {k : ℕ} :
    𝗧𝗔 ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ k] T ↔ T.SoundOnHierarchy Γ k := by
  simp only [provable_localReflectionOn_iff, TA.provable_iff, Semantics.Imp.models_imply,
    models_standardProvability_iff]
  exact ⟨fun h ↦ ⟨fun hT hσ ↦ h _ hσ hT⟩, fun h _ hσ hT ↦ h.sound hT hσ⟩

/-- A sentence provable in `T ∪ 𝗥𝗳𝗻 T` is provable in `T` together with a single `𝚷ᴬ₁` sentence
true in `ℕ`.
- [Bek05, proof of Corollary 2.19]
- [Lin97, §4, p. 53] -/
theorem exists_true_Pi1_of_provable_union_localReflection {φ : ArithmeticSentence}
    (h : T ∪ 𝗥𝗳𝗻 T ⊢ φ) :
    ∃ π : 𝚷ᴬ₁.Sentence, ℕ↓[ℒₒᵣ] ⊧ π.val ∧ insert π.val T ⊢ φ := by
  classical
  obtain ⟨⟨s, hs⟩, hsφ⟩ := Theory.compact_add_right h
  obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.mp hs
  let D := ⩖ σ ∈ t.filter (T ⊬ ·), T.standardProvability σ
  use .mkPi (∼D) (by simp [D, standardProvability_def])
  and_intros
  · change ℕ↓[ℒₒᵣ] ⊧ ∼D
    simp [D, models_standardProvability_iff, -models_iff]
  · change insert (∼D) T ⊢ φ
    apply (WeakerThan.ofSubset (Set.subset_insert _ _)).pbl hsφ ⨀ _
    apply FConj_iff_forall_provable.mpr
    intro ψ hψ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hψ
    by_cases hσT : T ⊢ σ
    · have h₁ : insert (∼D) T ⊢ σ := Axiomatized.to_adjoin hσT
      cl_prover [h₁]
    · have h₁ : insert (∼D) T ⊢ T.standardProvability σ 🡒 D :=
        right_Fdisj'_intro _ _ (Finset.mem_filter.mpr ⟨hσ, hσT⟩)
      have h₂ : insert (∼D) T ⊢ ∼D := Axiomatized.adjoin _ _
      cl_prover [h₁, h₂]

/-- If `T` together with `π` extends `𝗜𝚺₁` and proves the reflection of `T` for `∼π`, then it is
inconsistent. -/
lemma inconsistent_insert_of_provable_refl_neg {π : ArithmeticSentence} [𝗜𝚺₁ ⪯ insert π T]
    (h : insert π T ⊢ T.standardProvability.refl (∼π)) : Inconsistent (insert π T) := by
  have : 𝗜𝚺₁ ⪯ T ∪ {π} := by simpa using ‹𝗜𝚺₁ ⪯ insert π T›
  have : 𝗣𝗔⁻ ⪯ T ∪ {π} := (inferInstance : 𝗣𝗔⁻ ⪯ 𝗜𝚺₁).trans inferInstance
  rw [← Set.union_singleton] at h ⊢
  have h₁ : 𝗜𝚺₁ ⊢ (T ∪ {π}).standardProvability ⊥ 🡒 T.standardProvability (∼π) :=
    C_trans (K_left (provable_standardProvability_union_singleton_iff π ⊥)) <|
      T.standardProvability.mono (by cl_prover)
  have h₂ : T ∪ {π} ⊢ π := by_axm (by simp)
  apply inconsistent_iff_provable_bot.mpr
  apply ProvabilityAbstraction.löb_theorem (𝔅 := (T ∪ {π}).standardProvability)
  exact C_trans (WeakerThan.pbl h₁) (by cl_prover [h, h₂])

variable [𝗜𝚺₁ ⪯ T] {Γ : Polarity} {s s' : ℕ}

theorem union_localReflectionOn_weakerThan_of_le (h : s ≤ s') :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s] T ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s'] T := by
  apply WeakerThan.ofAxm!
  rintro φ (hφ | hφ)
  · exact by_axm <| Set.mem_union_left _ hφ
  · exact provable_localReflectionOn_prenexHierarchy_of_le
      (WeakerThan.ofSubset Set.subset_union_left) h
      (fun hσ ↦ by_axm <| Set.mem_union_right _ hσ) hφ

/-- Over `𝗕𝚺 k`, local reflection for prenex `Γ`-sentences of level `k` is equivalent to local
reflection for `Γ`-sentences of level `k`. -/
theorem union_localReflectionOn_prenexHierarchy_equiv_hierarchy {k : ℕ} [𝗕𝚺k ⪯ T] :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ k] T ≊ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ k] T := by
  apply Equiv.antisymm
  constructor
  · exact WeakerThan.ofSubset <| Set.union_subset_union_right T <|
      T.standardProvability.localReflectionOn_mono fun _ hσ ↦ hσ.hierarchy
  · apply WeakerThan.ofAxm!
    rintro φ (hφ | hφ)
    · exact by_axm <| Set.mem_union_left _ hφ
    · exact provable_localReflectionOn_hierarchy_of_prenexHierarchy_of_BSigma
        (WeakerThan.ofSubset Set.subset_union_left)
        (fun hσ ↦ by_axm <| Set.mem_union_right _ hσ) hφ

/-- Local reflection for prenex `Γ`-sentences of any level proves the consistency of `T`. -/
theorem union_con_weakerThan_union_localReflectionOn_prenexHierarchy (Γ : Polarity) (s : ℕ) :
    T ∪ T.Con ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s] T :=
  (union_con_weakerThan_union_localReflectionOn (C := ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 0)
    (Bounding.PrenexHierarchy.zero_iff.mpr (by simp))).trans
    (union_localReflectionOn_weakerThan_of_le (Nat.zero_le s))

/-- Local reflection for prenex `𝚷ᴬ_[k + 1]` sentences proves it for `𝚺ᴬ_[k]` sentences.
- [Bek05, Proposition 2.25] -/
theorem union_localReflectionOn_Sigma_weakerThan_Pi_succ {k : ℕ} [𝗕𝚺k ⪯ T] :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 k] T ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (k + 1)] T := by
  apply WeakerThan.ofAxm!
  rintro φ (hφ | hφ)
  · exact by_axm <| Set.mem_union_left _ hφ
  · exact provable_localReflectionOn_hierarchy_of_prenexHierarchy_of_BSigma
      (WeakerThan.ofSubset Set.subset_union_left)
      (provable_localReflectionOn_prenexHierarchy_of_lt (WeakerThan.ofSubset Set.subset_union_left)
        (Nat.lt_succ_self k) fun hσ ↦ by_axm <| Set.mem_union_right _ hσ) hφ

/-- - [Bek05, Proposition 2.25] -/
theorem union_localReflectionOn_Sigma_strictlyWeakerThan_Pi_succ {n : ℕ} [NeZero n] [𝗕𝚺n ⪯ T]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n] T)) :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n] T ⪱ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] T := by
  constructor
  · exact union_localReflectionOn_Sigma_weakerThan_Pi_succ
  · intro h
    exact not_provable_localReflectionOn_Pi_succ_of_Sigma hC fun hσ ↦
      h.pbl (by_axm (Set.mem_union_right _ hσ))

/-- - [Bek05, Proposition 2.25] -/
theorem union_localReflectionOn_Sigma1_strictlyWeakerThan_Pi2
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)) :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T ⪱ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] T :=
  have : 𝗕𝚺 1 ⪯ T := BSigma_weakerThan_ISigma.trans inferInstance
  union_localReflectionOn_Sigma_strictlyWeakerThan_Pi_succ hC

private lemma union_localReflectionOn_Pi1_weakerThan_zero :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 0] T := by
  have h₁ : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T ⪯
      T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1] T :=
    WeakerThan.ofSubset <| Set.union_subset_union_right T <|
      T.standardProvability.localReflectionOn_mono fun _ hσ ↦ hσ.hierarchy
  have h₂ : T ∪ T.Con ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 0] T := by
    apply WeakerThan.ofAxm!
    rintro φ (hφ | rfl)
    · exact by_axm <| Set.mem_union_left _ hφ
    · exact T.standardProvability.con_of_localReflection <|
        Bounding.PrenexHierarchy.zero_iff.mpr (by simp)
  exact (h₁.trans localReflection_Pi1_equiv_con.le).trans h₂

theorem union_localReflectionOn_Pi0_equiv_Pi1 :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 0] T ≊ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T := by
  apply Equiv.antisymm
  constructor
  · exact union_localReflectionOn_weakerThan_of_le zero_le_one
  · exact union_localReflectionOn_Pi1_weakerThan_zero

/-- - [Bek05, Proposition 2.25] -/
theorem union_localReflectionOn_Pi_strictlyWeakerThan_of_lt (h : s < s')
    (hs' : 2 ≤ s') (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] T)) :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] T ⪱ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s'] T := by
  constructor
  · exact union_localReflectionOn_weakerThan_of_le h.le
  intro h'
  have hR {k : ℕ} (hk : k < s') :
      T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s'] T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 k] T :=
    provable_localReflectionOn_prenexHierarchy_of_lt (WeakerThan.ofSubset Set.subset_union_left) hk
      fun hσ ↦ by_axm <| Set.mem_union_right _ hσ
  rcases s with _ | n
  · apply not_provable_localReflectionOn_Sigma_of_Pi (n := 1)
      (hC.of_le union_localReflectionOn_Pi0_equiv_Pi1.symm.le)
    exact fun hσ ↦ (h'.trans union_localReflectionOn_Pi0_equiv_Pi1.le).pbl (hR hs' hσ)
  · exact not_provable_localReflectionOn_Sigma_of_Pi hC fun hσ ↦ h'.pbl (hR h hσ)

/-- - [Bek05, Corollary 2.22] -/
theorem union_localReflectionOn_Pi_strictlyWeakerThan_union_localReflection
    (hC : Consistent (T ∪ 𝗥𝗳𝗻 T)) :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] T ⪱ T ∪ 𝗥𝗳𝗻 T :=
  swt_of_swt_of_wt
    (union_localReflectionOn_Pi_strictlyWeakerThan_of_lt (s' := s + 2) (by omega) (by omega)
      (hC.of_le (union_localReflectionOn_weakerThan_union_localReflection _)))
    (union_localReflectionOn_weakerThan_union_localReflection _)

/-- - [Bek05, Proposition 2.25] -/
theorem union_localReflectionOn_Sigma_strictlyWeakerThan_of_lt [𝗕𝚺(s + 1) ⪯ T] (h : s < s')
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 s] T)) :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 s] T ⪱ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 s'] T := by
  constructor
  · exact union_localReflectionOn_weakerThan_of_le h.le
  intro h'
  have hR : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 s] T ⊢*
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (s + 1)] T := fun hσ ↦
    h'.pbl <| provable_localReflectionOn_prenexHierarchy_of_le
      (WeakerThan.ofSubset Set.subset_union_left) h
      (fun hσ ↦ by_axm <| Set.mem_union_right _ hσ) hσ
  rcases s with _ | n
  · have h₀ : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 0] T ⪯
        T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T := by
      apply WeakerThan.ofAxm!
      rintro φ (hφ | hφ)
      · exact by_axm <| Set.mem_union_left _ hφ
      · exact provable_localReflectionOn_prenexHierarchy_of_lt
          (WeakerThan.ofSubset Set.subset_union_left) zero_lt_one
          (fun hσ ↦ by_axm <| Set.mem_union_right _ hσ) hφ
    apply not_provable_localReflectionOn_Sigma_of_Pi (n := 1)
      (hC.of_le union_localReflectionOn_Pi1_weakerThan_zero)
    exact fun hσ ↦ h₀.pbl (hR hσ)
  · have : 𝗕𝚺(n + 1) ⪯ T :=
      (CollectionOnPrenexHierarchy_weakerThan_of_le (Nat.le_succ _)).trans inferInstance
    obtain ⟨U, _, hU, e'⟩ :=
      exists_prenex_axiomatization_localReflectionOn_Sigma (T := T) (n := n)
    exact not_provable_localReflectionOn_union hU
      (union_localReflectionOn_prenexHierarchy_equiv_hierarchy.trans e') hC <|
      provable_localReflectionOn_hierarchy_of_prenexHierarchy_of_BSigma
        (WeakerThan.ofSubset Set.subset_union_left) hR

@[zoo]
instance :
    𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗜𝚺₁ ⪱
      𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗜𝚺₁ :=
  union_localReflectionOn_Pi_strictlyWeakerThan_of_lt one_lt_two le_rfl inferInstance

@[zoo]
instance :
    𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗜𝚺₁ ⪱
      𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 3] 𝗜𝚺₁ :=
  union_localReflectionOn_Pi_strictlyWeakerThan_of_lt (by omega) (by omega) inferInstance

@[zoo]
instance :
    𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 3] 𝗜𝚺₁ ⪱
      𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 4] 𝗜𝚺₁ :=
  union_localReflectionOn_Pi_strictlyWeakerThan_of_lt (by omega) (by omega) inferInstance

/-- Over `𝗜𝚺₁ ⪯ T`, the consistency of `T` is equivalent to the local reflection principle of `T`
for prenex `𝚷ᴬ₁` sentences. -/
theorem union_con_equiv_union_localReflectionOn_Pi1 :
    T ∪ T.Con ≊ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T := by
  apply Equiv.antisymm
  constructor
  · exact union_con_weakerThan_union_localReflectionOn_prenexHierarchy 𝚷 1
  · exact (WeakerThan.ofSubset <| Set.union_subset_union_right _ <|
      T.standardProvability.localReflectionOn_mono fun _ hσ ↦ hσ.hierarchy).trans
      localReflection_Pi1_equiv_con.le

theorem union_con_strictlyWeakerThan_union_localReflectionOn_Sigma {n : ℕ} [NeZero n]
    (hC : Consistent (T ∪ T.Con)) : T ∪ T.Con ⪱ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n] T := by
  constructor
  · exact union_con_weakerThan_union_localReflectionOn (by simp)
  · intro h
    have e := union_con_equiv_union_localReflectionOn_Pi1 (T := T)
    apply not_provable_localReflectionOn_Sigma_of_Pi (n := 1) (hC.of_le e.symm.le)
    intro σ hσ
    apply (h.trans e.le).pbl <| by_axm <| Set.mem_union_right _ <|
      T.standardProvability.localReflectionOn_mono (fun _ hτ ↦ hτ.hierarchy.mono ?_) hσ
    exact Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)

@[zoo]
instance : 𝗜𝚺₁ ∪ 𝗜𝚺₁.Con ≊ 𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗜𝚺₁ :=
  union_con_equiv_union_localReflectionOn_Pi1

@[zoo]
instance : 𝗜𝚺 2 ∪ (𝗜𝚺 2).Con ≊ 𝗜𝚺 2 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] (𝗜𝚺 2) :=
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺 2 := InductionOnPrenexHierarchy_weakerThan_of_le one_le_two
  union_con_equiv_union_localReflectionOn_Pi1

@[zoo]
instance : 𝗜𝚺 2 ∪ (𝗜𝚺 2).Con ⪱ 𝗜𝚺 2 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 2] (𝗜𝚺 2) :=
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺 2 := InductionOnPrenexHierarchy_weakerThan_of_le one_le_two
  have : 𝗕𝚺 2 ⪯ 𝗜𝚺 2 := BSigma_weakerThan_ISigma
  swt_of_swt_of_wt (union_con_strictlyWeakerThan_union_localReflectionOn_Sigma inferInstance)
    union_localReflectionOn_prenexHierarchy_equiv_hierarchy.symm.le

@[zoo]
instance : 𝗜𝚺₁ ∪ 𝗜𝚺₁.Con ⪱ 𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] 𝗜𝚺₁ :=
  swt_of_swt_of_wt (union_con_strictlyWeakerThan_union_localReflectionOn_Sigma inferInstance)
    union_localReflectionOn_prenexHierarchy_equiv_hierarchy.symm.le

@[zoo]
instance : 𝗜𝚺₁ ∪ 𝗜𝚺₁.Con ⪯ 𝗜𝚺₁ ∪ 𝗥𝗳𝗻 𝗜𝚺₁ :=
  union_con_weakerThan_union_localReflectionOn trivial

@[zoo]
instance : 𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 4] 𝗜𝚺₁ ⪱ 𝗜𝚺₁ ∪ 𝗥𝗳𝗻 𝗜𝚺₁ :=
  union_localReflectionOn_Pi_strictlyWeakerThan_union_localReflection inferInstance

@[zoo]
instance :
    𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] 𝗜𝚺₁ ⪱
      𝗜𝚺₁ ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗜𝚺₁ :=
  swt_of_wt_of_swt union_localReflectionOn_prenexHierarchy_equiv_hierarchy.le
    (union_localReflectionOn_Sigma1_strictlyWeakerThan_Pi2 inferInstance)

@[zoo]
instance :
    𝗜𝚺 2 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 2] (𝗜𝚺 2) ⪱
      𝗜𝚺 2 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 3] (𝗜𝚺 2) :=
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺 2 := InductionOnPrenexHierarchy_weakerThan_of_le one_le_two
  have : 𝗕𝚺 2 ⪯ 𝗜𝚺 2 := BSigma_weakerThan_ISigma
  swt_of_wt_of_swt union_localReflectionOn_prenexHierarchy_equiv_hierarchy.le
    (union_localReflectionOn_Sigma_strictlyWeakerThan_Pi_succ inferInstance)

@[zoo]
instance : 𝗜𝚺 2 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 3] (𝗜𝚺 2) ⪱ 𝗜𝚺 2 ∪ 𝗥𝗳𝗻 (𝗜𝚺 2) :=
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺 2 := InductionOnPrenexHierarchy_weakerThan_of_le one_le_two
  union_localReflectionOn_Pi_strictlyWeakerThan_union_localReflection inferInstance

@[zoo]
instance : 𝗜𝚺 2 ⪱ 𝗜𝚺 2 ∪ 𝗥𝗳𝗻 (𝗜𝚺 2) :=
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺 2 := InductionOnPrenexHierarchy_weakerThan_of_le one_le_two
  strictlyWeakerThan_localReflection

@[zoo]
theorem Peano_union_con_equiv_union_localReflectionOn_Pi1 :
    𝗣𝗔 ∪ 𝗣𝗔.Con ≊ 𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗣𝗔 :=
  union_con_equiv_union_localReflectionOn_Pi1

@[zoo]
theorem Peano_strictlyWeakerThan_union_localReflection : 𝗣𝗔 ⪱ 𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔 :=
  strictlyWeakerThan_localReflection

theorem Peano_union_con_strictlyWeakerThan_union_localReflectionOn_Sigma (n : ℕ) [NeZero n] :
    𝗣𝗔 ∪ 𝗣𝗔.Con ⪱ 𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n] 𝗣𝗔 :=
  union_con_strictlyWeakerThan_union_localReflectionOn_Sigma inferInstance

/-- - [Bek05, Proposition 2.25] -/
theorem Peano_union_localReflectionOn_Sigma_strictlyWeakerThan_Pi_succ (n : ℕ) [NeZero n] :
    𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n] 𝗣𝗔 ⪱
      𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] 𝗣𝗔 :=
  union_localReflectionOn_Sigma_strictlyWeakerThan_Pi_succ inferInstance

/-- - [Bek05, Proposition 2.25] -/
theorem Peano_union_localReflectionOn_Pi_strictlyWeakerThan_of_lt {n m : ℕ} (h : n < m)
    (hm : 2 ≤ m) :
    𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n] 𝗣𝗔 ⪱
      𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 m] 𝗣𝗔 :=
  union_localReflectionOn_Pi_strictlyWeakerThan_of_lt h hm inferInstance

/-- - [Bek05, Proposition 2.25] -/
theorem Peano_union_localReflectionOn_Sigma_strictlyWeakerThan_of_lt {n m : ℕ} (h : n < m) :
    𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] 𝗣𝗔 ⪱
      𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 m] 𝗣𝗔 :=
  union_localReflectionOn_Sigma_strictlyWeakerThan_of_lt h inferInstance

@[zoo]
instance : 𝗣𝗔 ∪ 𝗣𝗔.Con ⪱ 𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] 𝗣𝗔 :=
  swt_of_swt_of_wt (Peano_union_con_strictlyWeakerThan_union_localReflectionOn_Sigma 1)
    union_localReflectionOn_prenexHierarchy_equiv_hierarchy.symm.le

@[zoo]
instance :
    𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] 𝗣𝗔 ⪱
      𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗣𝗔 :=
  swt_of_wt_of_swt union_localReflectionOn_prenexHierarchy_equiv_hierarchy.le
    (Peano_union_localReflectionOn_Sigma_strictlyWeakerThan_Pi_succ 1)

@[zoo]
instance : 𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗣𝗔 ⪱ 𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔 :=
  union_localReflectionOn_Pi_strictlyWeakerThan_union_localReflection inferInstance

@[zoo]
instance :
    𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] 𝗣𝗔 ⪱
      𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 2] 𝗣𝗔 :=
  Peano_union_localReflectionOn_Sigma_strictlyWeakerThan_of_lt one_lt_two

@[zoo]
instance :
    𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗣𝗔 ⪱
      𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 3] 𝗣𝗔 :=
  Peano_union_localReflectionOn_Pi_strictlyWeakerThan_of_lt (by decide) (by decide)

@[zoo]
instance :
    𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 2] 𝗣𝗔 ⪱
      𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 3] 𝗣𝗔 :=
  have : 𝗕𝚺 2 ⪯ 𝗣𝗔 := BSigma_weakerThan_Peano
  swt_of_wt_of_swt union_localReflectionOn_prenexHierarchy_equiv_hierarchy.le
    (Peano_union_localReflectionOn_Sigma_strictlyWeakerThan_Pi_succ 2)

@[zoo]
instance : 𝗣𝗔 ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 3] 𝗣𝗔 ⪱ 𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔 :=
  union_localReflectionOn_Pi_strictlyWeakerThan_union_localReflection inferInstance

@[zoo]
instance : 𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔 ⪯ 𝗧𝗔 := inferInstance

end FFL.FirstOrder.Arithmetic
