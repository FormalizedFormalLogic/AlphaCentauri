module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Pair
public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.General

/-!
# Provability logics of `𝚺ᴬ_[n]` realizations of trace `ω`

For `2 ≤ n`, each of the seven logics that the classification allows is the provability logic of `T`
relative to some extension of `T` by instances of local reflection.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {α : Type u}

/-! ### Realizations in arbitrary lattice classes -/

section

variable {C : ArithmeticSentence → Prop}

/-- If the provability logic for arbitrary realizations is `𝐀`, then so is the one for realizations
in a lattice class. -/
lemma provabilityLogicRelativeToOn_eq_A_of_provabilityLogicRelativeTo [IsLatticeClass C]
    [Nonempty α] [𝗜𝚺₁ ⪯ U] (h : T.provabilityLogicRelativeTo U (α := α) = 𝐀) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐀 := by
  by_contra hA
  have h₁ : (T.provabilityLogicRelativeToOn U C (α := α)).trace = .univ :=
    Set.eq_univ_of_forall fun n ↦ by
      apply mem_trace_provabilityLogicRelativeToOn_iff.mpr
      apply provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn.subset
      rw [h]
      exact Logic.GLAlpha.mem_iff.mpr ⟨by simp, Set.subset_univ _⟩
  have h₂ := D_weakerThan_provabilityLogic_of_provable_localReflectionOn_Sigma1 (α := α)
    (provable_localReflectionOn_Sigma1_of_not_eq_A h₁ hA)
  rw [h] at h₂
  inhabit α
  exact (inferInstance : (𝐀 : Logic α) ⪱ 𝐃).notWT h₂

omit [𝗜𝚺₁ ⪯ T] in
/-- The provability logic relative to the common theorems of two theories. -/
lemma provabilityLogicRelativeToOn_inter {U₁ U₂ : ArithmeticTheory} :
    T.provabilityLogicRelativeToOn {σ | U₁ ⊢ σ ∧ U₂ ⊢ σ} C (α := α) =
      T.provabilityLogicRelativeToOn U₁ C ∩ T.provabilityLogicRelativeToOn U₂ C := by
  set U : ArithmeticTheory := {σ | U₁ ⊢ σ ∧ U₂ ⊢ σ}
  have h₁ : U ⪯ U₁ := WeakerThan.ofAxm! fun {_} (h : _ ∧ _) ↦ h.1
  have h₂ : U ⪯ U₂ := WeakerThan.ofAxm! fun {_} (h : _ ∧ _) ↦ h.2
  have h {σ : ArithmeticSentence} : U ⊢ σ ↔ U₁ ⊢ σ ∧ U₂ ⊢ σ :=
    ⟨fun h ↦ ⟨h₁.pbl h, h₂.pbl h⟩, fun h ↦ by_axm h⟩
  ext A
  exact ⟨fun hA ↦ ⟨fun f ↦ (h.mp (hA f)).1, fun f ↦ (h.mp (hA f)).2⟩,
    fun hA f ↦ h.mpr ⟨hA.1 f, hA.2 f⟩⟩

end

/-! ### The seven logics -/

section

variable {n : ℕ} {Γ : Polarity}

/-- `𝐀` is the provability logic relative to the iterated consistency statements. -/
theorem provabilityLogicRelativeToOn_turingOmega_eq_A {C : ArithmeticSentence → Prop}
    [IsLatticeClass C] [Nonempty α] (hC : Consistent (T ∪ T.Conω)) :
    T.provabilityLogicRelativeToOn (T ∪ T.Conω) C (α := α) = 𝐀 :=
  have : 𝗜𝚺₁ ⪯ T ∪ T.Conω :=
    (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left)
  provabilityLogicRelativeToOn_eq_A_of_provabilityLogicRelativeTo
    (provabilityLogic_turingOmega_eq_A hC)

omit [𝗜𝚺₁ ⪯ T] in
private lemma polarClass_hierarchy :
    polarClass (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) Γ = ℬ[<, ℒₒᵣ].Hierarchy Γ n := by
  ext σ
  cases Γ <;> simp

omit [𝗜𝚺₁ ⪯ T] in
private lemma provable_localReflectionOn_Sigma1_of_hierarchy {R : ArithmeticTheory}
    (h : 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T ⊆ R) :
    T ∪ R ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := fun hσ ↦
  by_axm <| Set.mem_union_right _ <| h <|
    T.standardProvability.localReflectionOn_mono (fun _ h ↦ h.strict_mono _ (by omega)) hσ

private lemma provable_localReflectionOn_Sigma1_of_isSigmaOrPi :
    T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T :=
  provable_localReflectionOn_of_provable_iff (WeakerThan.ofSubset Set.subset_union_left)
    (fun hσ ↦ by_axm (Set.mem_union_right _ hσ))
    fun σ hσ ↦ ⟨σ ⋎ ⊥, ⟨σ, ⊥, hσ.mono (by omega), by simp, rfl⟩, by cl_prover⟩

variable {R : ArithmeticTheory}

omit [T.Presentation 𝚺 1] in
private lemma ISigma1_weakerThan_union : 𝗜𝚺₁ ⪯ T ∪ R :=
  (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left)

/-- `𝐃` is the provability logic relative to local reflection for the disjunctions of a `𝚺ᴬ_[n]`
and a `𝚷ᴬ_[n]` sentence for realizations by `𝚺ᴬ_[n + 1]` sentences, when `1 ≤ n`. -/
theorem provabilityLogicRelativeToOn_isSigmaOrPi_eq_D [𝗕𝚺(n + 1) ⪯ T]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T)) :
    T.provabilityLogicRelativeToOn (T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T)
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐃 := by
  have : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T := ISigma1_weakerThan_union
  obtain ⟨σ, π, hσ, hπ, h⟩ := exists_unprovable_refl_or_refl_of_IsSigmaOrPi hC
  exact provabilityLogicRelativeToOn_eq_D provable_localReflectionOn_Sigma1_of_isSigmaOrPi
    fun h' ↦ h (h' σ π hσ (by simpa using hπ))

/-- `𝐒` is the provability logic relative to local reflection for the disjunctions of a `𝚺ᴬ_[n]`
and a `𝚷ᴬ_[n]` sentence for realizations by `𝚺ᴬ_[n]` sentences, when `2 ≤ n`. -/
theorem provabilityLogicRelativeToOn_isSigmaOrPi_eq_S
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 2)] T)) :
    T.provabilityLogicRelativeToOn (T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 2)] T)
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐒 := by
  have : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 2)] T := ISigma1_weakerThan_union
  exact provabilityLogicRelativeToOn_eq_S provable_localReflectionOn_Sigma1_of_isSigmaOrPi hC
    fun σ π hσ hπ ↦ by_axm (Set.mem_union_right _ ⟨_, ⟨σ, π, hσ, by simpa using hπ, rfl⟩, rfl⟩)

variable [𝗕𝚺(n + 2) ⪯ T]

/-- `𝐃𝐑 {Γ}` is the provability logic relative to local reflection for the `Γ` sentences of level
`n` for realizations by `𝚺ᴬ_[n]` sentences, when `2 ≤ n`. -/
theorem provabilityLogicRelativeToOn_localReflectionOn_eq_DRfn
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T)) :
    T.provabilityLogicRelativeToOn (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T)
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐃𝐑 {Γ} := by
  have : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T := ISigma1_weakerThan_union
  refine provabilityLogicRelativeToOn_eq_DRfn
    (provable_localReflectionOn_Sigma1_of_hierarchy subset_rfl) ?_ ?_
  · rw [polarClass_hierarchy]
    exact fun hσ ↦ by_axm (Set.mem_union_right _ hσ)
  · rw [polarClass_hierarchy]
    exact not_provable_localReflectionOn_alt hC

/-- `𝐃𝐑 Set.univ` is the provability logic relative to local reflection for the `𝚺ᴬ_[n]` and for the
`𝚷ᴬ_[n]` sentences for realizations by `𝚺ᴬ_[n]` sentences, when `2 ≤ n`. -/
theorem provabilityLogicRelativeToOn_localReflectionOn_eq_DRfn_univ
    (hC : Consistent (T ∪ (𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ∪
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T))) :
    T.provabilityLogicRelativeToOn (T ∪ (𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ∪
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T)) (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) =
        𝐃𝐑 .univ := by
  have : 𝗜𝚺₁ ⪯ T ∪ (𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ∪
    𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T) := ISigma1_weakerThan_union
  obtain ⟨σ, π, hσ, hπ, h⟩ := exists_unprovable_refl_or_of_Sigma_of_Pi hC
  refine provabilityLogicRelativeToOn_eq_DRfn_univ
    (provable_localReflectionOn_Sigma1_of_hierarchy Set.subset_union_left) (fun Γ ↦ ?_)
    fun h' ↦ h (h' σ π hσ (by simpa using hπ))
  rw [polarClass_hierarchy]
  cases Γ
  · exact fun hσ ↦ by_axm (Set.mem_union_right _ (.inl hσ))
  · exact fun hσ ↦ by_axm (Set.mem_union_right _ (.inr hσ))

/-- `𝐃𝐑∨` is the provability logic relative to the common theorems of the theories for `𝐃𝐑 {𝚺}` and
`𝐃𝐑 {𝚷}`. -/
theorem provabilityLogicRelativeToOn_inter_eq_DRfnOr
    (hC : ∀ Γ, Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T)) :
    T.provabilityLogicRelativeToOn
      {σ | T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ⊢ σ ∧
        T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T ⊢ σ}
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐃𝐑∨ := by
  rw [provabilityLogicRelativeToOn_inter, provabilityLogicRelativeToOn_localReflectionOn_eq_DRfn
    (hC 𝚺), provabilityLogicRelativeToOn_localReflectionOn_eq_DRfn (hC 𝚷), Logic.DRfnOr.eq_inter]

omit [𝗜𝚺₁ ⪯ T] [𝗕𝚺(n + 2) ⪯ T] in
private lemma consistent_union (hC : Consistent (T ∪ 𝗥𝗳𝗻 T)) (hR : R ⊆ 𝗥𝗳𝗻 T) :
    Consistent (T ∪ R) :=
  hC.of_le <| WeakerThan.ofSubset <| Set.union_subset_union_right T hR

omit [𝗜𝚺₁ ⪯ T] [𝗕𝚺(n + 2) ⪯ T] in
lemma consistent_turingOmega (hC : Consistent (T ∪ 𝗥𝗳𝗻 T)) : Consistent (T ∪ T.Conω) := by
  apply hC.of_le
  apply WeakerThan.ofAxm!
  rintro σ (hσ | ⟨n, rfl⟩)
  · exact by_axm (Set.mem_union_left _ hσ)
  · exact provable_neg_iterate_standardProvability_bot (fun hσ ↦ by_axm <| Set.mem_union_right _ <|
      T.standardProvability.localReflectionOn_mono (fun _ _ ↦ trivial) hσ) n

/-- The provability logics of trace `ω` for realizations by `𝚺ᴬ_[n]` sentences, when `2 ≤ n`, of `T`
relative to its consistent extensions are exactly seven. -/
theorem exists_provabilityLogicRelativeToOn_Sigma_eq_iff [Nonempty α]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻 T)) {L : Logic α} :
    (∃ U : ArithmeticTheory, T ⪯ U ∧ Consistent U ∧ L.trace = .univ ∧
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) = L) ↔
      L ∈ ({𝐀, 𝐃, 𝐃𝐑∨, 𝐃𝐑 {𝚺}, 𝐃𝐑 {𝚷}, 𝐃𝐑 .univ, 𝐒} : Set (Logic α)) := by
  constructor
  · rintro ⟨U, hTU, hU, hT, rfl⟩
    have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
    exact provabilityLogicRelativeToOn_mem_of_trace hU hT
  · intro hL
    have hT : L.trace = .univ := by
      have hA : (𝐀 : Logic α) ⪯ 𝐃 := by
        inhabit α
        infer_instance
      have : 𝐀 ⪯ L := by
        rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .refl _
        · exact hA
        all_goals exact hA.trans inferInstance
      exact Set.eq_univ_of_forall fun n ↦ Logic.trace_subset_of_mem (A := alpha n)
        (this.subset <| Logic.GLAlpha.mem_iff.mpr ⟨by simp, Set.subset_univ _⟩) (by simp)
    have hsub (C) : 𝗥𝗳𝗻[C] T ⊆ 𝗥𝗳𝗻 T :=
      T.standardProvability.localReflectionOn_mono fun _ _ ↦ trivial
    have hR (Γ) := consistent_union hC (hsub (ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)))
    have hle {R : ArithmeticTheory} : T ⪯ T ∪ R := WeakerThan.ofSubset Set.subset_union_left
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := consistent_turingOmega hC
      exact ⟨_, hle, h, hT, provabilityLogicRelativeToOn_turingOmega_eq_A h⟩
    · have : 𝗕𝚺(n + 1) ⪯ T :=
        (CollectionOnPrenexHierarchy_weakerThan_of_le (Nat.le_succ _)).trans ‹𝗕𝚺(n + 2) ⪯ T›
      have h := consistent_union hC (hsub (IsSigmaOrPi (n + 1)))
      exact ⟨_, hle, h, hT, provabilityLogicRelativeToOn_isSigmaOrPi_eq_D h⟩
    · refine ⟨_, ?_, ?_, hT, provabilityLogicRelativeToOn_inter_eq_DRfnOr hR⟩
      · exact WeakerThan.ofSubset fun σ hσ ↦ ⟨hle.pbl (by_axm hσ), hle.pbl (by_axm hσ)⟩
      · exact (hR 𝚺).of_le (WeakerThan.ofAxm! fun {_} (h : _ ∧ _) ↦ h.1)
    · exact ⟨_, hle, hR _, hT, provabilityLogicRelativeToOn_localReflectionOn_eq_DRfn (hR _)⟩
    · exact ⟨_, hle, hR _, hT, provabilityLogicRelativeToOn_localReflectionOn_eq_DRfn (hR _)⟩
    · have h := consistent_union hC (Set.union_subset (hsub (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)))
        (hsub (ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2))))
      exact ⟨_, hle, h, hT, provabilityLogicRelativeToOn_localReflectionOn_eq_DRfn_univ h⟩
    · have h := consistent_union hC (hsub (IsSigmaOrPi (n + 2)))
      exact ⟨_, hle, h, hT, provabilityLogicRelativeToOn_isSigmaOrPi_eq_S h⟩

end

end FFL.ProvabilityLogic

end
