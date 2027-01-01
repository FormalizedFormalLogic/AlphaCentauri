module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local.Polarity
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Provability.LocalReflectionConservativity
public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.General

/-!
# Provability logics of trace `ω` for realizations by `𝚺ᴬ_[n]` sentences

Let `T` be of infinite height and `2 ≤ n`. Each of the logics that the classification allows is the
provability logic of `T` relative to an extension of `T`. The class is that of the broad
`Hierarchy`.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] {α : Type u} {L : Logic α} {n : ℕ}

lemma union_disjLocalReflectionOn_weakerThan (Γ : Polarity) :
    T ∪ T.disjLocalReflectionOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) (ℬ[<, ℒₒᵣ].Hierarchy 𝚷 n) ⪯
      T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ n] T := by
  have h : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ n] T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ n] T :=
    provable_of_subset Set.subset_union_right
  apply union_weakerThan inferInstance
  cases Γ
  exacts [provable_disjLocalReflectionOn_of_left h, provable_disjLocalReflectionOn_of_right h]

lemma provable_localReflectionOn_Sigma1_of_isDisjSigmaPi [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U]
    (h : U ⊢* 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T) : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
  apply provable_localReflectionOn_iff.mpr
  exact fun σ hσ ↦ provable_localReflectionOn_iff.mp
    (provable_localReflectionOn_of_isDisj h (by simp)) σ (hσ.mono (by omega))

variable (hT : T.height = ⊤)

include hT

/-! ### Realization of the logics -/

section

variable [𝗜𝚺₁ ⪯ T]

/-- For realizations by `𝚺ᴬ_[n + 2]` sentences, `𝐃` is the provability logic relative to local
reflection for the disjunctions of a `𝚺ᴬ_[n + 1]` and a `𝚷ᴬ_[n + 1]` sentence. -/
theorem provabilityLogicRelativeToOn_isDisjSigmaPi_eq_D [𝗕𝚺(n + 1) ⪯ T] :
    T.provabilityLogicRelativeToOn (T ∪ 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T)
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐃 := by
  apply provabilityLogicRelativeToOn_eq_D <|
    provable_localReflectionOn_Sigma1_of_isDisjSigmaPi <| provable_of_subset Set.subset_union_right
  rw [polarClass_hierarchy]
  exact not_provable_disjLocalReflectionOn_of_isDisjSigmaPi <|
    consistent_union_localReflectionOn_of_height_eq_top hT _

/-- For realizations by `𝚺ᴬ_[n + 2]` sentences, `𝐒` is the provability logic relative to local
reflection for the disjunctions of a `𝚺ᴬ_[n + 2]` and a `𝚷ᴬ_[n + 2]` sentence. -/
theorem provabilityLogicRelativeToOn_isDisjSigmaPi_eq_S :
    T.provabilityLogicRelativeToOn (T ∪ 𝗥𝗳𝗻[IsDisjSigmaPi (n + 2)] T)
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐒 := by
  apply provabilityLogicRelativeToOn_eq_S <|
    consistent_union_localReflectionOn_of_height_eq_top hT _
  rw [polarClass_hierarchy]
  exact provable_of_subset Set.subset_union_right

end

variable [𝗕𝚺(n + 2) ⪯ T]

/-- For realizations by `𝚺ᴬ_[n + 2]` sentences, `𝐃𝐑 Γ` is the provability logic relative to local
reflection for the `Γ` sentences of level `n + 2`. -/
theorem provabilityLogicRelativeToOn_hierarchy_eq_DRfn {Γ : Polarity} :
    T.provabilityLogicRelativeToOn (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T)
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐃𝐑 Γ := by
  have : 𝗜𝚺₁ ⪯ T := (ISigma1_weakerThan_BSigma_add_two n).trans inferInstance
  apply provabilityLogicRelativeToOn_eq_DRfn
  all_goals rw [polarClass_hierarchy]
  · exact provable_of_subset Set.subset_union_right
  · exact not_provable_localReflectionOn_alt <|
      consistent_union_localReflectionOn_of_height_eq_top hT _

/-- For realizations by `𝚺ᴬ_[n + 2]` sentences, `𝐃𝐑𝚺𝚷` is the provability logic relative to local
reflection for the `𝚺ᴬ_[n + 2]` and for the `𝚷ᴬ_[n + 2]` sentences. -/
theorem provabilityLogicRelativeToOn_hierarchy_eq_DRfnSigmaPi :
    T.provabilityLogicRelativeToOn (T ∪ (𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ∪
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T)) (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) =
        𝐃𝐑𝚺𝚷 := by
  have : 𝗜𝚺₁ ⪯ T := (ISigma1_weakerThan_BSigma_add_two n).trans inferInstance
  apply provabilityLogicRelativeToOn_eq_DRfnSigmaPi
  · rintro (_ | _)
    all_goals rw [polarClass_hierarchy]
    · exact provable_of_subset <| Set.subset_union_left.trans Set.subset_union_right
    · exact provable_of_subset <| Set.subset_union_right.trans Set.subset_union_right
  · rw [polarClass_hierarchy]
    exact not_provable_localReflectionOn_isDisjSigmaPi <|
      consistent_union_localReflectionOn_union_of_height_eq_top hT _ _

/-- For realizations by `𝚺ᴬ_[n + 2]` sentences, `𝐃𝐑𝚫` is the provability logic relative to the
disjunctions of local reflection for a `𝚺ᴬ_[n + 2]` and for a `𝚷ᴬ_[n + 2]` sentence. -/
theorem provabilityLogicRelativeToOn_disjLocalReflectionOn_eq_DRfnDelta :
    T.provabilityLogicRelativeToOn (T ∪ T.disjLocalReflectionOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2))
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2))) (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐃𝐑𝚫 := by
  have : 𝗜𝚺₁ ⪯ T := (ISigma1_weakerThan_BSigma_add_two n).trans inferInstance
  apply provabilityLogicRelativeToOn_eq_DRfnDelta
  · rw [polarClass_hierarchy]
    exact provable_of_subset Set.subset_union_right
  · intro Γ h₁
    rw [polarClass_hierarchy, ← Γ.alt_alt] at h₁
    exact not_provable_localReflectionOn_alt
      (consistent_union_localReflectionOn_of_height_eq_top hT _) fun hσ ↦
        (union_disjLocalReflectionOn_weakerThan Γ.alt).pbl (h₁ hσ)

/-! ### The logics which occur -/

/-- The provability logics of trace `ω` for realizations by `𝚺ᴬ_[n + 2]` sentences of `T` relative
to its consistent extensions are `𝐀`, `𝐃`, `𝐃𝐑𝚫`, `𝐃𝐑𝚺`, `𝐃𝐑𝚷`, `𝐃𝐑𝚺𝚷` and `𝐒`. -/
theorem exists_provabilityLogicRelativeToOn_Sigma_eq_iff_of_trace :
    (L.trace = .univ ∧ ∃ U : ArithmeticTheory, T ⪯ U ∧ Consistent U ∧
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) = L) ↔
      L ∈ ({𝐀, 𝐃, 𝐃𝐑𝚫, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚺𝚷, 𝐒} : Set (Logic α)) := by
  have : 𝗜𝚺₁ ⪯ T := (ISigma1_weakerThan_BSigma_add_two n).trans inferInstance
  have : 𝗕𝚺(n + 1) ⪯ T :=
    (CollectionOnPrenexHierarchy_weakerThan_of_le n.succ.le_succ).trans ‹𝗕𝚺(n + 2) ⪯ T›
  constructor
  · rintro ⟨hL, U, hTU, hU, rfl⟩
    have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
    exact provabilityLogicRelativeToOn_mem_of_trace hU hL
  · intro hL
    have hC := consistent_union_localReflectionOn_of_height_eq_top hT
    constructor
    · apply Logic.trace_eq_univ_of_A_weakerThan
      have (L : Logic α) [𝐃 ⪯ L] : 𝐀 ⪯ L := (inferInstance : 𝐀 ⪯ 𝐃).trans inferInstance
      rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
    · rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hC := consistent_union_Conω_iff.mpr hT
        exact ⟨_, inferInstance, hC,
          provabilityLogicRelativeToOn_eq_A_iff_provabilityLogicRelativeTo_eq_A.mpr <|
            provabilityLogic_turingOmega_eq_A hC⟩
      · exact ⟨_, inferInstance, hC _, provabilityLogicRelativeToOn_isDisjSigmaPi_eq_D hT⟩
      · exact ⟨_, inferInstance, (hC _).of_le <| union_disjLocalReflectionOn_weakerThan 𝚺,
          provabilityLogicRelativeToOn_disjLocalReflectionOn_eq_DRfnDelta hT⟩
      · exact ⟨_, inferInstance, hC _, provabilityLogicRelativeToOn_hierarchy_eq_DRfn hT⟩
      · exact ⟨_, inferInstance, hC _, provabilityLogicRelativeToOn_hierarchy_eq_DRfn hT⟩
      · exact ⟨_, inferInstance, consistent_union_localReflectionOn_union_of_height_eq_top hT _ _,
          provabilityLogicRelativeToOn_hierarchy_eq_DRfnSigmaPi hT⟩
      · exact ⟨_, inferInstance, hC _, provabilityLogicRelativeToOn_isDisjSigmaPi_eq_S hT⟩

end FFL.ProvabilityLogic
