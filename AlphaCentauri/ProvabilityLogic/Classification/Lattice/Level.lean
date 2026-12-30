module

public import AlphaCentauri.FirstOrder.Arithmetic.R0.SoundOnHierarchy
public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Sigma

/-!
# Provability logics for realizations by `𝚺ᴬ_[n]` sentences as `n` varies

Let the consistent theory `U` prove local reflection of `T` for `𝚺ᴬ₁` sentences. For `2 ≤ n`, the
provability logic of `T` relative to `U` for realizations by `𝚺ᴬ_[n]` sentences is `𝐒` for every
`n`, or it is `𝐒` below some level and `𝐃` above it. The class is that of the broad `Hierarchy`.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic Formula

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] {α : Type u} {L : Logic α} {n m : ℕ}

/-- A formula belongs to the provability logic for arbitrary realizations if and only if it belongs
to those for realizations by `𝚺ᴬ_[n + 2]` sentences for all `n`. -/
lemma mem_provabilityLogicRelativeTo_iff_forall_Sigma {A : Formula α} :
    A ∈ T.provabilityLogicRelativeTo U ↔
      ∀ n, A ∈ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) := by
  classical
  constructor
  · exact fun h _ f ↦ h f.toRealization
  · intro h f
    choose s hs using fun a ↦ Bounding.Hierarchy.exists_level ℬ[<, ℒₒᵣ] (f.val a)
    let g (a : α) : ArithmeticSentence := if a ∈ A.atoms then f.val a else ⊥
    have hg (a) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (A.atoms.sup s + 2) (g a) := by
      by_cases ha : a ∈ A.atoms
      · simpa [g, ha] using (hs a 𝚺).mono <| (Finset.le_sup ha).trans <| Nat.le_add_right _ 2
      · simp [g, ha]
    have h₁ : f T A = (⟨g⟩ : Realization α ℒₒᵣ) T A := by
      apply interpret_congr_atoms
      simp +contextual [g]
    exact h₁ ▸ h _ ⟨⟨g⟩, hg⟩

variable [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U]

lemma provabilityLogicRelativeToOn_Sigma_eq_D_of_unprovable
    (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) {σ : ArithmeticSentence}
    (hσ : ∀ Γ, ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) σ) (h₁ : U ⊬ T.standardProvability.refl σ) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐃 := by
  apply provabilityLogicRelativeToOn_eq_D h
  rw [polarClass_hierarchy]
  exact fun h₂ ↦ h₁ <| provable_refl_of_disjLocalReflectionOn h₂ (hσ 𝚺) (hσ 𝚷)

variable (hU : Consistent U)

include hU

/-- Above a level where the provability logic is not `𝐒`, it is `𝐃`. -/
theorem provabilityLogicRelativeToOn_Sigma_eq_D_of_lt
    (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) (hnm : n < m)
    (h₁ : T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) ≠ 𝐒) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 2)) (α := α) = 𝐃 := by
  contrapose! h₁
  apply provabilityLogicRelativeToOn_eq_S hU
  rw [polarClass_hierarchy]
  apply provable_localReflectionOn_isDisj_iff.mpr
  intro σ π hσ hπ
  by_contra h₂
  exact h₁ <| provabilityLogicRelativeToOn_Sigma_eq_D_of_unprovable h
    (fun Γ ↦ .or (hσ.strict_mono Γ (by omega)) (hπ.strict_mono Γ (by omega))) h₂

/-- `U` proves local reflection of `T` for all sentences if and only if the provability logic for
realizations by `𝚺ᴬ_[n + 2]` sentences is `𝐒` for all `n`. -/
theorem provabilityLogicRelativeToOn_Sigma_eq_S_iff [Nonempty α] :
    (∀ n, T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐒) ↔
      U ⊢* 𝗥𝗳𝗻 T := by
  constructor
  · rintro h _ ⟨σ, -, rfl⟩
    let a : α := Classical.arbitrary α
    have h₁ : □#a 🡒 #a ∈ T.provabilityLogicRelativeTo U :=
      mem_provabilityLogicRelativeTo_iff_forall_Sigma.mpr fun n ↦ h n ▸ Logic.S.axiomT
    exact h₁ ⟨fun _ ↦ σ⟩
  · intro h n
    exact provabilityLogicRelativeToOn_eq_S hU fun hσ ↦
      h <| T.standardProvability.localReflectionOn_mono (fun _ _ ↦ trivial) hσ

/-- If `U` does not prove local reflection of `T` for all sentences, then the provability logics of
`T` relative to `U` for realizations by `𝚺ᴬ_[n + 2]` sentences are `𝐒` for `n < m` for some `m`,
`𝐃` for `m < n`, and one of five logics for `n = m`. -/
theorem exists_provabilityLogicRelativeToOn_Sigma_eq_ite
    (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) (h₁ : ¬U ⊢* 𝗥𝗳𝗻 T) :
    ∃ m, ∃ L ∈ ({𝐃, 𝐃𝐑𝚫, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚺𝚷} : Set (Logic α)), ∀ n,
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) =
        if n < m then 𝐒 else if n = m then L else 𝐃 := by
  classical
  by_cases h₂ : ∀ n,
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐒
  · have : IsEmpty α := by
      by_contra! hα
      exact h₁ <| (provabilityLogicRelativeToOn_Sigma_eq_S_iff hU).mp h₂
    exact ⟨0, 𝐃, by simp, by simp [h₂, Logic.D.eq_S]⟩
  · rw [not_forall] at h₂
    have h₃ := Nat.find_spec h₂
    have h₄ := provabilityLogicRelativeToOn_mem_of_localReflectionOn_Sigma1 (α := α)
      (C := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (Nat.find h₂ + 2)) h hU
    use Nat.find h₂, T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (Nat.find h₂ + 2)),
      by grind
    intro n
    split_ifs with h₅ h₆
    · exact not_not.mp <| Nat.find_min h₂ h₅
    · rw [h₆]
    · exact provabilityLogicRelativeToOn_Sigma_eq_D_of_lt hU h (by omega) h₃

/-- If `U` proves local reflection for the disjunctions of a `𝚺ᴬ_[n + 1]` and a `𝚷ᴬ_[n + 1]`
sentence, but not for a sentence that is both `𝚺ᴬ_[n + 3]` and `𝚷ᴬ_[n + 3]`, then the level at which
the provability logic changes is `n + 2`. -/
lemma provabilityLogicRelativeToOn_Sigma_eq_ite (h : U ⊢* 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T)
    {σ : ArithmeticSentence} (hσ : ∀ Γ, ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 3) σ)
    (h₁ : U ⊬ T.standardProvability.refl σ) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 2)) (α := α) =
      if m < n then 𝐒 else if m = n then
        T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) else 𝐃 := by
  have h₂ : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T :=
    provable_localReflectionOn_Sigma1_of_isDisjSigmaPi h
  split_ifs with h₃ h₄
  · apply provabilityLogicRelativeToOn_eq_S hU
    rw [polarClass_hierarchy]
    rw [provable_localReflectionOn_isDisj_iff] at h ⊢
    exact fun σ π hσ hπ ↦ h σ π (hσ.mono (by omega)) (hπ.mono (by omega))
  · rw [h₄]
  · exact provabilityLogicRelativeToOn_Sigma_eq_D_of_unprovable h₂
      (fun Γ ↦ (hσ Γ).mono (by omega)) h₁

omit hU [𝗜𝚺₁ ⪯ U]

omit [𝗜𝚺₁ ⪯ T] in
/-- If the height of `T` is infinite, then every level `n + 2` and each of the five logics occur
together. -/
theorem exists_provabilityLogicRelativeToOn_Sigma_eq_ite_of_mem [𝗕𝚺(n + 2) ⪯ T]
    (hT : T.height = ⊤) (hL : L ∈ ({𝐃, 𝐃𝐑𝚫, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚺𝚷} : Set (Logic α))) :
    ∃ U : ArithmeticTheory, T ⪯ U ∧ Consistent U ∧ U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T ∧
      ∀ m, T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 2)) =
        if m < n then 𝐒 else if m = n then L else 𝐃 := by
  have : 𝗜𝚺₁ ⪯ T := (ISigma1_weakerThan_BSigma_add_two n).trans inferInstance
  obtain ⟨U, h₁, h₂, rfl⟩ := exists_provabilityLogicRelativeToOn_Sigma_eq_of_mem (n := n) hT hL
  have hTU : T ⪯ U := (inferInstance : T ⪯ _).trans h₁
  have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
  have hC := consistent_union_localReflectionOn_union_of_height_eq_top hT
    (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2))
  have h₃ : U ⊢* 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T := fun hσ ↦
    h₁.pbl <| by_axm <| Set.mem_union_right _ hσ
  obtain ⟨σ, π, hσ, hπ, h⟩ : ∃ σ π, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) σ ∧
      ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2) π ∧ T ∪ (𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ∪
        𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T) ⊬ T.standardProvability.refl (σ ⋎ π) := by
    simpa [provable_localReflectionOn_isDisj_iff] using
      not_provable_localReflectionOn_isDisjSigmaPi hC
  exact ⟨U, hTU, hC.of_le h₂, provable_localReflectionOn_Sigma1_of_isDisjSigmaPi h₃,
    fun _ ↦ provabilityLogicRelativeToOn_Sigma_eq_ite (hC.of_le h₂) h₃
      (fun Γ ↦ .or (hσ.strict_mono Γ (by omega)) (hπ.strict_mono Γ (by omega))) (h <| h₂.pbl ·)⟩

/-- If `T` is sound for `𝚺ᴬ_[n + 1]` but not for `𝚺ᴬ_[n + 2]` sentences, then the truth provability
logic of `T` for realizations by `𝚺ᴬ_[m + 2]` sentences is `𝐒` for `m < n`, `𝐃𝐑𝚷` for `m = n`, and
`𝐃` for `n < m`. -/
theorem provabilityLogicRelativeToOn_Sigma_TA_eq_ite [T.SoundOnHierarchy 𝚺 (n + 1)]
    (hT : ¬T.SoundOnHierarchy 𝚺 (n + 2)) :
    T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 2)) (α := α) =
      if m < n then 𝐒 else if m = n then 𝐃𝐑𝚷 else 𝐃 := by
  have : 𝗥₀ ⪯ T := (inferInstance : 𝗥₀ ⪯ 𝗜𝚺₁).trans inferInstance
  have h : 𝗧𝗔 ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T :=
    TA_provable_localReflectionOn_iff.mpr <| soundOnHierarchy_pi_succ_iff.mpr inferInstance
  have h₁ : 𝗧𝗔 ⊢* 𝗥𝗳𝗻[IsDisjSigmaPi (n + 1)] T := provable_localReflectionOn_isDisj_iff.mpr
    fun _ _ hσ hπ ↦ h ⟨_, .or (hσ.strict_mono _ (by omega)) (hπ.mono (by omega)), rfl⟩
  rw [← TA_provable_localReflectionOn_iff] at hT
  have h₂ : T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) = 𝐃𝐑𝚷 := by
    apply provabilityLogicRelativeToOn_eq_DRfn
    all_goals rwa [polarClass_hierarchy]
  obtain ⟨σ, hσ, h₃⟩ : ∃ σ, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) σ ∧
      𝗧𝗔 ⊬ T.standardProvability.refl σ := by
    simpa [provable_localReflectionOn_iff] using hT
  rw [← h₂]
  exact provabilityLogicRelativeToOn_Sigma_eq_ite inferInstance h₁
    (fun Γ ↦ hσ.strict_mono Γ (by omega)) h₃

end FFL.ProvabilityLogic
