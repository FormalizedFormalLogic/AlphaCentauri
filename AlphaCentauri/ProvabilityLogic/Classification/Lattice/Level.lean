module

public import AlphaCentauri.FirstOrder.Arithmetic.R0.SoundOnHierarchy
public import AlphaCentauri.FirstOrder.Syntax.Classical.BoundingHierarchy
public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Sigma

/-!
# Provability logics of `𝚺ᴬ_[n]` realizations as `n` varies

If `U` proves local reflection of `T` for `𝚺ᴬ₁` sentences, then the provability logics of `T`
relative to `U` for realizations by `𝚺ᴬ_[n]` sentences, `2 ≤ n`, are `𝐒` below some level and `𝐃`
above it, and any of the remaining logics can occur at that level.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] {α : Type u} {n m : ℕ}

lemma provabilityLogicRelativeToOn_Sigma_antitone (h : n ≤ m) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m) (α := α) ⪯
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) :=
  provabilityLogicRelativeToOn_weakerThan_of_imp fun _ (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n _) ↦ hσ.mono h

/-- A formula belongs to the provability logic for arbitrary realizations if and only if it belongs
to those for realizations by `𝚺ᴬ_[n]` sentences for all large `n`. -/
lemma mem_provabilityLogicRelativeTo_iff_forall_Sigma {A : Formula α} (m : ℕ) :
    A ∈ T.provabilityLogicRelativeTo U ↔
      ∀ n, m ≤ n → A ∈ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) := by
  classical
  refine ⟨fun h n _ f ↦ h f.toRealization, fun h f ↦ ?_⟩
  choose s hs using fun a ↦ Bounding.Hierarchy.exists_level (ℬ := ℬ[<, ℒₒᵣ]) (f.val a)
  let f' : RealizationOn α (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + A.atoms.sup s)) :=
    ⟨⟨fun a ↦ if a ∈ A.atoms then f.val a else ⊥⟩, fun a ↦ by
      by_cases ha : a ∈ A.atoms
      · simpa [ha] using (hs a 𝚺).mono ((Finset.le_sup ha).trans (Nat.le_add_left _ m))
      · simp [ha]⟩
  have h₁ : f T A = f'.toRealization T A :=
    interpret_congr_atoms fun a ha ↦ by simp [f', ha]
  exact h₁ ▸ h _ (Nat.le_add_right _ _) f'

variable [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U]

section

variable (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)

include h

/-- If `U` does not prove local reflection for a sentence that is both `𝚺ᴬ_[n]` and `𝚷ᴬ_[n]`, then
`𝐃` is the provability logic for realizations by `𝚺ᴬ_[n]` sentences. -/
lemma provabilityLogicRelativeToOn_Sigma_eq_D_of_unprovable (hn : 2 ≤ n) {σ : ArithmeticSentence}
    (hσ : ∀ Γ, ℬ[<, ℒₒᵣ].Hierarchy Γ n σ) (hU : U ⊬ T.standardProvability.refl σ) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) (α := α) = 𝐃 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine provabilityLogicRelativeToOn_eq_D h fun h₁ ↦ hU ?_
  have := h₁ σ σ (hσ 𝚺) (by simpa using hσ 𝚷)
  cl_prover [this]

variable (hU : Consistent U)

include hU

/-- Above a level where the provability logic is not `𝐒`, it is `𝐃`. -/
theorem provabilityLogicRelativeToOn_Sigma_eq_D_of_lt (hn : 2 ≤ n) (hnm : n < m)
    (h₁ : T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) (α := α) ≠ 𝐒) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m) (α := α) = 𝐃 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h₂ := mt (provabilityLogicRelativeToOn_eq_S (α := α) h hU) h₁
  push Not at h₂
  obtain ⟨σ, π, hσ, hπ, h₂⟩ := h₂
  exact provabilityLogicRelativeToOn_Sigma_eq_D_of_unprovable h (by omega) (fun Γ ↦
    .or (hσ.strict_mono Γ hnm) (Bounding.Hierarchy.strict_mono (Γ := 𝚷) (by simpa using hπ) Γ hnm))
    h₂

/-- Below a level where the provability logic is not `𝐃`, it is `𝐒`. -/
theorem provabilityLogicRelativeToOn_Sigma_eq_S_of_lt (hn : 2 ≤ n) (hnm : n < m)
    (h₁ : T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m) (α := α) ≠ 𝐃) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) (α := α) = 𝐒 :=
  by_contra fun h₂ ↦ h₁ <| provabilityLogicRelativeToOn_Sigma_eq_D_of_lt h hU hn hnm h₂

/-- The provability logics of `T` relative to `U` for realizations by `𝚺ᴬ_[n]` sentences, `2 ≤ n`.
Either `U` proves local reflection for all sentences and all of them are `𝐒`, or they are `𝐒` below
some level `N` and `𝐃` above it. -/
theorem provabilityLogicRelativeToOn_Sigma_level [Nonempty α] :
    letI L (n : ℕ) : Logic α := T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n)
    (U ⊢* 𝗥𝗳𝗻 T ∧ (∀ n, 2 ≤ n → L n = 𝐒) ∧ T.provabilityLogicRelativeTo U (α := α) = 𝐒) ∨
    (¬U ⊢* 𝗥𝗳𝗻 T ∧ (∃ N, 2 ≤ N ∧ (∀ n, 2 ≤ n → n < N → L n = 𝐒) ∧
      L N ∈ ({𝐃, 𝐃𝐑∨, 𝐃𝐑 {𝚺}, 𝐃𝐑 {𝚷}, 𝐃𝐑 .univ} : Set (Logic α)) ∧ ∀ n, N < n → L n = 𝐃) ∧
      T.provabilityLogicRelativeTo U (α := α) = 𝐃) := by
  classical
  have h₀ {A : Formula α} := mem_provabilityLogicRelativeTo_iff_forall_Sigma (T := T) (U := U)
    (A := A)
  by_cases h₁ : U ⊢* 𝗥𝗳𝗻 T
  · have h₂ (n) (hn : 2 ≤ n) :
        T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) (α := α) = 𝐒 := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact provabilityLogicRelativeToOn_eq_S h hU fun σ π _ _ ↦ h₁ ⟨_, trivial, rfl⟩
    refine .inl ⟨h₁, h₂, Set.ext fun A ↦ (h₀ 2).trans ⟨fun h₃ ↦ h₂ 2 le_rfl ▸ h₃ 2 le_rfl, ?_⟩⟩
    exact fun hA n hn ↦ h₂ n hn ▸ hA
  · have h₂ : ∃ N, 2 ≤ N ∧
        T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 N) (α := α) ≠ 𝐒 := by
      by_contra! h₂
      refine h₁ ?_
      rintro _ ⟨σ, -, rfl⟩
      let a : α := Classical.arbitrary α
      have h₃ : □#a 🡒 #a ∈ T.provabilityLogicRelativeTo U :=
        (h₀ 2).mpr fun n hn ↦ h₂ n hn ▸ Logic.S.axiomT
      exact h₃ ⟨fun _ ↦ σ⟩
    obtain ⟨hN, hN'⟩ := Nat.find_spec h₂
    have h₃ (n) (hn : Nat.find h₂ < n) :
        T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) (α := α) = 𝐃 :=
      provabilityLogicRelativeToOn_Sigma_eq_D_of_lt h hU hN hn hN'
    refine .inr ⟨h₁, ⟨_, hN, fun n hn hn' ↦ ?_, ?_, h₃⟩, Set.ext fun A ↦
      (h₀ (Nat.find h₂ + 1)).trans
      ⟨fun h₄ ↦ h₃ _ (Nat.lt_succ_self _) ▸ h₄ _ le_rfl,
        fun hA n hn ↦ h₃ n hn ▸ hA⟩⟩
    · exact by_contra fun h₄ ↦ Nat.find_min h₂ hn' ⟨hn, h₄⟩
    · obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' hN
      rw [hN] at hN' ⊢
      have := provabilityLogicRelativeToOn_mem_of_localReflectionOn_Sigma1 (α := α)
        (C := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (N + 2)) h hU
      grind

end

/-- Every level `N` with `2 ≤ N` and every one of the five logics other than `𝐒` occur together. -/
theorem exists_provabilityLogicRelativeToOn_Sigma_level_eq [Nontrivial α] [𝗕𝚺(n + 2) ⪯ T]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻 T)) {L : Logic α}
    (hL : L ∈ ({𝐃, 𝐃𝐑∨, 𝐃𝐑 {𝚺}, 𝐃𝐑 {𝚷}, 𝐃𝐑 .univ} : Set (Logic α))) :
    ∃ U : ArithmeticTheory, T ⪯ U ∧ Consistent U ∧ U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T ∧
      (∀ m, 2 ≤ m → m < n + 2 →
        T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m) = (𝐒 : Logic α)) ∧
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) = L ∧
      ∀ m, n + 2 < m →
        T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m) = (𝐃 : Logic α) := by
  have hSD : (𝐒 : Logic α) ≠ 𝐃 := by
    inhabit α
    exact (Logic.strictlyWeakerThan_iff.mp (inferInstance : (𝐃 : Logic α) ⪱ 𝐒)).ne'
  have hRS : (𝐃𝐑 .univ : Logic α) ⪱ 𝐒 := Logic.DRfn.univ_strictlyWeakerThan_S
  have hLS : L ≠ 𝐒 := by
    have : L ⪯ 𝐃𝐑 .univ := by
      rcases hL with rfl | rfl | rfl | rfl | rfl
      · infer_instance
      · exact (inferInstance : (𝐃𝐑∨ : Logic α) ⪯ 𝐃𝐑 {𝚺}).trans
          (Logic.DRfn.weakerThan_of_subset (Set.subset_univ _))
      · exact Logic.DRfn.weakerThan_of_subset (Set.subset_univ _)
      · exact Logic.DRfn.weakerThan_of_subset (Set.subset_univ _)
      · exact .refl _
    exact fun h ↦ hRS.notWT (h ▸ this)
  have hle {R : ArithmeticTheory} : T ⪯ T ∪ R := WeakerThan.ofSubset Set.subset_union_left
  by_cases hLD : L = 𝐃
  · subst hLD
    have : 𝗕𝚺(n + 1) ⪯ T :=
      (CollectionOnPrenexHierarchy_weakerThan_of_le (Nat.le_succ _)).trans ‹𝗕𝚺(n + 2) ⪯ T›
    have hU : Consistent (T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T) :=
      hC.of_le <| WeakerThan.ofSubset <| Set.union_subset_union_right T <|
        T.standardProvability.localReflectionOn_mono fun _ _ ↦ trivial
    have hU' : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hle
    have h : T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T :=
      provable_localReflectionOn_Sigma1_of_isSigmaOrPi
    have hD := provabilityLogicRelativeToOn_isSigmaOrPi_eq_D (α := α) hU
    refine ⟨_, hle, hU, h, fun m hm hmn ↦ ?_, hD, fun m hm ↦ ?_⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      refine provabilityLogicRelativeToOn_eq_S h hU fun σ π hσ hπ ↦
        by_axm (Set.mem_union_right _ ⟨_, ⟨σ, π, hσ.mono (by omega), ?_, rfl⟩, rfl⟩)
      exact Bounding.Hierarchy.mono (s := m + 2) (by simpa using hπ) (by omega)
    · exact provabilityLogicRelativeToOn_Sigma_eq_D_of_lt h hU (by omega) hm
        (hD ▸ hSD.symm)
  · obtain ⟨U, hTU, hU, hT, hUL⟩ :=
      (exists_provabilityLogicRelativeToOn_Sigma_eq_iff (n := n) hC).mpr (.inr <| by grind :
        L ∈ ({𝐀, 𝐃, 𝐃𝐑∨, 𝐃𝐑 {𝚺}, 𝐃𝐑 {𝚷}, 𝐃𝐑 .univ, 𝐒} : Set (Logic α)))
    have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
    have h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
      refine provable_localReflectionOn_Sigma1_of_not_eq_A (hUL.symm ▸ hT) ?_
      rw [hUL]
      rintro rfl
      inhabit α
      have : (𝐃 : Logic α) ⪯ 𝐀 := by
        rcases hL with h | h | h | h | h <;> rw [h] <;> infer_instance
      exact (inferInstance : (𝐀 : Logic α) ⪱ 𝐃).notWT this
    exact ⟨U, hTU, hU, h,
      fun m hm hmn ↦ provabilityLogicRelativeToOn_Sigma_eq_S_of_lt h hU hm hmn (hUL ▸ hLD), hUL,
      fun m hm ↦ provabilityLogicRelativeToOn_Sigma_eq_D_of_lt h hU (by omega) hm (hUL ▸ hLS)⟩

section TA

/-- If `T` is sound for `𝚺ᴬ_[n]` but not for `𝚺ᴬ_[n + 1]` sentences, `1 ≤ n`, then the truth
provability logic of `T` for realizations by `𝚺ᴬ_[m]` sentences is `𝐒` for `2 ≤ m ≤ n`, `𝐃𝐑 {𝚷}`
for `m = n + 1`, and `𝐃` for `n + 1 < m`. -/
theorem provabilityLogicRelativeToOn_Sigma_TA [Nonempty α] [hT : T.SoundOnHierarchy 𝚺 (n + 1)]
    (hT' : ¬T.SoundOnHierarchy 𝚺 (n + 2)) :
    (∀ m, 2 ≤ m → m < n + 2 →
      T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m) = (𝐒 : Logic α)) ∧
    T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) = (𝐃𝐑 {𝚷} : Logic α) ∧
    ∀ m, n + 2 < m →
      T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m) = (𝐃 : Logic α) := by
  have hP : T.SoundOnHierarchy 𝚷 (n + 2) :=
    have : 𝗥₀ ⪯ T := (inferInstance : 𝗥₀ ⪯ 𝗜𝚺₁).trans inferInstance
    soundOnHierarchy_pi_succ_of_sigma T
  have hU : Consistent 𝗧𝗔 := inferInstance
  have h₀ {σ : ArithmeticSentence} : 𝗧𝗔 ⊢ T.standardProvability.refl σ ↔ (T ⊢ σ → ℕ↓[ℒₒᵣ] ⊧ σ) :=
    TA.provable_iff.trans <| Semantics.Imp.models_imply.trans <|
      imp_congr_left models_standardProvability_iff
  have h : 𝗧𝗔 ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact h₀.mpr fun h ↦ T.soundOnHierarchy 𝚺 (n + 1) h (hσ.mono (by omega))
  have h₁ : T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) =
      𝐃𝐑 {𝚷} := by
    refine provabilityLogicRelativeToOn_eq_DRfn h ?_ fun h₁ ↦ hT' ⟨fun {σ} hσ hσ' ↦ ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact h₀.mpr fun h ↦ T.soundOnHierarchy 𝚷 (n + 2) h (by simpa using hσ)
    · exact h₀.mp (h₁ ⟨σ, hσ', rfl⟩) hσ
  have h₂ : (𝐃𝐑 {𝚷} : Logic α) ≠ 𝐃 := by
    rw [← Logic.DRfn.empty_eq]
    exact fun h ↦ by simpa using Logic.DRfn.injective h
  have h₃ : (𝐃𝐑 {𝚷} : Logic α) ≠ 𝐒 := fun h ↦ by
    have h₃ : (𝐃𝐑 .univ : Logic α) ⪯ 𝐃𝐑 {𝚷} := h ▸ inferInstance
    simpa using Logic.DRfn.weakerThan_iff_subset.mp h₃ (Set.mem_univ 𝚺)
  exact ⟨fun m hm hmn ↦ provabilityLogicRelativeToOn_Sigma_eq_S_of_lt h hU hm hmn (h₁ ▸ h₂), h₁,
    fun m hm ↦ provabilityLogicRelativeToOn_Sigma_eq_D_of_lt h hU (by omega) hm (h₁ ▸ h₃)⟩

end TA

end FFL.ProvabilityLogic

end
