module

public import AlphaCentauri.ProvabilityLogic.Classification.Sigma1.Realization

/-!
# Classification of provability logics of `𝚺ᴬ₁` realizations

The provability logic of `T` relative to `U` under `𝚺ᴬ₁` realizations is one of `𝐆𝐋𝐕α X`, `𝐆𝐋𝐕β X`
and `𝐒𝐕 ∩ 𝐆𝐋𝐕β X`, where `X` is its persistent trace.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula
open Kripke Kripke.Model Kripke.Model.World

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1]

/-! ### The persistent trace of a provability logic -/

section

universe u

variable [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U] {α : Type u} {X : Logic α} {A : Formula α} {n : ℕ}

lemma provabilityLogicOn_Sigma1_of_GLV (h : 𝐆𝐋𝐕 ⊢ A) :
    A ∈ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) :=
  fun f ↦ WeakerThan.pbl (Logic.GLV.provable_ISigma1_of_provable h f)

lemma sumMdp_GLV_weakerThan_provabilityLogicOn_Sigma1
    (h : X ⊆ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)) :
    𝐆𝐋𝐕.sumMdp X ⪯ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) := by
  apply Logic.weakerThan_iff.mpr
  intro A hA f
  induction (hA : Logic.SumMdp _ _ A) with
  | mem₁ hA => exact provabilityLogicOn_Sigma1_of_GLV hA f
  | mem₂ hA => exact h hA f
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂

theorem alpha_mem_provabilityLogicOn_Sigma1_of_mem_persistentTrace
    (h : n ∈ (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTrace) :
    alpha n ∈ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) := by
  obtain ⟨A, hA, κ, _, M, _, _, hM, rfl, hMA⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨f, hf⟩ := exists_sigma1Realization_provable_iff (T := T) hM (A 🡒 alpha M.height)
  have h₁ : U ⊢ f.toRealization T (A 🡒 alpha M.height) :=
    WeakerThan.pbl <| K_right hf ⨀ provable_solovayRealization_imp_alpha M hMA
  have h₂ := lift_mem_provabilityLogicRelativeToOn (A := alpha M.height)
    (Γ := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) f.toRealization (by
      rw [LetterlessFormula.lift_alpha]
      exact h₁ ⨀ hA f)
  exact LetterlessFormula.lift_alpha ▸ h₂

theorem mem_persistentTrace_provabilityLogicOn_Sigma1_iff :
    n ∈ (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace ↔
      alpha n ∈ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
  ⟨alpha_mem_provabilityLogicOn_Sigma1_of_mem_persistentTrace,
    fun h ↦ Logic.persistentTrace_subset_of_mem h (by simp)⟩

lemma GLVAlpha_weakerThan_provabilityLogicOn_Sigma1 :
    𝐆𝐋𝐕α (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace ⪯
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
  sumMdp_GLV_weakerThan_provabilityLogicOn_Sigma1 <| by
    rintro _ ⟨n, hn, rfl⟩
    exact alpha_mem_provabilityLogicOn_Sigma1_of_mem_persistentTrace hn

/-- A provability logic of `𝚺ᴬ₁` realizations with an infinite complement of its trace is `𝐆𝐋𝐕α`
of the trace. -/
theorem provabilityLogicOn_Sigma1_eq_GLVAlpha
    (h : (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTraceᶜ.Infinite) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) =
      𝐆𝐋𝐕α (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace :=
  Logic.weakerThan_antisymm (Logic.weakerThan_GLVAlpha_persistentTrace h)
    GLVAlpha_weakerThan_provabilityLogicOn_Sigma1

/-! ### Provability logics not contained in `𝐒𝐕` -/

lemma exists_neg_conj_alpha_mem_provabilityLogicOn_Sigma1
    (h : ¬T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ⪯ 𝐒𝐕) :
    ∃ m, LetterlessFormula.lift (∼⩕ i ∈ Finset.range m, alpha i) ∈
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) := by
  classical
  obtain ⟨A, hA, hAS⟩ := not_weakerThan_iff.mp h
  obtain ⟨κ, _, M, _, _, hM, hMA, hr⟩ := Logic.SV.exists_countermodel hAS
  obtain ⟨f, hf⟩ := exists_sigma1Realization_provable_iff (T := T) hM
    (A ⋏ LetterlessFormula.lift (⩕ i ∈ Finset.range M.height, alpha i))
  use M.height
  apply lift_mem_provabilityLogicRelativeToOn f.toRealization
  have h₁ : U ⊢ ∼f.toRealization T
      (A ⋏ LetterlessFormula.lift (⩕ i ∈ Finset.range M.height, alpha i)) :=
    WeakerThan.pbl <| contra (K_left hf) ⨀ provable_solovayRealization_neg M hMA hr
  have h₂ := hA f
  simp only [standardInterpret, interpret] at h₁ h₂ ⊢
  cl_prover [h₁, h₂]

theorem persistentTrace_provabilityLogicOn_Sigma1_compl_finite
    (h : ¬T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ⪯ 𝐒𝐕) :
    (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTraceᶜ.Finite := by
  obtain ⟨m, hm⟩ := exists_neg_conj_alpha_mem_provabilityLogicOn_Sigma1 h
  exact (Set.finite_Iio m).subset fun n hn ↦
    not_le.mp fun hnm ↦ hn <| Logic.persistentTrace_subset_of_mem hm <| by
      simpa [LetterlessFormula.trace] using fun i hi ↦ (hi.trans_le hnm).ne'

/-- A provability logic of `𝚺ᴬ₁` realizations not contained in `𝐒𝐕` is `𝐆𝐋𝐕β` of its trace. -/
theorem provabilityLogicOn_Sigma1_eq_GLVBeta
    (h : ¬T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ⪯ 𝐒𝐕) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) =
      𝐆𝐋𝐕β _ (persistentTrace_provabilityLogicOn_Sigma1_compl_finite h) := by
  apply Logic.weakerThan_antisymm (Logic.weakerThan_GLVBeta_persistentTrace _)
  apply Logic.weakerThan_iff.mpr
  intro A hA
  obtain ⟨m, hm⟩ := exists_neg_conj_alpha_mem_provabilityLogicOn_Sigma1 h
  set L := T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)
  have h₁ : LetterlessFormula.lift (∼⩕ i ∈ Finset.range m, alpha i) 🡒 A ∈ 𝐆𝐋𝐕α
      L.persistentTrace := by
    apply Logic.GLVAlpha.mem_iff.mpr
    have h₂ : (LetterlessFormula.lift (∼⩕ i ∈ Finset.range m, alpha i) 🡒 A).persistentTrace ⊆
        Set.Iio m ∩ A.persistentTrace := by
      rintro n ⟨κ, _, M, _, _, hM, rfl, hMA⟩
      obtain ⟨h₂, h₃⟩ := not_forces_imp.mp hMA
      exact ⟨by simpa [RootedModel.height] using LetterlessFormula.forces_lift_iff.mp h₂,
        κ, _, M, _, _, hM, rfl, h₃⟩
    exact ⟨((Set.finite_Iio m).inter_of_left _).subset h₂,
      h₂.trans <| Set.inter_subset_right.trans <| Logic.GLVBeta.mem_iff.mp hA⟩
  exact provabilityLogicRelativeToOn_mdp
    (GLVAlpha_weakerThan_provabilityLogicOn_Sigma1.subset h₁) hm

/-! ### Provability logics containing `𝐀𝐕` -/

/-- If the provability logic of `𝚺ᴬ₁` realizations is of trace `ω` and contains a formula
unprovable in `𝐀𝐕`, then `U` proves local reflection for `𝚺ᴬ₁` sentences. -/
theorem provable_localReflectionOn_sigma1_of_mem_of_not_AV
    (hT : (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTrace = .univ)
    (hA : A ∈ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1))
    (hAA : 𝐀𝐕 ⊬ A) :
    U ⊢* T.standardProvability.reflOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) := by
  classical
  rintro _ ⟨σ, hσ, rfl⟩
  have hB : 𝐀 ⊬ ⊡A.persistenceAxiom 🡒 A := by
    contrapose hAA
    simpa [Logic.provable_iff_mem, persistentTrace_eq] using Logic.GLAlpha.mem_iff.mp hAA
  set B := ⊡A.persistenceAxiom 🡒 A
  obtain ⟨κ, _, N, _, v, hN, Rv, hv⟩ := Logic.A.exists_countermodel hB
  let M := StrongReflexiveCountermodel.ofReflexive N hN Rv hv
  have : Fintype M.World := Fintype.ofFinite _
  have : M.IsGL := inferInstanceAs (N.graft _ (Fin 1)).IsGL
  have hp := (not_forces_imp.mp M.root_not_forces).1
  obtain ⟨θ, hθ⟩ := Arithmetic.ISigma1.exists_matrix_provable_of_sentence hσ
  obtain ⟨f, hf⟩ := exists_sigma1Realization_provable_iff_modifiedSolovay (T := T) (M := M) hθ
    fun a ha _ _ ↦ Logic.GLV.persistent_of_forces_boxdot_persistenceAxiom hp (a := a) <| by
      have := @atoms_persistenceAxiom_subset _ A _ a
      simp only [B, atoms_imp, atoms_and, atoms_box, Finset.mem_union] at ha
      tauto
  have h₁ := Bootstrapping.ModifiedSolovaySentences.reflection T (M := M) hθ
  have h₂ : U ⊢ f.toRealization T B :=
    provabilityLogicRelativeToOn_mdp (provabilityLogicOn_Sigma1_of_GLV implyK) hA f
  have h₃ : U ⊢ T.standardProvability.conItr M.height := by
    have h₄ : ∼□^[M.height]⊥ ∈
        T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
      GLVAlpha_weakerThan_provabilityLogicOn_Sigma1.subset <| hT ▸
        Logic.GLAlpha.weakerThan_GLVAlpha.subset Logic.A.neg_boxItr_bot
    have h₅ := h₄ f
    simp only [standardInterpret, interpret, interpret_boxItr] at h₅
    unfold Provability.conItr
    cl_prover [h₅]
  exact WeakerThan.pbl h₁ ⨀ h₃ ⨀ (WeakerThan.pbl (K_left hf) ⨀ h₂)

lemma SV_weakerThan_provabilityLogicOn_Sigma1
    (h : U ⊢* T.standardProvability.reflOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)) :
    𝐒𝐕 ⪯ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
  sumMdp_GLV_weakerThan_provabilityLogicOn_Sigma1 <| by
    rintro _ ⟨A, rfl⟩ f
    exact provable_refl_sigma1Realization h f A

/-! ### Classification -/

lemma provabilityLogicOn_Sigma1_weakerThan_SV (hU : Consistent U)
    (hT : (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTrace = .univ) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ⪯ 𝐒𝐕 := by
  by_contra hS
  have h : (⊥ : Formula α) ∈ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) :=
    (provabilityLogicOn_Sigma1_eq_GLVBeta hS).symm.subset <|
      Logic.GLVBeta.mem_iff.mpr (hT ▸ Set.subset_univ _)
  exact unprovable_bot <| h ⟨⟨fun _ ↦ ⊥⟩, by simp⟩

/-- A provability logic of `𝚺ᴬ₁` realizations of trace `ω` contained in `𝐒𝐕` is `𝐀𝐕` or `𝐒𝐕`. -/
theorem provabilityLogicOn_Sigma1_eq_AV_or_eq_SV :
    letI L := T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)
    L.persistentTrace = .univ → L ⪯ 𝐒𝐕 → L = 𝐀𝐕 ∨ L = 𝐒𝐕 := by
  intro hT hS
  apply or_iff_not_imp_left.mpr
  intro h
  have h₁ := GLVAlpha_weakerThan_provabilityLogicOn_Sigma1 (T := T) (U := U) (α := α)
  rw [hT] at h₁
  obtain ⟨A, hA, hAA⟩ := not_weakerThan_iff.mp fun h₂ ↦ h (Logic.weakerThan_antisymm h₂ h₁)
  exact Logic.weakerThan_antisymm hS <| SV_weakerThan_provabilityLogicOn_Sigma1 <|
    provable_localReflectionOn_sigma1_of_mem_of_not_AV hT hA hAA

/-- The provability logic of `T` relative to `U` under `𝚺ᴬ₁` realizations is one of `𝐆𝐋𝐕α X`,
`𝐆𝐋𝐕β X` and `𝐒𝐕 ∩ 𝐆𝐋𝐕β X`, where `X` is its persistent trace. -/
theorem provabilityLogicOn_Sigma1_classification :
    letI L := T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)
    L = 𝐆𝐋𝐕α L.persistentTrace ∨
    ∃ hL : L.persistentTraceᶜ.Finite, L = 𝐆𝐋𝐕β _ hL ∨ L = 𝐒𝐕 ∩ 𝐆𝐋𝐕β _ hL := by
  set L := T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)
  rcases L.persistentTraceᶜ.finite_or_infinite with hL | hL
  swap
  · exact .inl (provabilityLogicOn_Sigma1_eq_GLVAlpha hL)
  by_cases hS : L ⪯ 𝐒𝐕
  swap
  · exact .inr ⟨hL, .inl (provabilityLogicOn_Sigma1_eq_GLVBeta hS)⟩
  let C : LetterlessFormula := ⩕ n ∈ hL.toFinset, alpha n
  let U' : ArithmeticTheory := insert ((⟨fun _ ↦ ⊥⟩ : Realization α ℒₒᵣ) T C.lift) U
  have : 𝗜𝚺₁ ⪯ U' := WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ U) <|
    WeakerThan.ofSubset (Set.subset_insert _ _)
  set L' := T.provabilityLogicRelativeToOn U' (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)
  have hL' {A : Formula α} : A ∈ L' ↔ C.lift 🡒 A ∈ L :=
    mem_provabilityLogicRelativeToOn_insert_iff _
  have hC {κ : Type u} [Nonempty κ] {M : RootedModel κ α} [Fintype M.World] [M.IsGL] :
      M.root ⊩ C.lift ↔ M.height ∈ L.persistentTrace := by
    rw [LetterlessFormula.forces_lift_iff]
    simp only [C, LetterlessFormula.spectrum_conj', LetterlessFormula.spectrum_alpha,
      Set.mem_iInter, Set.Finite.mem_toFinset, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by_contra fun h' ↦ h _ h' rfl, fun h n hn e ↦ hn (e ▸ h)⟩
  have hLL' : L ⪯ L' := ⟨fun A hA ↦ hL'.mpr <| provabilityLogicRelativeToOn_mdp
    (provabilityLogicOn_Sigma1_of_GLV implyK) hA⟩
  have hT : L'.persistentTrace = .univ := by
    apply Set.eq_univ_of_forall
    intro n
    apply mem_persistentTrace_provabilityLogicOn_Sigma1_iff.mpr
    by_cases hn : n ∈ L.persistentTrace
    · exact hLL'.subset (alpha_mem_provabilityLogicOn_Sigma1_of_mem_persistentTrace hn)
    · apply hL'.mpr
      apply provabilityLogicOn_Sigma1_of_GLV
      apply Logic.GLV.imp_of_height_not_mem_persistentTrace
      intro κ _ M _ _ hM hn'
      exact hn <| (by simpa using hn' : M.height = n) ▸ hC.mp hM
  have hS' : L' ⪯ 𝐒𝐕 := by
    by_contra hS'
    have h₁ : (⊥ : Formula α) ∈ L' :=
      (provabilityLogicOn_Sigma1_eq_GLVBeta hS').symm.subset <|
        Logic.GLVBeta.mem_iff.mpr (hT ▸ Set.subset_univ _)
    have h₂ : 𝐒𝐕 ⊢ C.lift (α := α) := by
      apply (inferInstance : 𝐀𝐕 ⪯ (𝐒𝐕 : Logic α)).pbl
      apply Logic.GLVAlpha.mem_iff.mpr
      exact ⟨hL.subset fun n ⟨κ, _, M, _, _, _, hn, hM⟩ ↦ hn ▸ hC.not.mp hM, Set.subset_univ _⟩
    exact unprovable_bot (𝓢 := (𝐒𝐕 : Logic α)) <| hS.pbl (hL'.mp h₁) ⨀ h₂
  have h : L = L' ∩ 𝐆𝐋𝐕β _ hL := by
    apply subset_antisymm
    · exact Set.subset_inter hLL'.subset (Logic.weakerThan_GLVBeta_persistentTrace hL).subset
    · rintro A ⟨hA₁, hA₂⟩
      have h₁ : ∼C.lift 🡒 A ∈ L := provabilityLogicOn_Sigma1_of_GLV <|
        Logic.GLV.imp_of_height_not_mem_persistentTrace fun M _ _ hM hn ↦
          hM (hC.mpr (Logic.GLVBeta.mem_iff.mp hA₂ hn))
      intro f
      have h₂ := h₁ f
      have h₃ := hL'.mp hA₁ f
      simp only [standardInterpret, interpret] at h₂ h₃ ⊢
      cl_prover [h₂, h₃]
  rcases provabilityLogicOn_Sigma1_eq_AV_or_eq_SV hT hS' with h' | h' <;>
    rw [show L' = _ from h'] at h
  · exact .inl <| h.trans (Logic.GLVAlpha.eq_inter_GLVBeta hL).symm
  · exact .inr ⟨hL, .inr h⟩

end

end FFL.ProvabilityLogic

end
