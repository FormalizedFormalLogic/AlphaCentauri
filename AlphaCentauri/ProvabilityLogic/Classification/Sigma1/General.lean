module

public import AlphaCentauri.ProvabilityLogic.Arithmetic.Letterless
public import AlphaCentauri.ProvabilityLogic.Classification.Sigma1.Realization

/-!
# Classification of provability logics of `𝚺ᴬ₁` realizations

The provability logic of `T` relative to `U` under `𝚺ᴬ₁` realizations is one of `𝐆𝐋𝐕α X`, `𝐆𝐋𝐕β X`
and `𝐒𝐕 ∩ 𝐆𝐋𝐕β X`, where `X` is its persistent trace.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder Formula
open Kripke Kripke.Model.World

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1]

/-! ### The persistent trace of a provability logic -/

section

universe u

variable [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U] {α : Type u} {Y : Logic α} {A : Formula α} {n : ℕ}

lemma provabilityLogicOn_Sigma1_of_GLV (h : 𝐆𝐋𝐕 ⊢ A) :
    A ∈ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) :=
  fun f ↦ WeakerThan.pbl (Logic.GLV.provable_ISigma1_of_provable h f)

lemma sumMdp_GLV_weakerThan_provabilityLogicOn_Sigma1
    (h : Y ⊆ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)) :
    𝐆𝐋𝐕.sumMdp Y ⪯ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) :=
  Logic.sumMdp.weakerThan_iff.mpr ⟨⟨fun _ ↦ provabilityLogicOn_Sigma1_of_GLV⟩, fun _ hA ↦ h hA⟩

theorem persistentTrace_provabilityLogicOn_Sigma1_eq :
    (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace =
      {n | U ⊢ T.letterlessInterpret (alpha n)} := by
  apply subset_antisymm
  · intro n h
    obtain ⟨A, hA, κ, _, M, _, _, hM, rfl, hMA⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨f, hf⟩ := exists_sigma1Realization_provable_iff (T := T) hM A
    exact provable_letterlessInterpret_alpha_of_solovay M hMA hf (hA f)
  · intro n h
    exact Logic.persistentTrace_subset_of_mem
      ((alpha_mem_provabilityLogicRelativeToOn_iff (σ := ⊥) (by simp)).mpr h) (by simp)

/-- The persistent trace of the provability logic under `𝚺ᴬ₁` realizations is the trace of the one
under arbitrary realizations. -/
lemma persistentTrace_provabilityLogicOn_Sigma1_eq_trace :
    (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace =
      (T.provabilityLogicRelativeTo U (α := α)).trace :=
  persistentTrace_provabilityLogicOn_Sigma1_eq.trans trace_provabilityLogicRelativeTo_eq.symm

theorem mem_persistentTrace_provabilityLogicOn_Sigma1_iff :
    n ∈ (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace ↔
      alpha n ∈ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) := by
  rw [persistentTrace_provabilityLogicOn_Sigma1_eq,
    alpha_mem_provabilityLogicRelativeToOn_iff (σ := ⊥) (by simp)]
  exact .rfl

lemma GLVAlpha_weakerThan_provabilityLogicOn_Sigma1 :
    𝐆𝐋𝐕α (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)).persistentTrace ⪯
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
  sumMdp_GLV_weakerThan_provabilityLogicOn_Sigma1 <| by
    rintro _ ⟨n, hn, rfl⟩
    exact mem_persistentTrace_provabilityLogicOn_Sigma1_iff.mp hn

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

/-- The provability logic under `𝚺ᴬ₁` realizations is contained in `𝐒𝐕` if and only if the one
under arbitrary realizations is contained in `𝐒`. -/
theorem provabilityLogicOn_Sigma1_weakerThan_SV_iff :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ⪯ 𝐒𝐕 ↔
      T.provabilityLogicRelativeTo U (α := α) ⪯ 𝐒 := by
  classical
  constructor
  · intro h
    by_contra hS
    obtain ⟨m, hm⟩ := exists_neg_conj_alpha_mem_provabilityLogic hS
    exact Logic.SV.unprovable_lift_neg_conj_alpha <|
      (provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn.trans h).pbl hm
  · intro h
    by_contra hS
    obtain ⟨A, hA, hAS⟩ := not_weakerThan_iff.mp hS
    obtain ⟨κ, _, M, _, _, hM, hMA, hr⟩ := Logic.SV.exists_countermodel hAS
    obtain ⟨f, hf⟩ := exists_sigma1Realization_provable_iff (T := T) hM A
    apply Logic.SV.unprovable_lift_neg_conj_alpha (α := α) (s := Finset.range M.height)
    apply (h.trans (inferInstance : 𝐒 ⪯ 𝐒𝐕)).pbl
    intro g
    rw [standardInterpret_lift]
    exact provable_letterlessInterpret_neg_conj_alpha_of_solovay M hMA hf (hA f) hr

theorem persistentTrace_provabilityLogicOn_Sigma1_compl_finite
    (h : ¬T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ⪯ 𝐒𝐕) :
    (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTraceᶜ.Finite := by
  rw [persistentTrace_provabilityLogicOn_Sigma1_eq_trace]
  exact provabilityLogic_trace_compl_finite <| provabilityLogicOn_Sigma1_weakerThan_SV_iff.not.mp h

/-- A provability logic of `𝚺ᴬ₁` realizations not contained in `𝐒𝐕` is `𝐆𝐋𝐕β` of its trace. -/
theorem provabilityLogicOn_Sigma1_eq_GLVBeta
    (h : ¬T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ⪯ 𝐒𝐕) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) =
      𝐆𝐋𝐕β _ (persistentTrace_provabilityLogicOn_Sigma1_compl_finite h) := by
  apply Logic.weakerThan_antisymm (Logic.weakerThan_GLVBeta_persistentTrace _)
  apply sumMdp_GLV_weakerThan_provabilityLogicOn_Sigma1
  apply Set.singleton_subset_iff.mpr
  apply provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn.subset
  apply (provabilityLogic_eq_GLBeta <|
    provabilityLogicOn_Sigma1_weakerThan_SV_iff.not.mp h).symm.subset
  simp [persistentTrace_provabilityLogicOn_Sigma1_eq_trace]

/-! ### Provability logics containing `𝐀𝐕` -/

/-- A provability logic of `𝚺ᴬ₁` realizations of trace `ω` other than `𝐀𝐕` requires local
reflection for `𝚺ᴬ₁` sentences. -/
theorem provable_localReflectionOn_Sigma1_of_ne_AV
    (hT : (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTrace = .univ)
    (h : T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ≠ 𝐀𝐕) :
    U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
  classical
  have hL : 𝐀𝐕 ⪯ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) := by
    simpa only [hT] using GLVAlpha_weakerThan_provabilityLogicOn_Sigma1 (T := T) (U := U) (α := α)
  obtain ⟨A, hA, hAA⟩ := not_weakerThan_iff.mp fun h' ↦ h (Logic.weakerThan_antisymm h' hL)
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
  apply provable_refl_of_modifiedSolovay hθ hf (provabilityLogicOn_Sigma1_of_GLV implyK f ⨀ hA f)
  have h₁ : U ⊢ f.toRealization T (∼□^[M.height]⊥) :=
    hL.subset (Logic.GLAlpha.weakerThan_GLVAlpha.subset Logic.A.neg_boxItr_bot) f
  simp only [standardInterpret, interpret, interpret_boxItr] at h₁
  cl_prover [h₁]

lemma SV_weakerThan_provabilityLogicOn_Sigma1 (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) :
    𝐒𝐕 ⪯ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
  sumMdp_GLV_weakerThan_provabilityLogicOn_Sigma1 <| by
    rintro _ ⟨A, rfl⟩ f
    exact provable_refl_sigma1Realization h f A

/-! ### Classification -/

lemma provabilityLogicOn_Sigma1_weakerThan_SV_iff_consistent
    (hT : (T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
      (α := α)).persistentTrace = .univ) :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) ⪯ 𝐒𝐕 ↔ Consistent U := by
  constructor
  · intro h
    by_contra hU
    exact unprovable_bot (𝓢 := (𝐒𝐕 : Logic α)) <| h.pbl fun _ ↦
      not_consistent_iff_inconsistent.mp hU _
  · intro hU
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
  exact Logic.weakerThan_antisymm hS <| SV_weakerThan_provabilityLogicOn_Sigma1 <|
    provable_localReflectionOn_Sigma1_of_ne_AV hT h

theorem provabilityLogicOn_Sigma1_eq_AV_iff [Nonempty α] :
    T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) = 𝐀𝐕 ↔
      (∀ n, U ⊢ T.letterlessInterpret (alpha n)) ∧ ¬U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
  constructor
  · intro h
    constructor
    · intro n
      apply (alpha_mem_provabilityLogicRelativeToOn_iff (C := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)
        (σ := ⊥) (by simp)).mp
      simp [h]
    · intro h₁
      exact (inferInstance : (𝐀𝐕 : Logic α) ⪱ 𝐒𝐕).notWT <|
        h ▸ SV_weakerThan_provabilityLogicOn_Sigma1 h₁
  · rintro ⟨hT, h⟩
    contrapose! h
    exact provable_localReflectionOn_Sigma1_of_ne_AV
      (by simpa [persistentTrace_provabilityLogicOn_Sigma1_eq, Set.eq_univ_iff_forall] using hT) h

/-- The provability logic of `T` relative to `U` under `𝚺ᴬ₁` realizations is one of `𝐆𝐋𝐕α X`,
`𝐆𝐋𝐕β X` and `𝐒𝐕 ∩ 𝐆𝐋𝐕β X`, where `X` is its persistent trace. -/
theorem provabilityLogicOn_Sigma1_classification :
    letI L := T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)
    L = 𝐆𝐋𝐕α L.persistentTrace ∨
    ∃ hL : L.persistentTraceᶜ.Finite, L = 𝐆𝐋𝐕β _ hL ∨ L = 𝐒𝐕 ∩ 𝐆𝐋𝐕β _ hL := by
  set L := T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α)
  by_cases hL : L.persistentTraceᶜ.Finite
  · by_cases hS : L ⪯ 𝐒𝐕
    · obtain ⟨U', hUU', hU', h₁, h₂⟩ :=
        exists_consistent_provabilityLogicRelativeToOn_eq_inter hL hS
        (fun _ ↦ mem_persistentTrace_provabilityLogicOn_Sigma1_iff.mp)
        (Logic.weakerThan_GLVBeta_persistentTrace hL).subset fun _ h ↦
          provabilityLogicOn_Sigma1_of_GLV <| Logic.GLVBeta.iff_provable_GLV.mp h
      have : 𝗜𝚺₁ ⪯ U' := (inferInstance : 𝗜𝚺₁ ⪯ U).trans hUU'
      have hT := Set.eq_univ_of_forall fun n ↦
        mem_persistentTrace_provabilityLogicOn_Sigma1_iff.mpr (h₁ n)
      rcases provabilityLogicOn_Sigma1_eq_AV_or_eq_SV hT
        ((provabilityLogicOn_Sigma1_weakerThan_SV_iff_consistent hT).mpr hU') with h | h
      · exact .inl <| (h ▸ h₂).trans (Logic.GLVAlpha.eq_inter_GLVBeta hL).symm
      · exact .inr ⟨hL, .inr <| h ▸ h₂⟩
    · exact .inr ⟨hL, .inl <| provabilityLogicOn_Sigma1_eq_GLVBeta hS⟩
  · exact .inl <| provabilityLogicOn_Sigma1_eq_GLVAlpha hL

end

end FFL.ProvabilityLogic

end
