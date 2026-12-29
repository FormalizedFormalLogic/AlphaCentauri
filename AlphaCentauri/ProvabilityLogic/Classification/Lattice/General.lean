module

public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Reflection

/-!
# Classification of provability logics of realizations in a lattice class

The provability logic of `T` relative to `U` for realizations in a class closed under conjunction
and disjunction is `𝐆𝐋α X`, `𝐆𝐋β X`, or `Y ∩ 𝐆𝐋β X` for one of six logics `Y`, where `X` is its
trace.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula
open Kripke Kripke.Model Kripke.Model.World

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {C : ArithmeticSentence → Prop}
  [IsLatticeClass C]

/-! ### Solovay realizations in lattice classes -/

section

variable {κ α : Type*} [Nonempty κ]

omit [IsLatticeClass C] in
lemma exists_realizationOn_provable_iff {g : Realization α ℒₒᵣ}
    (hg : ∀ a, ∃ σ, C σ ∧ 𝗜𝚺₁ ⊢ g.val a 🡘 σ) :
    ∃ f : RealizationOn α C, ∀ A, 𝗜𝚺₁ ⊢ f.toRealization T A 🡘 g T A := by
  classical
  choose σ hσ h using hg
  exact ⟨⟨⟨σ⟩, hσ⟩, fun A ↦ interpret_iff_of_atoms fun a _ ↦ E_symm (h a)⟩

lemma exists_realizationOn_provable_iff_solovay (M : RootedModel κ α) [Fintype M.World] [M.IsGL] :
    ∃ f : RealizationOn α C, ∀ A,
      𝗜𝚺₁ ⊢ f.toRealization T A 🡘 T.solovayRealization M T A := by
  classical
  choose S hS hS' using exists_mem_provable_solovay_iff (T := T) (M := M) (C := C)
  refine exists_realizationOn_provable_iff fun a ↦ ⟨⩖ x ∈ {x : M.World | x ⊩ #a}, S x,
    IsLatticeClass.fdisj' fun x _ ↦ hS x, ?_⟩
  refine E_intro (left_Fdisj'_intro _ _ fun x hx ↦ ?_) (left_Fdisj'_intro _ _ fun x hx ↦ ?_)
  · exact C_trans (K_left (hS' x)) (right_Fdisj'_intro _ _ hx)
  · exact C_trans (K_right (hS' x)) (right_Fdisj'_intro _ _ hx)

open Bootstrapping.ModifiedSolovaySentences in
lemma exists_realizationOn_provable_iff_modifiedSolovay [DecidableEq α] {A : Formula α}
    (M : StrongReflexiveCountermodel κ A) [Fintype M.World] [M.IsGL] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) (θ : ℬ[<, ℒₒᵣ].Semisentence 1) :
    ∃ f : RealizationOn α C, ∀ B,
      𝗜𝚺₁ ⊢ f.toRealization T B 🡘 T.modifiedSolovayRealization M σ θ T B := by
  classical
  have h (x : M.extendRoot.World) : ∃ π, C π ∧ 𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ x 🡘 π := by
    refine ⟨_, IsLatticeClass.and (IsLatticeClass.of_hierarchy_one (H_sigma_one T M σ θ x))
      (IsLatticeClass.fconj' fun z _ ↦ IsLatticeClass.of_hierarchy_one (Γ := 𝚷) ?_),
      modifiedSolovay_diag T M σ θ x⟩
    unfold notPayable notPayableAux
    split_ifs <;> simp [hσ]
  choose S hS hS' using h
  refine exists_realizationOn_provable_iff fun a ↦ ⟨⩖ x ∈ {x : M.extendRoot.World | x ⊩ #a}, S x,
    IsLatticeClass.fdisj' fun x _ ↦ hS x, ?_⟩
  refine E_intro (left_Fdisj'_intro _ _ fun x hx ↦ ?_) (left_Fdisj'_intro _ _ fun x hx ↦ ?_)
  · exact C_trans (K_left (hS' x)) (right_Fdisj'_intro _ _ hx)
  · exact C_trans (K_right (hS' x)) (right_Fdisj'_intro _ _ hx)

end

/-! ### The trace -/

section

variable [𝗜𝚺₁ ⪯ U] {α : Type u} {A : Formula α} {n : ℕ}

theorem alpha_mem_provabilityLogicRelativeToOn_of_mem_trace
    (h : n ∈ (T.provabilityLogicRelativeToOn U C (α := α)).trace) :
    alpha n ∈ T.provabilityLogicRelativeToOn U C (α := α) := by
  obtain ⟨A, hA, κ, _, M, _, _, rfl, hM⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨f, hf⟩ := exists_realizationOn_provable_iff_solovay (T := T) (C := C) M.extendRoot
  have h₁ : U ⊢ f.toRealization T (A 🡒 alpha M.height) :=
    WeakerThan.pbl <| K_right (hf _) ⨀ provable_solovayRealization_imp_alpha M hM
  rw [← LetterlessFormula.lift_alpha]
  exact lift_mem_provabilityLogicRelativeToOn f.toRealization <| by
    rw [LetterlessFormula.lift_alpha]
    exact h₁ ⨀ hA f

theorem mem_trace_provabilityLogicRelativeToOn_iff :
    n ∈ (T.provabilityLogicRelativeToOn U C (α := α)).trace ↔
      alpha n ∈ T.provabilityLogicRelativeToOn U C (α := α) :=
  ⟨alpha_mem_provabilityLogicRelativeToOn_of_mem_trace,
    fun h ↦ Logic.trace_subset_of_mem h (by simp)⟩

/-- A formula follows from the letterless formulas `alpha n` for finitely many elements `n` of its
trace. -/
lemma mem_provabilityLogicRelativeToOn_of_trace_finite (hA : A.trace.Finite)
    (h : A.trace ⊆ (T.provabilityLogicRelativeToOn U C (α := α)).trace) :
    A ∈ T.provabilityLogicRelativeToOn U C := by
  classical
  let Δ : FormulaFinset α := hA.toFinset.image alpha
  have h₁ : 𝐆𝐋 ⊢ Δ.conj 🡒 A := GL_imp_of_height_not_mem_trace fun M _ _ hM hn ↦ by
    have := forces_conj.mp hM (alpha M.height) <|
      Finset.mem_image_of_mem _ (hA.mem_toFinset.mpr hn)
    exact forces_alpha_iff.mp this rfl
  have h₂ : T.provabilityLogicRelativeToOn U C ⊢ Δ.conj :=
    FConj_iff_forall_provable.mpr fun B hB ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hB
      exact mem_trace_provabilityLogicRelativeToOn_iff.mp (h (hA.mem_toFinset.mp hn))
  exact provabilityLogicRelativeToOn_mdp
    (GL_weakerThan_provabilityLogicRelativeToOn.subset h₁) h₂

theorem provabilityLogicRelativeToOn_eq_GLAlpha
    (h : (T.provabilityLogicRelativeToOn U C (α := α)).traceᶜ.Infinite) :
    T.provabilityLogicRelativeToOn U C (α := α) =
      𝐆𝐋α (T.provabilityLogicRelativeToOn U C (α := α)).trace :=
  Logic.weakerThan_antisymm (Logic.weakerThan_GLAlpha_trace h) ⟨fun _ hA ↦
    have := Logic.GLAlpha.mem_iff.mp hA
    mem_provabilityLogicRelativeToOn_of_trace_finite this.1 this.2⟩

lemma exists_neg_conj_alpha_mem_provabilityLogicRelativeToOn
    (h : ¬T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒) :
    ∃ m, LetterlessFormula.lift (∼⩕ i ∈ Finset.range m, alpha i) ∈
      T.provabilityLogicRelativeToOn U C (α := α) := by
  classical
  obtain ⟨A, hA, hAS⟩ := not_weakerThan_iff.mp h
  obtain ⟨κ, _, M, _, hM, hr⟩ := Logic.S.exists_countermodel hAS
  have : Fintype M.World := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := exists_realizationOn_provable_iff_solovay (T := T) (C := C) M.extendRoot
  use M.height
  apply lift_mem_provabilityLogicRelativeToOn f.toRealization
  have h₁ : U ⊢ ∼f.toRealization T
      (A ⋏ LetterlessFormula.lift (⩕ i ∈ Finset.range M.height, alpha i)) :=
    WeakerThan.pbl <| contra (K_left (hf _)) ⨀ provable_solovayRealization_neg M hM hr
  have h₂ := hA f
  simp only [standardInterpret, interpret] at h₁ h₂ ⊢
  cl_prover [h₁, h₂]

theorem trace_provabilityLogicRelativeToOn_compl_finite
    (h : ¬T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒) :
    (T.provabilityLogicRelativeToOn U C (α := α)).traceᶜ.Finite := by
  obtain ⟨m, hm⟩ := exists_neg_conj_alpha_mem_provabilityLogicRelativeToOn h
  exact (Set.finite_Iio m).subset fun n hn ↦
    not_le.mp fun hnm ↦ hn <| Logic.trace_subset_of_mem hm <| by simpa using hnm

theorem provabilityLogicRelativeToOn_eq_GLBeta
    (h : ¬T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒) :
    T.provabilityLogicRelativeToOn U C (α := α) =
      𝐆𝐋β _ (trace_provabilityLogicRelativeToOn_compl_finite h) := by
  apply Logic.weakerThan_antisymm (Logic.weakerThan_GLBeta_trace _)
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_neg_conj_alpha_mem_provabilityLogicRelativeToOn h
  set B : LetterlessFormula := ∼⩕ i ∈ Finset.range m, alpha i
  have h₁ : (B.lift 🡒 A).trace ⊆ Set.Iio m ∩ A.trace := by
    rintro n ⟨κ, _, M, _, _, rfl, hM⟩
    obtain ⟨h₂, h₃⟩ := not_forces_imp.mp hM
    exact ⟨by simpa [B, RootedModel.height] using LetterlessFormula.forces_lift_iff.mp h₂,
      κ, _, M, _, _, rfl, h₃⟩
  exact provabilityLogicRelativeToOn_mdp
    (mem_provabilityLogicRelativeToOn_of_trace_finite
      (((Set.finite_Iio m).inter_of_left _).subset h₁)
      (h₁.trans <| Set.inter_subset_right.trans <| Logic.GLBeta.mem_iff.mp hA)) hm

/-! ### Trace `ω` -/

lemma provabilityLogicRelativeToOn_weakerThan_S_of_trace (hU : Consistent U)
    (hT : (T.provabilityLogicRelativeToOn U C (α := α)).trace = .univ) :
    T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒 := by
  by_contra hS
  have h : (⊥ : Formula α) ∈ T.provabilityLogicRelativeToOn U C :=
    (provabilityLogicRelativeToOn_eq_GLBeta hS).symm.subset <|
      Logic.GLBeta.mem_iff.mpr (hT ▸ Set.subset_univ _)
  exact unprovable_bot <| h ⟨⟨fun _ ↦ ⊥⟩, fun _ ↦ IsLatticeClass.falsum⟩

/-- A provability logic of trace `ω` other than `𝐀` requires local reflection for `𝚺ᴬ₁`
sentences. -/
theorem provable_localReflectionOn_Sigma1_of_not_eq_A
    (hT : (T.provabilityLogicRelativeToOn U C (α := α)).trace = .univ)
    (h : T.provabilityLogicRelativeToOn U C (α := α) ≠ 𝐀) :
    U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
  classical
  have hA : 𝐀 ⪯ T.provabilityLogicRelativeToOn U C (α := α) := ⟨fun _ hA ↦
    mem_provabilityLogicRelativeToOn_of_trace_finite (Logic.GLAlpha.mem_iff.mp hA).1
      (hT ▸ Set.subset_univ _)⟩
  obtain ⟨A, hAL, hAA⟩ := not_weakerThan_iff.mp fun h' ↦ h (Logic.weakerThan_antisymm h' hA)
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨κ, _, N, _, v, hN, Rv, hv⟩ := Logic.A.exists_countermodel hAA
  let M := StrongReflexiveCountermodel.ofReflexive N hN Rv hv
  have : Fintype M.World := Fintype.ofFinite _
  have : M.IsGL := inferInstanceAs (N.graft _ (Fin 1)).IsGL
  obtain ⟨θ, hθ⟩ := Arithmetic.ISigma1.exists_matrix_provable_of_sentence hσ
  obtain ⟨f, hf⟩ := exists_realizationOn_provable_iff_modifiedSolovay (T := T) (C := C) M hσ θ
  have h₁ := Bootstrapping.ModifiedSolovaySentences.reflection T (M := M) hθ
  have h₂ : U ⊢ f.toRealization T (∼□^[M.height]⊥) := hA.pbl Logic.A.neg_boxItr_bot f
  have h₃ : U ⊢ T.standardProvability.conItr M.height := by
    simp only [standardInterpret, interpret, interpret_boxItr] at h₂
    unfold Provability.conItr
    cl_prover [h₂]
  exact WeakerThan.pbl h₁ ⨀ h₃ ⨀ (WeakerThan.pbl (K_left (hf A)) ⨀ hAL f)

/-- A provability logic of trace `ω` for realizations in a lattice class is `𝐀` or one of six
logics between `𝐃` and `𝐒`. -/
theorem provabilityLogicRelativeToOn_mem_of_trace (hU : Consistent U)
    (hT : (T.provabilityLogicRelativeToOn U C (α := α)).trace = .univ) :
    T.provabilityLogicRelativeToOn U C (α := α) ∈
      ({𝐀, 𝐃, 𝐃𝐑∨, 𝐃𝐑 {𝚺}, 𝐃𝐑 {𝚷}, 𝐃𝐑 .univ, 𝐒} : Set (Logic α)) := by
  by_cases h : T.provabilityLogicRelativeToOn U C (α := α) = 𝐀
  · exact .inl h
  · exact .inr <| provabilityLogicRelativeToOn_mem_of_localReflectionOn_Sigma1
      (provable_localReflectionOn_Sigma1_of_not_eq_A hT h) hU

/-- The provability logic of `T` relative to `U` for realizations in a class closed under
conjunction and disjunction is `𝐆𝐋α X`, `𝐆𝐋β X`, or `Y ∩ 𝐆𝐋β X` for one of six logics `Y` between
`𝐃` and `𝐒`, where `X` is its trace. -/
theorem provabilityLogicRelativeToOn_classification :
    letI L := T.provabilityLogicRelativeToOn U C (α := α)
    L = 𝐆𝐋α L.trace ∨ ∃ hL : L.traceᶜ.Finite, L = 𝐆𝐋β _ hL ∨
      ∃ Y ∈ ({𝐃, 𝐃𝐑∨, 𝐃𝐑 {𝚺}, 𝐃𝐑 {𝚷}, 𝐃𝐑 .univ, 𝐒} : Set (Logic α)), L = Y ∩ 𝐆𝐋β _ hL := by
  set L := T.provabilityLogicRelativeToOn U C (α := α)
  rcases L.traceᶜ.finite_or_infinite with hL | hL
  swap
  · exact .inl (provabilityLogicRelativeToOn_eq_GLAlpha hL)
  by_cases hS : L ⪯ 𝐒
  swap
  · exact .inr ⟨hL, .inl (provabilityLogicRelativeToOn_eq_GLBeta hS)⟩
  let B : LetterlessFormula := ⩕ n ∈ hL.toFinset, alpha n
  let U' : ArithmeticTheory := insert ((⟨fun _ ↦ ⊥⟩ : Realization α ℒₒᵣ) T B.lift) U
  have : 𝗜𝚺₁ ⪯ U' := WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ U) <|
    WeakerThan.ofSubset (Set.subset_insert _ _)
  set L' := T.provabilityLogicRelativeToOn U' C (α := α)
  have hL' {A : Formula α} : A ∈ L' ↔ B.lift 🡒 A ∈ L :=
    mem_provabilityLogicRelativeToOn_insert_iff _
  have hB {κ : Type u} [Nonempty κ] {M : RootedModel κ α} [Fintype M.World] [M.IsGL] :
      M.root ⊩ B.lift ↔ M.height ∈ L.trace := by
    rw [LetterlessFormula.forces_lift_iff]
    simp only [B, LetterlessFormula.spectrum_conj', LetterlessFormula.spectrum_alpha,
      Set.mem_iInter, Set.Finite.mem_toFinset, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by_contra fun h' ↦ h _ h' rfl, fun h n hn e ↦ hn (e ▸ h)⟩
  have hGL {A : Formula α} (h : 𝐆𝐋 ⊢ A) : A ∈ L :=
    GL_weakerThan_provabilityLogicRelativeToOn.subset h
  have hLL' : L ⪯ L' := ⟨fun A hA ↦ hL'.mpr <| provabilityLogicRelativeToOn_mdp (hGL implyK) hA⟩
  have hT : L'.trace = .univ := by
    apply Set.eq_univ_of_forall
    intro n
    apply mem_trace_provabilityLogicRelativeToOn_iff.mpr
    by_cases hn : n ∈ L.trace
    · exact hLL'.subset (alpha_mem_provabilityLogicRelativeToOn_of_mem_trace hn)
    · refine hL'.mpr <| hGL <| GL_imp_of_height_not_mem_trace fun M _ _ hM hn' ↦ ?_
      exact hn <| (by simpa using hn' : M.height = n) ▸ hB.mp hM
  have hU' : Consistent U' := by
    by_contra hU'
    have h₁ : (⊥ : Formula α) ∈ L' := fun _ ↦
      not_consistent_iff_inconsistent.mp hU' _
    have h₂ : 𝐒 ⊢ B.lift (α := α) := by
      apply (inferInstance : 𝐀 ⪯ (𝐒 : Logic α)).pbl
      apply Logic.GLAlpha.mem_iff.mpr
      exact ⟨hL.subset fun n ⟨κ, _, M, _, _, hn, hM⟩ ↦ hn ▸ hB.not.mp hM, Set.subset_univ _⟩
    exact unprovable_bot (𝓢 := (𝐒 : Logic α)) <| hS.pbl (hL'.mp h₁) ⨀ h₂
  have h : L = L' ∩ 𝐆𝐋β _ hL := by
    apply subset_antisymm
    · exact Set.subset_inter hLL'.subset (Logic.weakerThan_GLBeta_trace hL).subset
    · rintro A ⟨hA₁, hA₂⟩
      have h₁ : ∼B.lift 🡒 A ∈ L := hGL <| GL_imp_of_height_not_mem_trace fun M _ _ hM hn ↦
        hM (hB.mpr (Logic.GLBeta.mem_iff.mp hA₂ hn))
      intro f
      have h₂ := h₁ f
      have h₃ := hL'.mp hA₁ f
      simp only [standardInterpret, interpret] at h₂ h₃ ⊢
      cl_prover [h₂, h₃]
  rcases provabilityLogicRelativeToOn_mem_of_trace hU' hT with h' | h'
  · rw [show L' = _ from h'] at h
    exact .inl <| h.trans (Logic.GLAlpha.eq_inter_GLBeta hL).symm
  · exact .inr ⟨hL, .inr ⟨L', h', h⟩⟩

end

end FFL.ProvabilityLogic

end
