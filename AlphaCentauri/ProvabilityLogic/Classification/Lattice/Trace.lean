module

public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Sigma

/-!
# Provability logics of `𝚺ᴬ_[n]` realizations of arbitrary trace

Which traces and which logics occur, depending on the height of `T`.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula

universe u

variable {T S : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {n : ℕ} {X : Set ℕ}

/-! ### Interpretations of letterless formulas -/

/-- The interpretation of a letterless formula by the provability of `T`. -/
noncomputable def letterlessInterpret (T : ArithmeticTheory) [T.Presentation 𝚺 1]
    (A : LetterlessFormula) : ArithmeticSentence :=
  (⟨Empty.elim⟩ : Realization Empty ℒₒᵣ) T A

omit [𝗜𝚺₁ ⪯ T] in
lemma standardInterpret_lift {α : Type*} (f : Realization α ℒₒᵣ) (A : LetterlessFormula) :
    f T A.lift = letterlessInterpret T A := by
  simp only [letterlessInterpret, Formula.standardInterpret, LetterlessFormula.interpret_lift]

omit [𝗜𝚺₁ ⪯ T] in
lemma letterlessInterpret_alpha : letterlessInterpret T (alpha n) =
    T.standardProvability (T.standardProvability^[n] ⊥) 🡒 T.standardProvability^[n] ⊥ := by
  simp only [letterlessInterpret, alpha, standardInterpret, interpret, interpret_boxItr,
    Function.iterate_succ_apply']

lemma unprovable_letterlessInterpret_alpha_of_lt_height (h : n < T.height) :
    T ⊬ letterlessInterpret T (alpha n) := fun h' ↦ by
  rw [letterlessInterpret_alpha] at h'
  exact h.not_ge <| Provability.height_le_of_boxBot (Arithmetic.löb_theorem h')

lemma ISigma1_unprovable_letterlessInterpret_alpha_of_le_height (h : n ≤ T.height) :
    𝗜𝚺₁ ⊬ letterlessInterpret T (alpha n) := fun h' ↦ by
  rcases h.lt_or_eq with h | h
  · exact unprovable_letterlessInterpret_alpha_of_lt_height h (WeakerThan.pbl h')
  · have h₁ : ℕ↓[ℒₒᵣ] ⊧ letterlessInterpret T (alpha n) := models_of_provable inferInstance h'
    rw [letterlessInterpret_alpha,
      ← Function.iterate_succ_apply' (f := T.standardProvability)] at h₁
    have h₂ := Semantics.Imp.models_imply.mp h₁ (models_boxBot_iff.mpr h.ge)
    rcases n with _ | n
    · simp at h₂
    · have := models_boxBot_iff.mp h₂
      rw [← h] at this
      exact absurd (ENat.natCast_le_natCast.mp this) (by omega)

/-- Adding interpretations of letterless formulas which hold at height `n` does not make `alpha n`
provable. -/
lemma unprovable_letterlessInterpret_alpha_of_union [𝗜𝚺₁ ⪯ S] {Y : Set LetterlessFormula}
    (hS : S ⊬ letterlessInterpret T (alpha n)) (hY : ∀ A ∈ Y, n ∉ A.trace) :
    S ∪ letterlessInterpret T '' Y ⊬ letterlessInterpret T (alpha n) := by
  intro h
  have h₁ : S ∪ letterlessInterpret T '' Y ⪯ insert (∼letterlessInterpret T (alpha n)) S := by
    apply WeakerThan.ofAxm!
    rintro _ (hσ | ⟨A, hA, rfl⟩)
    · exact by_axm (Set.mem_insert_of_mem _ hσ)
    · have h₂ : ∼alpha n 🡒 A ∈ 𝐆𝐋 := by
        apply Logic.GL.mem_iff_spectrum_eq_univ.mpr
        have := hY A hA
        ext k
        by_cases hk : k = n <;> simp_all [LetterlessFormula.trace]
      have h₃ : 𝗜𝚺₁ ⊢ ∼letterlessInterpret T (alpha n) 🡒 letterlessInterpret T A := by
        have := Logic.GL.arithmetical_soundness (f := ⟨Empty.elim⟩) (𝔅 := T.standardProvability) h₂
        simp only [interpret] at this
        simp only [letterlessInterpret, standardInterpret]
        cl_prover [this]
      exact deduction_iff.mpr (WeakerThan.pbl h₃)
  have h₂ : S ⊢ ∼letterlessInterpret T (alpha n) 🡒 letterlessInterpret T (alpha n) :=
    deduction_iff.mp (h₁.pbl h)
  exact hS (by cl_prover [h₂])

/-! ### Realization of the logics `𝐆𝐋α X` and `𝐆𝐋β X` -/

section

variable {α : Type u} {C : ArithmeticSentence → Prop}

omit [𝗜𝚺₁ ⪯ T] in
lemma lift_mem_provabilityLogicRelativeToOn_iff_provable {A : LetterlessFormula}
    (hC : ∃ σ, C σ) :
    A.lift ∈ T.provabilityLogicRelativeToOn S C (α := α) ↔ S ⊢ letterlessInterpret T A := by
  obtain ⟨σ, hσ⟩ := hC
  constructor
  · intro h
    have := h ⟨⟨fun _ ↦ σ⟩, fun _ ↦ hσ⟩
    rwa [standardInterpret_lift] at this
  · intro h f
    rwa [standardInterpret_lift]

variable [𝗜𝚺₁ ⪯ S] [IsLatticeClass C]

lemma trace_provabilityLogicRelativeToOn_union {Y : Set LetterlessFormula}
    (hS : ∀ n ∉ X, S ⊬ letterlessInterpret T (alpha n)) (hY : ∀ A ∈ Y, A.trace ⊆ X)
    (hX : ∀ n ∈ X, ∃ A ∈ Y, n ∈ A.trace) :
    (T.provabilityLogicRelativeToOn (S ∪ letterlessInterpret T '' Y) C (α := α)).trace = X := by
  have : 𝗜𝚺₁ ⪯ S ∪ letterlessInterpret T '' Y :=
    (inferInstance : 𝗜𝚺₁ ⪯ S).trans (WeakerThan.ofSubset Set.subset_union_left)
  have hC : ∃ σ, C σ := ⟨_, IsLatticeClass.verum⟩
  ext n
  constructor
  · intro h
    by_contra hn
    refine unprovable_letterlessInterpret_alpha_of_union (hS n hn) (fun A hA h ↦ hn (hY A hA h)) ?_
    rw [← lift_mem_provabilityLogicRelativeToOn_iff_provable (α := α) hC]
    simpa using mem_trace_provabilityLogicRelativeToOn_iff.mp h
  · intro hn
    obtain ⟨A, hA, hnA⟩ := hX n hn
    have h : A.lift ∈ T.provabilityLogicRelativeToOn (S ∪ letterlessInterpret T '' Y) C (α := α) :=
      (lift_mem_provabilityLogicRelativeToOn_iff_provable hC).mpr <|
        by_axm (Set.mem_union_right _ ⟨A, hA, rfl⟩)
    exact Logic.trace_subset_of_mem h (by simpa using hnA)

/-- `𝐆𝐋α X` for a coinfinite `X` is the provability logic relative to the interpretations of
`alpha n` for `n ∈ X`. -/
theorem provabilityLogicRelativeToOn_union_eq_GLAlpha (hX : Xᶜ.Infinite)
    (hS : ∀ n ∉ X, S ⊬ letterlessInterpret T (alpha n)) :
    T.provabilityLogicRelativeToOn (S ∪ letterlessInterpret T '' (alpha '' X)) C (α := α) =
      𝐆𝐋α X := by
  have : 𝗜𝚺₁ ⪯ S ∪ letterlessInterpret T '' (alpha '' X) :=
    (inferInstance : 𝗜𝚺₁ ⪯ S).trans (WeakerThan.ofSubset Set.subset_union_left)
  have h := trace_provabilityLogicRelativeToOn_union (α := α) (C := C) (Y := alpha '' X) hS
    (by rintro _ ⟨n, hn, rfl⟩; simpa using hn) (fun n hn ↦ ⟨_, ⟨n, hn, rfl⟩, by simp⟩)
  have h' := provabilityLogicRelativeToOn_eq_GLAlpha (h.symm ▸ hX)
  rwa [h] at h'

/-- `𝐆𝐋β X` is the provability logic relative to the interpretation of `beta X`. -/
theorem provabilityLogicRelativeToOn_union_eq_GLBeta (hX : Xᶜ.Finite)
    (hS : ∀ n ∉ X, S ⊬ letterlessInterpret T (alpha n)) :
    T.provabilityLogicRelativeToOn (S ∪ letterlessInterpret T '' {beta X hX}) C (α := α) =
      𝐆𝐋β X hX := by
  have : 𝗜𝚺₁ ⪯ S ∪ letterlessInterpret T '' {beta X hX} :=
    (inferInstance : 𝗜𝚺₁ ⪯ S).trans (WeakerThan.ofSubset Set.subset_union_left)
  have h := trace_provabilityLogicRelativeToOn_union (α := α) (C := C) (Y := {beta X hX}) hS
    (by simp) (by simp)
  set L := T.provabilityLogicRelativeToOn (S ∪ letterlessInterpret T '' {beta X hX}) C (α := α)
  have hL : ¬L ⪯ 𝐒 := fun hL ↦ by
    have h₁ : LetterlessFormula.lift (beta X hX) ∈ L :=
      (lift_mem_provabilityLogicRelativeToOn_iff_provable ⟨_, IsLatticeClass.verum⟩).mpr <|
        by_axm <| Set.mem_union_right _ <| Set.mem_image_of_mem _ rfl
    rw [LetterlessFormula.lift_beta] at h₁
    have h₂ : 𝐒 ⊢ ⩕ n ∈ hX.toFinset, alpha n (α := α) :=
      FConj'_iff_forall_provable.mpr fun n _ ↦ by
        simpa [alpha] using Logic.S.axiomT
    exact unprovable_bot (𝓢 := (𝐒 : Logic α)) (neg_mdp (hL.pbl h₁) h₂)
  have h' := provabilityLogicRelativeToOn_eq_GLBeta hL
  refine h'.trans (Set.ext fun A ↦ ?_)
  rw [Logic.GLBeta.mem_iff, Logic.GLBeta.mem_iff, h]

end

/-! ### The logics which occur -/

section

variable {α : Type u} {C : ArithmeticSentence → Prop} {L : Logic α}

omit [𝗜𝚺₁ ⪯ T] in
lemma height_eq_top_of_consistent (hC : Consistent (T ∪ 𝗥𝗳𝗻 T)) : T.height = ⊤ := by
  apply Provability.height_eq_top_iff.mpr
  intro n h
  refine hC.not_bot (neg_mdp (provable_neg_iterate_standardProvability_bot (fun hσ ↦ ?_) n)
    ((WeakerThan.ofSubset Set.subset_union_left).pbl h))
  exact by_axm <| Set.mem_union_right _ <|
    T.standardProvability.localReflectionOn_mono (fun _ _ ↦ trivial) hσ

/-- The provability logics for realizations by `𝚺ᴬ_[n]` sentences, when `2 ≤ n`, of `T` relative to
its extensions are exactly `𝐆𝐋α X`, `𝐆𝐋β X` and `Y ∩ 𝐆𝐋β X` for six logics `Y`. -/
theorem exists_provabilityLogicRelativeToOn_Sigma_eq_iff_of_trace [𝗕𝚺(n + 2) ⪯ T] [Nonempty α]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻 T)) :
    (∃ U : ArithmeticTheory, T ⪯ U ∧
      T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) = L) ↔
      (∃ X, L = 𝐆𝐋α X) ∨ ∃ X, ∃ hX : Xᶜ.Finite, L = 𝐆𝐋β X hX ∨
        ∃ Y ∈ ({𝐃, 𝐃𝐑∨, 𝐃𝐑 {𝚺}, 𝐃𝐑 {𝚷}, 𝐃𝐑 .univ, 𝐒} : Set (Logic α)), L = Y ∩ 𝐆𝐋β X hX := by
  constructor
  · rintro ⟨U, hTU, rfl⟩
    have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
    rcases provabilityLogicRelativeToOn_classification (T := T) (U := U)
      (C := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) (α := α) with h | ⟨hX, h⟩
    · exact .inl ⟨_, h⟩
    · exact .inr ⟨_, hX, h⟩
  · have hT (X : Set ℕ) : ∀ k ∉ X, T ⊬ letterlessInterpret T (alpha k) := fun k _ ↦
      unprovable_letterlessInterpret_alpha_of_lt_height (by simp [height_eq_top_of_consistent hC])
    have hle {R : ArithmeticTheory} : T ⪯ T ∪ R := WeakerThan.ofSubset Set.subset_union_left
    have h₁ (X : Set ℕ) (hX : Xᶜ.Finite) {Y : Logic α}
        (hY : Y ∈ ({𝐀, 𝐃, 𝐃𝐑∨, 𝐃𝐑 {𝚺}, 𝐃𝐑 {𝚷}, 𝐃𝐑 .univ, 𝐒} : Set (Logic α))) :
        ∃ U : ArithmeticTheory, T ⪯ U ∧
          T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) = Y ∩ 𝐆𝐋β X hX := by
      obtain ⟨U, hTU, -, -, rfl⟩ :=
        (exists_provabilityLogicRelativeToOn_Sigma_eq_iff (n := n) hC).mpr hY
      refine ⟨{σ | U ⊢ σ ∧ T ∪ letterlessInterpret T '' {beta X hX} ⊢ σ}, ?_, ?_⟩
      · exact WeakerThan.ofSubset fun σ hσ ↦ ⟨hTU.pbl (by_axm hσ), hle.pbl (by_axm hσ)⟩
      · rw [provabilityLogicRelativeToOn_inter,
          provabilityLogicRelativeToOn_union_eq_GLBeta hX (hT X)]
    rintro (⟨X, rfl⟩ | ⟨X, hX, rfl | ⟨Y, hY, rfl⟩⟩)
    · rcases Xᶜ.finite_or_infinite with hX | hX
      · rw [Logic.GLAlpha.eq_inter_GLBeta hX]
        exact h₁ X hX (.inl rfl)
      · exact ⟨_, hle, provabilityLogicRelativeToOn_union_eq_GLAlpha hX (hT X)⟩
    · exact ⟨_, hle, provabilityLogicRelativeToOn_union_eq_GLBeta hX (hT X)⟩
    · exact h₁ X hX (.inr hY)

lemma boxItr_bot_mem_provabilityLogicRelativeToOn_of_height {U : ArithmeticTheory} [𝗜𝚺₁ ⪯ U]
    {h : ℕ} (hT : T.height = h) : □^[h + 1]⊥ ∈ T.provabilityLogicRelativeToOn U C (α := α) :=
  fun f ↦ by
    simp only [standardInterpret, interpret, interpret_boxItr, Function.iterate_succ_apply']
    exact WeakerThan.pbl (𝓢 := 𝗜𝚺₁) <| T.standardProvability.D1 <|
      Provability.height_le_iff_boxBot.mp hT.le

/-- If `T` has finite height `h`, then the provability logics for realizations in a lattice class of
`T` relative to the extensions of `𝗜𝚺₁` are exactly `𝐆𝐋β X`, where `X` contains every `n > h`. -/
theorem exists_provabilityLogicRelativeToOn_eq_iff_of_height [IsLatticeClass C] {h : ℕ}
    (hT : T.height = h) :
    (∃ U : ArithmeticTheory, 𝗜𝚺₁ ⪯ U ∧ T.provabilityLogicRelativeToOn U C = L) ↔
      ∃ X, ∃ hX : Xᶜ.Finite, Set.Ioi h ⊆ X ∧ L = 𝐆𝐋β X hX := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    have h₁ := boxItr_bot_mem_provabilityLogicRelativeToOn_of_height (α := α) (U := U) (C := C) hT
    have hS : ¬T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒 := fun hS ↦
      unprovable_bot (𝓢 := (𝐒 : Logic α)) <|
        WeakerThan.pbl (𝓢 := 𝐀) Logic.A.neg_boxItr_bot ⨀ hS.pbl h₁
    refine ⟨_, _, subset_trans ?_ (Logic.trace_subset_of_mem h₁),
      provabilityLogicRelativeToOn_eq_GLBeta hS⟩
    have h₂ := trace_lift (α := α) (□^[h + 1]⊥)
    rw [LetterlessFormula.lift_boxItr, LetterlessFormula.lift_bot, LetterlessFormula.trace,
      LetterlessFormula.spectrum_boxItr_bot] at h₂
    exact fun k hk ↦ h₂.ge (by simpa using hk)
  · rintro ⟨X, hX, hXh, rfl⟩
    refine ⟨_, WeakerThan.ofSubset Set.subset_union_left,
      provabilityLogicRelativeToOn_union_eq_GLBeta hX fun n hn ↦
        ISigma1_unprovable_letterlessInterpret_alpha_of_le_height ?_⟩
    rw [hT]
    exact ENat.natCast_le_natCast.mpr (not_lt.mp fun h ↦ hn (hXh h))

end

end FFL.ProvabilityLogic

end
