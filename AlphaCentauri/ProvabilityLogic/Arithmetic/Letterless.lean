module

public import AlphaCentauri.ProvabilityLogic.Arithmetic.Interpret
public import AlphaCentauri.ProvabilityLogic.GLV.Trace

/-!
# Interpretations of letterless formulas

The interpretation of a letterless formula depends only on the provability predicate. Which of the
formulas `alpha n` it makes provable depends on the height of the theory.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] {n : ℕ} {A B : LetterlessFormula}
  {Y : LetterlessFormulaSet} {C : ArithmeticSentence → Prop} {α : Type*}

lemma letterlessInterpret_alpha : T.letterlessInterpret (alpha n) =
    T.standardProvability (T.standardProvability^[n] ⊥) 🡒 T.standardProvability^[n] ⊥ := by
  simp only [ArithmeticTheory.letterlessInterpret, alpha, standardInterpret, interpret,
    interpret_boxItr, Function.iterate_succ_apply']

/-! ### Provability of the interpretations -/

section

variable [𝗜𝚺₁ ⪯ T]

lemma ISigma1_provable_letterlessInterpret_imp (h : 𝐆𝐋 ⊢ A 🡒 B) :
    𝗜𝚺₁ ⊢ T.letterlessInterpret A 🡒 T.letterlessInterpret B :=
  Logic.GL.arithmetical_soundness h

lemma provable_letterlessInterpret_alpha_iff :
    T ⊢ T.letterlessInterpret (alpha n) ↔ T.height ≤ n := by
  rw [letterlessInterpret_alpha, Provability.height_le_iff_boxBot]
  exact ⟨Arithmetic.löb_theorem, C_of_conseq⟩

lemma ISigma1_provable_letterlessInterpret_alpha_iff :
    𝗜𝚺₁ ⊢ T.letterlessInterpret (alpha n) ↔ T.height < n := by
  constructor
  · intro h
    exact (provable_letterlessInterpret_alpha_iff.mp <| WeakerThan.pbl h).lt_of_ne <|
      (models_alpha_iff ⟨Empty.elim⟩).mp <| models_of_provable inferInstance h
  · intro h
    rw [letterlessInterpret_alpha]
    rcases n with _ | n
    · simp at h
    · rw [Function.iterate_succ_apply']
      exact C_of_conseq <| T.standardProvability.D1 <| Provability.height_le_iff_boxBot.mp <|
        ENat.lt_natCast_add_one_iff.mp <| by simpa using h

lemma TA_provable_letterlessInterpret_alpha_iff :
    𝗧𝗔 ⊢ T.letterlessInterpret (alpha n) ↔ T.height ≠ n :=
  TA.provable_iff.trans (models_alpha_iff _)

/-- After adding the interpretations of the formulas in `Y` to `U`, that of `alpha n` is provable
exactly if `U` already proves it or `n` is in the trace of `Y`. -/
lemma provable_union_letterlessInterpret_alpha_iff [𝗜𝚺₁ ⪯ U] :
    U ∪ T.letterlessInterpret '' Y ⊢ T.letterlessInterpret (alpha n) ↔
      U ⊢ T.letterlessInterpret (alpha n) ∨ n ∈ Y.trace := by
  constructor
  · intro h
    by_contra! hn
    have h₁ : U ∪ T.letterlessInterpret '' Y ⪯ insert (T.letterlessInterpret (∼alpha n)) U := by
      apply WeakerThan.ofAxm!
      rintro _ (hσ | ⟨A, hA, rfl⟩)
      · exact by_axm <| Set.mem_insert_of_mem _ hσ
      · have h₂ : n ∈ LetterlessFormula.spectrum A :=
          LetterlessFormulaSet.mem_spectrum.mp (Set.notMem_compl_iff.mp hn.2) A hA
        apply deduction_iff.mpr <| WeakerThan.pbl <| ISigma1_provable_letterlessInterpret_imp _
        apply Logic.GL.mem_iff_spectrum_eq_univ.mpr
        grind
    have h₂ : U ⊢ (T.letterlessInterpret (alpha n) 🡒 ⊥) 🡒 T.letterlessInterpret (alpha n) :=
      deduction_iff.mp <| h₁.pbl h
    exact hn.1 <| by cl_prover [h₂]
  · rintro (h | h)
    · exact WeakerThan.pbl h
    · obtain ⟨A, hA, hn⟩ : ∃ A ∈ Y, n ∉ LetterlessFormula.spectrum A := by
        simpa [LetterlessFormulaSet.trace] using h
      have h₁ : 𝐆𝐋 ⊢ A 🡒 alpha n := Logic.GL.mem_iff_spectrum_eq_univ.mpr <| by grind
      exact WeakerThan.pbl (ISigma1_provable_letterlessInterpret_imp h₁) ⨀
        by_axm (Set.mem_union_right _ ⟨A, hA, rfl⟩)

end

/-! ### Letterless formulas in provability logics -/

lemma alpha_mem_provabilityLogicRelativeToOn_iff {σ : ArithmeticSentence} (hσ : C σ) :
    alpha n ∈ T.provabilityLogicRelativeToOn U C (α := α) ↔
      U ⊢ T.letterlessInterpret (alpha n) := by
  simpa using lift_mem_provabilityLogicRelativeToOn_iff (α := α) (A := alpha n) hσ

lemma trace_provabilityLogicRelativeTo_eq [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U] :
    (T.provabilityLogicRelativeTo U (α := α)).trace =
      {n | U ⊢ T.letterlessInterpret (alpha n)} := by
  ext n
  rw [mem_trace_provabilityLogic_iff, ← provabilityLogicRelativeToOn_true]
  exact alpha_mem_provabilityLogicRelativeToOn_iff (σ := ⊤) trivial

lemma not_provabilityLogicRelativeToOn_union_beta_weakerThan_SV {X : Set ℕ} (hX : Xᶜ.Finite) :
    ¬T.provabilityLogicRelativeToOn (U ∪ T.letterlessInterpret '' {beta X hX}) C (α := α) ⪯
      𝐒𝐕 := by
  intro h
  apply Logic.SV.unprovable_lift_neg_conj_alpha (α := α) (s := hX.toFinset)
  apply h.pbl
  intro f
  rw [standardInterpret_lift]
  exact by_axm <| Set.mem_union_right _ <| Set.mem_image_of_mem _ rfl

lemma not_provabilityLogicRelativeToOn_weakerThan_SV_of_height_ne_top [𝗜𝚺₁ ⪯ U]
    (hT : T.height ≠ ⊤) : ¬T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒𝐕 := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n, T ⊢ T.standardProvability^[n] ⊥ := by
    simpa [Provability.height_eq_top_iff] using hT
  have h₁ : □^[n + 1](⊥ : Formula α) ∈ T.provabilityLogicRelativeToOn U C := by
    intro f
    simpa only [standardInterpret, interpret_boxItr, interpret, Function.iterate_succ_apply'] using
      (WeakerThan.pbl (T.standardProvability.D1 hn) : U ⊢ _)
  have h₂ : 𝐀 ⪯ (𝐒𝐕 : Logic α) := (inferInstance : 𝐀 ⪯ 𝐒).trans inferInstance
  exact unprovable_bot <| h₂.pbl Logic.A.neg_boxItr_bot ⨀ h.pbl h₁

/-- Let the provability logic of `T` relative to `U` under realizations in `C` be contained in `𝐒𝐕`
and in `L`, and contain `alpha n` for all `n ∈ X`, where `X` is cofinite. If it contains
`beta X hX 🡒 A` for all `A ∈ L`, then it is the intersection of `L` with the provability logic
under realizations in `C` relative to a consistent extension of `U`, and the latter logic contains
`alpha n` for all `n`. -/
lemma exists_consistent_provabilityLogicRelativeToOn_eq_inter {X : Set ℕ} {L : Logic α}
    (hX : Xᶜ.Finite) (hS : T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐒𝐕)
    (h₁ : ∀ n ∈ X, alpha n ∈ T.provabilityLogicRelativeToOn U C (α := α))
    (h₂ : T.provabilityLogicRelativeToOn U C ⊆ L)
    (h₃ : ∀ A ∈ L, beta X hX 🡒 A ∈ T.provabilityLogicRelativeToOn U C) :
    ∃ U' : ArithmeticTheory, U ⪯ U' ∧ Consistent U' ∧
      (∀ n, alpha n ∈ T.provabilityLogicRelativeToOn U' C (α := α)) ∧
      T.provabilityLogicRelativeToOn U C = T.provabilityLogicRelativeToOn U' C ∩ L := by
  let A : LetterlessFormula := ⩕ n ∈ hX.toFinset, alpha n
  have hA : A.lift = ⩕ n ∈ hX.toFinset, alpha n (α := α) := by
    simp [A, LetterlessFormula.lift_conj']
  have hU : U ⪯ insert (T.letterlessInterpret A) U := .ofSubset <| Set.subset_insert _ _
  use insert (T.letterlessInterpret A) U, hU
  and_intros
  · by_contra h
    apply Logic.SV.unprovable_lift_neg_conj_alpha (α := α) (s := hX.toFinset)
    apply hS.pbl
    exact mem_provabilityLogicRelativeToOn_insert_iff.mp fun _ ↦
      not_consistent_iff_inconsistent.mp h _
  · intro n
    by_cases hn : n ∈ X
    · exact fun f ↦ hU.pbl <| h₁ n hn f
    · rw [mem_provabilityLogicRelativeToOn_insert_iff, hA]
      exact left_Fconj'_intro (𝓢 := T.provabilityLogicRelativeToOn U C) _ <|
        hX.mem_toFinset.mpr hn
  · apply subset_antisymm
    · exact fun B hB ↦ ⟨fun f ↦ hU.pbl <| hB f, h₂ hB⟩
    · rintro B ⟨hB₁, hB₂⟩
      replace hB₁ := mem_provabilityLogicRelativeToOn_insert_iff.mp hB₁
      rw [hA] at hB₁
      exact of_C_of_C_of_A (𝓢 := T.provabilityLogicRelativeToOn U C) hB₁ (h₃ B hB₂) lem

end FFL.ProvabilityLogic
