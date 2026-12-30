module

public import AlphaCentauri.Logic.Entailment
public import Foundation.ProvabilityLogic.Trace

/-!
# Provability logics of realizations in a class of sentences
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder Formula

variable {T U U' : ArithmeticTheory} [T.Presentation 𝚺 1] {C C' : ArithmeticSentence → Prop}
  {α : Type*} {B : Formula α}

instance : ModusPonens (T.provabilityLogicRelativeToOn U C (α := α)) := ⟨fun h₁ h₂ f ↦ h₁ f ⨀ h₂ f⟩

instance : Entailment.Cl (T.provabilityLogicRelativeToOn U C (α := α)) where
  implyK _ := implyK
  implyS _ := implyS
  verum _ := C_id
  and₁ _ := by
    dsimp only [standardInterpret, interpret]
    cl_prover
  and₂ _ := by
    dsimp only [standardInterpret, interpret]
    cl_prover
  and₃ _ := by
    dsimp only [standardInterpret, interpret]
    cl_prover
  or₁ _ := by
    dsimp only [standardInterpret, interpret]
    cl_prover
  or₂ _ := by
    dsimp only [standardInterpret, interpret]
    cl_prover
  or₃ _ := by
    dsimp only [standardInterpret, interpret]
    cl_prover
  neg_equiv _ := by
    dsimp only [standardInterpret, interpret]
    cl_prover
  dne _ := by
    dsimp only [standardInterpret, interpret]
    cl_prover

/-- The provability logic grows with the theory in which the interpretations are to be proved. -/
lemma provabilityLogicRelativeToOn_weakerThan_of_weakerThan [U ⪯ U'] :
    T.provabilityLogicRelativeToOn U C (α := α) ⪯ T.provabilityLogicRelativeToOn U' C :=
  ⟨fun _ hA f ↦ WeakerThan.pbl (hA f)⟩

lemma provabilityLogicRelativeToOn_weakerThan_of_le (h : C ≤ C') :
    T.provabilityLogicRelativeToOn U C' (α := α) ⪯ T.provabilityLogicRelativeToOn U C :=
  ⟨fun _ hA f ↦ hA ⟨f.toRealization, fun a ↦ h _ (f.mem a)⟩⟩

lemma provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn :
    T.provabilityLogicRelativeTo U (α := α) ⪯ T.provabilityLogicRelativeToOn U C :=
  ⟨fun _ hA f ↦ hA f.toRealization⟩

lemma provabilityLogicRelativeToOn_eq_provabilityLogicRelativeTo [IsEmpty α] :
    T.provabilityLogicRelativeToOn U C (α := α) = T.provabilityLogicRelativeTo U :=
  provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn.subset.antisymm'
    fun _ hA f ↦ hA ⟨f, isEmptyElim⟩

lemma provabilityLogicRelativeToOn_theory_inter :
    T.provabilityLogicRelativeToOn (theory U ∩ theory U') C (α := α) =
      T.provabilityLogicRelativeToOn U C ∩ T.provabilityLogicRelativeToOn U' C :=
  Set.ext fun _ ↦ (forall_congr' fun _ ↦ provable_theory_inter_iff).trans forall_and

lemma GL_weakerThan_provabilityLogicRelativeToOn [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U] :
    𝐆𝐋 ⪯ T.provabilityLogicRelativeToOn U C (α := α) :=
  .trans ⟨fun _ ↦ provabilityLogic_of_GL⟩
    provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn

/-! ### Letterless formulas -/

/-- The interpretation of a letterless formula by the provability of `T`. -/
noncomputable def _root_.FFL.FirstOrder.ArithmeticTheory.letterlessInterpret (T : ArithmeticTheory)
    [T.Presentation 𝚺 1] (A : LetterlessFormula) : ArithmeticSentence :=
  (⟨Empty.elim⟩ : Realization Empty ℒₒᵣ) T A

section

variable {A : LetterlessFormula}

lemma standardInterpret_lift (f : Realization α ℒₒᵣ) : f T A.lift = T.letterlessInterpret A :=
  LetterlessFormula.interpret_lift

lemma lift_mem_provabilityLogicRelativeToOn_iff {σ : ArithmeticSentence} (hσ : C σ) :
    A.lift ∈ T.provabilityLogicRelativeToOn U C (α := α) ↔ U ⊢ T.letterlessInterpret A := by
  constructor
  · intro h
    exact standardInterpret_lift (T := T) (⟨fun _ ↦ σ⟩ : Realization α ℒₒᵣ) ▸
      h ⟨⟨fun _ ↦ σ⟩, fun _ ↦ hσ⟩
  · intro h f
    rwa [standardInterpret_lift]

/-- Adding the interpretation of a letterless formula `A` to `U` amounts to assuming `A`. -/
lemma mem_provabilityLogicRelativeToOn_insert_iff :
    B ∈ T.provabilityLogicRelativeToOn (insert (T.letterlessInterpret A) U) C ↔
      A.lift 🡒 B ∈ T.provabilityLogicRelativeToOn U C := by
  apply forall_congr'
  intro f
  rw [← standardInterpret_lift f.toRealization]
  exact deduction_iff

end

end FFL.ProvabilityLogic
