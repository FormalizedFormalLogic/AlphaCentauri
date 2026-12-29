module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import AlphaCentauri.FirstOrder.Incompleteness.Monoconsistent

/-!
# Independent formulas of consistent r.e. theories

- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

/-- The members of an r.e. family of consistent extensions of `𝗥₀` have a common independent `𝚷ᴬ₁`
sentence.
- [Lin97] -/
theorem exists_independent_of_family {ι : Type*} [Primcodable ι] {T : ι → ArithmeticTheory}
    (hT : REPred fun x : ι × ArithmeticSentence ↦ x.2 ∈ T x.1) [∀ i, 𝗥₀ ⪯ T i]
    [∀ i, Consistent (T i)] :
    ∃ π : ArithmeticSentence, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1 π ∧ ∀ i, Independent (T i) π := by
  have h : Theory.RE (⋃ i, (T i).theory) :=
    ⟨((Theory.rePred_provable hT).comp <| Computable.snd.pair .fst).projection.of_eq <| by
      simp [Theory.theory]⟩
  obtain ⟨π, hπ, h₁, h₂⟩ := exists_pi1_notMem_of_monoconsistent (X := ⋃ i, (T i).theory) <|
    Theory.monoconsistent_iUnion.mpr fun i ↦
      (Theory.monoconsistent_theory_iff.mpr inferInstance).of_le inferInstance
  exact ⟨π, hπ, fun i ↦ ⟨fun h ↦ h₁ <| Set.mem_iUnion_of_mem i h,
    fun h ↦ h₂ <| Set.mem_iUnion_of_mem i h⟩⟩

end FFL.FirstOrder.Arithmetic
