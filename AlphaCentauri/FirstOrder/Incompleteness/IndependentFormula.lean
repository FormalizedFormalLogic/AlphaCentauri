module

public import AlphaCentauri.FirstOrder.Incompleteness.Monoconsistent
public import AlphaCentauri.Propositional.Boolean.Interpret

/-!
# Independent formulas of consistent r.e. theories

- [HP98]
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

/-- For a consistent r.e. extension `T` of `𝗥₀` there are a `𝚷ᴬ₁` and a `𝚺ᴬ₁` formula `ξ(x)` such
that `T` stays consistent when, for every numeral `k`, one of `ξ(k)` and `∼ξ(k)` is added to it, in
any combination.
- [HP98]
- [Lin97]
-/
theorem exists_independent_formula {T : ArithmeticTheory} [T.RE] [𝗥₀ ⪯ T] [Consistent T]
    (Γ : Polarity) : ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 1 ξ ∧
      ∀ f : ℕ → Bool, Consistent (T ∪ Set.range fun k : ℕ ↦ bif f k then ξ/[k] else ∼ξ/[k]) := by
  obtain ⟨ξ, hξ, -, h⟩ := exists_monoconsistent_union_range (p := fun _ ↦ False) (Y := T.theory)
    (.const False) ((Theory.monoconsistent_theory_iff.mpr ‹_›).union_of_le inferInstance) Γ
  exact ⟨ξ, hξ, fun f ↦ (h f <| by simp).consistent ⟨⊤, by simp [Theory.theory]⟩⟩

/-- For an r.e. set `X` of sentences monoconsistent with `𝗥₀` there are a `𝚷ᴬ₁` and a `𝚺ᴬ₁` formula
`ξ(x)` such that every propositional combination of the sentences `ξ(k)` that belongs to `X` is a
tautology.
- [Lin97] -/
theorem exists_valid_of_interpret_mem {X : Set ArithmeticSentence} [Theory.RE X]
    (hX : Theory.Monoconsistent 𝗥₀ X) (Γ : Polarity) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 1 ξ ∧
      ∀ φ : Propositional.Formula ℕ, φ.interpret (fun k : ℕ ↦ (ξ/[k] : ArithmeticSentence)) ∈ X →
        Semantics.Valid (Propositional.Tarski.Valuation ℕ) φ := by
  have : Theory.RE (∅ : ArithmeticTheory) := .ofFinite Set.finite_empty
  obtain ⟨ξ, hξ, -, h⟩ := exists_monoconsistent_union_range (T := ∅) (p := fun _ ↦ False)
    (.const False) (by simpa using hX) Γ
  use ξ, hξ
  intro φ hφ v
  classical
  by_contra hv
  apply Theory.monoconsistent_iff_unprovable_neg.mp (h (fun k ↦ decide (v k)) (by simp)) _ hφ
  apply ((Propositional.Formula.provable_interpret_or_provable_neg (v := v) _ φ).resolve_left
    fun h ↦ hv h.left).right
  intro k
  by_cases hk : v k
  · exact .inl ⟨hk, by_axm <| Set.mem_union_right _ ⟨k, by simp [hk]⟩⟩
  · exact .inr ⟨hk, by_axm <| Set.mem_union_right _ ⟨k, by simp [hk]⟩⟩

end FFL.FirstOrder.Arithmetic
