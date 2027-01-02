module

public import AlphaCentauri.FirstOrder.Arithmetic.CodedComprehension.Cut
public import AlphaCentauri.FirstOrder.Arithmetic.Q.InterpretationOfPeanoMinus
public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.Shortening
/-! # Interpretation of `𝗜𝚫₀` in `𝗤` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open CodedComprehension

namespace ISigma0

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ ∪ codedComprehension :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻) inferInstance

/-- In every model of `𝗣𝗔⁻ ∪ codedComprehension`, the formula `cutClosureFormula smallDef.val`
defines the image of an end extension of a model of `𝗜𝚫₀`. -/
lemma exists_endExtension_of_codedComprehension (V : Type) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ ∪ codedComprehension] : ∃ (S : Type) (_ : ORingStructure S) (e : S ⊆ₑ V),
      (∀ x, V ⊧/![x] (cutClosureFormula smallDef.val) ↔ x ∈ Set.range e) ∧ S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔⁻ ∪ codedComprehension) inferInstance
  have : V↓[ℒₒᵣ] ⊧* codedComprehension :=
    models_of_subtheory (U := 𝗣𝗔⁻ ∪ codedComprehension) inferInstance
  let I := closedCutOfInductive {x : V | Small x} ⟨small_zero, fun _ ↦ Small.succ⟩
  use I.carrier, inferInstance, I.endExtension
  and_intros
  · intro x
    rw [ClosedCut.range_endExtension_emb]
    exact Set.ext_iff.mp (setOf_cutClosureFormula smallDef.val) x
  · exact models_ISigma0_of_small fun _ hx ↦ closedCutOfInductive_subset _ hx

noncomputable abbrev interpretationOfCodedComprehension : 𝗣𝗔⁻ ∪ codedComprehension ⊳! 𝗜𝚺₀ :=
  restrictInterpretation (cutClosureFormula smallDef.val) <| by
    intro V _ _
    obtain ⟨S, _, e, he, hS⟩ := exists_endExtension_of_codedComprehension V
    exact ⟨S, inferInstance, e.emb, he, hS⟩

lemma exists_finite_weakerThan_codedComprehension :
    ∃ F ⊆ 𝗜𝚺₀, F.Finite ∧ codedComprehension ⪯ F := by
  choose F hF hfin hσ using fun σ (h : σ ∈ codedComprehension) ↦
    Entailment.Compact.finite_provable (provable_of_mem_codedComprehension h)
  use ⋃ σ, ⋃ h, F σ h
  and_intros
  · exact Set.iUnion₂_subset hF
  · exact codedComprehension_finite.biUnion' fun σ h ↦ by simpa using hfin σ h
  · apply Entailment.WeakerThan.ofAxm!
    intro σ h
    exact Entailment.Axiomatized.weakening (Set.subset_iUnion₂ σ h) (hσ σ h)

/-- In every model of `𝗣𝗔⁻`, some formula defines the image of an end extension of a model of
`𝗜𝚫₀`. -/
lemma exists_endExtension_definition_of_PeanoMinus :
    ∃ D : ArithmeticSemisentence 1, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻],
      ∃ (S : Type) (_ : ORingStructure S) (e : S ⊆ₑ V),
        (∀ x, V ⊧/![x] D ↔ x ∈ Set.range e) ∧ S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := by
  obtain ⟨F, hF, hfin, hc⟩ := exists_finite_weakerThan_codedComprehension
  have : 𝗣𝗔⁻ ∪ codedComprehension ⪯ 𝗣𝗔⁻ ∪ F := Theory.weakerThan_union_right hc _
  obtain ⟨D, hD⟩ := exists_endExtension_definition_of_finite hF hfin
  apply exists_endExtension_definition_trans hD (D₂ := cutClosureFormula smallDef.val)
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ ∪ codedComprehension :=
    models_of_subtheory (U := 𝗣𝗔⁻ ∪ F) inferInstance
  exact exists_endExtension_of_codedComprehension V

/-- `𝗜𝚫₀` is interpretable in `𝗤`.
- [HP98, Theorem V.5.7] -/
noncomputable abbrev interpretationInQ : 𝗤 ⊳! 𝗜𝚺₀ :=
  have h := exists_finite_weakerThan_codedComprehension
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ ∪ h.choose :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻) inferInstance
  have : 𝗣𝗔⁻ ∪ codedComprehension ⪯ 𝗣𝗔⁻ ∪ h.choose :=
    Theory.weakerThan_union_right h.choose_spec.2.2 _
  interpretationOfCodedComprehension.comp <|
    (DirectInterpretation.ofWeakerThan _ _).comp <|
      (interpretationOfFinite h.choose_spec.1 h.choose_spec.2.1).comp PeanoMinus.interpretationInQ

end ISigma0

end FFL.FirstOrder.Arithmetic
