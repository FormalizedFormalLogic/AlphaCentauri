module

public import AlphaCentauri.Interpretability.CodedComprehensionCut
public import AlphaCentauri.Interpretability.RobinsonQ
public import AlphaCentauri.Interpretability.Shortening

/-! # Interpretation of $\mathsf{I}\Delta_0$ in $\mathsf{Q}$ -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open CodedComprehension

namespace ISigma0

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ ∪ codedComprehension :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻) inferInstance

noncomputable abbrev interpretationOfCodedComprehension : 𝗣𝗔⁻ ∪ codedComprehension ⊳ 𝗜𝚺₀ :=
  restrictInterpretation (cutClosureFormula smallDef.val) <| by
    intro V _ h
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := (Semantics.ModelsSet.union_iff.mp h).1
    have : V↓[ℒₒᵣ] ⊧* codedComprehension := (Semantics.ModelsSet.union_iff.mp h).2
    let I := closedCutOfInductive {x : V | Small x} ⟨small_zero, fun _ ↦ Small.succ⟩
    use I.carrier, inferInstance, I.endExtension.emb
    and_intros
    · intro x
      rw [ClosedCut.range_endExtension_emb]
      exact Set.ext_iff.mp (setOf_cutClosureFormula smallDef.val) x
    · exact models_ISigma0_of_small fun _ hx ↦ closedCutOfInductive_subset _ hx

lemma PeanoMinus_union_codedComprehension_weakerThan : 𝗣𝗔⁻ ∪ codedComprehension ⪯ 𝗜𝚺₀ := by
  apply Entailment.WeakerThan.ofAxm!
  rintro σ (hσ | hσ)
  · exact Entailment.WeakerThan.pbl (𝓢 := 𝗣𝗔⁻) (Entailment.by_axm hσ)
  · exact provable_of_mem_codedComprehension hσ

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

/-- $\mathsf{I}\Delta_0$ is interpretable in $\mathsf{Q}$.
- [HP98, Theorem V.5.7] -/
noncomputable abbrev interpretationInQ : 𝗤 ⊳ 𝗜𝚺₀ :=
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
