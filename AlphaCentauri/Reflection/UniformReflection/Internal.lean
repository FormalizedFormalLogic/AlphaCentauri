module

public import AlphaCentauri.Reflection.Definability.UniformReflectionCode
public import AlphaCentauri.Bootstrapping.Proof.UniversalClosure
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.ProvabilityFormula
public import Foundation.FirstOrder.Incompleteness.Consistency

/-!
# Internal uniform $\Pi_1$ reflection from consistency
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FFL.Entailment Arithmetic

variable {U : ArithmeticTheory} [U.Δ₁] [𝗜𝚺₁ ⪯ U]
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section model

variable {e e' w k θ a z : V}

lemma boundedSatisfied_congr (hθ : IsSemiformula ℒₒᵣ k θ) (hθb : IsBounded θ)
    (h : ∀ i < k, e.[i] = e'.[i]) : BoundedSatisfied e θ ↔ BoundedSatisfied e' θ := by
  have hb : IsSemitermVec ℒₒᵣ k k (bvarVec 0 k) := IsSemitermVec.bvarVec (by simp)
  have hθ' : subst ℒₒᵣ (bvarVec 0 k) θ = θ :=
    subst_eq_self hθ hb fun i hi ↦ by rw [nth_bvarVec _ _ _ hi, zero_add]
  have hv : termValVec e k (bvarVec 0 k) = termValVec e' k (bvarVec 0 k) := by
    apply nth_ext' k (by simp [hb.isUTerm]) (by simp [hb.isUTerm])
    intro i hi
    simp [hb.isUTerm, hi, nth_bvarVec _ _ _ hi, h i hi]
  rw [← hθ', BoundedSatisfied.subst hb hθ hθb, BoundedSatisfied.subst hb hθ hθb, hv]

/-- If `U` is consistent and proves the instance of `^∀ θ` by the numerals listed in `w`, then
`θ` is satisfied whenever its free bound variables take the values the numerals denote. -/
lemma boundedSatisfied_of_provable_subst (hU : U.Consistent V) (hw : len w = k)
    (hδ : ∀ i < k, w.[i] = numeral (dec a).[i]) (hθ : (ℒₒᵣ).IsSemisentence k (^∀ θ))
    (hθb : IsBounded θ) (h : Provable U (subst ℒₒᵣ w (^∀ θ))) :
    BoundedSatisfied (z ∷ dec a) θ := by
  by_contra hn
  have hθ' : (ℒₒᵣ).IsSemisentence (k + 1) θ := Language.IsSemisentence.all_iff.mp hθ
  have hws : IsSemitermVec ℒₒᵣ k 0 w :=
    IsSemitermVec.iff.mpr ⟨hw, fun i hi ↦ by rw [hδ i hi]; simp⟩
  have hv : IsSemitermVec ℒₒᵣ (k + 1) 0 (numeral z ∷ w) := hws.adjoin (by simp)
  have hφ : IsSemiformula ℒₒᵣ 0 (subst ℒₒᵣ (numeral z ∷ w) θ) := hθ'.isSemiformula.subst hv
  have hφb : IsBounded (subst ℒₒᵣ (numeral z ∷ w) θ) := IsBounded.subst hv hθ'.isSemiformula hθb
  have hws' : termShiftVec ℒₒᵣ k w = w := by
    apply nth_ext' k (by simp [hws.isUTerm]) hw
    intro i hi
    simp [hws.isUTerm, hi, hδ i hi]
  have hφs : (ℒₒᵣ).IsSemisentence 0 (neg ℒₒᵣ (subst ℒₒᵣ (numeral z ∷ w) θ)) := by
    rw [Language.IsSemisentence.neg_iff]
    apply Language.IsSemisentence.of_shift_eq hφ
    rw [shift_substs hθ'.isSemiformula hv, hθ'.shift_eq, termShiftVec_cons (by simp) hws.isUTerm,
      hws', numeral_shift]
  have hb : BoundedSatisfied (dec 0) (neg ℒₒᵣ (subst ℒₒᵣ (numeral z ∷ w) θ)) := by
    rw [BoundedSatisfied.neg_iff hφb hφ.isUFormula, BoundedSatisfied.subst hv hθ'.isSemiformula hθb,
      termValVec_cons (by simp) hws.isUTerm]
    rwa [boundedSatisfied_congr hθ'.isSemiformula hθb]
    intro i hi
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp
    · have hi : i < k := by simpa using hi
      simp [hws.isUTerm, hi, hδ i hi]
  have h₁ := provable_of_boundedSatisfied (T := U) hφs (hφb.neg hφ.isUFormula) hb
  have h₂ : Provable U (neg ℒₒᵣ (subst ℒₒᵣ w (^∀ θ))) := by
    have hq : IsSemiformula ℒₒᵣ 1 (subst ℒₒᵣ (qVec ℒₒᵣ w) θ) := by
      simpa using hθ'.isSemiformula.subst hws.qVec
    rw [substs_all hθ'.isSemiformula.isUFormula, neg_all hq.isUFormula]
    apply Derivable.toProvable
    apply Derivable.exs hq.neg (t := numeral z) (by simp)
    rw [substs1, substs_neg hq (m := 0) (by simp), ← substs1,
      substs1_subst_qVec hws hθ'.isSemiformula (by simp)]
    exact h₁.toDerivable
  have hy : IsFormula ℒₒᵣ (subst ℒₒᵣ w (^∀ θ)) := hθ.isSemiformula.subst hws
  let φ : Formula V ℒₒᵣ := ⟨subst ℒₒᵣ w (^∀ θ), hy⟩
  have h₃ : U.internalize V ⊢ φ := tprovable_iff_provable.mpr h
  have h₄ : U.internalize V ⊢ ∼φ := tprovable_iff_provable.mpr (by simpa [φ] using h₂)
  have h₅ : U.internalize V ⊢ ⊥ := by cl_prover [h₃, h₄]
  apply hU
  simpa [Sentence.quote_def] using tprovable_iff_provable.mp h₅

end model

/-- In a model of `𝗜𝚺₁`, every internal axiom of uniform $\Pi_1$ reflection for `U` is internally
provable from `U` together with the consistency statement of `U`. -/
axiom provable_union_con_of_mem_uniformReflectionOn_Pi1 {U : ArithmeticTheory} [U.Δ₁] [𝗜𝚺₁ ⪯ U]
    {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {p : V}
    (hp : p ∈ Theory.Δ₁Class (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] U)) : Provable (U ∪ U.Con) p

end FFL.FirstOrder.Arithmetic.Bootstrapping
