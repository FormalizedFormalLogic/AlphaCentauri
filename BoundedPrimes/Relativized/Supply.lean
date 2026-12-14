import BoundedPrimes.Relativized.Lists
import BoundedPrimes.Relativized.Averaging

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section AdditiveCounting

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X n : V} {d C : ℕ}

theorem local_bounds (X : V) (C d : ℕ) : LocalBounds X C d :=
  fun _ _ _ _ S F => ⟨S.miss_bound F,S.list_bound F⟩

theorem curve_inputs (X : V) (C d : ℕ) : CurveInputs X C d :=
  (local_bounds X C d).curves

theorem additive_counting (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V)*log X) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r :=
  section_six_from_bounds C d hc large length (local_bounds _ _ _) (local_bounds _ _ _)

end AdditiveCounting

section UniformCounting

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N k K j i t y z D W X : V} {A : V → V → Prop} {r : V → V → V}

theorem suffix_counting (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V)*log X) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A →
        ∃ r, Estimates A n N D ((log X)^d) r ∧ SuffixOnly n N r := by
  obtain ⟨N,D,hn,le,pos,cap,mk⟩ := additive_counting C d hc large length
  refine ⟨N,D,hn,le,pos,cap,?_⟩
  intro A dA
  obtain ⟨_,tree⟩ := mk A dA
  exact tree.canonical hn

lemma packed_predicate (dA : Relativized.level.DefinableRel A) (N : V) :
    Relativized.level.DefinablePred (fun z => A (z/N) (z%N)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

theorem uniform_counting (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n+k ≤ (C : V)*log X) :
    ∃ N K D, Exponential n N ∧ Exponential k K ∧ N*K ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → V → Prop, Relativized.level.DefinableRel A →
        ∃ u, FamilyTree A n N K D ((log X)^d) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨M,D,hm,le,pos,cap,mk⟩ := suffix_counting C d hc large length
  obtain ⟨N,⟨_,hn⟩,_⟩ := power_initial_segment hm le_self_add
  obtain ⟨K,⟨_,hk⟩,_⟩ := power_initial_segment hm le_add_self
  have eq := hm.uniq (hn.add_mul hk)
  subst M
  refine ⟨N,K,D,hn,hk,le,pos,cap,?_⟩
  intro A dA
  obtain ⟨r,h,e⟩ := mk (fun z => A (z/N) (z%N)) (packed_predicate dA N)
  exact ⟨_,slice_tree (A := A) hn hk h e⟩

end UniformCounting

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
