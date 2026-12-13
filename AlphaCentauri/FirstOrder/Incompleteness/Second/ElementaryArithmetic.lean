module

public import AlphaCentauri.FirstOrder.Incompleteness.Second.CutProvability
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Incompleteness
public import Foundation.FirstOrder.Incompleteness.Reflection.Local
/-! # The second incompleteness theorem over `𝗘𝗔 ∪ 𝗕𝚺₁` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.Entailment

/-- `y` is the code of the formula `x` with the numeral of `x` substituted. -/
private noncomputable def diagonalGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y x. ∃ n, !Bootstrapping.Arithmetic.numeralGraph n x ∧ !(Bootstrapping.substs1Graph ℒₒᵣ) y n x”

open EA.Bootstrapping EA.Bootstrapping.Arithmetic in
private lemma evalb_diagonalGraph {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (y x : V) :
    diagonalGraph.val.Evalb ![y, x] ↔ y = substs1 ℒₒᵣ (numeral x) x := by
  simp [diagonalGraph]

private lemma exists_sigmaOneMatrix_diagonalGraph_unique :
    ∃ m : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (I : ClosedCut M)
      (w₁ w₂ y₁ y₂ x : M), w₁ ∈ (ClosedCut.log^[m] I).carrier →
      w₂ ∈ (ClosedCut.log^[m] I).carrier → y₁ ∈ (ClosedCut.log^[m] I).carrier →
      y₂ ∈ (ClosedCut.log^[m] I).carrier → x ∈ (ClosedCut.log^[m] I).carrier →
      (sigmaOneMatrix diagonalGraph).val.Evalb ![w₁, y₁, x] →
      (sigmaOneMatrix diagonalGraph).val.Evalb ![w₂, y₂, x] → y₁ = y₂ := by
  set S := sigmaOneMatrix diagonalGraph
  -- The variables are `w₁, w₂, y₁, y₂, x`.
  set H : ℬ[<, ℒₒᵣ].Semisentence 5 :=
    ⟨“w₁ w₂ y₁ y₂ x. !S.val w₁ y₁ x ∧ !S.val w₂ y₂ x ∧ y₁ ≠ y₂”, by
      simp only [Bounding.Closure.and_iff, Bounding.Closure.neg_iff, S.bounded.rew, true_and]
      exact .rel _ _⟩
  obtain ⟨m, hm⟩ := exists_not_evalb_of_models_ElementaryArithmetic_union_BSigma1 H <| by
    intro V _ hV x hx
    have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 := (Semantics.ModelsSet.union_iff.mp hV).1
    have : S.val.Evalb ![x 0, x 2, x 4] ∧ S.val.Evalb ![x 1, x 3, x 4] ∧ x 2 ≠ x 3 := by
      simpa [H] using hx
    obtain ⟨h₁, h₂, hne⟩ := this
    apply hne
    rw [(evalb_diagonalGraph _ _).mp <|
        (evalb_iff_exists_sigmaOneMatrix _ ![x 2, x 4]).mpr ⟨x 0, by simpa using h₁⟩,
      (evalb_diagonalGraph _ _).mp <|
        (evalb_iff_exists_sigmaOneMatrix _ ![x 3, x 4]).mpr ⟨x 1, by simpa using h₂⟩]
  use m
  intro M _ _ I w₁ w₂ y₁ y₂ x hw₁ hw₂ hy₁ hy₂ hx h₁ h₂
  by_contra hne
  apply hm M I ![w₁, w₂, y₁, y₂, x]
  · intro i
    match i with
    | 0 => exact hw₁
    | 1 => exact hw₂
    | 2 => exact hy₁
    | 3 => exact hy₂
    | 4 => exact hx
  · have : S.val.Evalb ![w₁, y₁, x] ∧ S.val.Evalb ![w₂, y₂, x] ∧ y₁ ≠ y₂ := ⟨h₁, h₂, hne⟩
    simpa [H] using this

section

variable (U : ArithmeticTheory) [U.Δ₁]

/-- The formula `∃ b w, J(b) ∧ J(w) ∧ S(w, b, x) ∧ ¬B(b)`, where `S` is the bounded matrix of
`b = x(⌜x⌝)` and `B` is provability in `U` along the cut defined by `J`. -/
private noncomputable def diagonalFormula (J : ArithmeticSemisentence 1) :
    ArithmeticSemisentence 1 :=
  “x. ∃ b, ∃ w, !J b ∧ !J w ∧ !(sigmaOneMatrix diagonalGraph).val w b x ∧
    ¬!(cutProvability U J) b”

/-- The sentence `D(⌜D⌝)` for the formula `D` of `diagonalFormula`. -/
private noncomputable def diagonalSentence (J : ArithmeticSemisentence 1) : ArithmeticSentence :=
  Rew.subst ![(↑(⌜diagonalFormula U J⌝ : ℕ) : ArithmeticSemiterm Empty 0)] ▹ diagonalFormula U J

variable {U}

private lemma exists_models_diagonalSentence_iff :
    ∃ m : ℕ, ∀ (J : ArithmeticSemisentence 1) (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
      (I : ClosedCut M), {x : M | M ⊧/![x] J} = I.carrier →
      I.carrier ⊆ (ClosedCut.log^[m] (ClosedCut.univ M)).carrier →
      (M↓[ℒₒᵣ] ⊧ diagonalSentence U J ↔
        ¬(cutProvability U J).Evalb ![((⌜diagonalSentence U J⌝ : ℕ) : M)]) := by
  obtain ⟨m, hm⟩ := exists_sigmaOneMatrix_diagonalGraph_unique
  use m
  intro J M _ _ I hI hIm
  set D := diagonalFormula U J
  set G := diagonalSentence U J
  set S := sigmaOneMatrix diagonalGraph
  have : ℕ↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁ := Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨w, hw⟩ := (evalb_iff_exists_sigmaOneMatrix (V := ℕ) diagonalGraph
    ![(⌜G⌝ : ℕ), (⌜D⌝ : ℕ)]).mp <| (evalb_diagonalGraph _ _).mpr <| by
      have e := natCast_quote_subst_numeral (V := ℕ) D (⌜D⌝ : ℕ)
      have hG : (⌜G⌝ : ℕ) = ⌜Rew.subst ![(↑(⌜D⌝ : ℕ) : ArithmeticSemiterm Empty 0)] ▹ D⌝ := rfl
      rw [hG]
      generalize (⌜Rew.subst ![(↑(⌜D⌝ : ℕ) : ArithmeticSemiterm Empty 0)] ▹ D⌝ : ℕ) = a at e ⊢
      generalize (⌜D⌝ : ℕ) = d at e ⊢
      simpa using e
  have hwM : S.val.Evalb ![(w : M), ((⌜G⌝ : ℕ) : M), ((⌜D⌝ : ℕ) : M)] := by
    convert evalb_natCast_of_evalb (M := M) _ hw using 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => match i with | 0 => rfl | 1 => rfl
  have hJ (x : M) : J.Evalb ![x] ↔ x ∈ I.carrier := Set.ext_iff.mp hI x
  have eG : M↓[ℒₒᵣ] ⊧ G ↔ ∃ b w, J.Evalb ![b] ∧ J.Evalb ![w] ∧
      S.val.Evalb ![w, b, ((⌜D⌝ : ℕ) : M)] ∧ ¬(cutProvability U J).Evalb ![b] := by
    have e : (Semiterm.val (L := ℒₒᵣ) ![] Empty.elim ∘
        ![(↑(⌜D⌝ : ℕ) : ArithmeticSemiterm Empty 0)]) = ![((⌜D⌝ : ℕ) : M)] := by
      generalize (⌜D⌝ : ℕ) = d
      funext i
      simp [numeral_eq_natCast]
    have hG : G = Rew.subst ![(↑(⌜D⌝ : ℕ) : ArithmeticSemiterm Empty 0)] ▹ D := rfl
    rw [hG, models_iff, Semiformula.eval_substs, e]
    generalize (⌜D⌝ : ℕ) = d
    simp [D, diagonalFormula, S]
  rw [eG]
  constructor
  · rintro ⟨b, w', hb, hw', hS, hn⟩
    have : b = ((⌜G⌝ : ℕ) : M) := hm M (ClosedCut.univ M) w' w b _ _ (hIm ((hJ w').mp hw'))
      (ClosedCut.natCast_mem _ w) (hIm ((hJ b).mp hb)) (ClosedCut.natCast_mem _ _)
      (ClosedCut.natCast_mem _ _) hS hwM
    rwa [← this]
  · intro hn
    use ((⌜G⌝ : ℕ) : M), (w : M), (hJ _).mpr (ClosedCut.natCast_mem I _),
      (hJ _).mpr (ClosedCut.natCast_mem I _), hwM, hn

variable [∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔], EA.LocallyDelta0Axioms U V]

/-- `𝗘𝗔 ∪ 𝗕𝚺₁` does not prove the consistency of a theory `U` containing `𝗜𝚺₀`. -/
theorem ElementaryArithmetic_union_BSigma1.unprovable_consistent [𝗜𝚺₀ ⪯ U] :
    𝗘𝗔 ∪ 𝗕𝚺₁ ⊬ U.consistent.val := by
  intro h
  obtain ⟨m₁, h₁⟩ := exists_provabilityMatrix_cutProvability (U := U)
  obtain ⟨m₂, h₂⟩ := exists_provabilityMatrix_modusPonens (U := U)
  obtain ⟨m₃, h₃⟩ := exists_models_diagonalSentence_iff (U := U)
  obtain ⟨m₄, h₄⟩ := exists_forall_not_provabilityMatrix_falsum h
  set n := m₁ + m₂ + m₃
  -- The cut `J` is `log^[n] J'`, where `J' = log^[n] J''` and `J'' = log^[m₄] M`.
  set J := logFormula^[n] (logFormula^[n] (logFormula^[m₄] ⊤))
  have hJ : IsClosedCutFormula J :=
    ((IsClosedCutFormula.verum.logFormula_iterate m₄).logFormula_iterate n).logFormula_iterate n
  have hcut (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : {x : M | M ⊧/![x] J} =
      (ClosedCut.log^[n] (ClosedCut.log^[n] (ClosedCut.log^[m₄] (ClosedCut.univ M)))).carrier :=
    setOf_logFormula_iterate n <| setOf_logFormula_iterate n <| setOf_logFormula_iterate m₄ <| by
      ext x
      simp [ClosedCut.univ]
  set G := diagonalSentence U J
  set σ : ArithmeticSentence := (cutProvability U J)/[⌜G⌝]
  have hdiag (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
      M↓[ℒₒᵣ] ⊧ G ↔ ¬(cutProvability U J).Evalb ![((⌜G⌝ : ℕ) : M)] := by
    apply h₃ J M _ (hcut M)
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact ClosedCut.log_iterate_subset _ (by omega)
  have hσ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
      M↓[ℒₒᵣ] ⊧ σ ↔ (cutProvability U J).Evalb ![((⌜G⌝ : ℕ) : M)] := by
    simp [σ, models_iff, Semiformula.eval_substs, Arithmetic.gödelNumber'_eq_coe_encode,
      Sentence.quote_eq_encode_nat, numeral_eq_natCast, -Sentence.coe_quote]
  -- `U` proves `G 🡒 σ 🡒 ⊥`, so its proof has a standard witness `c`.
  have hU : U ⊢ G 🡒 σ 🡒 ⊥ := WeakerThan.pbl <| Arithmetic.complete.{0} 𝗜𝚺₀ _ <| by
    intro M _ _
    have : M↓[ℒₒᵣ] ⊧ G → M↓[ℒₒᵣ] ⊧ σ → False := by
      intro hG hB
      exact (hdiag M).mp hG ((hσ M).mp hB)
    simpa [models_iff] using this
  obtain ⟨c, hc⟩ := exists_provabilityMatrix_of_provable hU
  -- Every model of `𝗜𝚺₀` satisfies `G`.
  have hG (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : M↓[ℒₒᵣ] ⊧ G := by
    set J'' := ClosedCut.log^[m₄] (ClosedCut.univ M)
    set J' := ClosedCut.log^[n] J''
    rw [hdiag M]
    intro hB
    obtain ⟨v, hvJ, hv⟩ := (evalb_cutProvability J _).mp hB
    have hvI : v ∈ (ClosedCut.log^[n] J').carrier := (Set.ext_iff.mp (hcut M) v).mp hvJ
    obtain ⟨y₁, hy₁, hy₁'⟩ :=
      h₁ J hJ G M J' v (ClosedCut.log_iterate_subset J' (by omega) hvI) hv
    obtain ⟨y₂, hy₂, hy₂'⟩ := h₂ M J' G (σ 🡒 ⊥) c v (ClosedCut.natCast_mem _ _)
      (ClosedCut.log_iterate_subset J' (by omega) hvI) (hc M) hv
    obtain ⟨y₃, hy₃, hy₃'⟩ := h₂ M J'' σ ⊥ y₂ y₁
      (ClosedCut.log_iterate_subset J'' (by omega) hy₂)
      (ClosedCut.log_iterate_subset J'' (by omega) hy₁) hy₂' hy₁'
    exact h₄ M (ClosedCut.univ M) y₃ hy₃ hy₃'
  -- Then `U` proves `G`, which is false in `ℕ`.
  obtain ⟨v, hv⟩ := exists_provabilityMatrix_of_provable
    (WeakerThan.pbl (𝓢 := 𝗜𝚺₀) (Arithmetic.complete.{0} 𝗜𝚺₀ G hG) : U ⊢ G)
  apply (hdiag ℕ).mp (hG ℕ)
  apply (evalb_cutProvability J _).mpr
  use v
  constructor
  · apply (Set.ext_iff.mp (hcut ℕ) v).mpr
    simpa using ClosedCut.natCast_mem (M := ℕ) _ v
  · simpa using hv ℕ

variable (U) in
/-- A theory between `𝗜𝚺₀` and `𝗘𝗔 ∪ 𝗕𝚺₁` does not prove its own consistency. -/
theorem ElementaryArithmetic_union_BSigma1.consistent_unprovable_of_weakerThan [𝗜𝚺₀ ⪯ U]
    [U ⪯ 𝗘𝗔 ∪ 𝗕𝚺₁] : U ⊬ U.consistent.val := by
  intro h
  exact ElementaryArithmetic_union_BSigma1.unprovable_consistent (WeakerThan.pbl h)

/-- Local reflection for a class containing `⊥` strictly strengthens a theory between `𝗜𝚺₀` and
`𝗘𝗔 ∪ 𝗕𝚺₁`. -/
theorem ElementaryArithmetic_union_BSigma1.strictlyWeakerThan_union_localReflectionOn
    [𝗜𝚺₀ ⪯ U] [U ⪯ 𝗘𝗔 ∪ 𝗕𝚺₁] {C : ArithmeticSentence → Prop} (hC : C ⊥) :
    U ⪱ U ∪ 𝗥𝗳𝗻[C] U :=
  StrictlyWeakerThan.of_unprovable_provable (φ := U.consistent)
    (consistent_unprovable_of_weakerThan U) (U.standardProvability.con_of_localReflection hC)

end

private instance : 𝗜𝚺₀ ⪯ 𝗘𝗔 ∪ 𝗕𝚺₁ :=
  WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance (WeakerThan.ofSubset Set.subset_union_left)

theorem not_provable_con_ISigma0_ISigma0 : 𝗜𝚺₀ ⊬ 𝗜𝚺₀.consistent.val :=
  ElementaryArithmetic_union_BSigma1.consistent_unprovable_of_weakerThan 𝗜𝚺₀

theorem ISigma0_strictlyWeakerThan_ISigma0_union_localReflectionOn {C : ArithmeticSentence → Prop}
    (hC : C ⊥) : 𝗜𝚺₀ ⪱ 𝗜𝚺₀ ∪ 𝗥𝗳𝗻[C] 𝗜𝚺₀ :=
  ElementaryArithmetic_union_BSigma1.strictlyWeakerThan_union_localReflectionOn hC

end FFL.FirstOrder.Arithmetic
