module

public meta import AlphaCentauri.Zoo.Attribute
public import AlphaCentauri.FirstOrder.Incompleteness.Second.CutProvability
public import AlphaCentauri.FirstOrder.Incompleteness.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Incompleteness
public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.InterpretationInQ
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

open Theory.ElementaryPresented

variable (U : ArithmeticTheory) [U.ElementaryPresented]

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

section EndExtension

variable {S M : Type} [ORingStructure S] [ORingStructure M] (e : S ⊆ₑ M)

private lemma EndExtension.emb_natCast' [S↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (n : ℕ) :
    e (n : S) = (n : M) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih]

private lemma EndExtension.evalb_iff {k : ℕ} (θ : ℬ[<, ℒₒᵣ].Semisentence k) (x : Fin k → S) :
    θ.val.Evalb (fun i ↦ e (x i)) ↔ θ.val.Evalb x := by
  simpa [Empty.eq_elim, Function.comp_def] using
    (Bounding.bounded_absolute e.emb θ.bounded x Empty.elim).symm

end EndExtension

private lemma exists_models_diagonalSentence_iff :
    ∃ m : ℕ, ∀ (J : ArithmeticSemisentence 1) (M : Type) [ORingStructure M]
      [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (S : Type) [ORingStructure S] [S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (e : S ⊆ₑ M)
      (I : ClosedCut S), (∀ x : M, J.Evalb ![x] ↔ ∃ s ∈ I.carrier, e s = x) →
      I.carrier ⊆ (ClosedCut.log^[m] (ClosedCut.univ S)).carrier →
      (M↓[ℒₒᵣ] ⊧ diagonalSentence U J ↔ ¬∃ v ∈ I.carrier,
        (provabilityMatrix U).val.Evalb ![v, ((⌜diagonalSentence U J⌝ : ℕ) : S)]) := by
  obtain ⟨m, hm⟩ := exists_sigmaOneMatrix_diagonalGraph_unique
  use m
  intro J M _ _ S _ _ e I hJ hIm
  set D := diagonalFormula U J
  set G := diagonalSentence U J
  set Sm := sigmaOneMatrix diagonalGraph
  set φ₀ := provabilityMatrix U
  have : ℕ↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁ := Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨w, hw⟩ := (evalb_iff_exists_sigmaOneMatrix (V := ℕ) diagonalGraph
    ![(⌜G⌝ : ℕ), (⌜D⌝ : ℕ)]).mp <| (evalb_diagonalGraph _ _).mpr <| by
      have e := natCast_quote_subst_numeral (V := ℕ) D (⌜D⌝ : ℕ)
      have hG : (⌜G⌝ : ℕ) = ⌜Rew.subst ![(↑(⌜D⌝ : ℕ) : ArithmeticSemiterm Empty 0)] ▹ D⌝ := rfl
      rw [hG]
      generalize (⌜Rew.subst ![(↑(⌜D⌝ : ℕ) : ArithmeticSemiterm Empty 0)] ▹ D⌝ : ℕ) = a at e ⊢
      generalize (⌜D⌝ : ℕ) = d at e ⊢
      simpa using e
  have hwS : Sm.val.Evalb ![(w : S), ((⌜G⌝ : ℕ) : S), ((⌜D⌝ : ℕ) : S)] := by
    convert evalb_natCast_of_evalb (M := S) _ hw using 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => match i with | 0 => rfl | 1 => rfl
  have hSm (a b : S) : Sm.val.Evalb ![e a, e b, ((⌜D⌝ : ℕ) : M)] ↔
      Sm.val.Evalb ![a, b, ((⌜D⌝ : ℕ) : S)] := by
    rw [← EndExtension.emb_natCast' e, ← EndExtension.evalb_iff e]
    apply iff_of_eq
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => match i with | 0 => rfl | 1 => rfl
  have hφ₀ (a b : S) : φ₀.val.Evalb ![e a, e b] ↔ φ₀.val.Evalb ![a, b] := by
    rw [← EndExtension.evalb_iff e]
    apply iff_of_eq
    congr 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => match i with | 0 => rfl
  -- `B(e b)` in `M` says that some `v` in `I` satisfies `φ₀(v, b)` in `S`.
  have hB (b : S) : (cutProvability U J).Evalb ![e b] ↔ ∃ v ∈ I.carrier, φ₀.val.Evalb ![v, b] := by
    rw [evalb_cutProvability]
    constructor
    · rintro ⟨v, hv, hvb⟩
      obtain ⟨v, hvI, rfl⟩ := (hJ v).mp hv
      exact ⟨v, hvI, (hφ₀ v b).mp hvb⟩
    · rintro ⟨v, hvI, hvb⟩
      exact ⟨e v, (hJ _).mpr ⟨v, hvI, rfl⟩, (hφ₀ v b).mpr hvb⟩
  have eG : M↓[ℒₒᵣ] ⊧ G ↔ ∃ b w, J.Evalb ![b] ∧ J.Evalb ![w] ∧
      Sm.val.Evalb ![w, b, ((⌜D⌝ : ℕ) : M)] ∧ ¬(cutProvability U J).Evalb ![b] := by
    have e : (Semiterm.val (L := ℒₒᵣ) ![] Empty.elim ∘
        ![(↑(⌜D⌝ : ℕ) : ArithmeticSemiterm Empty 0)]) = ![((⌜D⌝ : ℕ) : M)] := by
      generalize (⌜D⌝ : ℕ) = d
      funext i
      simp [numeral_eq_natCast]
    have hG : G = Rew.subst ![(↑(⌜D⌝ : ℕ) : ArithmeticSemiterm Empty 0)] ▹ D := rfl
    rw [hG, models_iff, Semiformula.eval_substs, e]
    generalize (⌜D⌝ : ℕ) = d
    simp [D, diagonalFormula, Sm]
  rw [eG]
  constructor
  · rintro ⟨b, w', hb, hw', hS, hn⟩
    obtain ⟨b, hbI, rfl⟩ := (hJ b).mp hb
    obtain ⟨w', hwI, rfl⟩ := (hJ w').mp hw'
    have : b = ((⌜G⌝ : ℕ) : S) := hm S (ClosedCut.univ S) w' w b _ _ (hIm hwI)
      (ClosedCut.natCast_mem _ w) (hIm hbI) (ClosedCut.natCast_mem _ _)
      (ClosedCut.natCast_mem _ _) ((hSm w' b).mp hS) hwS
    rw [hB, this] at hn
    exact hn
  · intro hn
    use e ((⌜G⌝ : ℕ) : S), e (w : S), (hJ _).mpr ⟨_, ClosedCut.natCast_mem I _, rfl⟩,
      (hJ _).mpr ⟨_, ClosedCut.natCast_mem I _, rfl⟩, (hSm _ _).mpr hwS
    rwa [hB]

open DirectTranslation in
/-- `𝗘𝗔 ∪ 𝗕𝚺₁` does not prove the consistency of a theory `U` containing `𝗣𝗔⁻`, if in every model
of `U` the formula `δ` defines the image of an end extension of a model of `𝗜𝚺₀`. -/
theorem ElementaryArithmetic_union_BSigma1.unprovable_consistent_of_endExtension [𝗣𝗔⁻ ⪯ U]
    (δ : ArithmeticSemisentence 1)
    (hδ : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* U], ∃ (S : Type) (_ : ORingStructure S)
      (e : S ⊆ₑ M), (∀ x, M ⊧/![x] δ ↔ x ∈ Set.range e) ∧ S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀) :
    𝗘𝗔 ∪ 𝗕𝚺₁ ⊬ U.consistent.val := by
  intro h
  have : 𝗘𝗤 ℒₒᵣ ⪯ U := WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  have hδ' (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* U] : ∃ (S : Type) (_ : ORingStructure S)
      (ι : S ↪ₛ[ℒₒᵣ] M), (∀ x, M ⊧/![x] δ ↔ x ∈ Set.range ι) ∧ S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := by
    obtain ⟨S, _, e, he, hS⟩ := hδ M
    exact ⟨S, inferInstance, e.emb, he, hS⟩
  obtain ⟨m₁, h₁⟩ := exists_provabilityMatrix_of_provable_cut (U := U)
  obtain ⟨m₂, h₂⟩ := exists_provabilityMatrix_modusPonens (U := U)
  obtain ⟨m₃, h₃⟩ := exists_models_diagonalSentence_iff (U := U)
  obtain ⟨m₄, h₄⟩ := exists_forall_not_provabilityMatrix_falsum h
  set n := m₁ + m₂ + m₃
  -- In a model `S` of `𝗜𝚺₀`, the cut `K` is `log^[n] K'`, where `K' = log^[n] K''` and
  -- `K'' = log^[m₄] S`; the formula `J` defines its image in a model of `U`.
  set J₀ := logFormula^[n] (logFormula^[n] (logFormula^[m₄] ⊤))
  set K : (S : Type) → [ORingStructure S] → [S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] → ClosedCut S := fun S _ _ ↦
    ClosedCut.log^[n] (ClosedCut.log^[n] (ClosedCut.log^[m₄] (ClosedCut.univ S)))
  have hK (S : Type) [ORingStructure S] [S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
      {x : S | S ⊧/![x] J₀} = (K S).carrier :=
    setOf_logFormula_iterate n <| setOf_logFormula_iterate n <| setOf_logFormula_iterate m₄ <| by
      ext x
      simp [ClosedCut.univ]
  set ne := provable_restrict_nonempty δ hδ'
  set cl := @provable_restrict_closed U 𝗜𝚺₀ _ δ hδ'
  set J : ArithmeticSemisentence 1 := δ ⋏ (restrict ⟨δ⟩ ne cl).translate J₀
  have hJ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* U] (S : Type) [ORingStructure S]
      [S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (e : S ⊆ₑ M) (he : ∀ x, M ⊧/![x] δ ↔ x ∈ Set.range e) (x : M) :
      J.Evalb ![x] ↔ ∃ s ∈ (K S).carrier, e s = x := by
    apply (evalb_and_restrict_translate_iff ⟨δ⟩ ne cl e.emb he J₀ x).trans
    simp [← hK S]
  have hKsub (S : Type) [ORingStructure S] [S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (k : ℕ) (hk : k ≤ n + n + m₄) :
      (K S).carrier ⊆ (ClosedCut.log^[k] (ClosedCut.univ S)).carrier := by
    simp only [K]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact ClosedCut.log_iterate_subset _ hk
  set G := diagonalSentence U J
  set σ : ArithmeticSentence := (cutProvability U J)/[⌜G⌝]
  -- The meaning of `G` and `σ` in a model of `U` is carried by a model of `𝗜𝚺₀`.
  have hsem (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* U] : ∃ (S : Type) (_ : ORingStructure S)
      (_ : S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀), (M↓[ℒₒᵣ] ⊧ G ↔ ¬∃ v ∈ (K S).carrier,
        (provabilityMatrix U).val.Evalb ![v, ((⌜G⌝ : ℕ) : S)]) ∧
      (M↓[ℒₒᵣ] ⊧ σ → ∃ v ∈ (K S).carrier,
        (provabilityMatrix U).val.Evalb ![v, ((⌜G⌝ : ℕ) : S)]) := by
    have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* U)
    obtain ⟨S, _, e, he, hS⟩ := hδ M
    use S, inferInstance, hS
    constructor
    · exact h₃ J M S e (K S) (hJ M S e he) (hKsub S m₃ (by omega))
    · intro hσ
      have : (cutProvability U J).Evalb ![e ((⌜G⌝ : ℕ) : S)] := by
        rw [EndExtension.emb_natCast' e]
        simpa [σ, models_iff, Semiformula.eval_substs, Arithmetic.gödelNumber'_eq_coe_encode,
          Sentence.quote_eq_encode_nat, numeral_eq_natCast, -Sentence.coe_quote] using hσ
      obtain ⟨v, hv, hvG⟩ := (evalb_cutProvability J _).mp this
      obtain ⟨v, hvK, rfl⟩ := (hJ M S e he v).mp hv
      use v, hvK
      rw [← EndExtension.evalb_iff e]
      convert hvG using 2
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => match i with | 0 => rfl
  -- `U` proves `G 🡒 σ 🡒 ⊥`, so its proof has a standard witness `c`.
  have hU : U ⊢ G 🡒 σ 🡒 ⊥ := Arithmetic.complete.{0} U _ <| by
    intro M _ _
    obtain ⟨S, _, _, hG, hσ⟩ := hsem M
    have : M↓[ℒₒᵣ] ⊧ G → M↓[ℒₒᵣ] ⊧ σ → False := by
      intro hG' hσ'
      exact hG.mp hG' (hσ hσ')
    simpa [models_iff] using this
  obtain ⟨c, hc⟩ := exists_provabilityMatrix_of_provable hU
  -- The premises of provability along `J` are theorems of `U`.
  have hJn (k : ℕ) : U ⊢ Rew.subst ![(↑k : ArithmeticSemiterm Empty 0)] ▹ J :=
    Arithmetic.complete.{0} U _ <| by
      intro M _ _
      have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* U)
      obtain ⟨S, _, e, he, hS⟩ := hδ M
      have := (hJ M S e he (k : M)).mpr
        ⟨k, ClosedCut.natCast_mem _ k, EndExtension.emb_natCast' e k⟩
      simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
        numeral_eq_natCast] using this
  have hJs : U ⊢ ∀¹ (J 🡒 Rew.subst ![‘#0 + 1’] ▹ J) := Arithmetic.complete.{0} U _ <| by
    intro M _ _
    have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* U)
    obtain ⟨S, _, e, he, hS⟩ := hδ M
    simp only [models_iff, Semiformula.eval_all, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, Semiformula.eval_substs]
    intro x hx
    obtain ⟨s, hs, rfl⟩ := (hJ M S e he x).mp (by simpa [Matrix.constant_eq_singleton] using hx)
    have := (hJ M S e he (e (s + 1))).mpr ⟨s + 1, (K S).succ_mem hs, rfl⟩
    simpa [Matrix.constant_eq_singleton] using this
  have hσJ : U ⊢ ∀¹ (J 🡒 Rew.subst ![#0, ↑(⌜G⌝ : ℕ)] ▹ (provabilityMatrix U).val 🡒
      Rew.subst ![] ▹ σ) := Arithmetic.complete.{0} U _ <| by
    intro M _ _
    have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* U)
    simp only [models_iff, Semiformula.eval_all, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, Semiformula.eval_substs]
    intro x h₁ h₂
    simp only [σ, cutProvability, Semiformula.eval_substs, Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
    use x
    constructor
    · simpa [Matrix.constant_eq_singleton] using h₁
    · simpa [Matrix.fun_eq_vec_two, Arithmetic.gödelNumber'_eq_coe_encode,
        Sentence.quote_eq_encode_nat, numeral_eq_natCast, -Sentence.coe_quote] using h₂
  -- In every model of `𝗜𝚺₀`, no `v` in `K` satisfies `φ₀(v, ⌜G⌝)`.
  have hG (S : Type) [ORingStructure S] [S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
      ¬∃ v ∈ (K S).carrier, (provabilityMatrix U).val.Evalb ![v, ((⌜G⌝ : ℕ) : S)] := by
    set K'' := ClosedCut.log^[m₄] (ClosedCut.univ S)
    set K' := ClosedCut.log^[n] K''
    rintro ⟨v, hvK, hv⟩
    obtain ⟨y₁, hy₁, hy₁'⟩ := h₁ J G σ (hJn 0) (hJn 1) hJs hσJ S K' v
      (ClosedCut.log_iterate_subset K' (by omega) hvK) hv
    obtain ⟨y₂, hy₂, hy₂'⟩ := h₂ S K' G (σ 🡒 ⊥) c v (ClosedCut.natCast_mem _ _)
      (ClosedCut.log_iterate_subset K' (by omega) hvK) (hc S) hv
    obtain ⟨y₃, hy₃, hy₃'⟩ := h₂ S K'' σ ⊥ y₂ y₁
      (ClosedCut.log_iterate_subset K'' (by omega) hy₂)
      (ClosedCut.log_iterate_subset K'' (by omega) hy₁) hy₂' hy₁'
    exact h₄ S (ClosedCut.univ S) y₃ hy₃ hy₃'
  -- Then `U` proves `G`, and with a standard witness of this proof, `U` proves `⊥`.
  have hUG : U ⊢ G := Arithmetic.complete.{0} U _ <| by
    intro M _ _
    obtain ⟨S, _, _, hG', -⟩ := hsem M
    exact hG'.mpr (hG S)
  obtain ⟨v, hv⟩ := exists_provabilityMatrix_of_provable hUG
  have hbot : U ⊢ ⊥ := Arithmetic.complete.{0} U _ <| by
    intro M _ _
    obtain ⟨S, _, _, -, -⟩ := hsem M
    exact (hG S ⟨v, ClosedCut.natCast_mem _ v, hv S⟩).elim
  obtain ⟨w, hw⟩ := exists_provabilityMatrix_of_provable hbot
  exact h₄ ℕ (ClosedCut.univ ℕ) w (by simpa using ClosedCut.natCast_mem (M := ℕ) _ w)
    (by simpa using hw ℕ)

/-- `𝗘𝗔 ∪ 𝗕𝚺₁` does not prove the consistency of a theory `U` containing `𝗜𝚺₀`. -/
theorem ElementaryArithmetic_union_BSigma1.unprovable_consistent [𝗜𝚺₀ ⪯ U] :
    𝗘𝗔 ∪ 𝗕𝚺₁ ⊬ U.consistent.val :=
  unprovable_consistent_of_endExtension ⊤ <| by
    intro M _ _
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* U)
    use M, inferInstance, EndExtension.refl _ M
    constructor
    · intro x
      simp
    · infer_instance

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

private instance : 𝗘𝗔 ⪯ 𝗘𝗔 ∪ 𝗕𝚺₁ := WeakerThan.ofSubset Set.subset_union_left

open Theory.ElementaryPresented in
theorem not_provable_con_ISigma0_ISigma0 : 𝗜𝚺₀ ⊬ 𝗜𝚺₀.consistent.val := by
  intro h
  exact ElementaryArithmetic_union_BSigma1.unprovable_consistent <|
    Coherent.provable_consistent (WeakerThan.pbl h)

theorem ISigma0_strictlyWeakerThan_ISigma0_union_localReflectionOn {C : ArithmeticSentence → Prop}
    (hC : C ⊥) : 𝗜𝚺₀ ⪱ 𝗜𝚺₀ ∪ 𝗥𝗳𝗻[C] 𝗜𝚺₀ :=
  StrictlyWeakerThan.of_unprovable_provable (φ := 𝗜𝚺₀.consistent) not_provable_con_ISigma0_ISigma0
    (𝗜𝚺₀.standardProvability.con_of_localReflection hC)

@[zoo]
instance : 𝗜𝚺₀ ⪱ 𝗜𝚺₀ ∪ 𝗜𝚺₀.Con :=
  StrictlyWeakerThan.of_unprovable_provable (φ := 𝗜𝚺₀.consistent)
    not_provable_con_ISigma0_ISigma0 (by_axm (Set.mem_union_right _ rfl))

open Theory.ElementaryPresented in
theorem ElementaryArithmetic_union_BSigma1.unprovable_consistent_PeanoMinus :
    𝗘𝗔 ∪ 𝗕𝚺₁ ⊬ 𝗣𝗔⁻.consistent.val := by
  intro h
  obtain ⟨δ, hδ⟩ := ISigma0.exists_endExtension_definition_of_PeanoMinus
  exact unprovable_consistent_of_endExtension δ hδ (Coherent.provable_consistent h)

theorem not_provable_con_PeanoMinus_ElementaryArithmetic : 𝗘𝗔 ⊬ 𝗣𝗔⁻.consistent.val := by
  intro h
  exact ElementaryArithmetic_union_BSigma1.unprovable_consistent_PeanoMinus <|
    (WeakerThan.ofSubset Set.subset_union_left).pbl h

theorem not_provable_con_PeanoMinus_ISigma0_union_Omega1 : 𝗜𝚺₀ ∪ 𝝮₁ ⊬ 𝗣𝗔⁻.consistent.val := by
  intro h
  exact not_provable_con_PeanoMinus_ElementaryArithmetic <| (inferInstance : 𝗜𝚺₀ ∪ 𝝮₁ ⪯ 𝗘𝗔).pbl h

end FFL.FirstOrder.Arithmetic
