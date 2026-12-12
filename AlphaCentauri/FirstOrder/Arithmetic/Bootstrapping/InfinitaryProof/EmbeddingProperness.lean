module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.EmbeddingCorrectness

/-!
# Properness of the immediate subproofs of embeddings
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

open OrdinalNotation StepDownArgument InternalMeasures
open Arithmetic (numeral numeral_semiterm)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PreProof

open EmbeddingData

variable {a b c d d' e i k m n p q r s t w x y A D M X : V}

/-! ## Derivations of membership in `N` -/

lemma argument_add_one_lt_qqFunc {k f v : V} (hi : i < len v) :
    argument i (^func k f v) + 1 < ^func k f v := by
  have : argument i (^func k f v) = v.[i] := by simp [argument, qqFunc]
  rw [this]
  exact lt_of_le_of_lt (lt_iff_succ_le.mp (nth_lt_self hi)) (terms_lt_qqFunc k f v)

lemma argument_add_one_lt (hs : t = sumOfArguments t ∨ t = productOfArguments t) (hi : i < 2) :
    argument i t + 1 < t := by
  rcases hs with h | h <;> rw [h] <;>
    exact argument_add_one_lt_qqFunc (by simpa [one_add_one_eq_two] using hi)

lemma termValue_le_of_ne (he : ∀ i < len e, ∃ a ≤ M, e.[i] = numeral a) (ht : IsUTerm ℒₒᵣ t)
    (htl : t ≤ len e) (hM : 1 ≤ M) (hs : t ≠ sumOfArguments t) (hp : t ≠ productOfArguments t) :
    termValue e t ≤ M := by
  rcases ht.case with ⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hf, hv, rfl⟩
  · simp [termValue]
  · have hx : x < len e := lt_of_lt_of_le (lt_of_le_of_lt (le_pair_right 1 x) (lt_add_one _)) htl
    obtain ⟨a, ha, hea⟩ := he x hx
    simpa [termValue, hea, hx, termVal_numeral] using ha
  · rcases Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := IsUTermVec.empty_iff.mp hv
      rw [termValue, termFvSubst_func hf (by simp), termFvSubstVec_nil, ← Arithmetic.coe_zero_eq,
        termVal_zero]
      exact zero_le
    · obtain rfl := IsUTermVec.empty_iff.mp hv
      rw [termValue, termFvSubst_func hf (by simp), termFvSubstVec_nil, ← Arithmetic.coe_one_eq,
        termVal_one]
      exact hM
    · obtain ⟨a, b, -, -, rfl⟩ := IsUTermVec.two_iff.mp hv
      have e : (^func 2 ⌜(Language.Add.add : (ℒₒᵣ).Func 2)⌝ ?[a, b] : V) = a ^+ b := rfl
      rw [e] at hs
      exact absurd (by simp [sumOfArguments]) hs
    · obtain ⟨a, b, -, -, rfl⟩ := IsUTermVec.two_iff.mp hv
      have e : (^func 2 ⌜(Language.Mul.mul : (ℒₒᵣ).Func 2)⌝ ?[a, b] : V) = a ^* b := rfl
      rw [e] at hp
      exact absurd (by simp [productOfArguments]) hp

lemma isProper_natMemCuts (ha : IsProper a) (hb : IsProper b)
    (hαa : ordinalTag a = finiteOrdinal (2 * argument 0 (π₁ x) + 2))
    (hαb : ordinalTag b = finiteOrdinal (2 * argument 1 (π₁ x) + 2))
    (hs : π₁ x = sumOfArguments (π₁ x) ∨ π₁ x = productOfArguments (π₁ x))
    (haM : natNotMem M ∈ endSequent a) (hbM : natNotMem M ∈ endSequent b) (hM : 2 * π₁ x + 2 ≤ M)
    (hw : w = argumentValue x 0 + argumentValue x 1 ∨ w = argumentValue x 0 * argumentValue x 1) :
    IsProper (natMemCuts x a b w) ∧ natNotMem M ∈ endSequent (natMemCuts x a b w) := by
  have hlt {i : V} (hi : i < 2) : 2 * argument i (π₁ x) + 2 < 2 * π₁ x := by
    have := mul_lt_mul_of_pos_left (argument_add_one_lt hs hi) (two_pos : (0 : V) < 2)
    rwa [mul_add, mul_one] at this
  have h₀ := hlt (i := 0) two_pos
  have h₁ := hlt (i := 1) one_lt_two
  have hbase {q n : V} (hq : natNotMem M ∈ endSequent q) (hn : n < 2 * π₁ x) :
      n ≤ natBound (endSequent q) :=
    le_trans (le_trans hn.le le_self_add) (le_trans hM (le_natBound hq))
  obtain ⟨hpa, hta⟩ := isProper_inflate ha hαa (Or.inr ⟨rfl, h₀⟩)
    (fun _ ↦ hbase haM h₀)
  obtain ⟨hpb, htb⟩ := isProper_inflate hb hαb (Or.inr ⟨rfl, lt_trans h₁ (lt_add_one _)⟩)
    (fun _ ↦ hbase hbM h₁)
  have hax : IsProper (axiomLeaf (finiteOrdinal (2 * π₁ x))
      (insert (natNotMem (argumentValue x 0)) (insert (natNotMem (argumentValue x 1))
        {natMem w}))) := by
    rw [isProper_axiomLeaf]
    use by simp
    use by
      right; right
      use argumentValue x 0, lt_trans (lt_natNotMem _) (lt_of_mem (by simp)),
        argumentValue x 1, lt_trans (lt_natNotMem _) (lt_of_mem (by simp)), by simp, by simp
      rcases hw with rfl | rfl <;> simp
    use nf_omegaMulAdd _ _
    exact one_lt_omegaMulAdd (Or.inr (lt_of_le_of_lt (le_trans one_le_two le_add_self) h₀))
  constructor
  · simp only [natMemCuts, isProper_cut]
    exact ⟨isCutFormula_natMem _ _,
      by rw [ordinalTag_cut, ordinalTag_axiomLeaf, omegaMulAdd_add_one, htb],
      ⟨isCutFormula_natMem _ _, by rw [ordinalTag_axiomLeaf, hta], hax, hpa⟩, hpb⟩
  · rw [natMemCuts, endSequent_cut]
    exact mem_cup_iff.mpr (Or.inr (mem_bitRemove_iff.mpr ⟨by simp, by simpa using hbM⟩))

lemma two_mul_add_five_le_exsIntro {t : V} (ht : 0 < t) (s p d : V) :
    2 * t + 5 ≤ exsIntro s p t d := by
  have h : t < π₂ (sndIdx (exsIntro s p t d)) := by
    simpa [exsIntro, sndIdx] using lt_of_lt_of_le (lt_pair_left_of_pos ht d) (le_pair_right p _)
  calc 2 * t + 5 = 2 * (t + 1) + 3 := by grind
    _ ≤ 2 * π₂ (sndIdx (exsIntro s p t d)) + 3 := by gcongr; exact lt_iff_succ_le.mp h
    _ ≤ exsIntro s p t d := two_mul_add_three_le (by rw [tag_exsIntro]; norm_num)

lemma isProper_natMemDerivation (he : ∀ i < len e, ∃ a ≤ M, e.[i] = numeral a)
    (ht : IsUTerm ℒₒᵣ t) (htl : t ≤ len e) (htM : 2 * t + 2 ≤ M) :
    IsProper (natMemDerivation e M t) ∧ natNotMem M ∈ endSequent (natMemDerivation e M t) := by
  have hev : IsUTermVec ℒₒᵣ (len e) e :=
    (isSemitermVec_of_eq_numeral fun i hi ↦ (he i hi).imp fun _ h ↦ h.2).isUTerm
  induction t using ISigma1.sigma1_order_induction
  · definability
  case ind t ih =>
  have ht0 : t ≠ 0 := by
    rcases ht.case with ⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, -, -, rfl⟩ <;> simp [qqBvar, qqFvar, qqFunc]
  have hcuts {w : V} (hs : t = sumOfArguments t ∨ t = productOfArguments t)
      (hw : w = argumentValue ⟪t, e, M⟫ 0 + argumentValue ⟪t, e, M⟫ 1 ∨
        w = argumentValue ⟪t, e, M⟫ 0 * argumentValue ⟪t, e, M⟫ 1) :
      IsProper (natMemCuts ⟪t, e, M⟫ (natMemDerivation e M (argument 0 t))
          (natMemDerivation e M (argument 1 t)) w) ∧
        natNotMem M ∈ endSequent (natMemCuts ⟪t, e, M⟫ (natMemDerivation e M (argument 0 t))
          (natMemDerivation e M (argument 1 t)) w) := by
    have hargs : IsUTerm ℒₒᵣ (argument 0 t) ∧ IsUTerm ℒₒᵣ (argument 1 t) := by
      rcases hs with h | h
      · rw [h, sumOfArguments] at ht
        simpa [Arithmetic.qqAdd] using ht
      · rw [h, productOfArguments] at ht
        simpa [Arithmetic.qqMul] using ht
    have IH (i : V) (hu : IsUTerm ℒₒᵣ (argument i t)) :=
      ih (argument i t) (argument_lt ht0 i) hu (le_trans (argument_lt ht0 i).le htl)
        (le_trans (by gcongr; exact (argument_lt ht0 i).le) htM)
    obtain ⟨h₀p, h₀M⟩ := IH 0 hargs.1
    obtain ⟨h₁p, h₁M⟩ := IH 1 hargs.2
    exact isProper_natMemCuts h₀p h₁p
      (by simpa using ordinalTag_natMemDerivation (e := e) (M := M) hargs.1)
      (by simpa using ordinalTag_natMemDerivation (e := e) (M := M) hargs.2) (by simpa using hs)
      h₀M h₁M (by simpa using htM) hw
  rw [natMemDerivation_eq (argument_lt ht0 0) (argument_lt ht0 1), natMemDerivationStep]
  simp only [pi₁_pair]
  split_ifs with hs hp
  · exact hcuts (Or.inl hs) (Or.inl rfl)
  · exact hcuts (Or.inr hp) (Or.inr rfl)
  · have hv := termValue_le_of_ne he ht htl (le_trans (le_trans one_le_two le_add_self) htM) hs hp
    simp only [natMemLeaf, isProper_axiomLeaf, endSequent_axiomLeaf, pi₁_pair, pi₂_pair]
    constructor
    · use by simp
      use Or.inr (Or.inl ⟨termValue e t, le_trans hv (le_natBound (by simp)), by simp⟩)
      use nf_omegaMulAdd _ _
      exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two (by simp)))
    · simp

lemma isProper_natSucc (hp : IsProper p) (hα : Lt (oadd 0 1 0) (ordinalTag p))
    (hM : natNotMem M ∈ endSequent p) :
    IsProper (natSucc w p) ∧ ordinalTag (natSucc w p) = addTerm (ordinalTag p) 0 1 ∧
      natNotMem M ∈ endSequent (natSucc w p) := by
  have hax : IsProper (axiomLeaf (ordinalTag p) (insert (natNotMem w) {natMem (w + 1)})) := by
    rw [isProper_axiomLeaf]
    use by simp
    use by
      right; right
      use w, lt_trans (lt_natNotMem _) (lt_of_mem (by simp)), w,
        lt_trans (lt_natNotMem _) (lt_of_mem (by simp)), by simp, by simp
      simp
    exact ⟨hp.nf_ordinalTag, hα⟩
  and_intros
  · simp only [natSucc, isProper_cut]
    exact ⟨isCutFormula_natMem _ _, by rw [ordinalTag_axiomLeaf], hax, hp⟩
  · simp [natSucc, ordinalTag_cut]
  · rw [natSucc, endSequent_cut]
    exact mem_cup_iff.mpr (Or.inr (mem_bitRemove_iff.mpr ⟨by simp, hM⟩))

/-! ## The bounded `ω`-rule -/

/-- If the end-sequent of the embedding of `d = allIntro s p d'` with bounded principal formula
`∀ x < u, q` is not an axiom, some instance of the principal formula below the value of `u` is
false. -/
lemma exists_lt_not_boundedTrue_allInstance
    (h : IsEmbeddingCondition (allIntro s p d') M e X c) (hp : ^∀ p ∈ s)
    (hb : IsBounded (^∀ p)) (hA : ¬IsAxiom (embeddingEndSequent (allIntro s p d') M e X)) :
    ∃ x < termValue e (universalBoundTerm ⟪allIntro s p d', M, e, X, c⟫),
      ¬BoundedTrue (allInstance (universalFormula ⟪allIntro s p d', M, e, X, c⟫) x) := by
  have hev := h.isSemitermVec
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.all.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
  have hU := universalFormula_allIntro h hp
  have hmem : universalFormula ⟪allIntro s p d', M, e, X, c⟫ ∈
      embeddingEndSequent (allIntro s p d') M e X := by
    have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
      (d := allIntro s p d') (p := ^∀ p) (by simpa using hp)
    rwa [embeddedFormula, fvSubst_all hpf.isUFormula,
      nf_all (hpf.fvSubst (hev.weaken (zero_le (a := 1)))).isUFormula,
      hide_of_ne_exs h.2.2.2.2.2 (by simp [qqAll, qqExs]), ← hU] at this
  have hps : IsSemiformula ℒₒᵣ 0 (^∀ p) := by simpa using hpf
  have hUb : IsBounded (universalFormula ⟪allIntro s p d', M, e, X, c⟫) := by
    simpa [universalFormula, closedFormula] using
      (IsBounded.fvSubst hev hps.isUFormula hb).nf (hps.fvSubst hev).isUFormula
  have hF : ¬BoundedTrue (universalFormula ⟪allIntro s p d', M, e, X, c⟫) := by
    intro hT
    exact hA (Or.inl ⟨_, hmem, hUb, hT⟩)
  obtain ⟨u, q, ⟨t, htu, rfl⟩, hqb, rfl⟩ := IsBounded.of_all hb
  obtain ⟨hlt, hqf⟩ := IsSemiformula.or.mp hpf
  have ht0 : IsSemiterm ℒₒᵣ 0 t :=
    IsSemiterm.of_termBShift htu (by simpa [Arithmetic.qqNLT] using hlt)
  have hτ0 : IsSemiterm ℒₒᵣ 0 (termFvSubst ℒₒᵣ e t) := ht0.termFvSubst hev
  have hQf : IsSemiformula ℒₒᵣ 1 (fvSubst ℒₒᵣ e q) := hqf.fvSubst (hev.weaken (zero_le (a := 1)))
  have hQb : IsBounded (fvSubst ℒₒᵣ e q) := IsBounded.fvSubst hev hqf.isUFormula hqb
  have hY : fvSubst ℒₒᵣ e (Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ t) ^⋎ q) =
      Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ (termFvSubst ℒₒᵣ e t)) ^⋎ fvSubst ℒₒᵣ e q := by
    rw [fvSubst_or hlt.isUFormula hqf.isUFormula, termBShift_zero ht0, termBShift_zero hτ0]
    simp only [Arithmetic.qqNLT]
    rw [fvSubst_nrel (by simp) (by simp [ht0.isUTerm])]
    rw [show (2 : V) = 0 + 1 + 1 by norm_num, termFvSubstVec_cons (by simp) (by simp [ht0.isUTerm]),
      termFvSubstVec_cons ht0.isUTerm (by simp), termFvSubstVec_nil, termFvSubst_bvar]
  set τ := termFvSubst ℒₒᵣ e t
  set Q := fvSubst ℒₒᵣ e q
  set Z := Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ τ) ^⋎ Q
  have hτu : IsUTerm ℒₒᵣ (termBShift ℒₒᵣ τ) := hτ0.isUTerm.termBShift
  have hNb : IsBounded (Arithmetic.qqNLT (^#0 : V) (termBShift ℒₒᵣ τ)) := by simp [Arithmetic.qqNLT]
  have hNu : IsUFormula ℒₒᵣ (Arithmetic.qqNLT (^#0 : V) (termBShift ℒₒᵣ τ)) := by
    simp [Arithmetic.qqNLT, hτu]
  have hZf : IsSemiformula ℒₒᵣ 1 Z := hY ▸ hpf.fvSubst (hev.weaken (zero_le (a := 1)))
  have hZb : IsBounded Z := by simp [Z, hNb, hQb]
  have hball : fvSubst ℒₒᵣ e (^∀ (Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ t) ^⋎ q)) =
      qqBall (termBShift ℒₒᵣ τ) Q := by
    rw [fvSubst_all hpf.isUFormula, hY]
    rfl
  have hBb : IsBounded (qqBall (termBShift ℒₒᵣ τ) Q) :=
    hball ▸ IsBounded.fvSubst hev hps.isUFormula hb
  have hBu : IsUFormula ℒₒᵣ (qqBall (termBShift ℒₒᵣ τ) Q) := hball ▸ (hps.fvSubst hev).isUFormula
  have hUf :
      universalFormula ⟪allIntro s (Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ t) ^⋎ q) d', M, e, X, c⟫ =
      nf (qqBall (termBShift ℒₒᵣ τ) Q) := by
    rw [← hball]
    simp [universalFormula, closedFormula]
  have hT : universalBoundTerm
      ⟪allIntro s (Arithmetic.qqNLT ^#0 (termBShift ℒₒᵣ t) ^⋎ q) d', M, e, X, c⟫ = t := by
    simpa [universalBoundTerm, argument, Arithmetic.qqNLT, qqNRel, qqOr, sndIdx] using
      termBShift_zero ht0
  obtain ⟨x, hx, hxQ⟩ : ∃ x < termVal 0 τ, ¬BoundedSatisfied (x ∷ 0) Q := by
    by_contra hc
    apply hF
    rw [hUf, BoundedTrue, BoundedSatisfied.nf_iff hBu hBb,
      BoundedSatisfied.ball_iff hτ0.isUTerm hQb hQf.isUFormula]
    intro y hy
    by_contra hn
    exact hc ⟨y, hy, hn⟩
  use x
  rw [hT]
  use hx
  rw [hUf, show qqBall (termBShift ℒₒᵣ τ) Q = ^∀ Z from rfl, nf_all hZf.isUFormula, allInstance,
    show sndIdx (^∀ nf Z : V) = nf Z by simp [qqAll, sndIdx], substs1]
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral x] : V) := by simp [numeral_semiterm]
  have hnZ := hZf.nf
  have hnZb := hZb.nf hZf.isUFormula
  rw [BoundedTrue, BoundedSatisfied.nf_iff (hnZ.subst hw).isUFormula (IsBounded.subst hw hnZ hnZb),
    BoundedSatisfied.subst hw hnZ hnZb, termValVec_cons₁ (numeral_semiterm 0 x).isUTerm,
    termVal_numeral, BoundedSatisfied.nf_iff hZf.isUFormula hZb,
    BoundedSatisfied.or_iff hNb hNu hQb hQf.isUFormula, BoundedSatisfied.nlt_iff (by simp) hτu,
    termVal_termBShift hτ0.isUTerm, not_or, not_not]
  exact ⟨by simpa using hx, hxQ⟩


lemma isProper_boundedUniversalPremise
    (h : IsEmbeddingCondition (allIntro s p d') M e X c) (hp : ^∀ p ∈ s)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (free ℒₒᵣ p) (setShift ℒₒᵣ s)))
    (hb : IsBounded (^∀ p)) (hA : ¬IsAxiom (embeddingEndSequent (allIntro s p d') M e X)) :
    IsProper (boundedUniversalPremise ⟪allIntro s p d', M, e, X, c⟫) := by
  have hex := exists_lt_not_boundedTrue_allInstance h hp hb hA
  set D := ⟪allIntro s p d', M, e, X, c⟫ with hD
  have hev := h.isSemitermVec
  have hpf : IsSemiformula ℒₒᵣ 1 p := by
    simpa using IsSemiformula.all.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
  have hps : (ℒₒᵣ).IsSemisentence 1 (fvSubst ℒₒᵣ e p) :=
    h.isSemisentence_fvSubst hpf (le_of_lt (by simp))
  obtain ⟨u, q, ⟨t, htu, rfl⟩, hqb, hpq⟩ := IsBounded.of_all hb
  have hpb : IsBounded p := by simp [hpq, hqb, Arithmetic.qqNLT]
  have hU := universalFormula_allIntro h hp
  rw [← hD] at hU
  have hP : 𝚺ᴬ₁-Predicate fun x ↦ ¬BoundedTrue (allInstance (universalFormula D) x) := by
    definability
  obtain ⟨m, hm⟩ : ∃ m, m = universalCounterexample D := ⟨_, rfl⟩
  have hmlt : m < termValue e (universalBoundTerm D) := by
    simpa [hm, universalCounterexample, counterexample, D] using leastBelow_lt_of_exists hP hex
  have hmF : ¬BoundedTrue (allInstance (universalFormula D) m) := by
    simpa [hm, universalCounterexample, counterexample, D] using leastBelow_spec hP hex
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral m] : V) := by simp [numeral_semiterm]
  have hIe : allInstance (universalFormula D) m =
      nf (substs1 ℒₒᵣ (numeral m) (nf (fvSubst ℒₒᵣ e p))) := by
    simp [hU, allInstance, qqAll, sndIdx]
  have hIq : IsSequentFormula (allInstance (universalFormula D) m) := by
    simpa [hIe] using isSequentFormula_nf (hps.nf.substs1_numeral m)
  have hIu : IsUFormula ℒₒᵣ (allInstance (universalFormula D) m) := by
    simpa [hIe] using (hps.nf.substs1_numeral m).nf.isSemiformula.isUFormula
  have hIb : IsBounded (allInstance (universalFormula D) m) := by
    have hY := hps.isSemiformula.nf
    have hYb := (IsBounded.fvSubst hev hpf.isUFormula hpb).nf hps.isSemiformula.isUFormula
    rw [hIe, substs1]
    exact (IsBounded.subst hw hY hYb).nf (hY.subst hw).isUFormula
  have hC : complement (allInstance (universalFormula D) m) =
      neg ℒₒᵣ (allInstance (universalFormula D) m) := complement_of_isUFormula hIu
  have hL : premiseLevel D = premiseOrdinal (allIntro s p d') c := by simp [D, premiseLevel]
  have hlt : d' < allIntro s p d' := by simp
  have hd0 : 0 < allIntro s p d' := pos_of_gt hlt
  have hT : universalBoundTerm D = termBShift ℒₒᵣ t := by
    simp [D, universalBoundTerm, hpq, argument, Arithmetic.qqNLT, qqNRel, qqOr, sndIdx]
  have hTu : IsUTerm ℒₒᵣ (universalBoundTerm D) := by
    simpa [hT] using htu.isSemiterm.termBShift.isUTerm
  have hTp : universalBoundTerm D < p := by
    rw [hT]
    exact lt_trans (Arithmetic.lt_qqNLT_right _ _) (hpq ▸ lt_or_left _ _)
  have hTd : universalBoundTerm D < allIntro s p d' := lt_trans hTp (p_lt_allIntro s p d')
  have hT3 : 2 * universalBoundTerm D + 3 ≤ M :=
    calc 2 * universalBoundTerm D + 3 ≤ 2 * pre₂ (allIntro s p d') + 3 := by
          rw [pre₂_allIntro]; gcongr
      _ ≤ allIntro s p d' := two_mul_pre₂_add_three_le (by rw [tag_allIntro]; norm_num)
      _ ≤ M := h.2.2.1
  obtain ⟨hnP, hnM⟩ := isProper_natMemDerivation h.2.2.2.1 hTu
    (le_trans hTd.le h.2.2.2.2.1) (le_trans (by gcongr; norm_num) hT3)
  have hnα := ordinalTag_natMemDerivation (e := e) (M := M) hTu
  have hcnm : counterexampleNatMem D = cut 0 (natMem (termValue e (universalBoundTerm D)))
      (axiomLeaf (ordinalTag (natMemDerivation e M (universalBoundTerm D)))
        (insert (natNotMem (termValue e (universalBoundTerm D))) {natMem m}))
      (natMemDerivation e M (universalBoundTerm D)) := by
    simp [counterexampleNatMem, D, hm]
  have hcP : IsProper (counterexampleNatMem D) := by
    have hax : IsProper (axiomLeaf (ordinalTag (natMemDerivation e M (universalBoundTerm D)))
        (insert (natNotMem (termValue e (universalBoundTerm D))) {natMem m})) := by
      rw [isProper_axiomLeaf, hnα]
      use by simp
      use Or.inr (Or.inl ⟨m, le_trans hmlt.le (le_natBound (by simp)), by simp⟩)
      use nf_omegaMulAdd _ _
      exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two le_add_self))
    rw [hcnm, isProper_cut]
    exact ⟨isCutFormula_natMem _ _, by rw [ordinalTag_axiomLeaf], hax, hnP⟩
  have hcα : ordinalTag (counterexampleNatMem D) =
      omegaMulAdd 0 (2 * universalBoundTerm D + 2 + 1) := by
    rw [hcnm, ordinalTag_cut, ordinalTag_axiomLeaf, hnα, omegaMulAdd_add_one]
  have hcM : natNotMem M ∈ endSequent (counterexampleNatMem D) := by
    rw [hcnm, endSequent_cut]
    exact mem_cup_iff.mpr (Or.inr (mem_bitRemove_iff.mpr ⟨by simp, hnM⟩))
  obtain ⟨hRP, hRα⟩ := isProper_inflate_premiseOrdinal hcP hcα hd0
    (by rw [add_assoc, show (2 : V) + 1 = 3 by norm_num]; exact two_mul_add_three_lt_eight_mul hTd)
    (le_trans (by rw [add_assoc]; norm_num) (le_trans hT3 (le_natBound hcM))) c 1
  obtain ⟨hIP, hIα⟩ := isProper_inflate_embedding hlt (isProper_embedding.mpr
    (h.allIntro_instance hd' m))
  have hinst : inflate (premiseLevel D) (universalInstance D m) =
      inflate (premiseOrdinal (allIntro s p d') c)
        (embedding d' (max M m) (numeral m ∷ e) X c) := by
    simp [D, premiseLevel, universalInstance]
  have hax : IsProper (axiomLeaf (premiseOrdinal (allIntro s p d') c)
      {complement (allInstance (universalFormula D) m)}) := by
    rw [isProper_axiomLeaf]
    use isSequent_singleton.mpr hIq.complement
    use Or.inl ⟨_, by simp, hC ▸ hIb.neg hIu, by
      rwa [hC, BoundedTrue, BoundedSatisfied.neg_iff hIb hIu]⟩
    exact ⟨nf_premiseOrdinal _ _, one_lt_premiseOrdinal hd0 c⟩
  rw [boundedUniversalPremise, ← hm, hinst, hL, isProper_cut, isProper_cut]
  exact ⟨isCutFormula_natMem _ _, by rw [ordinalTag_cut, hIα, hRα],
    ⟨⟨hIq.complement, Or.inl ⟨0, le_rfl, isSigmaPrenex_zero_iff.mpr (hC ▸ hIb.neg hIu)⟩⟩,
      by rw [hIα, ordinalTag_axiomLeaf], hIP, hax⟩, hRP⟩

/-! ## The induction chain -/

section inductionChain

variable {B N P : V} {K : V → V}
  (hB : ∀ i, allInstance B i = K 0 ^⋏ ((neg ℒₒᵣ (K i) ^⋎ K (i + 1)) ^⋏ neg ℒₒᵣ (K s)))
  (hBa : ∃ B' < B, B = ^∀ B') (hP : IsProper P) (hα : Lt (oadd 0 1 0) (ordinalTag P))
  (hBs : (ℒₒᵣ).IsSentence B)
include hB hBa hP hα hBs

omit hP hα in
lemma isSentence_allInstance_inductionFormula (i : V) :
    (ℒₒᵣ).IsSentence (K 0 ^⋏ ((neg ℒₒᵣ (K i) ^⋎ K (i + 1)) ^⋏ neg ℒₒᵣ (K s))) := by
  obtain ⟨B', -, rfl⟩ := hBa
  rw [← hB]
  exact isSentence_allInstance hBs i

lemma isProper_inductionBase :
    IsProper (inductionBase B P) ∧ ordinalTag (inductionBase B P) = addTerm (ordinalTag P) 0 1 := by
  rw [inductionBase, isProper_cut, isProper_inversionAnd, isProper_inversionAll, isProper_axiomLeaf,
    ordinalTag_cut, ordinalTag_inversionAnd, ordinalTag_inversionAll, ordinalTag_axiomLeaf, hB]
  exact ⟨⟨isCutFormula_natMem _ _, rfl, ⟨by simp,
    isSentence_allInstance_inductionFormula hB hBa hBs 0,
    ⟨_, lt_K!_left _ _, _, lt_K!_right _ _, rfl⟩, hBs, hBa, hP⟩,
    by simp, Or.inr (Or.inl ⟨0, zero_le, by simp⟩), hP.nf_ordinalTag, hα⟩, rfl⟩

lemma isProper_inductionStep (hi : i ≤ N) :
    IsProper (inductionStep B P N i) ∧
      ordinalTag (inductionStep B P N i) = addTerm (ordinalTag P) 0 1 := by
  have h₁ : π₂ (sndIdx (allInstance B i)) = (neg ℒₒᵣ (K i) ^⋎ K (i + 1)) ^⋏ neg ℒₒᵣ (K s) := by
    simp [hB]
  have h₂ : π₁ (sndIdx (π₂ (sndIdx (allInstance B i)))) = neg ℒₒᵣ (K i) ^⋎ K (i + 1) := by
    simp [hB]
  have hI := isSentence_allInstance_inductionFormula hB hBa hBs i
  have hY := (Language.IsSemisentence.and_iff.mp hI).2
  rw [inductionStep, isProper_cut, isProper_inversionOr, isProper_inversionAnd,
    isProper_inversionAnd, isProper_inversionAll, isProper_axiomLeaf, ordinalTag_cut,
    ordinalTag_inversionOr, ordinalTag_inversionAnd, ordinalTag_inversionAnd,
    ordinalTag_inversionAll, ordinalTag_axiomLeaf, h₂, h₁, hB]
  exact ⟨⟨isCutFormula_natMem _ _, rfl, ⟨(Language.IsSemisentence.and_iff.mp hY).1,
    ⟨_, lt_or_left _ _, _, lt_or_right _ _, rfl⟩, by simp, hY,
    ⟨_, lt_K!_left _ _, _, lt_K!_right _ _, rfl⟩, by simp, hI,
    ⟨_, lt_K!_left _ _, _, lt_K!_right _ _, rfl⟩, hBs, hBa, hP⟩, by simp,
    Or.inr (Or.inl ⟨i, le_trans hi (le_natBound (by simp)), by simp⟩),
    hP.nf_ordinalTag, hα⟩, rfl⟩

lemma isProper_inductionNegation :
    IsProper (inductionNegation B P) ∧
      ordinalTag (inductionNegation B P) = addTerm (ordinalTag P) 0 1 := by
  have h₁ : π₂ (sndIdx (allInstance B 0)) = (neg ℒₒᵣ (K 0) ^⋎ K (0 + 1)) ^⋏ neg ℒₒᵣ (K s) := by
    simp [hB]
  have hI := isSentence_allInstance_inductionFormula hB hBa hBs 0
  rw [inductionNegation, isProper_cut, isProper_inversionAnd, isProper_inversionAnd,
    isProper_inversionAll, isProper_axiomLeaf, ordinalTag_cut, ordinalTag_inversionAnd,
    ordinalTag_inversionAnd, ordinalTag_inversionAll, ordinalTag_axiomLeaf, h₁, hB]
  exact ⟨⟨isCutFormula_natMem _ _, rfl, ⟨by simp, (Language.IsSemisentence.and_iff.mp hI).2,
    ⟨_, lt_K!_left _ _, _, lt_K!_right _ _, rfl⟩, by simp, hI,
    ⟨_, lt_K!_left _ _, _, lt_K!_right _ _, rfl⟩, hBs, hBa, hP⟩,
    by simp, Or.inr (Or.inl ⟨0, zero_le, by simp⟩), hP.nf_ordinalTag, hα⟩, rfl⟩

/-- The induction chain from a proper `P` with ordinal tag `ω * a` is proper with ordinal tag
`ω * a + (i + 2)` up to `N`.
- [Fre15, Lemma 2.8] -/
lemma isProper_inductionChain (hK : ∀ i, IsUFormula ℒₒᵣ (K i)) (hKc : ∀ i, IsCutFormula c (K i))
    (hPα : ordinalTag P = omegaMulAdd a 0) (i : V) (hi : i ≤ N) :
    IsProper (inductionChain ⟪c, B, P, N⟫ i) ∧
      ordinalTag (inductionChain ⟪c, B, P, N⟫ i) = omegaMulAdd a (i + 2) := by
  have hF := inductionFormula_eq_of_allInstance hB hK
  revert hi
  induction i using ISigma1.sigma1_succ_induction
  · clear hF hB hBa hP hα hBs hK hKc hPα
    definability
  case zero =>
    intro _
    obtain ⟨hbP, hbα⟩ := isProper_inductionBase hB hBa hP hα hBs
    rw [hPα, omegaMulAdd_add_one, zero_add] at hbα
    rw [inductionChain_zero, hPα, omegaMulAdd_zero_addTerm, zero_add]
    exact isProper_inflate hbP hbα (Or.inr ⟨rfl, one_lt_two⟩)
      (fun _ ↦ one_le_natBound _)
  case succ i ih =>
    intro hi
    obtain ⟨hcP, hcα⟩ := ih (le_trans le_self_add hi)
    obtain ⟨hsP, hsα⟩ := isProper_inductionStep hB hBa hP hα hBs (le_trans le_self_add hi)
    rw [hPα, omegaMulAdd_add_one, zero_add] at hsα
    obtain ⟨hiP, hiα⟩ := isProper_inflate (b := a) (j := i + 2) hsP hsα
      (Or.inr ⟨rfl, lt_of_lt_of_le one_lt_two le_add_self⟩) (fun _ ↦ one_le_natBound _)
    rw [inductionChain_succ]
    simp only [inductionLink, pi₁_pair, pi₂_pair, add_tsub_cancel_right, hF, hPα,
      omegaMulAdd_zero_addTerm, isProper_cut, ordinalTag_cut, show i + 1 + 1 = i + 2 by
        rw [add_assoc, one_add_one_eq_two]]
    exact ⟨⟨hKc i, by rw [hiα, hcα], hiP, hcP⟩, by
      rw [hiα, omegaMulAdd_add_one, add_right_comm]⟩

end inductionChain

/-! ## The existential rule hiding an induction axiom -/

/-- The immediate subproof of the embedded `d = exsIntro s p t d'` whose principal formula is
hidden by an induction entry without parameters left is proper.
- [Fre15, Lemma 2.8] -/
lemma isProper_inductionPremise
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hH : IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫)
    (hP : ¬IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) (hc₁ : 1 < c) :
    IsProper (inductionPremise ⟪exsIntro s p t d', M, e, X, c⟫) := by
  have hc : ¬c ≤ 1 := not_le.mpr hc₁
  obtain ⟨Q, hQ, ⟨k, hk, hQk⟩, -, hBQ⟩ := exists_inductionMatrix_eq h hp ht hH hP
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hB (i : V) : allInstance (inductionMatrix D) i =
      nf (substs1 ℒₒᵣ (numeral 0) Q) ^⋏ ((neg ℒₒᵣ (nf (substs1 ℒₒᵣ (numeral i) Q)) ^⋎
        nf (substs1 ℒₒᵣ (numeral (i + 1)) Q)) ^⋏
          neg ℒₒᵣ (nf (substs1 ℒₒᵣ (numeral (witnessValue D)) Q))) := by
    rw [hBQ]
    exact allInstance_allInstance_nf_neg_prenexInductionAxiom hQ _ i
  obtain ⟨B', hB'lt, hB'⟩ : ∃ B' < inductionMatrix D, inductionMatrix D = ^∀ B' := by
    rw [hBQ, allInstance_nf_neg_prenexInductionAxiom hQ]
    exact ⟨_, lt_forall _, rfl⟩
  have hBs : (ℒₒᵣ).IsSentence (inductionMatrix D) := by
    have hpf : IsSemiformula ℒₒᵣ 1 p := by
      simpa using IsSemiformula.exs.mp ((CutFreeDerivation.case h.1).1 _ (by simpa using hp))
    have hps := h.isSemisentence_fvSubst hpf (le_of_lt (by simp))
    rw [show inductionMatrix D = nf (fvSubst ℒₒᵣ e (substs1 ℒₒᵣ t p)) by
        simp [D, inductionMatrix, closedFormula],
      h.nf_fvSubst_substs1 hpf ht (le_of_lt (by simp)) (le_of_lt (by simp))]
    exact (hps.nf.substs1_numeral _).nf
  have hKs (i : V) : (ℒₒᵣ).IsSentence (nf (substs1 ℒₒᵣ (numeral i) Q)) := by
    have hAs := isSentence_allInstance (hB' ▸ hBs) i
    rw [← hB', hB] at hAs
    exact Language.IsSemisentence.neg_iff.mp (Language.IsSemisentence.or_iff.mp
      (Language.IsSemisentence.and_iff.mp (Language.IsSemisentence.and_iff.mp hAs).2).1).1
  have hK (i : V) := (hKs i).isSemiformula.isUFormula
  have hKc (i : V) : IsCutFormula c (nf (substs1 ℒₒᵣ (numeral i) Q)) := by
    have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral i] : V) := by simp [numeral_semiterm]
    exact ⟨Or.inl ⟨hKs i, nf_nf (hQ.subst hw).isUFormula⟩, Or.inl ⟨k, hk,
      IsSigmaPrenex.nf (hQ.subst hw).isUFormula (IsSigmaPrenex.subst hw hQ hQk)⟩⟩
  have hBa : ∃ B' < inductionMatrix D, inductionMatrix D = ^∀ B' := ⟨B', hB'lt, hB'⟩
  have hEP : existentialPremise D = embedding d' M e X c := by
    simp [D, existentialPremise, embedWith]
  have hPP : IsProper (existentialPremise D) := by
    rw [hEP, isProper_embedding]
    exact h.of_lt hd'.2 (HasAtomicAxioms.exsIntro_iff.mp h.2.1) (by simp)
  have hEα : ordinalTag (existentialPremise D) = omegaMulAdd (2 * d' + 1) 0 := by
    rw [hEP, ordinalTag_embedding, embeddingOrdinal_of_not_le hc]
  have hα1 : Lt (oadd 0 1 0) (ordinalTag (existentialPremise D)) := by
    rw [hEα]
    exact one_lt_omegaMulAdd (Or.inl (by simp))
  obtain ⟨hCP, hCα⟩ := isProper_inductionChain hB hBa hPP hα1 hBs hK hKc hEα (witnessValue D)
    le_self_add
  obtain ⟨hNP, hNα⟩ := isProper_inductionNegation
    (K := fun i ↦ nf (substs1 ℒₒᵣ (numeral i) Q)) hB hBa hPP hα1 hBs
  rw [hEα, omegaMulAdd_add_one, zero_add] at hNα
  obtain ⟨hNIP, hNIα⟩ := isProper_inflate (b := 2 * d' + 1) (j := witnessValue D + 2) hNP hNα
    (Or.inr ⟨rfl, lt_of_lt_of_le one_lt_two le_add_self⟩) (fun _ ↦ one_le_natBound _)
  have hrank : rank D = c := by simp [D]
  have hICP : IsProper (inductionConclusion D) := by
    rw [inductionConclusion, isProper_cut, hrank, hEα, omegaMulAdd_zero_addTerm,
      inductionFormula_eq_of_allInstance hB hK]
    exact ⟨hKc _, by rw [hNIα, hCα], hNIP, hCP⟩
  have hICα :
      ordinalTag (inductionConclusion D) = omegaMulAdd (2 * d' + 1) (witnessValue D + 3) := by
    rw [inductionConclusion, ordinalTag_cut, hEα, omegaMulAdd_zero_addTerm, hNIα,
      omegaMulAdd_add_one, add_assoc, show (2 + 1 : V) = 3 by norm_num]
  have hlt : 2 * d' + 1 < 2 * exsIntro s p t d' :=
    calc 2 * d' + 1 < 2 * d' + 1 + 1 := lt_add_one _
      _ = 2 * (d' + 1) := by grind
      _ ≤ 2 * exsIntro s p t d' := by gcongr; exact lt_iff_succ_le.mp (d_lt_exsIntro s p t d')
  have hL : premiseLevel D = omegaMulAdd (2 * exsIntro s p t d') 0 := by
    simp [D, premiseLevel, premiseOrdinal_of_not_le hc]
  have hs := shows_descend (c := witnessValue D + 3) (j := 0) (Or.inl hlt)
  rw [← hICα, ← omegaMulAdd_add_one, ← hICα, ← hL] at hs
  have hAP : IsProper (accumulation (witnessValue D + 4)
      (descend (ordinalTag (inductionConclusion D)) (premiseLevel D)) (inductionConclusion D)) := by
    rw [isProper_accumulation, IsAccumulationCondition, hs.2.2.2]
    use hs.mono (le_natBound (by
      rw [endSequent_accumulation (by simp), show witnessValue D + 4 - 1 = witnessValue D + 3 by
        rw [show (4 : V) = 3 + 1 by norm_num, ← add_assoc, add_tsub_cancel_right]]
      simp))
  have hev := h.isSemitermVec
  have htd : t < exsIntro s p t d' := t_lt_exsIntro s p t d'
  have ht5 : 2 * t + 5 ≤ M := le_trans (two_mul_add_five_le_exsIntro ht.isUTerm.pos s p d') h.2.2.1
  obtain ⟨hnP, hnM⟩ := isProper_natMemDerivation h.2.2.2.1 ht.isUTerm
    (le_trans htd.le h.2.2.2.2.1) (le_trans (by gcongr; norm_num) ht5)
  have hnα := ordinalTag_natMemDerivation (e := e) (M := M) ht.isUTerm
  have h₀ := isProper_natSucc (w := witnessValue D) hnP
    (by rw [hnα]; exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two le_add_self))) hnM
  rw [hnα, omegaMulAdd_add_one] at h₀
  have h₁ := isProper_natSucc (w := witnessValue D + 1) h₀.1
    (by rw [h₀.2.1]; exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two
      (le_add_self.trans le_self_add)))) h₀.2.2
  rw [h₀.2.1, omegaMulAdd_add_one] at h₁
  have h₂ := isProper_natSucc (w := witnessValue D + 2) h₁.1
    (by rw [h₁.2.1]; exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two
      ((le_add_self.trans le_self_add).trans le_self_add)))) h₁.2.2
  rw [h₁.2.1, omegaMulAdd_add_one] at h₂
  have hW : witnessNatMem D = natSucc (witnessValue D + 2) (natSucc (witnessValue D + 1)
      (natSucc (witnessValue D) (natMemDerivation e M t))) := by
    simp [witnessNatMem, D]
  obtain ⟨hWP, hWα⟩ := isProper_inflate (b := 2 * exsIntro s p t d') (j := 0) h₂.1 h₂.2.1
    (Or.inl (pos_of_gt hlt))
    (fun _ ↦ le_trans (le_of_eq (by grind)) (le_trans ht5 (le_natBound h₂.2.2)))
  rw [inductionPremise, isProper_cut, ordinalTag_accumulation, hs.2.2.2, hW, hL]
  exact ⟨isCutFormula_natMem _ _, hWα.symm, hL ▸ hAP, hWP⟩

/-- The immediate subproof of the embedded `d = exsIntro s p t d'` of cut rank at most `1` whose
principal formula is hidden by an induction entry without parameters left is proper. -/
lemma isProper_inductionCut
    (h : IsEmbeddingCondition (exsIntro s p t d') M e X c) (hp : ^∃ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd' : CutFreeDerivationOf (∅ : Theory ℒₒᵣ) d' (insert (substs1 ℒₒᵣ t p) s))
    (hH : IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫)
    (hP : ¬IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫) (hc : c ≤ 1) :
    IsProper (inductionCut ⟪exsIntro s p t d', M, e, X, c⟫) := by
  obtain ⟨hQs, hQk, -⟩ := inductionRuleMatrix_spec h hp ht hH hP hc
  set D := ⟪exsIntro s p t d', M, e, X, c⟫ with hD
  have hEP : existentialPremise D = embedding d' M e X c := by
    simp [D, existentialPremise, embedWith]
  have hPP : IsProper (existentialPremise D) := by
    rw [hEP, isProper_embedding]
    exact h.of_lt hd'.2 (HasAtomicAxioms.exsIntro_iff.mp h.2.1) (by simp)
  have hEα : ordinalTag (existentialPremise D) = omegaMulAdd 0 (8 * d' + 3) := by
    rw [hEP, ordinalTag_embedding, embeddingOrdinal_of_le hc]
  have hIP : IsProper (inductionRule (inductionRuleMatrix D) (witnessValue D)
      (existentialPremise D)) := by
    rw [isProper_inductionRule, hEP, ordinalTag_embedding]
    exact ⟨⟨hQs, hQk, one_lt_embeddingOrdinal _ _⟩, hEP ▸ hPP⟩
  have hIα : ordinalTag (inductionRule (inductionRuleMatrix D) (witnessValue D)
      (existentialPremise D)) = omegaMulAdd 0 (8 * d' + 3 + 2) := by
    rw [ordinalTag_inductionRule, hEα, omegaMulAdd_addTerm]
  have hlt : 8 * d' + 3 + 2 < 8 * exsIntro s p t d' :=
    calc 8 * d' + 3 + 2 < 8 * (d' + 1) := by
          rw [mul_add, mul_one, add_assoc]
          exact (add_lt_add_iff_left _).mpr (by norm_num)
      _ ≤ 8 * exsIntro s p t d' := by
          gcongr
          exact lt_iff_succ_le.mp (d_lt_exsIntro s p t d')
  have hL : premiseLevel D = omegaMulAdd 0 (8 * exsIntro s p t d') := by
    simp [D, premiseLevel, premiseOrdinal_of_le hc]
  obtain ⟨hLP, hLα⟩ := isProper_inflate hIP hIα (Or.inr ⟨rfl, hlt⟩) (fun h ↦ absurd h (lt_irrefl 0))
  have htd : t < exsIntro s p t d' := t_lt_exsIntro s p t d'
  have ht2 : 2 * t + 2 ≤ M := le_trans (by gcongr; norm_num)
    (le_trans (two_mul_add_five_le_exsIntro ht.isUTerm.pos s p d') h.2.2.1)
  obtain ⟨hnP, hnM⟩ := isProper_natMemDerivation h.2.2.2.1 ht.isUTerm
    (le_trans htd.le h.2.2.2.2.1) ht2
  obtain ⟨hRP, hRα⟩ := isProper_inflate hnP (ordinalTag_natMemDerivation ht.isUTerm)
    (Or.inr ⟨rfl, lt_trans ((add_lt_add_iff_left _).mpr (by norm_num))
      (two_mul_add_three_lt_eight_mul htd)⟩) (fun h ↦ absurd h (lt_irrefl 0))
  have hN : natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D)) =
      natMemDerivation e M t := by
    simp [D]
  rw [inductionCut, isProper_cut, hL, hN]
  exact ⟨isCutFormula_natMem _ _, hLα.trans hRα.symm, hLP, hRP⟩

/-! ## Embeddings of axioms -/

lemma isAxiom_embeddingEndSequent_axL (h : IsEmbeddingCondition (axL s p) M e X c) (hp : p ∈ s)
    (hnp : neg ℒₒᵣ p ∈ s) : IsAxiom (embeddingEndSequent (axL s p) M e X) := by
  have hev := h.isSemitermVec
  have hpf : IsFormula ℒₒᵣ p := (CutFreeDerivation.case h.1).1 p (by simpa using hp)
  have hl := HasAtomicAxioms.axL_iff.mp h.2.1
  have hmem {r : V} (hr : r ∈ s) : embeddedFormula e X M r ∈ embeddingEndSequent (axL s p) M e X :=
    embeddedFormula_mem_embeddingEndSequent (by simpa using hr)
  have key {k R v : V} (hR : (ℒₒᵣ).IsRel k R) (hv : IsUTermVec ℒₒᵣ k v)
      (h₁ : ^rel k R v ∈ s) (h₂ : ^nrel k R v ∈ s) :
      IsAxiom (embeddingEndSequent (axL s p) M e X) := by
    have hw := (hev.isUTerm.termFvSubstVec hv).termNfVec
    have e₁ : embeddedFormula e X M (^rel k R v) =
        ^rel k R (termNfVec k (termFvSubstVec ℒₒᵣ k e v)) := by
      rw [embeddedFormula, fvSubst_rel hR hv, nf_rel hR (hev.isUTerm.termFvSubstVec hv),
        hide_of_ne_exs h.2.2.2.2.2 (by simp [qqRel, qqExs])]
    have e₂ : embeddedFormula e X M (^nrel k R v) =
        ^nrel k R (termNfVec k (termFvSubstVec ℒₒᵣ k e v)) := by
      rw [embeddedFormula, fvSubst_nrel hR hv, nf_nrel hR (hev.isUTerm.termFvSubstVec hv),
        hide_of_ne_exs h.2.2.2.2.2 (by simp [qqNRel, qqExs])]
    have hu : IsUFormula ℒₒᵣ (^rel k R (termNfVec k (termFvSubstVec ℒₒᵣ k e v))) := by
      simp [hR, hw]
    by_cases ht : BoundedTrue (^rel k R (termNfVec k (termFvSubstVec ℒₒᵣ k e v)))
    · exact Or.inl ⟨_, e₁ ▸ hmem h₁, IsBounded.rel, ht⟩
    · apply Or.inl
      use ^nrel k R (termNfVec k (termFvSubstVec ℒₒᵣ k e v)), e₂ ▸ hmem h₂, IsBounded.nrel
      rw [BoundedTrue, ← neg_rel hR hw, BoundedSatisfied.neg_iff IsBounded.rel hu]
      exact ht
  rcases hpf.isUFormula.case with ⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, -, -, rfl⟩ | ⟨p₁, p₂, -, -, rfl⟩ | ⟨p₁, -, rfl⟩ | ⟨p₁, -, rfl⟩
  · exact key hR hv hp (by simpa [neg_rel hR hv] using hnp)
  · exact key hR hv (by simpa [neg_nrel hR hv] using hnp) hp
  all_goals simp [IsLiteral, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs, fstIdx] at hl

lemma isAxiom_embeddingEndSequent_verumIntro (h : IsEmbeddingCondition (verumIntro s) M e X c)
    (hs : ^⊤ ∈ s) : IsAxiom (embeddingEndSequent (verumIntro s) M e X) := by
  have := embeddedFormula_mem_embeddingEndSequent (e := e) (X := X) (M := M)
    (d := verumIntro s) (p := ^⊤) (by simpa using hs)
  rw [embeddedFormula, fvSubst_verum, nf_verum,
    hide_of_ne_exs h.2.2.2.2.2 (by simp [qqVerum, qqExs])] at this
  exact Or.inl ⟨_, this, by simp, by simp [BoundedTrue]⟩

/-! ## Properness of the immediate subproofs -/

lemma embeddingRule_ne_axiomLeaf (hA : ¬IsAxiom (embeddingEndSequent d M e X))
    (h₂ : 2 ≤ tag d) (h₇ : tag d ≤ 7) : embeddingRule ⟪d, M, e, X, c⟫ ≠ RuleTag.axiomLeaf := by
  have hA' : ¬IsAxiom (embeddingEndSequentOfData ⟪d, M, e, X, c⟫) := by
    simpa [embeddingEndSequentOfData] using hA
  have hl : lastInference ⟪d, M, e, X, c⟫ = tag d := by simp [lastInference]
  simp only [embeddingRule, hA', ↓reduceIte, hl]
  split_ifs with h₁ h₂' h₃ h₄ h₅
  · simp [RuleTag.conjunction, RuleTag.axiomLeaf]
  · simp [RuleTag.disjunction, RuleTag.axiomLeaf]
  · simp [RuleTag.universal, RuleTag.axiomLeaf]
  · simp [RuleTag.existential, RuleTag.axiomLeaf]
  · simp [RuleTag.accumulation, RuleTag.axiomLeaf]
  · exfalso
    have h₃' : 3 ≤ tag d := by
      simpa [lt_iff_succ_le, show (2 : V) + 1 = 3 by norm_num] using lt_of_le_of_ne h₂ (Ne.symm h₁)
    have h₄' : 4 ≤ tag d := by
      simpa [lt_iff_succ_le, show (3 : V) + 1 = 4 by norm_num] using
        lt_of_le_of_ne h₃' (Ne.symm h₂')
    exact h₅ ⟨h₄', h₇⟩

/-- An embedding satisfying its side condition is locally correct at its `n`-th immediate
subproof, which is proper.
- [Fre15, Proposition 2.15] -/
theorem IsEmbeddingCondition.isProper_premise_and_isLocallyCorrectAt
    (h : IsEmbeddingCondition d M e X c) (n : V) :
    IsProper (premise (embedding d M e X c) n) ∧ IsLocallyCorrectAt (embedding d M e X c) n := by
  by_cases hA : IsAxiom (embeddingEndSequent d M e X)
  · rw [premise_eq_self (by simp [lastRule_embedding, embeddingRule, hA])]
    exact ⟨isProper_embedding.mpr h, isLocallyCorrectAt_embedding_of_isAxiom hA n⟩
  have hinf {d' M' e' X' : V} (hd : d' < d) (hq : IsEmbeddingCondition d' M' e' X' c) :
      IsProper (inflate (premiseOrdinal d c) (embedding d' M' e' X' c)) :=
    (isProper_inflate_embedding hd (isProper_embedding.mpr hq)).1
  have hpre (h₂ : 2 ≤ tag d) (h₇ : tag d ≤ 7) :
      premise (embedding d M e X c) n = embeddingPremise ⟪d, M, e, X, c⟫ n :=
    premise_embedding (embeddingRule_ne_axiomLeaf hA h₂ h₇) n
  rcases (CutFreeDerivation.case h.1).2 with ⟨s, p, rfl, hp, hnp⟩ | ⟨s, rfl, hs⟩ |
    ⟨s, p, q, dp, dq, rfl, hpq, hdp, hdq⟩ | ⟨s, p, q, d', rfl, hpq, hd'⟩ |
    ⟨s, p, d', rfl, hp, hd'⟩ |
    ⟨s, p, t, d', rfl, hp, ht, hd'⟩ | ⟨s, d', rfl, hs', hd'⟩ | ⟨s, d', rfl, hs', hd'⟩ |
    ⟨s, p, rfl, -, hT⟩
  · exact absurd (isAxiom_embeddingEndSequent_axL h hp hnp) hA
  · exact absurd (isAxiom_embeddingEndSequent_verumIntro h hs) hA
  · obtain ⟨hap, haq⟩ := HasAtomicAxioms.andIntro_iff.mp h.2.1
    use by
      rw [hpre (by norm_num) (by norm_num)]
      rcases eq_or_ne n 1 with rfl | hn
      · simpa [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith] using
          hinf (by simp) (h.of_lt hdq.2 haq (by simp))
      · simpa [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith, hn] using
          hinf (by simp) (h.of_lt hdp.2 hap (by simp))
    exact isLocallyCorrectAt_embedding_andIntro h hpq hdp hdq n
  · use by
      rw [hpre (by norm_num) (by norm_num)]
      simpa [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith] using
        hinf (by simp) (h.of_lt hd'.2 (HasAtomicAxioms.orIntro_iff.mp h.2.1) (by simp))
    exact isLocallyCorrectAt_embedding_orIntro h hpq hd' n
  · by_cases hb : IsBounded (^∀ p)
    · use by
        rw [hpre (by norm_num) (by norm_num)]
        simpa [embeddingPremise, lastInference, universalPremise, hb] using
          isProper_boundedUniversalPremise h hp hd' hb hA
      exact isLocallyCorrectAt_embedding_allIntro_of_isBounded h hp hd' hb n
    · use by
        rw [hpre (by norm_num) (by norm_num)]
        simpa [embeddingPremise, lastInference, universalPremise, hb, universalInstance,
          premiseLevel] using hinf (by simp) (h.allIntro_instance hd' n)
      exact isLocallyCorrectAt_embedding_allIntro_of_not_isBounded h hp hd' hb n
  · have hpre' := hpre (by norm_num) (by norm_num)
    by_cases hP : IsParameterExistential ⟪exsIntro s p t d', M, e, X, c⟫
    · use by
        rw [hpre']
        simpa [embeddingPremise, lastInference, existentialPremiseAt, hP, parameterPremise,
          premiseLevel] using hinf (by simp) (h.exsIntro_instanceEntry hd' hP)
      exact isLocallyCorrectAt_embedding_exsIntro_of_isParameterExistential h hp ht hd' hP n
    by_cases hH : IsHiddenExistential ⟪exsIntro s p t d', M, e, X, c⟫
    · rcases le_or_gt c 1 with hc | hc
      · use by
          rw [hpre']
          simpa [embeddingPremise, lastInference, existentialPremiseAt, hP, hH, hc] using
            isProper_inductionCut h hp ht hd' hH hP hc
        exact isLocallyCorrectAt_embedding_exsIntro_of_isHiddenExistential_of_le_one h hp ht hd' hH
          hP hc n
      · use by
          rw [hpre']
          simpa [embeddingPremise, lastInference, existentialPremiseAt, hP, hH, not_le.mpr hc]
            using isProper_inductionPremise h hp ht hd' hH hP hc
        exact isLocallyCorrectAt_embedding_exsIntro_of_isHiddenExistential_of_one_lt h hp ht hd' hH
          hP hc n
    use by
      rw [hpre']
      rcases eq_or_ne n 1 with rfl | hn
      · simpa [embeddingPremise, lastInference, existentialPremiseAt, hP, hH, premiseLevel,
          existentialPremise, embedWith] using
          hinf (by simp) (h.of_lt hd'.2 (HasAtomicAxioms.exsIntro_iff.mp h.2.1) (by simp))
      · have htd : t < exsIntro s p t d' := t_lt_exsIntro s p t d'
        have ht2 : 2 * t + 2 ≤ M := le_trans (by gcongr; norm_num)
          (le_trans (two_mul_add_five_le_exsIntro ht.isUTerm.pos s p d') h.2.2.1)
        obtain ⟨hnP, hnM⟩ := isProper_natMemDerivation h.2.2.2.1 ht.isUTerm
          (le_trans htd.le h.2.2.2.2.1) ht2
        simpa [embeddingPremise, lastInference, existentialPremiseAt, hP, hH, premiseLevel, hn]
          using (isProper_inflate_premiseOrdinal hnP (ordinalTag_natMemDerivation ht.isUTerm)
            (pos_of_gt (d_lt_exsIntro s p t d')) (lt_trans ((add_lt_add_iff_left _).mpr
              (by norm_num)) (two_mul_add_three_lt_eight_mul htd)) (le_trans ht2 (le_natBound hnM))
            c 0).1
    exact isLocallyCorrectAt_embedding_exsIntro_of_not_isHiddenExistential h hp ht hd' hH n
  · use by
      rw [hpre (by norm_num) (by norm_num)]
      simpa [embeddingPremise, lastInference, inflatedPremise, premiseLevel, embedWith] using
        hinf (by simp) (h.of_lt hd' (HasAtomicAxioms.wkRule_iff.mp h.2.1) (by simp))
    exact isLocallyCorrectAt_embedding_wkRule hs' n
  · use by
      rw [hpre (by norm_num) (by norm_num)]
      simpa [embeddingPremise, lastInference, shiftPremise, premiseLevel] using
        hinf (by simp) (h.of_shiftRule hd')
    exact isLocallyCorrectAt_embedding_shiftRule h hs' hd' n
  · exact absurd hT (not_mem_empty_Δ₁Class p)

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
