module

public import AlphaCentauri.Reflection.Definability.UniformReflectionCode
public import AlphaCentauri.Bootstrapping.Proof.Deduction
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

section standard

/-- `w.[i]` is the numeral of `x`. -/
noncomputable def numeralEntryDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w i x. ∃ z, !nthDef z w i ∧ !numeralGraph z x”

@[simp]
lemma eval_numeralEntryDef (v : Fin 3 → V) :
    V ⊧/v numeralEntryDef.val ↔ (v 0).[v 1] = numeral (v 2) := by
  simp [numeralEntryDef]

lemma numeralEntryDef_quote : (⌜numeralEntryDef.val⌝ : V) =
    ^∃ (subst ℒₒᵣ ?[^#0, ^#1, ^#2] ⌜nthDef.val⌝ ^⋏ subst ℒₒᵣ ?[^#0, ^#3] ⌜numeralGraph.val⌝) := by
  rw [numeralEntryDef, Bounding.HierarchySymbol.Semiformula.val_mkSigma, Sentence.quote_ex,
    Sentence.quote_and, Semisentence.quote_substs, Semisentence.quote_substs]
  simp only [matrixToVec_succ, matrixToVec_nil, Matrix.vecHead, Matrix.vecTail,
    Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_succ, Semiterm.empty_quote_bvar]
  simp

/-- `w.[i]` is the numeral of the value of `^#i` under the assignment coded by `a`. -/
noncomputable def assignedEntryDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “i w a. ∃ c, !qqBvarDef c i ∧ ∃ x, !tvDef x a c ∧ !numeralEntryDef w i x”

@[simp]
lemma eval_assignedEntryDef (v : Fin 3 → V) :
    V ⊧/v assignedEntryDef.val ↔ (v 1).[v 0] = numeral (dec (v 2)).[v 0] := by
  simp [assignedEntryDef]

/-- `w.[i]` is the numeral of the value of `^#i` under `a` for every `i < k`. -/
noncomputable def assignedEntriesDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “k w a. ∀ i < k, !assignedEntryDef i w a”

@[simp]
lemma eval_assignedEntriesDef (v : Fin 3 → V) :
    V ⊧/v assignedEntriesDef.val ↔ ∀ i < v 0, (v 1).[i] = numeral (dec (v 2)).[i] := by
  simp [assignedEntriesDef]

/-- `q = ^∀ θ` is a semisentence of arity `k` with a $\Delta_0$ matrix `θ`. -/
noncomputable def piOneMatrixDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “k q θ. !qqAllDef q θ ∧ !(isSemisentence ℒₒᵣ).sigma k q ∧ !isBounded.sigma θ”

@[simp]
lemma eval_piOneMatrixDef (v : Fin 3 → V) :
    V ⊧/v piOneMatrixDef.val ↔
      v 1 = ^∀ v 2 ∧ (ℒₒᵣ).IsSemisentence (v 0) (v 1) ∧ IsBounded (v 2) := by
  simp [piOneMatrixDef]

variable (U) in
/-- The formalized core of $\mathrm{Con}(U) \to \mathrm{RFN}_U(\Pi_1)$, in the variables
`y w k q θ a`. -/
noncomputable def reflectionCoreDef : ArithmeticSemisentence 6 :=
  lenDef.val/[#2, #1] 🡒 assignedEntriesDef.val/[#2, #1, #5] 🡒
    (substsGraph ℒₒᵣ).val/[#0, #1, #3] 🡒 piOneMatrixDef.val/[#2, #3, #4] 🡒
      (provable U).val/[#0] 🡒 U.consistent.val/[] 🡒
        ∀¹ psatDef.val/[‘(#0 + #6) * (#0 + #6) + #6 + 1’, #5]

lemma models_reflectionCoreDef (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 6 → W) :
    W ⊧/e (reflectionCoreDef U) := by
  simp only [reflectionCoreDef, Fin.isValue, LogicalConnective.HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₂, Semiterm.val_bvar, Bounding.HierarchySymbol.Defined.iff,
    Matrix.cons_val_zero, Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.comp₃, eval_assignedEntriesDef, Matrix.cons_app_two,
    Fin.succ_one_eq_two, eval_piOneMatrixDef, Matrix.comp₁, Matrix.comp₀, consistent.defined,
    Semiformula.eval_all, Semiterm.val_operator, Matrix.cons_app_six, Tarski.Structure.Add.add,
    Tarski.Structure.Mul.mul, Tarski.Structure.numeral_eq_numeral, ORingStructure.one_eq_one,
    Matrix.cons_app_five, eval_psatDef, LogicalConnective.Prop.arrow_eq, and_imp]
  intro hk hδ hy hq hqs hθ hpr hcon z
  rw [show (z + e 5) * (z + e 5) + e 5 + 1 = ppair z (e 5) from rfl, dec_ppair]
  rw [hq] at hy hqs
  exact boundedSatisfied_of_provable_subst hcon hk.symm hδ hqs hθ (hy ▸ hpr)

end standard

section code

variable {k m i q w : V}

lemma subst_ssnumsConjunct (hw : IsSemitermVec ℒₒᵣ (k + 3) m w) (hi : i < k) :
    subst ℒₒᵣ w (ssnumsConjunct i) =
      subst ℒₒᵣ ?[w.[0], numeral i, w.[i + 3]] ⌜numeralEntryDef.val⌝ := by
  have hN : IsSemiformula ℒₒᵣ 3 (⌜nthDef.val⌝ : V) := by
    simpa using (Language.IsSemisentence.quote (V := V) nthDef.val).isSemiformula
  have hG : IsSemiformula ℒₒᵣ 2 (⌜numeralGraph.val⌝ : V) := by
    simpa using (Language.IsSemisentence.quote (V := V) numeralGraph.val).isSemiformula
  have hi₃ : i + 3 < k + 3 := (add_lt_add_iff_right 3).mpr hi
  have h₀ := hw.nth (show (0 : V) < k + 3 by simp)
  have h₃ := hw.nth hi₃
  have hv : IsSemitermVec ℒₒᵣ 3 m (?[w.[0], numeral i, w.[i + 3]] : V) := by simp [h₀, h₃]
  have e₃ (x v : V) : (x ∷ v).[3] = v.[2] := by
    have := nth_adjoin_succ x v 2; norm_num at this; exact this
  have hs₁ : IsSemitermVec ℒₒᵣ 3 (k + 3 + 1) (?[^#0, ^#1, numeral i] : V) := by
    simp
  have hs₂ : IsSemitermVec ℒₒᵣ 2 (k + 3 + 1) (?[^#0, ^#(i + 4)] : V) := by
    have : i + 4 < k + 3 + 1 := by
      rw [show k + 3 + 1 = k + 4 by rw [add_assoc]; norm_num]
      exact (add_lt_add_iff_right 4).mpr hi
    simp [this]
  have hu₁ : IsSemitermVec ℒₒᵣ 3 (3 + 1) (?[^#0, ^#1, ^#2] : V) := by norm_num
  have hu₂ : IsSemitermVec ℒₒᵣ 2 (3 + 1) (?[^#0, ^#3] : V) := by norm_num
  have hw₁ : (qVec ℒₒᵣ w).[1] = termBShift ℒₒᵣ w.[0] := by
    simp [qVec, hw.lh, nth_termBShiftVec hw.isUTerm]
  have hw₄ : (qVec ℒₒᵣ w).[i + 4] = termBShift ℒₒᵣ w.[i + 3] := by
    simp [qVec, hw.lh, nth_termBShiftVec hw.isUTerm, hi₃,
      show i + 4 = i + 3 + 1 by rw [add_assoc]; norm_num]
  have hv₁ : (qVec ℒₒᵣ (?[w.[0], numeral i, w.[i + 3]] : V)).[1] = termBShift ℒₒᵣ w.[0] := by
    simp [qVec, hv.lh, h₀.isUTerm, h₃.isUTerm]
  have hv₂ : (qVec ℒₒᵣ (?[w.[0], numeral i, w.[i + 3]] : V)).[2] = numeral i := by
    simp [qVec, hv.lh, h₀.isUTerm, h₃.isUTerm]
  have hv₃ : (qVec ℒₒᵣ (?[w.[0], numeral i, w.[i + 3]] : V)).[3] = termBShift ℒₒᵣ w.[i + 3] := by
    simp [qVec, hv.lh, h₀.isUTerm, h₃.isUTerm, e₃]
  rw [numeralEntryDef_quote, ssnumsConjunct,
    substs_ex (IsSemiformula.and.mpr ⟨hN.subst hs₁, hG.subst hs₂⟩).isUFormula,
    substs_ex (IsSemiformula.and.mpr ⟨hN.subst hu₁, hG.subst hu₂⟩).isUFormula,
    substs_and (hN.subst hs₁).isUFormula (hG.subst hs₂).isUFormula,
    substs_and (hN.subst hu₁).isUFormula (hG.subst hu₂).isUFormula,
    substs_substs hN hw.qVec hs₁, substs_substs hN hv.qVec hu₁, substs_substs hG hw.qVec hs₂,
    substs_substs hG hv.qVec hu₂]
  simp [hw₁, hw₄, hv₁, hv₂, hv₃, numeral_substs hw.qVec]

lemma termSubstVec_fvarVec_bvarVec (k : V) :
    termSubstVec ℒₒᵣ k (fvarVec (k + 1)) (bvarVec 1 k) = termShiftVec ℒₒᵣ k (fvarVec k) := by
  have hb := (IsSemitermVec.bvarVec (L := ℒₒᵣ) (j := 1) (k := k) (n := k + 1)
    (by rw [add_comm])).isUTerm
  have hf := (isSemitermVec_fvarVec (L := ℒₒᵣ) k 0).isUTerm
  apply nth_ext' k (by simp [hb]) (by simp [hf])
  intro i hi
  rw [nth_termSubstVec hb hi, nth_bvarVec _ _ _ hi, termSubst_bvar,
    nth_fvarVec (k + 1) (1 + i) (by rw [add_comm 1 i]; simpa using hi), nth_termShiftVec hf hi,
    nth_fvarVec k i hi, termShift_fvar, add_comm]

omit [𝗜𝚺₁ ⪯ U] in
lemma subst_fvarVec_uniformReflectionMatrix (hq : (ℒₒᵣ).IsSemisentence k q) :
    subst ℒₒᵣ (fvarVec (k + 1)) (imp ℒₒᵣ (subst ℒₒᵣ (^#0 ∷ numeral q ∷ bvarVec 1 k) (ssnumsCode k))
      (imp ℒₒᵣ (subst ℒₒᵣ ?[^#0] ⌜(provable U).val⌝) (subst ℒₒᵣ (bvarVec 1 k) q))) =
    imp ℒₒᵣ (subst ℒₒᵣ (^&0 ∷ numeral q ∷ termShiftVec ℒₒᵣ k (fvarVec k)) (ssnumsCode k))
      (imp ℒₒᵣ (subst ℒₒᵣ ?[^&0] ⌜(provable U).val⌝) (shift ℒₒᵣ (subst ℒₒᵣ (fvarVec k) q))) := by
  have hf := isSemitermVec_fvarVec (L := ℒₒᵣ) (k + 1) 0
  have hc : (ℒₒᵣ).IsSemisentence (k + 1 + 1) (ssnumsCode k) := by
    simpa [add_assoc, one_add_one_eq_two] using isSemisentence_ssnumsCode (V := V) k
  have hb : IsSemitermVec ℒₒᵣ k (k + 1) (bvarVec 1 k) := IsSemitermVec.bvarVec (by rw [add_comm])
  have hv : IsSemitermVec ℒₒᵣ (k + 1 + 1) (k + 1) (^#0 ∷ numeral q ∷ bvarVec 1 k) := by
    simp [hb]
  have hpr : IsSemiformula ℒₒᵣ 1 (⌜(provable U).val⌝ : V) := by simp
  have h₁ : IsSemitermVec ℒₒᵣ 1 (k + 1) (?[^#0] : V) := by simp
  have hS := hc.isSemiformula.subst hv
  have hP := hpr.subst h₁
  have hQ := hq.isSemiformula.subst hb
  rw [subst_imp hf hS (IsSemiformula.imp.mpr ⟨hP, hQ⟩), subst_imp hf hP hQ,
    substs_substs hc.isSemiformula hf hv, substs_substs hpr hf h₁,
    substs_substs hq.isSemiformula hf hb,
    shift_substs hq.isSemiformula (isSemitermVec_fvarVec k 0), hq.shift_eq,
    termSubstVec_fvarVec_bvarVec, termSubstVec_cons (by simp) (by simp [hb.isUTerm]),
    termSubstVec_cons (by simp) hb.isUTerm, termSubstVec_fvarVec_bvarVec]
  rw [termSubstVec_cons₁ (by simp), termSubst_bvar, nth_fvarVec (k + 1) 0 (by simp),
    numeral_substs hf]

lemma exists_exs_eq_subst_ssnumsCode (hw : IsSemitermVec ℒₒᵣ (k + 2) 0 w) :
    ∃ Φ : Semiformula V ℒₒᵣ 1, (∃¹ Φ).val = subst ℒₒᵣ w (ssnumsCode k) ∧
      Φ.free.val = subst ℒₒᵣ ?[numeral k, ^&0] ⌜lenDef.val⌝ ^⋏
        (subst ℒₒᵣ (^&0 ∷ termShiftVec ℒₒᵣ (k + 2) w) (^⋀ ssnumsConjuncts k) ^⋏
          subst ℒₒᵣ ?[termShift ℒₒᵣ w.[0], ^&0, termShift ℒₒᵣ w.[1]]
            ⌜(substsGraph ℒₒᵣ).val⌝) := by
  have hB := isSemisentence_ssnumsCode (V := V) k
  rw [ssnumsCode, Language.IsSemisentence.exs_iff] at hB
  obtain ⟨Φ, h₁, h₂⟩ := exists_exs_eq_subst_qqExs hw hB
  use Φ
  rw [h₂, ssnumsCode]
  refine ⟨h₁, ?_⟩
  rw [Language.IsSemisentence.and_iff, Language.IsSemisentence.and_iff] at hB
  obtain ⟨hL, hC, hS⟩ := hB
  have hρ : IsSemitermVec ℒₒᵣ (k + 2 + 1) 0 (^&0 ∷ termShiftVec ℒₒᵣ (k + 2) w) :=
    hw.termShiftVec.adjoin (by simp)
  have hlen : IsSemiformula ℒₒᵣ 2 (⌜lenDef.val⌝ : V) := by
    simpa using (Language.IsSemisentence.quote (V := V) lenDef.val).isSemiformula
  have hsg : IsSemiformula ℒₒᵣ 3 (⌜(substsGraph ℒₒᵣ).val⌝ : V) := by
    simpa using (Language.IsSemisentence.quote (V := V) (substsGraph ℒₒᵣ).val).isSemiformula
  have hv₂ : IsSemitermVec ℒₒᵣ 2 (k + 2 + 1) (?[numeral k, ^#0] : V) := by simp
  have hv₃ : IsSemitermVec ℒₒᵣ 3 (k + 2 + 1) (?[^#1, ^#0, ^#2] : V) := by
    simpa using lt_add_of_le_of_pos (le_add_self : (2 : V) ≤ k + 2) one_pos
  rw [substs_and hL.isSemiformula.isUFormula
      (IsSemiformula.and.mpr ⟨hC.isSemiformula, hS.isSemiformula⟩).isUFormula,
    substs_and hC.isSemiformula.isUFormula hS.isSemiformula.isUFormula,
    substs_substs hlen hρ hv₂, substs_substs hsg hρ hv₃]
  simp [numeral_substs hρ, nth_termShiftVec hw.isUTerm,
    nth_termShiftVec hw.isUTerm (lt_of_lt_of_le one_lt_two (le_add_self : (2 : V) ≤ k + 2))]

end code

section internal

private noncomputable def assignedEntriesSucc : ArithmeticSemisentence 3 :=
  “j w a. !assignedEntriesDef j w a → !assignedEntryDef j w a → !assignedEntriesDef (j + 1) w a”

private noncomputable def assignedEntriesZero : ArithmeticSemisentence 2 :=
  “w a. !assignedEntriesDef 0 w a”

/-- If `A` internally implies each entry condition below `k`, it implies all of them at once. -/
lemma tprovable_imp_assignedEntries (t u : Term V ℒₒᵣ) (A : Formula V ℒₒᵣ) (k : V)
    (h : ∀ i < k, U.internalize V ⊢ A 🡒
      (⌜assignedEntryDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 i, t, u]) :
    U.internalize V ⊢ A 🡒 (⌜assignedEntriesDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 k, t, u] := by
  let Φ : Semiformula V ℒₒᵣ 1 :=
    (⌜assignedEntriesDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![Semiterm.bvar 0, t.bShift, u.bShift]
  have hΦ (s : Term V ℒₒᵣ) :
      Φ.subst ![s] = (⌜assignedEntriesDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![s, t, u] := by
    unfold Φ
    rw [Semiformula.substs_substs]
    congr 1
    funext i
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  have hval (s : Term V ℒₒᵣ) :
      (A 🡒 Φ.subst ![s]).val = imp ℒₒᵣ A.val (subst ℒₒᵣ ?[s.val] Φ.val) := by
    simp
  suffices ∀ j ≤ k, Provable U (imp ℒₒᵣ A.val (subst ℒₒᵣ ?[numeral j] Φ.val)) by
    rw [← hΦ]
    apply tprovable_iff_provable.mpr
    rw [hval]
    simpa using this k le_rfl
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    have h₁ := tprovable_subst_of_models (T := U) (φ := assignedEntriesZero)
      (by intro W _ _ e; simp [assignedEntriesZero]) ![t, u]
    have e : (⌜assignedEntriesZero⌝ : Semiformula V ℒₒᵣ 2).subst ![t, u] = Φ.subst ![𝕹 0] := by
      rw [hΦ]
      simp only [assignedEntriesZero, typed_quote_rew_subst, Semiformula.substs_substs]
      congr 1
      funext i
      match i with
      | 0 => simp
      | 1 => simp
      | 2 => simp
    rw [e] at h₁
    have h₂ : U.internalize V ⊢ A 🡒 Φ.subst ![𝕹 0] := by cl_prover [h₁]
    have := tprovable_iff_provable.mp h₂
    rw [hval] at this
    simpa using this
  case succ j ih =>
    intro hj
    have h₀ : U.internalize V ⊢ A 🡒 Φ.subst ![𝕹 j] := by
      apply tprovable_iff_provable.mpr
      rw [hval]
      simpa using ih (le_trans le_self_add hj)
    have h₁ := tprovable_subst_of_models (T := U) (φ := assignedEntriesSucc) (by
      intro W _ _ e
      simp only [assignedEntriesSucc, Fin.isValue, LogicalConnective.HomClass.map_imply,
        Semiformula.eval_substs, Matrix.comp₃, Semiterm.val_bvar, eval_assignedEntriesDef,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two, Fin.Fin1.eq_one,
        Matrix.cons_val_fin_one, eval_assignedEntryDef, Semiterm.val_operator, Matrix.comp₂,
        Matrix.comp₀, Tarski.Structure.numeral_eq_numeral, ORingStructure.one_eq_one,
        Tarski.Structure.Add.add, LogicalConnective.Prop.arrow_eq]
      intro h₁ h₂ i hi
      rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
      · exact h₁ i hi
      · exact h₂) ![𝕹 j, t, u]
    have e : (⌜assignedEntriesSucc⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 j, t, u] =
        (Φ.subst ![𝕹 j] 🡒 (⌜assignedEntryDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 j, t, u] 🡒
          Φ.subst ![𝕹 j + 𝕹 1]) := by
      rw [hΦ, hΦ]
      unfold assignedEntriesSucc
      simp only [LCWQIsoGödelQuote.imply, Semiformula.substs_imp, typed_quote_rew_subst,
        Semiformula.substs_substs]
      have v (s : ArithmeticSemiterm Empty 3) (x : Term V ℒₒᵣ)
          (hx : Semiterm.subst ![𝕹 j, t, u] ⌜(Rew.emb s : SyntacticSemiterm ℒₒᵣ 3)⌝ = x) :
          ((Semiterm.subst ![𝕹 j, t, u]) ⨟
            fun i ↦ ⌜(Rew.emb (![s, #1, #2] i) : SyntacticSemiterm ℒₒᵣ 3)⌝) = ![x, t, u] := by
        funext i
        match i with
        | 0 => simpa using hx
        | 1 => simp
        | 2 => simp
      rw [v #0 (𝕹 j) (by simp), v ‘(#0 + 1)’ (𝕹 j + 𝕹 1) (by simp)]
    rw [e] at h₁
    have h₂ := h j (lt_of_lt_of_le (lt_add_one j) hj)
    have h₃ := Arithmetic.replace U Φ (𝕹 j + 𝕹 1) (𝕹 (j + 1))
    have h₄ := Arithmetic.numeral_add U j 1
    have h₅ : U.internalize V ⊢ A 🡒 Φ.subst ![𝕹 (j + 1)] := by
      cl_prover [h₀, h₁, h₂, h₃, h₄]
    have := tprovable_iff_provable.mp h₅
    rw [hval] at this
    simpa using this

private noncomputable def bvarCodeDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “c i. !qqBvarDef c i”

private noncomputable def assignedEntryOfValue : ArithmeticSemisentence 5 :=
  “i w a x c. !bvarCodeDef c i → !tvDef x a c → !numeralEntryDef w i x → !assignedEntryDef i w a”

/-- If `x` is the value of `^#i` under `a`, then `w.[i]` being the numeral of `x` internally
implies the entry condition. -/
lemma tprovable_numeralEntry_imp_assignedEntry (w x a : Term V ℒₒᵣ) (i : V)
    (h : U.internalize V ⊢ tvF x a (^#i)) :
    U.internalize V ⊢ (⌜numeralEntryDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![w, 𝕹 i, x] 🡒
      (⌜assignedEntryDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 i, w, a] := by
  have h₁ := tprovable_subst_of_models (T := U) (φ := assignedEntryOfValue) (by
    intro W _ _ e
    simpa [assignedEntryOfValue, bvarCodeDef] using
      fun (h₁ : e 4 = ^#(e 0)) (h₂ : e 3 = termVal (dec (e 2)) (e 4))
        (h₃ : (e 1).[e 0] = numeral (e 3)) ↦ by rw [h₃, h₂, h₁, termVal_bvar])
    ![𝕹 i, w, a, x, 𝕹 (^#i)]
  have h₂ := tprovable_subst_numeral_of_sigma1 (T := U) bvarCodeDef (w := ![^#i, i]) (by
    simp [bvarCodeDef])
  rw [numeral_vec_two] at h₂
  simp only [assignedEntryOfValue, LCWQIsoGödelQuote.imply, Semiformula.substs_imp,
    typed_quote_rew_subst, Semiformula.substs_substs] at h₁
  have h₃ : U.internalize V ⊢ (⌜bvarCodeDef.val⌝ : Semiformula V ℒₒᵣ 2).subst ![𝕹 (^#i), 𝕹 i] 🡒
      tvF x a (^#i) 🡒 (⌜numeralEntryDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![w, 𝕹 i, x] 🡒
        (⌜assignedEntryDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 i, w, a] := by
    simpa [tvF, Matrix.vecHead, Matrix.vecTail] using h₁
  exact h₃ ⨀ h₂ ⨀ h

omit [𝗜𝚺₁ ⪯ U] in
private lemma tprovable_reflectionCore_rearrange {L C S E M R K Ψ X : Formula V ℒₒᵣ}
    (h₁ : U.internalize V ⊢ L 🡒 E 🡒 S 🡒 M 🡒 R 🡒 K 🡒 Ψ) (h₂ : U.internalize V ⊢ M)
    (h₃ : U.internalize V ⊢ X 🡘 Ψ) (h₄ : U.internalize V ⊢ C 🡒 E) :
    U.internalize V ⊢ L ⋏ (C ⋏ S) 🡒 K 🡒 R 🡒 X := by
  cl_prover 256 [h₁, h₂, h₃, h₄]

lemma provable_consistent_imp_uniformReflectionMatrix {k θ : V}
    (hq : (ℒₒᵣ).IsSemisentence k (^∀ θ)) (hθ : IsBounded θ) :
    Provable U (imp ℒₒᵣ ⌜U.consistent.val⌝
      (imp ℒₒᵣ (subst ℒₒᵣ (^&0 ∷ numeral (^∀ θ) ∷ termShiftVec ℒₒᵣ k (fvarVec k)) (ssnumsCode k))
        (imp ℒₒᵣ (subst ℒₒᵣ ?[^&0] ⌜(provable U).val⌝)
          (shift ℒₒᵣ (subst ℒₒᵣ (fvarVec k) (^∀ θ)))))) := by
  let A : Term V ℒₒᵣ := (assignment k).shift.shift
  have h₁ := tprovable_subst_of_models (T := U) (φ := reflectionCoreDef U)
    (fun W _ _ e ↦ models_reflectionCoreDef W e)
    ![Semiterm.fvar 1, Semiterm.fvar 0, 𝕹 k, 𝕹 (^∀ θ), 𝕹 θ, A]
  simp only [reflectionCoreDef, LCWQIsoGödelQuote.imply, Semiformula.substs_imp,
    typed_quote_rew_subst, Semiformula.substs_substs] at h₁
  have h₂ : U.internalize V ⊢ (⌜lenDef.val⌝ : Semiformula V ℒₒᵣ 2).subst ![𝕹 k, Semiterm.fvar 0] 🡒
      (⌜assignedEntriesDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 k, Semiterm.fvar 0, A] 🡒
      (⌜(substsGraph ℒₒᵣ).val⌝ : Semiformula V ℒₒᵣ 3).subst
        ![Semiterm.fvar 1, Semiterm.fvar 0, 𝕹 (^∀ θ)] 🡒
      (⌜piOneMatrixDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 k, 𝕹 (^∀ θ), 𝕹 θ] 🡒
      (⌜(provable U).val⌝ : Semiformula V ℒₒᵣ 1).subst ![Semiterm.fvar 1] 🡒
      (⌜U.consistent.val⌝ : Semiformula V ℒₒᵣ 0) 🡒
      ∀¹ psatF (pTerm (Semiterm.bvar 0) A.bShift) θ := by
    simpa [psatF, pTerm, typed_quote_rew_subst, Semiformula.substs_substs, SemitermVec.q,
      Matrix.vecHead, Matrix.vecTail, Matrix.constant_eq_singleton] using h₁
  have h₃ : U.internalize V ⊢
      (⌜piOneMatrixDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 k, 𝕹 (^∀ θ), 𝕹 θ] := by
    have := tprovable_subst_numeral_of_sigma1 (T := U) piOneMatrixDef (w := ![k, ^∀ θ, θ])
      (by simp [hq, hθ])
    rwa [numeral_vec_three] at this
  have h₄ : U.internalize V ⊢ (instFormula k (^∀ θ) hq.isSemiformula).shift.shift 🡘
      ∀¹ psatF (pTerm (Semiterm.bvar 0) A.bShift) θ := by
    have := tprovable_instFormula_qqAll_iff (T := U) (Language.IsSemisentence.all_iff.mp hq) hθ
      hq.isSemiformula
    simpa [A, ← Semiterm.bShift_shift_comm] using TProof.shift! (TProof.shift! this)
  have hfk := isSemitermVec_fvarVec (L := ℒₒᵣ) k 0
  have hρ₀ : IsSemitermVec ℒₒᵣ (k + 2) 0
      (^&0 ∷ numeral (^∀ θ) ∷ termShiftVec ℒₒᵣ k (fvarVec k)) := by
    have := (hfk.termShiftVec.adjoin (show IsSemiterm ℒₒᵣ 0 (numeral (^∀ θ)) by simp)).adjoin
      (show IsSemiterm ℒₒᵣ 0 (^&0 : V) by simp)
    rwa [add_assoc, one_add_one_eq_two] at this
  obtain ⟨Φ, hΦ₁, hΦ₂⟩ := exists_exs_eq_subst_ssnumsCode hρ₀
  set ρ := ^&0 ∷ termShiftVec ℒₒᵣ (k + 2) (^&0 ∷ numeral (^∀ θ) ∷ termShiftVec ℒₒᵣ k (fvarVec k))
    with hρdef
  have hρ : IsSemitermVec ℒₒᵣ (k + 3) 0 ρ := by
    have := hρ₀.termShiftVec.adjoin (show IsSemiterm ℒₒᵣ 0 (^&0 : V) by simp)
    rwa [add_assoc, show (2 : V) + 1 = 3 by norm_num] at this
  have hρ0 : ρ.[0] = ^&0 := by simp [ρ]
  have hρi : ∀ i < k, ρ.[i + 3] = ^&(i + 2) := by
    intro i hi
    have hi₂ : i + 2 < k + 2 := (add_lt_add_iff_right 2).mpr hi
    rw [hρdef, show i + 3 = i + 2 + 1 by rw [add_assoc]; norm_num, nth_adjoin_succ,
      nth_termShiftVec hρ₀.isUTerm hi₂, show i + 2 = i + 1 + 1 by rw [add_assoc]; norm_num,
      nth_adjoin_succ, nth_adjoin_succ, nth_termShiftVec hfk.isUTerm hi, nth_fvarVec k i hi,
      termShift_fvar, termShift_fvar]
  have hCs : IsSemiformula ℒₒᵣ 0 (subst ℒₒᵣ ρ (^⋀ ssnumsConjuncts k)) := by
    have := Φ.free.isSemiformula
    rw [hΦ₂] at this
    exact (IsSemiformula.and.mp (IsSemiformula.and.mp this).2).1
  let Cj : Formula V ℒₒᵣ := ⟨_, hCs⟩
  have eΦ : Φ.free = (⌜lenDef.val⌝ : Semiformula V ℒₒᵣ 2).subst ![𝕹 k, Semiterm.fvar 0] ⋏
      (Cj ⋏ (⌜(substsGraph ℒₒᵣ).val⌝ : Semiformula V ℒₒᵣ 3).subst
        ![Semiterm.fvar 1, Semiterm.fvar 0, 𝕹 (^∀ θ)]) := by
    ext
    rw [hΦ₂]
    simp [Cj, Sentence.quote_eq]
  have hNE : ∀ i < k, U.internalize V ⊢ Cj 🡒 (⌜numeralEntryDef.val⌝ : Semiformula V ℒₒᵣ 3).subst
      ![Semiterm.fvar 0, 𝕹 i, Semiterm.fvar (i + 2)] := by
    intro i hi
    have h := provable_imp_subst_qqConj_nth (T := U) hρ (ssnumsConjuncts k) (by
      intro j hj
      rw [len_ssnumsConjuncts] at hj
      rw [nth_ssnumsConjuncts k j hj]
      exact (isSemisentence_ssnumsConjunct hj).isSemiformula) i (by simpa using hi)
    rw [nth_ssnumsConjuncts k i hi, subst_ssnumsConjunct hρ hi, hρ0, hρi i hi] at h
    apply tprovable_iff_provable.mpr
    simpa [Cj, Sentence.quote_eq] using h
  have hAE : U.internalize V ⊢ Cj 🡒
      (⌜assignedEntriesDef.val⌝ : Semiformula V ℒₒᵣ 3).subst ![𝕹 k, Semiterm.fvar 0, A] := by
    apply tprovable_imp_assignedEntries
    intro i hi
    have htv : U.internalize V ⊢ tvF (Semiterm.fvar (i + 2)) A (^#i) := by
      simpa [A, add_assoc, one_add_one_eq_two] using
        TProof.shift! (TProof.shift! (tprovable_tvF_fvar_assignment (T := U) k i hi))
    have := tprovable_numeralEntry_imp_assignedEntry (Semiterm.fvar 0) _ A i htv
    exact C_trans (hNE i hi) this
  let P : Formula V ℒₒᵣ := (⌜(provable U).val⌝ : Semiformula V ℒₒᵣ 1).subst ![Semiterm.fvar 0]
  let Q : Formula V ℒₒᵣ := (instFormula k (^∀ θ) hq.isSemiformula).shift
  have h₅ : U.internalize V ⊢ Φ.free 🡒
      ((⌜U.consistent.val⌝ : Semiformula V ℒₒᵣ 0) 🡒 P 🡒 Q).shift := by
    have e : ((⌜U.consistent.val⌝ : Semiformula V ℒₒᵣ 0) 🡒 P 🡒 Q).shift =
        ((⌜U.consistent.val⌝ : Semiformula V ℒₒᵣ 0) 🡒
          (⌜(provable U).val⌝ : Semiformula V ℒₒᵣ 1).subst ![Semiterm.fvar 1] 🡒 Q.shift) := by
      have e₁ : (((⌜(provable U).val⌝ : Semiformula V ℒₒᵣ 1).subst ![Semiterm.fvar 0] :
          Formula V ℒₒᵣ)).shift =
          ((⌜(provable U).val⌝ : Semiformula V ℒₒᵣ 1).subst ![Semiterm.fvar 1] :
            Formula V ℒₒᵣ) := by
        rw [Semiformula.shift_substs, typed_quote_shift]
        congr 1
        funext i
        match i with
        | 0 => simp
      simp [P, typed_quote_shift, e₁]
    rw [e, eΦ]
    exact tprovable_reflectionCore_rearrange h₂ h₃ h₄ hAE
  have h₆ := TProof.exs_imp_of_free h₅
  have h₇ : U.internalize V ⊢ (⌜U.consistent.val⌝ : Semiformula V ℒₒᵣ 0) 🡒 ∃¹ Φ 🡒 P 🡒 Q := by
    cl_prover [h₆]
  rw [← hΦ₁]
  simpa [P, Q, instFormula, Sentence.quote_eq] using tprovable_iff_provable.mp h₇

end internal

/-- In a model of `𝗜𝚺₁`, every internal axiom of uniform $\Pi_1$ reflection for `U` is internally
provable from `U` together with the consistency statement of `U`. -/
theorem provable_union_con_of_mem_uniformReflectionOn_Pi1 {p : V}
    (hp : p ∈ Theory.Δ₁Class (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] U)) : Provable (U ∪ U.Con) p := by
  obtain ⟨k, -, b, -, q, -, hq, hS, rfl⟩ :=
    (UniformReflectionR.defined U (hcond := IsPrenexHierarchy.defined 𝚷 1)).df ![p] |>.mp hp
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp hS
  change (ℒₒᵣ).IsSemisentence k (^∀ θ) at hq
  change Provable _ (uniformReflectionCode U k (^∀ θ))
  rw [uniformReflectionCode, ← qqAlls_succ']
  apply Provable.qqAlls_of_subst_fvarVec
  · have hb : IsSemitermVec ℒₒᵣ k (k + 1) (bvarVec 1 k) := IsSemitermVec.bvarVec (by rw [add_comm])
    have hbs : termShiftVec ℒₒᵣ k (bvarVec 1 k) = bvarVec 1 k := by
      apply nth_ext' k (by simp [hb.isUTerm]) (by simp)
      intro i hi
      rw [nth_termShiftVec hb.isUTerm hi, nth_bvarVec _ _ _ hi, termShift_bvar]
    have hc : (ℒₒᵣ).IsSemisentence (k + 1 + 1) (ssnumsCode k) := by
      simpa [add_assoc, one_add_one_eq_two] using isSemisentence_ssnumsCode (V := V) k
    have hv : termShiftVec ℒₒᵣ (k + 1 + 1) (^#0 ∷ numeral (^∀ θ) ∷ bvarVec 1 k) =
        ^#0 ∷ numeral (^∀ θ) ∷ bvarVec 1 k := by
      rw [termShiftVec_cons (by simp) (by simp [hb.isUTerm]),
        termShiftVec_cons (by simp) hb.isUTerm, hbs]
      simp
    rw [Language.IsSemisentence.imp_iff, Language.IsSemisentence.imp_iff]
    exact ⟨hc.subst (by simp [hb]) hv,
      (Language.IsSemisentence.quote _).subst (by simp) (by simp), hq.subst hb hbs⟩
  · rw [subst_fvarVec_uniformReflectionMatrix hq, Derivation.provable_union_singleton_iff]
    exact provable_consistent_imp_uniformReflectionMatrix hq hθ

end FFL.FirstOrder.Arithmetic.Bootstrapping
