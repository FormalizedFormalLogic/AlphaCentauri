module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InternalTSchema
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Soundness
public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.Reflection

/-!
# Standard provability predicates of the fragments of arithmetic
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PeanoMinus ISigma0 ISigma1 _root_.FFL.Entailment
open Arithmetic (numeral numeral_semiterm)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1]

lemma provable_iff_subst_qqToPrenex {Γ : Polarity} (s : ℕ) {k A B : V}
    (hA : (ℒₒᵣ).IsSemisentence (k + s) A) (hB : (ℒₒᵣ).IsSemisentence (k + s) B)
    (H : ∀ w, IsSemitermVec ℒₒᵣ (k + s) 0 w →
      Provable T (iff ℒₒᵣ (subst ℒₒᵣ w A) (subst ℒₒᵣ w B)))
    {v : V} (hv : IsSemitermVec ℒₒᵣ k 0 v) :
    Provable T (iff ℒₒᵣ (subst ℒₒᵣ v (qqToPrenex Γ s A)) (subst ℒₒᵣ v (qqToPrenex Γ s B))) := by
  induction s generalizing Γ k v with
  | zero => simpa using H v (by simpa using hv)
  | succ s ih =>
    have hk : k + ↑(s + 1) = k + 1 + ↑s := by push_cast; rw [← add_assoc, add_right_comm]
    rw [hk] at hA hB H
    have hP {P : V} (hP : (ℒₒᵣ).IsSemisentence (k + 1 + s) P) :
        (ℒₒᵣ).IsSemisentence (k + 1) (qqToPrenex Γ.alt s P) :=
      .of_shift_eq (isSemiformula_qqToPrenex.mpr hP.isSemiformula)
        (by rw [shift_qqToPrenex hP.isSemiformula.isUFormula, hP.shift_eq])
    have e {P : V} (hPs : IsSemiformula ℒₒᵣ (k + 1) P) :
        subst ℒₒᵣ v (qqQuant Γ P) = qqQuant Γ (subst ℒₒᵣ (qVec ℒₒᵣ v) P) := by
      cases Γ <;> simp [hPs.isUFormula]
    rw [qqToPrenex_succ, qqToPrenex_succ, e (hP hA).isSemiformula, e (hP hB).isSemiformula]
    apply provable_iff_qqQuant_qqQuant (by simpa using (hP hA).isSemiformula.subst hv.qVec)
      (by simpa using (hP hB).isSemiformula.subst hv.qVec)
    rw [free_subst_qVec hv (hP hA), free_subst_qVec hv (hP hB)]
    exact ih hA hB H (by simp [hv.termShiftVec])

/-- Adding a vacuous innermost quantifier to a prenex formula gives an equivalent one. -/
lemma provable_iff_subst_qqToPrenex_succ (Γ : Polarity) (s : ℕ) {k θ v : V}
    (hθ : (ℒₒᵣ).IsSemisentence (k + s) θ) (hv : IsSemitermVec ℒₒᵣ k 0 v) :
    Provable T (iff ℒₒᵣ (subst ℒₒᵣ v (qqToPrenex Γ s θ))
      (subst ℒₒᵣ v (qqToPrenex Γ (s + 1) (subst ℒₒᵣ (bvarVec 1 (k + s)) θ)))) := by
  obtain ⟨Γ', e⟩ := exists_qqToPrenex_succ_eq Γ s (subst ℒₒᵣ (bvarVec 1 (k + s)) θ)
  have hθ' : (ℒₒᵣ).IsSemisentence (k + s + 1) (subst ℒₒᵣ (bvarVec 1 (k + s)) θ) :=
    hθ.subst (IsSemitermVec.bvarVec (by rw [add_comm])) (termShiftVec_bvarVec _ _)
  rw [e]
  apply provable_iff_subst_qqToPrenex s hθ (by cases Γ' <;> simpa using hθ') _ hv
  intro w hw
  have hq : subst ℒₒᵣ w (qqQuant Γ' (subst ℒₒᵣ (bvarVec 1 (k + s)) θ)) =
      qqQuant Γ' (subst ℒₒᵣ w θ) := by
    cases Γ' <;> simp [hθ'.isSemiformula.isUFormula,
      subst_qVec_subst_bvarVec_one hθ.isSemiformula hw]
  rw [hq]
  exact provable_iff_qqQuant (hθ.isSemiformula.subst hw) Γ'

/-- `Z(0, p⃗) → ∀x (Z(x, p⃗) → Z(x + 1, p⃗)) → ∀x Z(x, p⃗)`, where the bound variable `0` of `Z` is
the induction variable and its bound variables `1, …, m` are the parameters `p⃗`. -/
noncomputable def inductionBody (m Z : V) : V :=
  imp ℒₒᵣ (subst ℒₒᵣ (numeral 0 ∷ bvarVec 0 m) Z)
    (imp ℒₒᵣ (^∀ imp ℒₒᵣ Z (subst ℒₒᵣ ((^#0 ^+ numeral 1) ∷ bvarVec 1 m) Z)) (^∀ Z))

section inductionBody

variable {m Z : V}

private lemma isSemitermVec_numeral_zero_cons :
    IsSemitermVec ℒₒᵣ (m + 1) m (numeral 0 ∷ bvarVec 0 m) :=
  IsSemitermVec.cons_iff.mpr ⟨numeral_semiterm _ _, IsSemitermVec.bvarVec (by simp)⟩

private lemma isSemitermVec_succ_cons :
    IsSemitermVec ℒₒᵣ (m + 1) (m + 1) ((^#0 ^+ numeral 1) ∷ bvarVec 1 m) :=
  IsSemitermVec.cons_iff.mpr ⟨by simp [Arithmetic.qqAdd], IsSemitermVec.bvarVec (by rw [add_comm])⟩

lemma isSemisentence_inductionBody (hZ : (ℒₒᵣ).IsSemisentence (m + 1) Z) :
    (ℒₒᵣ).IsSemisentence m (inductionBody m Z) := by
  have hb₀ := (IsSemitermVec.bvarVec (L := ℒₒᵣ) (by simp : 0 + m ≤ m)).isUTerm
  have hb₁ := (IsSemitermVec.bvarVec (L := ℒₒᵣ) (by rw [add_comm] : 1 + m ≤ m + 1)).isUTerm
  have h₀ := hZ.subst isSemitermVec_numeral_zero_cons (by
    rw [termShiftVec_cons (numeral_semiterm 0 0).isUTerm hb₀, Arithmetic.numeral_shift,
      termShiftVec_bvarVec])
  have h₁ := hZ.subst isSemitermVec_succ_cons (by
    rw [termShiftVec_cons (IsSemitermVec.cons_iff.mp (isSemitermVec_succ_cons (m := m))).1.isUTerm
      hb₁, termShift_succ_bvar_zero, termShiftVec_bvarVec])
  exact Language.IsSemisentence.imp_iff.mpr ⟨h₀, Language.IsSemisentence.imp_iff.mpr
    ⟨Language.IsSemisentence.all_iff.mpr (Language.IsSemisentence.imp_iff.mpr ⟨hZ, h₁⟩),
      Language.IsSemisentence.all_iff.mpr hZ⟩⟩

lemma subst_fvarVec_inductionBody (hZ : IsSemiformula ℒₒᵣ (m + 1) Z) :
    subst ℒₒᵣ (fvarVec m) (inductionBody m Z) =
      indBodyVal (subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) Z) := by
  have hf : IsSemitermVec ℒₒᵣ m 0 (fvarVec m) := isSemitermVec_fvarVec m 0
  have hq : IsSemitermVec ℒₒᵣ (m + 1) 1 (qVec ℒₒᵣ (fvarVec m)) := by simpa using hf.qVec
  have hb₀ : IsSemitermVec ℒₒᵣ m m (bvarVec 0 m) := IsSemitermVec.bvarVec (by simp)
  have hb₁ : IsSemitermVec ℒₒᵣ m (m + 1) (bvarVec 1 m) := IsSemitermVec.bvarVec (by rw [add_comm])
  have ht := (IsSemitermVec.cons_iff.mp (isSemitermVec_succ_cons (m := (0 : V)))).1
  have h₀ : subst ℒₒᵣ (fvarVec m) (subst ℒₒᵣ (numeral 0 ∷ bvarVec 0 m) Z) =
      subst ℒₒᵣ (numeral 0 ∷ fvarVec m) Z := by
    rw [substs_substs hZ hf isSemitermVec_numeral_zero_cons,
      termSubstVec_cons (numeral_semiterm 0 0).isUTerm hb₀.isUTerm, Arithmetic.numeral_substs hf]
    congr 2
    apply nth_ext' m (by simp [hb₀.isUTerm]) hf.lh
    intro i hi
    rw [nth_termSubstVec hb₀.isUTerm hi, nth_bvarVec 0 m i hi, termSubst_bvar, zero_add]
  have h₁ : subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) (subst ℒₒᵣ ((^#0 ^+ numeral 1) ∷ bvarVec 1 m) Z) =
      subst ℒₒᵣ ((^#0 ^+ numeral 1) ∷ fvarVec m) Z := by
    rw [substs_substs hZ hq isSemitermVec_succ_cons, termSubstVec_cons ht.isUTerm hb₁.isUTerm,
      termSubst_eq_self (by simpa using ht) (by simp [nth_qVec_zero])]
    congr 2
    apply nth_ext' m (by simp [hb₁.isUTerm]) hf.lh
    intro i hi
    rw [nth_termSubstVec hb₁.isUTerm hi, nth_bvarVec 1 m i hi, termSubst_bvar, add_comm,
      nth_qVec_succ hf.isUTerm hi, nth_fvarVec m i hi, termBShift_fvar]
  have hX := hZ.subst isSemitermVec_numeral_zero_cons
  have hY := hZ.subst isSemitermVec_succ_cons
  have hZY := IsSemiformula.imp.mpr ⟨hZ, hY⟩
  have hA₁ : IsSemiformula ℒₒᵣ m (^∀ imp ℒₒᵣ Z _) := IsSemiformula.all.mpr hZY
  have hA₂ : IsSemiformula ℒₒᵣ m (^∀ Z) := IsSemiformula.all.mpr hZ
  rw [inductionBody, subst_imp hf hX (IsSemiformula.imp.mpr ⟨hA₁, hA₂⟩), subst_imp hf hA₁ hA₂,
    substs_all hZY.isUFormula, substs_all hZ.isUFormula, subst_imp hq hZ hY, h₀, h₁, indBodyVal,
    coe_substCode_zero, coe_substCode_succ]
  have e₀ : SemitermVec.val (![Arithmetic.typedNumeral 0] : SemitermVec V ℒₒᵣ 1 0) =
      ?[numeral 0] := by simp
  have e₁ : SemitermVec.val
      (![Semiterm.bvar 0 + Arithmetic.typedNumeral 1] : SemitermVec V ℒₒᵣ 1 1) =
      ?[^#0 ^+ numeral 1] := by simp
  rw [e₀, e₁, subst_subst_qVec_fvarVec hZ (numeral_semiterm 2 0),
    subst_subst_qVec_fvarVec hZ (by
      rw [← one_add_one_eq_two]
      exact (IsSemitermVec.cons_iff.mp (isSemitermVec_succ_cons (m := (1 : V)))).1)]

end inductionBody

lemma tprovable_indFormula_imp_indFormula {K K' : Semiformula V ℒₒᵣ 1}
    (h : T.internalize V ⊢ ∀¹ (K 🡘 K')) :
    T.internalize V ⊢ indFormula K' 🡒 indFormula K := by
  have h₀ := TProof.specialize! h (Arithmetic.typedNumeral 0)
  have hs := TProof.shift! h
  simp only [Semiformula.shift_all, Semiformula.shift_iff] at hs
  have h₁ := TProof.specialize! hs (Semiterm.fvar 0)
  have h₂ := TProof.specialize! hs (Semiterm.fvar 0 + Arithmetic.typedNumeral 1)
  simp only [Semiformula.substs_imply] at h₀ h₁ h₂
  have h₃ : T.internalize V ⊢
      ∀¹ ((K 🡒 K.subst ![Semiterm.bvar 0 + Arithmetic.typedNumeral 1]) 🡘
        (K' 🡒 K'.subst ![Semiterm.bvar 0 + Arithmetic.typedNumeral 1])) := by
    apply TProof.all!
    have h : T.internalize V ⊢
        (K.shift.subst ![Semiterm.fvar 0] 🡒
            K.shift.subst ![Semiterm.fvar 0 + Arithmetic.typedNumeral 1]) 🡘
          (K'.shift.subst ![Semiterm.fvar 0] 🡒
            K'.shift.subst ![Semiterm.fvar 0 + Arithmetic.typedNumeral 1]) := by
      cl_prover [h₁, h₂]
    simpa [Semiformula.free, Semiformula.shift_substs, Semiformula.substs_substs] using h
  have h₄ := tprovable_all_iff_all K K' ⨀ h
  have h₅ := tprovable_all_iff_all _ _ ⨀ h₃
  unfold indFormula
  cl_prover [h₀, h₄, h₅]

/-- Every axiom of `𝗜𝚺 s` is provable in `𝗜𝚺 (s + 1)`. -/
lemma provable_ISigma_succ_of_mem_axiomClass {s : ℕ} {p : V} (hp : p ∈ (𝗜𝚺s).axiomClass)
    (hpf : (ℒₒᵣ).IsSentence p) : Provable (𝗜𝚺 (s + 1)) p := by
  rcases InductionOnPrenexHierarchy.mem_axiomClass_iff.mp hp with h | h
  · apply Derivable.toProvable
    apply Derivable.by_axm (by simp [hpf.isSemiformula]) p (by simp) hpf
      (InductionOnPrenexHierarchy.mem_axiomClass_iff.mpr (Or.inl h))
  obtain ⟨b, K, rfl, hU, hKs, hKS, hsub⟩ := h
  obtain ⟨m, hbv⟩ : ∃ m, bv ℒₒᵣ b = m := ⟨_, rfl⟩
  rw [hbv] at hpf hsub ⊢
  have hbs : (ℒₒᵣ).IsSemisentence m b := by
    apply isSemisentence_iff.mpr ⟨hbv ▸ hU.isSemiformula, ?_⟩
    rw [← freeVariables_qqAlls hU m]
    exact hpf.freeVariables_eq
  have hfv := isSemitermVec_fvarVec (L := ℒₒᵣ) m 0
  have hsub₀ := hsub
  rw [show indBodyVal K = _ ^⋎ (_ ^⋎ ^∀ K) from rfl] at hsub
  obtain ⟨b₁, b₂, rfl, -, h₂⟩ := exists_eq_or_of_subst_eq hU hsub
  obtain ⟨b₃, b₄, rfl, -, h₄⟩ := exists_eq_or_of_subst_eq (IsUFormula.or.mp hU).2 h₂
  obtain ⟨Z, rfl, hZK⟩ := exists_eq_all_of_subst_eq (IsUFormula.or.mp (IsUFormula.or.mp hU).2).2 h₄
  have hZs : (ℒₒᵣ).IsSemisentence (m + 1) Z :=
    Language.IsSemisentence.all_iff.mp (Language.IsSemisentence.or_iff.mp
      (Language.IsSemisentence.or_iff.mp hbs).2).2
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp <|
    IsPrenexHierarchy.of_subst hfv.qVec hZs.isSemiformula (hZK ▸ hKS)
  set b := b₁ ^⋎ b₃ ^⋎ ^∀ qqToPrenex 𝚺 s θ
  have hθs : (ℒₒᵣ).IsSemisentence (m + 1 + s) θ := by
    apply Language.IsSemisentence.of_shift_eq (isSemiformula_qqToPrenex.mp hZs.isSemiformula)
    have := hZs.shift_eq
    rwa [shift_qqToPrenex (isUFormula_qqToPrenex.mp hZs.isSemiformula.isUFormula),
      qqToPrenex_inj] at this
  have hbv₁ : IsSemitermVec ℒₒᵣ (m + 1 + s) (m + 1 + s + 1) (bvarVec 1 (m + 1 + s)) :=
    IsSemitermVec.bvarVec (by rw [add_comm])
  set θ' := subst ℒₒᵣ (bvarVec 1 (m + 1 + s)) θ
  have hθ's : (ℒₒᵣ).IsSemisentence (m + 1 + s + 1) θ' :=
    hθs.subst hbv₁ (termShiftVec_bvarVec _ _)
  set Z' := qqToPrenex 𝚺 (s + 1) θ'
  have hZ's : (ℒₒᵣ).IsSemisentence (m + 1) Z' := by
    apply Language.IsSemisentence.of_shift_eq (isSemiformula_qqToPrenex.mpr (by
      simpa [add_assoc] using hθ's.isSemiformula))
    rw [shift_qqToPrenex hθ's.isSemiformula.isUFormula, hθ's.shift_eq]
  have hZ'p : IsPrenexHierarchy 𝚺 (s + 1) Z' :=
    isPrenexHierarchy_iff_exists_qqToPrenex.mpr ⟨θ', rfl, hθ.subst hbv₁ hθs.isSemiformula⟩
  set b' := inductionBody m Z'
  have hb's : (ℒₒᵣ).IsSemisentence m b' := isSemisentence_inductionBody hZ's
  set m₀ := bv ℒₒᵣ b'
  have hm₀ : m₀ ≤ m := hb's.isSemiformula.bv_le
  have hb'₀ : (ℒₒᵣ).IsSemisentence m₀ b' :=
    .of_shift_eq hb's.isSemiformula.isUFormula.isSemiformula hb's.shift_eq
  set K' := subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) Z'
  have hK's : IsSemiformula ℒₒᵣ 1 K' := by simpa using hZ's.isSemiformula.subst hfv.qVec
  have hsub' : subst ℒₒᵣ (fvarVec m₀) b' = indBodyVal K' := by
    rw [subst_congr hb'₀.isSemiformula (isSemitermVec_fvarVec m₀ 0).isUTerm hfv.isUTerm le_rfl hm₀
      fun i hi ↦ by rw [nth_fvarVec m₀ i hi, nth_fvarVec m i (lt_of_lt_of_le hi hm₀)]]
    exact subst_fvarVec_inductionBody hZ's.isSemiformula
  have hax : Provable (𝗜𝚺 (s + 1)) (qqAlls b' m) := by
    have hp' : (ℒₒᵣ).IsSentence (qqAlls b' m₀) :=
      Language.IsSemisentence.qqAlls (by simpa using hb'₀)
    have hax₀ : Provable (𝗜𝚺 (s + 1)) (qqAlls b' m₀) := by
      apply Derivable.toProvable
      apply Derivable.by_axm (by simp [hp'.isSemiformula]) (qqAlls b' m₀) (by simp)
      · exact hp'
      exact InductionOnPrenexHierarchy.mem_axiomClass_iff.mpr (Or.inr ⟨b', K', rfl,
        hb'₀.isSemiformula.isUFormula, hK's,
        IsPrenexHierarchy.subst hfv.qVec hZ's.isSemiformula hZ'p, hsub'⟩)
    rw [← add_tsub_cancel_of_le hm₀, qqAlls_add]
    exact Provable.qqAlls_of_isSentence hp' hax₀ _
  let Kt : Semiformula V ℒₒᵣ 1 := ⟨K, by simpa using hKs⟩
  let K't : Semiformula V ℒₒᵣ 1 := ⟨K', by simpa using hK's⟩
  have hiff : Provable (𝗜𝚺 (s + 1)) (iff ℒₒᵣ (free ℒₒᵣ K) (free ℒₒᵣ K')) := by
    rw [← hZK, free_subst_qVec hfv hZs, free_subst_qVec hfv hZ's]
    exact provable_iff_subst_qqToPrenex_succ 𝚺 s hθs (by simp [hfv.termShiftVec])
  have hall : (𝗜𝚺 (s + 1)).internalize V ⊢ ∀¹ (Kt 🡘 K't) := TProof.all! (by
    simpa only [tprovable_iff_provable, Semiformula.free_iff, Semiformula.val_iff,
      Semiformula.free_val] using hiff : (𝗜𝚺 (s + 1)).internalize V ⊢ (Kt 🡘 K't).free)
  have hd : Derivable (𝗜𝚺 (s + 1))
      (insert (neg ℒₒᵣ (subst ℒₒᵣ (fvarVec m) b')) ({subst ℒₒᵣ (fvarVec m) b} : V)) := by
    have e₁ : indBodyVal K' = (indFormula K't).val := indBodyVal_val K't
    have e₂ : indBodyVal K = (indFormula Kt).val := indBodyVal_val Kt
    rw [subst_fvarVec_inductionBody hZ's.isSemiformula, hsub₀, e₁, e₂]
    have h := Derivable.of_tprovable_imp (s := {neg ℒₒᵣ (indFormula K't).val})
      (tprovable_indFormula_imp_indFormula hall)
      (Derivable.em (by simp) (indFormula K't).val (by simp) (by simp))
    exact h.ofSetEq fun x ↦ by simp; tauto
  apply Derivable.toProvable
  rw [← singleton_eq_insert]
  apply Derivable.cut (qqAlls b' m) _ (Derivable.neg_qqAlls_qqAlls hbs hb's hd)
  have hf {c : V} (hc : (ℒₒᵣ).IsSemisentence m c) : IsFormula ℒₒᵣ (qqAlls c m) :=
    IsSemiformula.qqAlls (by simpa using hc.isSemiformula)
  apply Derivable.wk (by simp [hf hbs, hf hb's]) _ hax.toDerivable
  intro x hx
  simp_all

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping FFL.Entailment

theorem ISigma.provable_standardProvability_imp_succ (s : ℕ) (σ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ (𝗜𝚺 s).standardProvability σ 🡒 (𝗜𝚺 (s + 1)).standardProvability σ :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff, standardProvability_def] using fun hp ↦
      (Derivable.of_forall_provable (fun _ hp hpf ↦ provable_ISigma_succ_of_mem_axiomClass hp hpf)
        hp.toDerivable).toProvable

theorem ISigma.provable_standardProvability_imp_of_le {m n : ℕ} (h : m ≤ n)
    (σ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ (𝗜𝚺 m).standardProvability σ 🡒 (𝗜𝚺 n).standardProvability σ := by
  induction h with
  | refl => cl_prover
  | step _ ih => exact C_trans ih (ISigma.provable_standardProvability_imp_succ _ σ)

/-- `𝗜𝚺₁` proves that the consistency of `T` implies each `𝚷ᴬ₁` sentence provable in `T`. The class
is the broad one, closed under bounded quantifiers and Boolean combinations. -/
lemma provable_consistent_imp_of_provable {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗣𝗔⁻ ⪯ T]
    {π : ArithmeticSentence} (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) (h : T ⊢ π) :
    𝗜𝚺₁ ⊢ T.consistent.val 🡒 π := by
  have : T.standardProvability.FormalizedCompleteOn (∼π) :=
    ⟨provable_sigma_one_complete (by simpa using hπ.neg)⟩
  have h₁ : 𝗜𝚺₁ ⊢ T.consistent.val 🡒 T.standardProvability π 🡒 π :=
    T.standardProvability.localReflection_of_con
  have h₂ : 𝗜𝚺₁ ⊢ T.standardProvability π := T.standardProvability.D1 h
  cl_prover [h₁, h₂]

end FFL.FirstOrder.Arithmetic
