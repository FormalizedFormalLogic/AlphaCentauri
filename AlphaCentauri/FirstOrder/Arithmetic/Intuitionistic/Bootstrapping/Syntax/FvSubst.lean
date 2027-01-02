module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Substitution
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Depth
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.FreeVariables
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Proof.Basic

/-!
# Substitution of free variables on codes of intuitionistic formulas

The simultaneous substitution of terms for free variables on codes of intuitionistic formulas and
on finite sets of them, and how it commutes with the other operations on codes.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

-- `definability` cannot use the case distinction on the right-hand side.
attribute [-simp] termFvSubst_fvar

/-! ### Terms -/

section term

variable {n m k t v w w' x : V}

lemma lt_of_mem_termFreeVariables (ht : IsUTerm L t) : ∀ x ∈ termFreeVariables L t, x < t := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x => simp
  | func k f v hf hv ih =>
    intro x hx
    obtain ⟨i, hi, hx⟩ : ∃ i < k, x ∈ termFreeVariables L v.[i] := by
      rw [termFreeVariables_func hf hv] at hx
      obtain ⟨i, hi, hx⟩ := mem_listUnion_iff.mp hx
      rw [len_termFreeVariablesVec hv] at hi
      exact ⟨i, hi, by rwa [nth_termFreeVariablesVec hv hi] at hx⟩
    exact lt_trans (ih i hi x hx) (nth_lt_qqFunc_of_lt (by rwa [← hv.lh]))

lemma mem_termFreeVariables_func_iff {f : V} (hf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    x ∈ termFreeVariables L (^func k f v) ↔ ∃ i < k, x ∈ termFreeVariables L v.[i] := by
  grind

@[grind =]
lemma mem_termFreeVariables_termShift_iff (ht : IsUTerm L t) :
    x ∈ termFreeVariables L (termShift L t) ↔ ∃ y ∈ termFreeVariables L t, x = y + 1 := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar y => simp
  | func k f v hf hv ih =>
    rw [termShift_func hf hv, mem_termFreeVariables_func_iff hf hv.termShiftVec]
    simp only [mem_termFreeVariables_func_iff hf hv]
    constructor
    · rintro ⟨i, hi, h⟩
      rw [nth_termShiftVec hv hi, ih i hi] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact ⟨y, ⟨i, hi, hy⟩, rfl⟩
    · rintro ⟨y, ⟨i, hi, hy⟩, rfl⟩
      exact ⟨i, hi, by rw [nth_termShiftVec hv hi, ih i hi]; exact ⟨y, hy, rfl⟩⟩

lemma termFvSubst_congr (ht : IsUTerm L t)
    (h : ∀ x ∈ termFreeVariables L t, termFvSubst L w ^&x = termFvSubst L w' ^&x) :
    termFvSubst L w t = termFvSubst L w' t := by
  revert h
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x => simp
  | func k f v hf hv ih =>
    intro h
    rw [termFvSubst_func hf hv, termFvSubst_func hf hv]
    congr 1
    apply nth_ext' k (by simp [hv]) (by simp [hv])
    intro i hi
    rw [nth_termFvSubstVec hv hi, nth_termFvSubstVec hv hi]
    exact ih i hi fun x hx ↦ h x <| (mem_termFreeVariables_func_iff hf hv).mpr ⟨i, hi, hx⟩

@[simp, grind =]
lemma termFvSubst_nil (ht : IsUTerm L t) : termFvSubst L 0 t = t := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x => simp [termFvSubst_fvar]
  | func k f v hf hv ih =>
    rw [termFvSubst_func hf hv]
    congr 1
    apply nth_ext' k (by simp [hv]) hv.lh.symm
    intro i hi
    rw [nth_termFvSubstVec hv hi, ih i hi]

lemma termFvSubst_eq_self' (ht : IsUTerm L t)
    (h : ∀ x ∈ termFreeVariables L t, termFvSubst L w ^&x = ^&x) : termFvSubst L w t = t := by
  rw [termFvSubst_congr (w' := 0) ht (by simpa using h), termFvSubst_nil ht]

@[simp]
lemma termFvSubst_fvarVec_fvar (k x : V) : termFvSubst L (fvarVec k) ^&x = ^&x := by
  by_cases h : x < k <;> simp [termFvSubst_fvar, h, nth_fvarVec]

@[simp, grind =]
lemma termFvSubst_fvarVec (ht : IsUTerm L t) : termFvSubst L (fvarVec k) t = t :=
  termFvSubst_eq_self' ht (by simp)

@[simp]
lemma termFvSubst_numeral (w x : V) :
    termFvSubst ℒₒᵣ w (Arithmetic.numeral x) = Arithmetic.numeral x :=
  (Language.IsClosedSemiterm.numeral 0 x).termFvSubst_eq_self

lemma termFvSubst_termShift_eq (ht : IsUTerm L t)
    (h : ∀ x ∈ termFreeVariables L t, termFvSubst L w ^&(x + 1) = termFvSubst L w' ^&x) :
    termFvSubst L w (termShift L t) = termFvSubst L w' t := by
  revert h
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x => simp
  | func k f v hf hv ih =>
    intro h
    rw [termShift_func hf hv, termFvSubst_func hf hv.termShiftVec, termFvSubst_func hf hv]
    congr 1
    apply nth_ext' k (by simp [hv]) (by simp [hv])
    intro i hi
    rw [nth_termFvSubstVec hv.termShiftVec hi, nth_termShiftVec hv hi, nth_termFvSubstVec hv hi]
    exact ih i hi fun x hx ↦ h x <| (mem_termFreeVariables_func_iff hf hv).mpr ⟨i, hi, hx⟩

lemma termShift_termFvSubst_of_lt {n : V} (hw : IsSemitermVec L (len w) 0 w)
    (ht : IsSemiterm L n t) (h : ∀ x ∈ termFreeVariables L t, x < len w) :
    termShift L (termFvSubst L w t) = termFvSubst L (termShiftVec L (len w) w) t := by
  rw [termShift_termFvSubst (hw.weaken zero_le) ht]
  apply termFvSubst_termShift_eq ht.isUTerm
  intro x hx
  simp [termFvSubst_fvar, h x hx, hw.isUTerm]

lemma termFvSubst_termFvSubst (hv : IsSemitermVec L (len v) 0 v) (ht : IsUTerm L t)
    (h : ∀ x ∈ termFreeVariables L t,
      termFvSubst L w (termFvSubst L v ^&x) = termFvSubst L w' ^&x) :
    termFvSubst L w (termFvSubst L v t) = termFvSubst L w' t := by
  revert h
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x =>
    intro h
    exact h x (by simp)
  | func k f r hf hr ih =>
    intro h
    have hr' := hv.isUTerm.termFvSubstVec hr
    rw [termFvSubst_func hf hr, termFvSubst_func hf hr', termFvSubst_func hf hr]
    congr 1
    apply nth_ext' k (by simp [hr']) (by simp [hr])
    intro i hi
    rw [nth_termFvSubstVec hr' hi, nth_termFvSubstVec hr hi, nth_termFvSubstVec hr hi]
    exact ih i hi fun x hx ↦ h x <| (mem_termFreeVariables_func_iff hf hr).mpr ⟨i, hi, hx⟩

lemma termFvSubstVec_matrixToVec {k : ℕ} {t : Fin k → V} (ht : ∀ i, IsUTerm L (t i)) :
    termFvSubstVec L (k : V) w (matrixToVec t) = matrixToVec fun i ↦ termFvSubst L w (t i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := termFvSubstVec_cons (w := w) (ht 0) (isUTermVec_matrixToVec fun i ↦ ht i.succ)
    simpa [Matrix.vecHead, Matrix.vecTail, Function.comp_def, ih fun i ↦ ht i.succ] using h

@[simp, grind =]
lemma termFreeVariables_termBShift (ht : IsUTerm L t) :
    termFreeVariables L (termBShift L t) = termFreeVariables L t := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x => simp
  | func k f v hf hv ih =>
    apply mem_ext
    intro x
    rw [termBShift_func hf hv, mem_termFreeVariables_func_iff hf hv.termBShiftVec,
      mem_termFreeVariables_func_iff hf hv]
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    rw [nth_termBShiftVec hv hi, ih i hi]

lemma mem_termFreeVariables_termSubst (hw : IsSemitermVec L n m w) (ht : IsSemiterm L n t) :
    ∀ x ∈ termFreeVariables L (termSubst L w t),
      x ∈ termFreeVariables L t ∨ ∃ i < n, x ∈ termFreeVariables L w.[i] := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    intro x hx
    exact .inr ⟨z, hz, by simpa using hx⟩
  | fvar x => simp
  | func k f v hf hv ih =>
    intro x hx
    rw [termSubst_func hf hv.isUTerm,
      mem_termFreeVariables_func_iff hf (hw.termSubstVec hv).isUTerm] at hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [nth_termSubstVec hv.isUTerm hi] at hx
    exact (ih i hi x hx).imp_left fun h ↦
      (mem_termFreeVariables_func_iff hf hv.isUTerm).mpr ⟨i, hi, h⟩

end term

/-! ### Substitution in a formula -/

namespace FvSubstᵢ

variable (L)

noncomputable def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y w k R v. ∃ v', !(termFvSubstVecGraph L) v' k w v ∧ !qqRelDef y k R v'”
  falsum := .mkSigma “y w. !qqFalsumDef y”
  and := .mkSigma “y w p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y w p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  imp := .mkSigma “y w p₁ p₂ y₁ y₂. !qqImpDef y y₁ y₂”
  all := .mkSigma “y w p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqAllDef y y₁”
  exs := .mkSigma “y w p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”

noncomputable def construction : UformulaRec1ᵢ.Construction V (blueprint L) where
  rel w := fun k R v ↦ ^rel k R (termFvSubstVec L k w v)
  falsum _ := ^⊥
  and _ := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or _ := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  imp _ := fun _ _ y₁ y₂ ↦ y₁ ^🡒 y₂
  all _ := fun _ ys ↦ ^∀ ys.[0]
  exs _ := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end FvSubstᵢ

open FvSubstᵢ

variable (L)

/-- The formula with code `p` with the entries of `w` substituted for the free variables `&x` with
`x < len w`, the intuitionistic counterpart of `fvSubst`. -/
noncomputable def fvSubstᵢ (w p : V) : V := (FvSubstᵢ.construction L).result L w p

noncomputable def fvSubstᵢGraph : 𝚺ᴬ₁.Semisentence 3 := (blueprint L).result L

variable {L}

instance fvSubstᵢ.defined : 𝚺ᴬ₁-Function₂[V] fvSubstᵢ L via fvSubstᵢGraph L :=
  (FvSubstᵢ.construction L).result_defined

instance fvSubstᵢ.definable : 𝚺ᴬ₁-Function₂[V] fvSubstᵢ L := fvSubstᵢ.defined.to_definable

instance fvSubstᵢ.definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Function₂[V] fvSubstᵢ L :=
  fvSubstᵢ.definable.of_sigmaOne

variable {n m k w w' p q s t v x : V}

@[simp, grind =]
lemma fvSubstᵢ_rel {R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    fvSubstᵢ L w (^rel k R v) = ^rel k R (termFvSubstVec L k w v) := by
  simp [fvSubstᵢ, hR, hv, FvSubstᵢ.construction]

@[simp, grind =]
lemma fvSubstᵢ_falsum (w : V) : fvSubstᵢ L w ^⊥ = ^⊥ := by
  simp [fvSubstᵢ, FvSubstᵢ.construction]

@[simp, grind =]
lemma fvSubstᵢ_and (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    fvSubstᵢ L w (p ^⋏ q) = fvSubstᵢ L w p ^⋏ fvSubstᵢ L w q := by
  simp [fvSubstᵢ, hp, hq, FvSubstᵢ.construction]

@[simp, grind =]
lemma fvSubstᵢ_or (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    fvSubstᵢ L w (p ^⋎ q) = fvSubstᵢ L w p ^⋎ fvSubstᵢ L w q := by
  simp [fvSubstᵢ, hp, hq, FvSubstᵢ.construction]

@[simp, grind =]
lemma fvSubstᵢ_imp (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    fvSubstᵢ L w (p ^🡒 q) = fvSubstᵢ L w p ^🡒 fvSubstᵢ L w q := by
  simp [fvSubstᵢ, hp, hq, FvSubstᵢ.construction]

@[simp, grind =]
lemma fvSubstᵢ_all (hp : IsUFormulaᵢ L p) : fvSubstᵢ L w (^∀ p) = ^∀ (fvSubstᵢ L w p) := by
  simp [fvSubstᵢ, hp, FvSubstᵢ.construction]

@[simp, grind =]
lemma fvSubstᵢ_exs (hp : IsUFormulaᵢ L p) : fvSubstᵢ L w (^∃ p) = ^∃ (fvSubstᵢ L w p) := by
  simp [fvSubstᵢ, hp, FvSubstᵢ.construction]

lemma lt_of_mem_freeVariablesᵢ (hp : IsUFormulaᵢ L p) : ∀ x ∈ freeVariablesᵢ L p, x < p := by
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv =>
    intro x hx
    rw [freeVariablesᵢ_rel hR hv] at hx
    obtain ⟨i, hi, hx⟩ := mem_listUnion_iff.mp hx
    rw [len_termFreeVariablesVec hv] at hi
    rw [nth_termFreeVariablesVec hv hi] at hx
    exact lt_trans (lt_of_mem_termFreeVariables (hv.nth hi) x hx)
      (nth_lt_qqRel_of_lt (by rwa [← hv.lh]))
  | falsum => simp
  | and p q hp hq ihp ihq =>
    intro x hx
    rcases (by simpa [hp, hq] using hx : x ∈ freeVariablesᵢ L p ∨ x ∈ freeVariablesᵢ L q) with h | h
    · exact lt_trans (ihp x h) (by simp)
    · exact lt_trans (ihq x h) (by simp)
  | or p q hp hq ihp ihq =>
    intro x hx
    rcases (by simpa [hp, hq] using hx : x ∈ freeVariablesᵢ L p ∨ x ∈ freeVariablesᵢ L q) with h | h
    · exact lt_trans (ihp x h) (by simp)
    · exact lt_trans (ihq x h) (by simp)
  | imp p q hp hq ihp ihq =>
    intro x hx
    rcases (by simpa [hp, hq] using hx : x ∈ freeVariablesᵢ L p ∨ x ∈ freeVariablesᵢ L q) with h | h
    · exact lt_trans (ihp x h) (by simp)
    · exact lt_trans (ihq x h) (by simp)
  | all p hp ih =>
    intro x hx
    exact lt_trans (ih x (by simpa [hp] using hx)) (by simp)
  | exs p hp ih =>
    intro x hx
    exact lt_trans (ih x (by simpa [hp] using hx)) (by simp)

lemma mem_freeVariablesᵢ_rel_iff {R x : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    x ∈ freeVariablesᵢ L (^rel k R v) ↔ ∃ i < k, x ∈ termFreeVariables L v.[i] := by
  grind

@[simp, grind =>]
lemma IsSemiformulaᵢ.fvSubst (hw : IsSemitermVec L (len w) 0 w) (hp : IsSemiformulaᵢ L n p) :
    IsSemiformulaᵢ L n (fvSubstᵢ L w p) := by
  induction hp using IsSemiformulaᵢ.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv => simp [hR, hv.isUTerm, (hw.weaken zero_le).termFvSubstVec hv]
  | falsum => simp
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq | imp n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp, ihq]
  | all n p hp ih | exs n p hp ih => simp [hp.isUFormulaᵢ, ih]

@[grind =>]
lemma depthᵢ_fvSubstᵢ (hw : IsSemitermVec L (len w) 0 w) (hp : IsSemiformulaᵢ L n p) :
    depthᵢ L (fvSubstᵢ L w p) = depthᵢ L p := by
  induction hp using IsSemiformulaᵢ.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv => simp [hR, hv.isUTerm, hw.isUTerm.termFvSubstVec hv.isUTerm]
  | falsum => simp
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq | imp n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.fvSubst hw).isUFormulaᵢ, (hq.fvSubst hw).isUFormulaᵢ,
      ihp, ihq]
  | all n p hp ih | exs n p hp ih => simp [hp.isUFormulaᵢ, (hp.fvSubst hw).isUFormulaᵢ, ih]

@[grind =]
lemma mem_freeVariablesᵢ_shiftᵢ_iff {x : V} (hp : IsUFormulaᵢ L p) :
    x ∈ freeVariablesᵢ L (shiftᵢ L p) ↔ ∃ y ∈ freeVariablesᵢ L p, x = y + 1 := by
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv =>
    rw [shiftᵢ_rel hR hv, mem_freeVariablesᵢ_rel_iff hR hv.termShiftVec]
    simp only [mem_freeVariablesᵢ_rel_iff hR hv]
    constructor
    · rintro ⟨i, hi, h⟩
      rw [nth_termShiftVec hv hi, mem_termFreeVariables_termShift_iff (hv.nth hi)] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact ⟨y, ⟨i, hi, hy⟩, rfl⟩
    · rintro ⟨y, ⟨i, hi, hy⟩, rfl⟩
      use i, hi
      rw [nth_termShiftVec hv hi, mem_termFreeVariables_termShift_iff (hv.nth hi)]
      exact ⟨y, hy, rfl⟩
  | falsum => simp
  | and p q hp hq ihp ihq | or p q hp hq ihp ihq | imp p q hp hq ihp ihq =>
    simp [hp, hq, ihp, ihq, or_and_right, exists_or]
  | all p hp ih | exs p hp ih => simp [hp, ih]

lemma fvSubstᵢ_congr (hp : IsUFormulaᵢ L p)
    (h : ∀ x ∈ freeVariablesᵢ L p, termFvSubst L w ^&x = termFvSubst L w' ^&x) :
    fvSubstᵢ L w p = fvSubstᵢ L w' p := by
  revert h
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv =>
    intro h
    rw [fvSubstᵢ_rel hR hv, fvSubstᵢ_rel hR hv]
    congr 1
    apply nth_ext' k (by simp [hv]) (by simp [hv])
    intro i hi
    rw [nth_termFvSubstVec hv hi, nth_termFvSubstVec hv hi]
    exact termFvSubst_congr (hv.nth hi) fun x hx ↦
      h x <| (mem_freeVariablesᵢ_rel_iff hR hv).mpr ⟨i, hi, hx⟩
  | falsum => simp
  | and p q hp hq ihp ihq | or p q hp hq ihp ihq | imp p q hp hq ihp ihq =>
    intro h
    simp only [freeVariablesᵢ_and hp hq, freeVariablesᵢ_or hp hq, freeVariablesᵢ_imp hp hq,
      mem_cup_iff, or_imp, forall_and] at h
    simp [hp, hq, ihp h.1, ihq h.2]
  | all p hp ih | exs p hp ih =>
    intro h
    simp only [freeVariablesᵢ_all hp, freeVariablesᵢ_exs hp] at h
    simp [hp, ih h]

@[simp, grind =]
lemma fvSubstᵢ_nil (hp : IsUFormulaᵢ L p) : fvSubstᵢ L 0 p = p := by
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv =>
    rw [fvSubstᵢ_rel hR hv]
    congr 1
    apply nth_ext' k (by simp [hv]) hv.lh.symm
    intro i hi
    rw [nth_termFvSubstVec hv hi, termFvSubst_nil (hv.nth hi)]
  | _ => simp_all

lemma fvSubstᵢ_eq_self (hp : IsUFormulaᵢ L p)
    (h : ∀ x ∈ freeVariablesᵢ L p, termFvSubst L w ^&x = ^&x) : fvSubstᵢ L w p = p := by
  rw [fvSubstᵢ_congr (w' := 0) hp (by simpa using h), fvSubstᵢ_nil hp]

@[simp, grind =]
lemma fvSubstᵢ_fvarVec (hp : IsUFormulaᵢ L p) : fvSubstᵢ L (fvarVec k) p = p :=
  fvSubstᵢ_eq_self hp (by simp)

@[grind =]
lemma IsSentenceᵢ.fvSubstᵢ_eq_self (hp : IsSentenceᵢ L p) : fvSubstᵢ L w p = p :=
  Bootstrapping.fvSubstᵢ_eq_self hp.isFormulaᵢ.isUFormulaᵢ (by simp [hp.freeVariablesᵢ_eq])

/-- If `v` sends each free variable `&x` of `p` where `w` sends `&(x + 1)`, then substituting `w`
after the shift of free variables is substituting `v`. -/
lemma fvSubstᵢ_shiftᵢ (hp : IsUFormulaᵢ L p)
    (h : ∀ x ∈ freeVariablesᵢ L p, termFvSubst L w ^&(x + 1) = termFvSubst L v ^&x) :
    fvSubstᵢ L w (shiftᵢ L p) = fvSubstᵢ L v p := by
  revert h
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv =>
    intro h
    rw [shiftᵢ_rel hR hv, fvSubstᵢ_rel hR hv.termShiftVec, fvSubstᵢ_rel hR hv]
    congr 1
    apply nth_ext' k (by simp [hv]) (by simp [hv])
    intro i hi
    rw [nth_termFvSubstVec hv.termShiftVec hi, nth_termShiftVec hv hi, nth_termFvSubstVec hv hi]
    exact termFvSubst_termShift_eq (hv.nth hi) fun x hx ↦
      h x <| (mem_freeVariablesᵢ_rel_iff hR hv).mpr ⟨i, hi, hx⟩
  | falsum => simp
  | and p q hp hq ihp ihq | or p q hp hq ihp ihq | imp p q hp hq ihp ihq =>
    intro h
    simp only [freeVariablesᵢ_and hp hq, freeVariablesᵢ_or hp hq, freeVariablesᵢ_imp hp hq,
      mem_cup_iff, or_imp, forall_and] at h
    simp [hp, hq, hp.shift, hq.shift, ihp h.1, ihq h.2]
  | all p hp ih | exs p hp ih =>
    intro h
    simp only [freeVariablesᵢ_all hp, freeVariablesᵢ_exs hp] at h
    simp [hp, hp.shift, ih h]

lemma fvSubstᵢ_fvSubstᵢ (hv : IsSemitermVec L (len v) 0 v) (hp : IsUFormulaᵢ L p)
    (h : ∀ x ∈ freeVariablesᵢ L p,
      termFvSubst L w (termFvSubst L v ^&x) = termFvSubst L w' ^&x) :
    fvSubstᵢ L w (fvSubstᵢ L v p) = fvSubstᵢ L w' p := by
  have hv' {p : V} (hp : IsUFormulaᵢ L p) : IsUFormulaᵢ L (fvSubstᵢ L v p) :=
    (hp.isSemiformulaᵢ.fvSubst hv).isUFormulaᵢ
  revert h
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R r hR hr =>
    intro h
    have hr' := hv.isUTerm.termFvSubstVec hr
    rw [fvSubstᵢ_rel hR hr, fvSubstᵢ_rel hR hr', fvSubstᵢ_rel hR hr]
    congr 1
    apply nth_ext' k (by simp [hr']) (by simp [hr])
    intro i hi
    rw [nth_termFvSubstVec hr' hi, nth_termFvSubstVec hr hi, nth_termFvSubstVec hr hi]
    exact termFvSubst_termFvSubst hv (hr.nth hi) fun x hx ↦
      h x <| (mem_freeVariablesᵢ_rel_iff hR hr).mpr ⟨i, hi, hx⟩
  | falsum => simp
  | and p q hp hq ihp ihq | or p q hp hq ihp ihq | imp p q hp hq ihp ihq =>
    intro h
    simp only [freeVariablesᵢ_and hp hq, freeVariablesᵢ_or hp hq, freeVariablesᵢ_imp hp hq,
      mem_cup_iff, or_imp, forall_and] at h
    simp [hp, hq, hv' hp, hv' hq, ihp h.1, ihq h.2]
  | all p hp ih | exs p hp ih =>
    intro h
    simp only [freeVariablesᵢ_all hp, freeVariablesᵢ_exs hp] at h
    simp [hp, hv' hp, ih h]

lemma shiftᵢ_fvSubstᵢ (hw : IsSemitermVec L (len w) 0 w) (hp : IsSemiformulaᵢ L n p) :
    shiftᵢ L (fvSubstᵢ L w p) = fvSubstᵢ L (^&0 ∷ termShiftVec L (len w) w) (shiftᵢ L p) := by
  induction hp using IsSemiformulaᵢ.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    have hv' := hw.isUTerm.termFvSubstVec hv.isUTerm
    rw [fvSubstᵢ_rel hR hv.isUTerm, shiftᵢ_rel hR hv', shiftᵢ_rel hR hv.isUTerm,
      fvSubstᵢ_rel hR hv.isUTerm.termShiftVec]
    apply congrArg _ <| nth_ext' k (by simp [hv']) (by simp [hv.isUTerm]) _
    intro i hi
    rw [nth_termShiftVec hv' hi, nth_termFvSubstVec hv.isUTerm.termShiftVec hi,
      nth_termShiftVec hv.isUTerm hi, nth_termFvSubstVec hv.isUTerm hi]
    exact termShift_termFvSubst (hw.weaken zero_le) (hv.nth hi)
  | falsum => simp
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq | imp n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.fvSubst hw).isUFormulaᵢ, (hq.fvSubst hw).isUFormulaᵢ,
      ihp, ihq]
  | all n p hp ih | exs n p hp ih => simp [hp.isUFormulaᵢ, (hp.fvSubst hw).isUFormulaᵢ, ih]

/-- Substituting closed terms for all free variables of a formula leaves no free variable. -/
lemma shiftᵢ_fvSubstᵢ_eq_self (hw : IsSemitermVec L (len w) 0 w)
    (hc : ∀ i < len w, termShift L w.[i] = w.[i]) (hp : IsSemiformulaᵢ L n p)
    (h : ∀ x ∈ freeVariablesᵢ L p, x < len w) :
    shiftᵢ L (fvSubstᵢ L w p) = fvSubstᵢ L w p := by
  rw [shiftᵢ_fvSubstᵢ hw hp]
  apply fvSubstᵢ_shiftᵢ hp.isUFormulaᵢ
  intro x hx
  simp [termFvSubst_fvar, h x hx, len_termShiftVec hw.isUTerm,
    nth_termShiftVec hw.isUTerm (h x hx), hc x (h x hx)]

lemma shiftᵢ_fvSubstᵢ_of_lt (hw : IsSemitermVec L (len w) 0 w) (hp : IsSemiformulaᵢ L n p)
    (h : ∀ x ∈ freeVariablesᵢ L p, x < len w) :
    shiftᵢ L (fvSubstᵢ L w p) = fvSubstᵢ L (termShiftVec L (len w) w) p := by
  rw [shiftᵢ_fvSubstᵢ hw hp]
  apply fvSubstᵢ_shiftᵢ hp.isUFormulaᵢ
  intro x hx
  simp [termFvSubst_fvar, h x hx, hw.isUTerm]

lemma fvSubstᵢ_substᵢ {v : V} (hw : IsSemitermVec L (len w) 0 w) (hp : IsSemiformulaᵢ L n p)
    (hv : IsSemitermVec L n m v) :
    fvSubstᵢ L w (substᵢ L v p) = substᵢ L (termFvSubstVec L n w v) (fvSubstᵢ L w p) := by
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing m v with
  | definable => definability
  | rel n k R u hR hu =>
    have hu' : IsSemitermVec L k n (termFvSubstVec L k w u) :=
      (hw.weaken zero_le).termFvSubstVec hu
    have hvu := (hv.termSubstVec hu).isUTerm
    rw [substᵢ_rel hR hu.isUTerm, fvSubstᵢ_rel hR hvu, fvSubstᵢ_rel hR hu.isUTerm,
      substᵢ_rel hR hu'.isUTerm]
    apply congrArg _ <| nth_ext' k (by simp [hvu]) (by simp [hu'.isUTerm]) _
    intro i hi
    rw [nth_termFvSubstVec hvu hi, nth_termSubstVec hu'.isUTerm hi,
      nth_termFvSubstVec hu.isUTerm hi, nth_termSubstVec hu.isUTerm hi]
    exact termFvSubst_termSubst hw hv (hu.nth hi)
  | falsum => simp
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq | imp n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.fvSubst hw).isUFormulaᵢ, (hq.fvSubst hw).isUFormulaᵢ,
      (hp.subst hv).isUFormulaᵢ, (hq.subst hv).isUFormulaᵢ, ihp hv, ihq hv]
  | all n p hp ih | exs n p hp ih =>
    simp [hp.isUFormulaᵢ, (hp.fvSubst hw).isUFormulaᵢ, (hp.subst hv.qVec).isUFormulaᵢ, ih hv.qVec,
      termFvSubstVec_qVec_closed hw hv]

lemma fvSubstᵢ_substs1ᵢ (hw : IsSemitermVec L (len w) 0 w) (ht : IsSemiterm L n t)
    (hp : IsSemiformulaᵢ L 1 p) :
    fvSubstᵢ L w (substs1ᵢ L t p) = substs1ᵢ L (termFvSubst L w t) (fvSubstᵢ L w p) := by
  have h : termFvSubstVec L 1 w ?[t] = ?[termFvSubst L w t] := by
    simpa using termFvSubstVec_cons (k := 0) (w := w) (v := 0) ht.isUTerm (by simp)
  rw [substs1ᵢ, fvSubstᵢ_substᵢ hw hp (m := n) (by simp [ht]), h, substs1ᵢ]

lemma freeᵢ_fvSubstᵢ (hw : IsSemitermVec L (len w) 0 w) (hp : IsSemiformulaᵢ L 1 p) :
    freeᵢ L (fvSubstᵢ L w p) =
      fvSubstᵢ L (^&0 ∷ termShiftVec L (len w) w) (freeᵢ L p) := by
  rw [freeᵢ, freeᵢ, fvSubstᵢ_substs1ᵢ (n := 0) hw.fvar_cons_termShiftVec (by simp) hp.shift,
    ← shiftᵢ_fvSubstᵢ hw hp]
  simp [termFvSubst_fvar]

lemma mem_freeVariablesᵢ_substᵢ (hp : IsSemiformulaᵢ L n p) (hw : IsSemitermVec L n m w) :
    ∀ x ∈ freeVariablesᵢ L (substᵢ L w p),
      x ∈ freeVariablesᵢ L p ∨ ∃ i < n, x ∈ termFreeVariables L w.[i] := by
  revert m w
  induction hp using IsSemiformulaᵢ.pi1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    intro m w hw x hx
    rw [substᵢ_rel hR hv.isUTerm,
      mem_freeVariablesᵢ_rel_iff hR (hw.termSubstVec hv).isUTerm] at hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [nth_termSubstVec hv.isUTerm hi] at hx
    exact (mem_termFreeVariables_termSubst hw (hv.nth hi) x hx).imp_left fun h ↦
      (mem_freeVariablesᵢ_rel_iff hR hv.isUTerm).mpr ⟨i, hi, h⟩
  | falsum => simp
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq | imp n p q hp hq ihp ihq =>
    intro m w hw x hx
    have h₁ := ihp hw x
    have h₂ := ihq hw x
    simp only [substᵢ_and, substᵢ_or, substᵢ_imp, freeVariablesᵢ_and, freeVariablesᵢ_or,
      freeVariablesᵢ_imp, hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.subst hw).isUFormulaᵢ,
      (hq.subst hw).isUFormulaᵢ, mem_cup_iff] at hx ⊢
    tauto
  | all n p hp ih | exs n p hp ih =>
    intro m w hw x hx
    simp only [substᵢ_all, substᵢ_exs, freeVariablesᵢ_all, freeVariablesᵢ_exs, hp.isUFormulaᵢ,
      (hp.subst hw.qVec).isUFormulaᵢ] at hx ⊢
    apply (ih hw.qVec x hx).imp_right
    rintro ⟨i, hi, hx⟩
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp [qVec] at hx
    · have hi : i < n := by simpa using hi
      rw [nth_qVec_succ hw.isUTerm hi, termFreeVariables_termBShift (hw.nth hi).isUTerm] at hx
      exact ⟨i, hi, hx⟩

/-! ### Substitution in a finite set of formulas -/

variable (L) in
lemma fvSubstImageᵢ_existsUnique (w s : V) :
    ∃! t : V, ∀ y, y ∈ t ↔ ∃ x ∈ s, y = fvSubstᵢ L w x :=
  sigma₁_replacement (by definability) s

variable (L) in
noncomputable def fvSubstImageᵢ (w s : V) : V :=
  Classical.choose! (fvSubstImageᵢ_existsUnique L w s)

variable (L) in
noncomputable def fvSubstImageᵢGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “t w s. (∀ y ∈' t, ∃ x ∈' s, !(fvSubstᵢGraph L) y w x) ∧
    (∀ x ∈' s, ∃ y, !(fvSubstᵢGraph L) y w x ∧ y ∈ t)”

@[simp, grind =]
lemma mem_fvSubstImageᵢ_iff : q ∈ fvSubstImageᵢ L w s ↔ ∃ p ∈ s, q = fvSubstᵢ L w p :=
  Classical.choose!_spec (fvSubstImageᵢ_existsUnique L w s) q

instance fvSubstImageᵢ.defined :
    𝚺ᴬ₁-Function₂[V] fvSubstImageᵢ L via fvSubstImageᵢGraph L := .mk fun v ↦ by
  have h (t w s : V) : t = fvSubstImageᵢ L w s ↔
      (∀ y ∈ t, ∃ x ∈ s, y = fvSubstᵢ L w x) ∧ ∀ x ∈ s, fvSubstᵢ L w x ∈ t := by
    constructor
    · rintro rfl
      grind
    · rintro ⟨h₁, h₂⟩
      apply mem_ext
      grind
  simp [fvSubstImageᵢGraph, h]

instance fvSubstImageᵢ.definable : 𝚺ᴬ₁-Function₂[V] fvSubstImageᵢ L :=
  fvSubstImageᵢ.defined.to_definable

instance fvSubstImageᵢ.definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1]-Function₂[V] fvSubstImageᵢ L := fvSubstImageᵢ.definable.of_sigmaOne

@[simp, grind =]
lemma fvSubstImageᵢ_insert :
    fvSubstImageᵢ L w (insert p s) = insert (fvSubstᵢ L w p) (fvSubstImageᵢ L w s) :=
  mem_ext <| by simp

@[simp, grind =]
lemma fvSubstImageᵢ_union :
    fvSubstImageᵢ L w (s ∪ t) = fvSubstImageᵢ L w s ∪ fvSubstImageᵢ L w t :=
  mem_ext <| by simp [or_and_right, exists_or]

lemma fvSubstImageᵢ_eq_self (h : ∀ p ∈ s, IsSentenceᵢ L p) : fvSubstImageᵢ L w s = s := by
  apply mem_ext
  intro y
  rw [mem_fvSubstImageᵢ_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [(h x hx).fvSubstᵢ_eq_self]
  · intro hy
    exact ⟨y, hy, (h y hy).fvSubstᵢ_eq_self.symm⟩

lemma IsFormulaSetᵢ.fvSubstImage (hw : IsSemitermVec L (len w) 0 w) (hs : IsFormulaSetᵢ L s) :
    IsFormulaSetᵢ L (fvSubstImageᵢ L w s) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_fvSubstImageᵢ_iff.mp hq
  exact (hs p hp).fvSubst hw

lemma setShiftᵢ_fvSubstImageᵢ (hw : IsSemitermVec L (len w) 0 w) (hs : IsFormulaSetᵢ L s) :
    setShiftᵢ L (fvSubstImageᵢ L w s) =
      fvSubstImageᵢ L (^&0 ∷ termShiftVec L (len w) w) (setShiftᵢ L s) := by
  have h : ∀ p ∈ s, shiftᵢ L (fvSubstᵢ L w p) =
      fvSubstᵢ L (^&0 ∷ termShiftVec L (len w) w) (shiftᵢ L p) :=
    fun p hp ↦ shiftᵢ_fvSubstᵢ hw (hs p hp)
  apply mem_ext
  grind

lemma fvSubstImageᵢ_setShiftᵢ {u v : V}
    (hv : ∀ x < u, x < len v ∧ v.[x] = termFvSubst L w ^&(x + 1)) (hs : IsFormulaSetᵢ L s)
    (hsu : s ≤ u) : fvSubstImageᵢ L w (setShiftᵢ L s) = fvSubstImageᵢ L v s := by
  have h : ∀ p ∈ s, fvSubstᵢ L w (shiftᵢ L p) = fvSubstᵢ L v p := fun p hp ↦
    fvSubstᵢ_shiftᵢ (hs p hp).isUFormulaᵢ fun x hx ↦ by
      have hxp := lt_of_mem_freeVariablesᵢ (hs p hp).isUFormulaᵢ x hx
      obtain ⟨h₁, h₂⟩ := hv x <| hxp.trans_le <| (lt_of_mem hp).le.trans hsu
      rw [termFvSubst_fvar v, ite_eq_left h₁, h₂]
  apply mem_ext
  grind

/-! ### Vectors of terms -/

section vector

variable {i k m n p v w : V}

@[simp]
lemma termSubstVec_bvarVec_zero (hv : IsSemitermVec L n m v) :
    termSubstVec L n v (bvarVec 0 n) = v := by
  have h : IsUTermVec L n (bvarVec 0 n) := (IsSemitermVec.bvarVec le_rfl).isUTerm
  apply nth_ext' n (by simp [h]) hv.lh
  intro i hi
  rw [nth_termSubstVec h hi, nth_bvarVec _ _ _ hi, termSubst_bvar, zero_add]

lemma termSubstVec_eq_self (hv : IsSemitermVec L k 0 v) : termSubstVec L k w v = v := by
  apply nth_ext' k (by simp [hv.isUTerm]) hv.lh
  intro i hi
  rw [nth_termSubstVec hv.isUTerm hi, termSubst_eq_self (hv.nth hi) (by simp)]

@[simp, grind =]
lemma termFvSubstVec_fvarVec (hv : IsUTermVec L n v) : termFvSubstVec L n (fvarVec k) v = v := by
  apply nth_ext' n (by simp [hv]) hv.lh.symm
  intro i hi
  rw [nth_termFvSubstVec hv hi, termFvSubst_fvarVec (hv.nth hi)]

/-- `fvarVecFrom m n = ⟨^&m, …, ^&(m + n - 1)⟩`. -/
noncomputable def fvarVecFrom (m n : V) : V :=
  termSubstVec ℒₒᵣ n (fvarVec (m + n)) (bvarVec m n)

instance fvarVecFrom.definable : 𝚺ᴬ₁-Function₂[V] fvarVecFrom := by
  unfold fvarVecFrom
  definability

instance fvarVecFrom.definable' (Γ k) : Γᴬ_[k + 1]-Function₂[V] fvarVecFrom :=
  fvarVecFrom.definable.of_sigmaOne

private lemma isUTermVec_bvarVec (m n : V) : IsUTermVec ℒₒᵣ n (bvarVec m n) :=
  (IsSemitermVec.bvarVec (le_refl (m + n))).isUTerm

@[simp, grind =]
lemma len_fvarVecFrom (m n : V) : len (fvarVecFrom m n) = n := by
  simp [fvarVecFrom, isUTermVec_bvarVec]

@[simp, grind =]
lemma nth_fvarVecFrom (hi : i < n) : (fvarVecFrom m n).[i] = ^&(m + i) := by
  rw [fvarVecFrom, nth_termSubstVec (isUTermVec_bvarVec m n) hi, nth_bvarVec _ _ _ hi,
    termSubst_bvar, nth_fvarVec _ _ (by simpa using hi)]

@[simp, grind .]
lemma isSemitermVec_fvarVecFrom (m n k : V) : IsSemitermVec L n k (fvarVecFrom m n) :=
  IsSemitermVec.iff.mpr ⟨len_fvarVecFrom m n, fun i hi ↦ by simp [hi]⟩

lemma termShiftVec_fvarVecFrom (m n : V) :
    termShiftVec L n (fvarVecFrom m n) = fvarVecFrom (m + 1) n := by
  have h := (isSemitermVec_fvarVecFrom (L := L) m n 0).isUTerm
  apply nth_ext' n (by simp [h]) (by simp)
  intro i hi
  rw [nth_termShiftVec h hi, nth_fvarVecFrom hi, nth_fvarVecFrom hi, termShift_fvar,
    add_right_comm]

@[grind .]
lemma IsSemitermVec.vecAppend (hv : IsSemitermVec L (len v) n v)
    (hw : IsSemitermVec L (len w) n w) :
    IsSemitermVec L (len (vecAppend v w)) n (vecAppend v w) := by
  apply IsSemitermVec.iff.mpr
  use rfl
  intro i hi
  rcases lt_or_ge i (len v) with h | h
  · rw [nth_vecAppend_of_lt h]
    exact hv.nth h
  · obtain ⟨i, rfl⟩ := exists_add_of_le h
    rw [nth_vecAppend_len_add]
    exact hw.nth (by simpa using hi)

@[simp, grind .]
lemma IsSemitermVec.concat {t : V} (hv : IsSemitermVec L k n v) (ht : IsSemiterm L n t) :
    IsSemitermVec L (k + 1) n (Arithmetic.concat v t) := by
  apply IsSemitermVec.iff.mpr
  use by simp [hv.lh]
  intro i hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
  · rw [concat_nth_lt v t (by rwa [hv.lh])]
    exact hv.nth hi
  · rwa [concat_nth_len' v t hv.lh]

lemma termShiftVec_concat {t : V} (hv : IsSemitermVec L k n v) (ht : IsSemiterm L n t) :
    termShiftVec L (k + 1) (concat v t) = concat (termShiftVec L k v) (termShift L t) := by
  have hvt := (hv.concat ht).isUTerm
  apply nth_ext' (k + 1) (by simp [hvt]) (by simp [hv.isUTerm])
  intro i hi
  rw [nth_termShiftVec hvt hi]
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
  · rw [concat_nth_lt v t (by rwa [hv.lh]), concat_nth_lt _ _ (by simpa [hv.isUTerm] using hi),
      nth_termShiftVec hv.isUTerm hi]
  · rw [concat_nth_len' v t hv.lh, concat_nth_len' _ _ (by simp [hv.isUTerm])]

lemma isSemitermVec_vecAppend_fvarVec (hv : IsSemitermVec L n 0 v) :
    IsSemitermVec L (len (vecAppend (fvarVec m) v)) 0 (vecAppend (fvarVec m) v) :=
  .vecAppend (by simpa using isSemitermVec_fvarVec m 0) (by simpa [hv.lh] using hv)

/-- Substituting `v` for the fresh variables of an instance of `p`. -/
lemma fvSubstᵢ_substᵢ_fvarVecFrom (hp : IsSemiformulaᵢ L n p)
    (hm : ∀ x ∈ freeVariablesᵢ L p, x < m) (hv : IsSemitermVec L n 0 v) :
    fvSubstᵢ L (vecAppend (fvarVec m) v) (substᵢ L (fvarVecFrom m n) p) = substᵢ L v p := by
  have h₁ := isSemitermVec_fvarVecFrom (L := L) m n 0
  rw [fvSubstᵢ_substᵢ (isSemitermVec_vecAppend_fvarVec hv) hp h₁,
    fvSubstᵢ_eq_self hp.isUFormulaᵢ]
  · congr 1
    apply nth_ext' n (by simp [h₁.isUTerm]) hv.lh
    intro i hi
    have h₂ : (vecAppend (fvarVec m) v).[m + i] = v.[i] := by
      simpa using nth_vecAppend_len_add (fvarVec m) v i
    rw [nth_termFvSubstVec h₁.isUTerm hi, nth_fvarVecFrom hi, termFvSubst_fvar,
      ite_eq_left (by simpa [hv.lh] using hi), h₂]
  · intro x hx
    rw [termFvSubst_fvar, ite_eq_left (by simpa using lt_of_lt_of_le (hm x hx) le_self_add),
      nth_vecAppend_of_lt (by simpa using hm x hx), nth_fvarVec _ _ (hm x hx)]

/-- Renaming the free variables to the next ones is the shift. -/
lemma fvSubstᵢ_fvarVecFrom_one (hp : IsUFormulaᵢ L p) (hm : ∀ x ∈ freeVariablesᵢ L p, x < m) :
    fvSubstᵢ L (fvarVecFrom 1 m) p = shiftᵢ L p := by
  rw [← fvSubstᵢ_shiftᵢ (w := fvarVec 0) hp, fvSubstᵢ_fvarVec hp.shift]
  intro x hx
  rw [termFvSubst_fvarVec_fvar, termFvSubst_fvar, ite_eq_left (by simpa using hm x hx),
    nth_fvarVecFrom (hm x hx), add_comm]

end vector

end FFL.FirstOrder.Arithmetic.Bootstrapping
