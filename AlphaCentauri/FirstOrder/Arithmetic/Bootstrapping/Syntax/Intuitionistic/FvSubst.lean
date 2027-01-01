module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Substitution
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Depth
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FreeVariables
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Basic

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

variable {n m k w p q s t : V}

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

lemma IsSentenceᵢ.fvSubstᵢ_eq_self (hp : IsSentenceᵢ L p) : fvSubstᵢ L w p = p := by
  have h := hp.shift_eq
  have hp' := hp.isFormulaᵢ.isUFormulaᵢ
  clear hp
  revert h
  induction hp' using IsUFormulaᵢ.ISigma1.pi1_succ_induction with
  | definable => definability
  | rel k R v hR hv =>
    intro h
    replace h : termShiftVec L k v = v := by simpa [hR, hv] using h
    rw [fvSubstᵢ_rel hR hv]
    apply congrArg _ <| nth_ext' k (by simp [hv]) hv.lh.symm _
    intro i hi
    have hi' := (hv.nth hi).isSemiterm
    rw [nth_termFvSubstVec hv hi]
    apply Language.IsClosedSemiterm.termFvSubst_eq_self <|
      Language.IsClosedSemiterm.of_termShift_eq hi' _
    rw [← nth_termShiftVec hv hi, h]
  | falsum => simp
  | and p q hp hq ihp ihq | or p q hp hq ihp ihq | imp p q hp hq ihp ihq | all p hp ih
  | exs p hp ih =>
    simp_all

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
  simp

/-- If `v` sends each `&x` with `x < u` where `w` sends `&(x + 1)`, then substituting `w` after the
shift of free variables is substituting `v`. -/
lemma fvSubstᵢ_shiftᵢ {u v : V} (hv : ∀ x < u, x < len v ∧ v.[x] = termFvSubst L w ^&(x + 1))
    (hp : IsUFormulaᵢ L p) (hpu : p ≤ u) : fvSubstᵢ L w (shiftᵢ L p) = fvSubstᵢ L v p := by
  revert hpu
  induction hp using IsUFormulaᵢ.ISigma1.pi1_succ_induction with
  | definable => definability
  | rel k R ts hR hts =>
    intro hu
    rw [shiftᵢ_rel hR hts, fvSubstᵢ_rel hR hts.termShiftVec, fvSubstᵢ_rel hR hts]
    apply congrArg _ <| nth_ext' k (by simp [hts]) (by simp [hts]) _
    intro i hi
    rw [nth_termFvSubstVec hts.termShiftVec hi, nth_termShiftVec hts hi, nth_termFvSubstVec hts hi]
    exact termFvSubst_termShift hv (hts.nth hi).isSemiterm
      ((nth_lt_qqRel_of_lt (by rwa [← hts.lh])).le.trans hu)
  | falsum => simp
  | and p q hp hq ihp ihq | or p q hp hq ihp ihq | imp p q hp hq ihp ihq =>
    intro hu
    simp [hp, hq, hp.shift, hq.shift, ihp (le_trans (by simp [le_of_lt]) hu),
      ihq (le_trans (by simp [le_of_lt]) hu)]
  | all p hp ih | exs p hp ih =>
    intro hu
    simp [hp, hp.shift, ih (le_trans (by simp [le_of_lt]) hu)]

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
  have h : ∀ p ∈ s, fvSubstᵢ L w (shiftᵢ L p) = fvSubstᵢ L v p :=
    fun p hp ↦ fvSubstᵢ_shiftᵢ hv (hs p hp).isUFormulaᵢ ((lt_of_mem hp).le.trans hsu)
  apply mem_ext
  grind

end FFL.FirstOrder.Arithmetic.Bootstrapping
