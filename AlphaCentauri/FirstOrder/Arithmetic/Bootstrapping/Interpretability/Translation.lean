module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Substitution
public import AlphaCentauri.FirstOrder.LK.Interpretation.Basic

/-!
# Internal translation along tables of operators
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {Γ : SigmaPiDelta} {m : ℕ}

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Tables of operators -/

/-- The code of the domain formula listed in the table `tbl`. -/
noncomputable def tableDomain (tbl : V) : V := tbl.[0]

/-- The code of the formula interpreting the `k`-ary relation symbol `r`, listed in `tbl`. -/
noncomputable def tableRel (tbl k r : V) : V := (tbl.[1]).[⟪k, r⟫]

/-- The code of the formula of the graph of the `k`-ary function symbol `f`, listed in `tbl`. -/
noncomputable def tableFunc (tbl k f : V) : V := (tbl.[2]).[⟪k, f⟫]

def tableDomainGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “y tbl. ∃ i, i = 0 ∧ !nthDef y tbl i”

def tableRelGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y tbl k r. ∃ rs, !nthDef rs tbl 1 ∧ ∃ i, !pairDef i k r ∧ !nthDef y rs i”

def tableFuncGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y tbl k f. ∃ fs, !nthDef fs tbl 2 ∧ ∃ i, !pairDef i k f ∧ !nthDef y fs i”

instance tableDomain.defined : 𝚺ᴬ₁-Function₁ (tableDomain : V → V) via tableDomainGraph :=
  .mk fun v ↦ by simp [tableDomainGraph, tableDomain]

instance tableDomain.definable : 𝚺ᴬ₁-Function₁ (tableDomain : V → V) :=
  tableDomain.defined.to_definable

instance tableDomain.definable' : Γᴬ_[m + 1]-Function₁ (tableDomain : V → V) :=
  tableDomain.definable.of_sigmaOne

instance tableRel.defined : 𝚺ᴬ₁-Function₃ (tableRel : V → V → V → V) via tableRelGraph :=
  .mk fun v ↦ by simp [tableRelGraph, tableRel]

instance tableRel.definable : 𝚺ᴬ₁-Function₃ (tableRel : V → V → V → V) :=
  tableRel.defined.to_definable

instance tableRel.definable' : Γᴬ_[m + 1]-Function₃ (tableRel : V → V → V → V) :=
  tableRel.definable.of_sigmaOne

instance tableFunc.defined : 𝚺ᴬ₁-Function₃ (tableFunc : V → V → V → V) via tableFuncGraph :=
  .mk fun v ↦ by simp [tableFuncGraph, tableFunc]

instance tableFunc.definable : 𝚺ᴬ₁-Function₃ (tableFunc : V → V → V → V) :=
  tableFunc.defined.to_definable

instance tableFunc.definable' : Γᴬ_[m + 1]-Function₃ (tableFunc : V → V → V → V) :=
  tableFunc.definable.of_sigmaOne

/-! ## Relocated formulas -/

section relocate

variable (L : Language) [L.Encodable] [L.LORDefinable]

/-- `relocate L i s p` substitutes `^#i` for the bound variable `^#0` of `p` and `^#(s + j)` for
`^#(j + 1)`, for every `j < bv L p`. -/
noncomputable def relocate (i s p : V) : V := subst L (^#i ∷ bvarVec s (bv L p)) p

/-- `domainAt L tbl i` is the domain formula of `tbl` applied to the bound variable `^#i`. -/
noncomputable def domainAt (tbl i : V) : V := subst L ?[^#i] (tableDomain tbl)

/-- `funcTail L tbl k f` is the formula of the graph of the `k`-ary function symbol `f` applied to
`^#k, ^#0, …, ^#(k - 1)`. -/
noncomputable def funcTail (tbl k f : V) : V := subst L (^#k ∷ bvarVec 0 k) (tableFunc tbl k f)

noncomputable def relocateGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y i s p. ∃ b, !qqBvarDef b i ∧ ∃ m, !(bvGraph L) m p ∧ ∃ bs, !bvarVecDef bs s m ∧
    ∃ w, !adjoinDef w b bs ∧ !(substsGraph L) y w p”

noncomputable def domainAtGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y tbl i. ∃ d, !tableDomainGraph d tbl ∧ ∃ b, !qqBvarDef b i ∧ ∃ w, !mkVec₁Def w b ∧
    !(substsGraph L) y w d”

noncomputable def funcTailGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y tbl k f. ∃ g, !tableFuncGraph g tbl k f ∧ ∃ b, !qqBvarDef b k ∧ ∃ bs, !bvarVecDef bs 0 k ∧
    ∃ w, !adjoinDef w b bs ∧ !(substsGraph L) y w g”

variable {L}

instance relocate.defined : 𝚺ᴬ₁-Function₃[V] relocate L via relocateGraph L :=
  .mk fun v ↦ by simp [relocateGraph, relocate]

instance relocate.definable : 𝚺ᴬ₁-Function₃[V] relocate L := relocate.defined.to_definable

instance relocate.definable' : Γᴬ_[m + 1]-Function₃[V] relocate L :=
  relocate.definable.of_sigmaOne

lemma relocate_eq_subst {n i s p : V} (hp : IsSemiformula L (n + 1) p) :
    relocate L i s p = subst L (^#i ∷ bvarVec s n) p := by
  have h₁ : IsSemiformula L (bv L p) p := isSemiformula_iff.mpr ⟨hp.isUFormula, le_rfl⟩
  have h₂ : IsUTermVec L (bv L p + 1) (^#i ∷ bvarVec s (bv L p)) :=
    (IsSemitermVec.bvarVec (L := L) (n := s + bv L p) le_rfl).isUTerm.adjoin (by simp)
  have h₃ : IsUTermVec L (n + 1) (^#i ∷ bvarVec s n) :=
    (IsSemitermVec.bvarVec (L := L) (n := s + n) le_rfl).isUTerm.adjoin (by simp)
  rw [relocate]
  apply subst_congr h₁ h₂ h₃ (by simp) hp.bv_le
  intro j hj
  rcases zero_or_succ j with (rfl | ⟨j, rfl⟩)
  · simp
  · have h₄ : j < n := by
      have h₅ : j + 1 < n + 1 := lt_of_lt_of_le hj hp.bv_le
      simpa using h₅
    have h₆ : j < bv L p := lt_trans (by simp) hj
    rw [nth_adjoin_succ, nth_adjoin_succ, nth_bvarVec _ _ _ h₆, nth_bvarVec _ _ _ h₄]

instance domainAt.defined : 𝚺ᴬ₁-Function₂[V] domainAt L via domainAtGraph L :=
  .mk fun v ↦ by simp [domainAtGraph, domainAt]

instance domainAt.definable : 𝚺ᴬ₁-Function₂[V] domainAt L := domainAt.defined.to_definable

instance domainAt.definable' : Γᴬ_[m + 1]-Function₂[V] domainAt L :=
  domainAt.definable.of_sigmaOne

instance funcTail.defined : 𝚺ᴬ₁-Function₃[V] funcTail L via funcTailGraph L :=
  .mk fun v ↦ by simp [funcTailGraph, funcTail]

instance funcTail.definable : 𝚺ᴬ₁-Function₃[V] funcTail L := funcTail.defined.to_definable

instance funcTail.definable' : Γᴬ_[m + 1]-Function₃[V] funcTail L :=
  funcTail.definable.of_sigmaOne

end relocate

/-! ## Vectors of guards -/

section guardVec

variable (L : Language) [L.Encodable] [L.LORDefinable]

noncomputable def guardVec.blueprint : PR.Blueprint 3 where
  zero := .mkSigma “y tbl s w. y = 0”
  succ := .mkSigma
    “y ih k tbl s w. ∃ d, !(domainAtGraph L) d tbl k ∧ ∃ wk, !nthDef wk w k ∧
      ∃ r, !(relocateGraph L) r k s wk ∧ ∃ c, !qqAndDef c d r ∧ !concatDef y ih c”

noncomputable def guardVec.construction : PR.Construction V (guardVec.blueprint L) where
  zero := fun _ ↦ 0
  succ := fun x k ih ↦ concat ih (domainAt L (x 0) k ^⋏ relocate L k (x 1) (x 2).[k])
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

/-- `guardVec L tbl s w k` is the vector whose `j`-th entry, for `j < k`, is the conjunction of
the domain formula of `tbl` at `^#j` and `relocate L j s w.[j]`. -/
noncomputable def guardVec (tbl s w k : V) : V := (guardVec.construction L).result ![tbl, s, w] k

/-- The `𝚺ᴬ₁` graph of `guardVec`, with argument order `(y, tbl, s, w, k)`. -/
noncomputable def guardVecGraph : 𝚺ᴬ₁.Semisentence 5 :=
  (guardVec.blueprint L).resultDef |>.rew (Rew.subst ![#0, #4, #1, #2, #3])

variable {L}

@[simp]
lemma guardVec_zero (tbl s w : V) : guardVec L tbl s w 0 = 0 := by
  simp [guardVec, guardVec.construction]

@[simp]
lemma guardVec_succ (tbl s w k : V) :
    guardVec L tbl s w (k + 1) =
      concat (guardVec L tbl s w k) (domainAt L tbl k ^⋏ relocate L k s w.[k]) := by
  simp [guardVec, guardVec.construction]

instance guardVec.defined : 𝚺ᴬ₁-Function₄[V] guardVec L via guardVecGraph L := .mk fun v ↦ by
  simp [(guardVec.construction L).result_defined_iff, guardVecGraph]; rfl

instance guardVec.definable : 𝚺ᴬ₁-Function₄[V] guardVec L := guardVec.defined.to_definable

instance guardVec.definable' : Γᴬ_[m + 1]-Function₄[V] guardVec L :=
  guardVec.definable.of_sigmaOne

@[simp]
lemma len_guardVec (tbl s w k : V) : len (guardVec L tbl s w k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => simp [ih]

lemma nth_guardVec (tbl s w k : V) :
    ∀ j < k, (guardVec L tbl s w k).[j] = domainAt L tbl j ^⋏ relocate L j s w.[j] := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    intro j hj
    rcases (lt_succ_iff_le.mp hj).lt_or_eq with hlt | rfl
    · rw [guardVec_succ, concat_nth_lt _ _ (by simpa using hlt)]
      exact ih j hlt
    · rw [guardVec_succ, concat_nth_len' _ _ (by simp)]

end guardVec

/-! ## Translation of terms -/

section varEqual

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable]

namespace VarEqual

variable (L₁)

noncomputable def blueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma
    “y z tbl. ∃ a, !qqBvarDef a 0 ∧ ∃ b, !qqBvarDef b (z + 1) ∧ ∃ e, !mkVec₂Def e a b ∧
      !qqRelDef y 2 ↑(Encodable.encode (Language.Eq.eq : L₁.Rel 2)) e”
  fvar := .mkSigma
    “y x tbl. ∃ a, !qqBvarDef a 0 ∧ ∃ b, !qqFvarDef b x ∧ ∃ e, !mkVec₂Def e a b ∧
      !qqRelDef y 2 ↑(Encodable.encode (Language.Eq.eq : L₁.Rel 2)) e”
  func := .mkSigma
    “y k f v w tbl. ∃ g, !(guardVecGraph L₁) g tbl (k + 1) w k ∧ ∃ c, !qqConjGraph c g ∧
      ∃ h, !(funcTailGraph L₁) h tbl k f ∧ ∃ i, !(impGraph L₁) i c h ∧ !qqAllsDef y i k”

noncomputable def construction : Language.TermRec.Construction V (blueprint L₁) where
  bvar (_ z) := ^rel 2 (Encodable.encode (Language.Eq.eq : L₁.Rel 2) : V) ?[^#0, ^#(z + 1)]
  fvar (_ x) := ^rel 2 (Encodable.encode (Language.Eq.eq : L₁.Rel 2) : V) ?[^#0, ^&x]
  func (param k f _ w) :=
    qqAlls (imp L₁ (^⋀ guardVec L₁ (param 0) (k + 1) w k) (funcTail L₁ (param 0) k f)) k
  bvar_defined := .mk fun v ↦ by simp [blueprint, numeral_eq_natCast]
  fvar_defined := .mk fun v ↦ by simp [blueprint, numeral_eq_natCast]
  func_defined := .mk fun v ↦ by simp [blueprint]

end VarEqual

open VarEqual

variable (L₁ L₂)

/-- `varEqual L₁ L₂ tbl t` is the coded `L₁`-formula saying, along the table `tbl`, that the
bound variable `^#0` is the value of the coded `L₂`-term `t`, whose bound variable `^#x` becomes
`^#(x + 1)`. -/
noncomputable def varEqual (tbl t : V) : V := (construction L₁).result L₂ ![tbl] t

/-- `varEqual L₁ L₂ tbl` applied entrywise to the coded `k`-vector `v`. -/
noncomputable def varEqualVec (tbl k v : V) : V := (construction L₁).resultVec L₂ ![tbl] k v

/-- The `𝚺ᴬ₁` graph of `varEqual`, with argument order `(y, tbl, t)`. -/
noncomputable def varEqualGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (blueprint L₁).result L₂ |>.rew <| Rew.subst ![#0, #2, #1]

/-- The `𝚺ᴬ₁` graph of `varEqualVec`, with argument order `(y, tbl, k, v)`. -/
noncomputable def varEqualVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (blueprint L₁).resultVec L₂ |>.rew <| Rew.subst ![#0, #2, #3, #1]

variable {L₁ L₂}

instance varEqual.defined : 𝚺ᴬ₁-Function₂[V] varEqual L₁ L₂ via varEqualGraph L₁ L₂ :=
  .mk fun v ↦ by
    simpa [varEqualGraph, varEqual, Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using
      (construction L₁).result_defined.defined ![v 0, v 2, v 1]

instance varEqual.definable : 𝚺ᴬ₁-Function₂[V] varEqual L₁ L₂ := varEqual.defined.to_definable

instance varEqual.definable' : Γᴬ_[m + 1]-Function₂[V] varEqual L₁ L₂ :=
  varEqual.definable.of_sigmaOne

instance varEqualVec.defined : 𝚺ᴬ₁-Function₃[V] varEqualVec L₁ L₂ via varEqualVecGraph L₁ L₂ :=
  .mk fun v ↦ by
    simpa [varEqualVecGraph, varEqualVec, Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using
      (construction L₁).resultVec_defined.defined ![v 0, v 2, v 3, v 1]

instance varEqualVec.definable : 𝚺ᴬ₁-Function₃[V] varEqualVec L₁ L₂ :=
  varEqualVec.defined.to_definable

instance varEqualVec.definable' : Γᴬ_[m + 1]-Function₃[V] varEqualVec L₁ L₂ :=
  varEqualVec.definable.of_sigmaOne

@[simp]
lemma varEqual_bvar (tbl z : V) :
    varEqual L₁ L₂ tbl ^#z =
      ^rel 2 (Encodable.encode (Language.Eq.eq : L₁.Rel 2) : V) ?[^#0, ^#(z + 1)] := by
  simp [varEqual, construction]

@[simp]
lemma varEqual_fvar (tbl x : V) :
    varEqual L₁ L₂ tbl ^&x =
      ^rel 2 (Encodable.encode (Language.Eq.eq : L₁.Rel 2) : V) ?[^#0, ^&x] := by
  simp [varEqual, construction]

@[simp]
lemma varEqual_func {tbl k f v : V} (hf : L₂.IsFunc k f) (hv : IsUTermVec L₂ k v) :
    varEqual L₁ L₂ tbl (^func k f v) =
      qqAlls (imp L₁ (^⋀ guardVec L₁ tbl (k + 1) (varEqualVec L₁ L₂ tbl k v) k)
        (funcTail L₁ tbl k f)) k := by
  simp [varEqual, varEqualVec, construction, hf, hv]

@[simp]
lemma len_varEqualVec {tbl k v : V} (hv : IsUTermVec L₂ k v) :
    len (varEqualVec L₁ L₂ tbl k v) = k := (construction L₁).resultVec_lh L₂ _ hv

@[simp]
lemma nth_varEqualVec {tbl k v i : V} (hv : IsUTermVec L₂ k v) (hi : i < k) :
    (varEqualVec L₁ L₂ tbl k v).[i] = varEqual L₁ L₂ tbl v.[i] :=
  (construction L₁).nth_resultVec L₂ _ hv hi

@[simp]
lemma varEqualVec_nil (tbl : V) : varEqualVec L₁ L₂ tbl 0 0 = 0 :=
  (construction L₁).resultVec_nil L₂ _

end varEqual

/-! ## Translation of formulas -/

section translate

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable]

variable (L₁ L₂)

/-- `translateRel L₁ L₂ tbl k R v` is the translation along `tbl` of the coded atomic formula
`^rel k R v`. -/
noncomputable def translateRel (tbl k R v : V) : V :=
  qqAlls (imp L₁ (^⋀ guardVec L₁ tbl k (varEqualVec L₁ L₂ tbl k v) k) (tableRel tbl k R)) k

/-- The `𝚺ᴬ₁` graph of `translateRel`, with argument order `(y, tbl, k, R, v)`. -/
noncomputable def translateRelGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y tbl k R v. ∃ w, !(varEqualVecGraph L₁ L₂) w tbl k v ∧ ∃ g, !(guardVecGraph L₁) g tbl k w k ∧
    ∃ c, !qqConjGraph c g ∧ ∃ r, !tableRelGraph r tbl k R ∧ ∃ i, !(impGraph L₁) i c r ∧
    !qqAllsDef y i k”

variable {L₁ L₂}

instance translateRel.defined :
    𝚺ᴬ₁-Function₄[V] translateRel L₁ L₂ via translateRelGraph L₁ L₂ :=
  .mk fun v ↦ by simp [translateRelGraph, translateRel]

instance translateRel.definable : 𝚺ᴬ₁-Function₄[V] translateRel L₁ L₂ :=
  translateRel.defined.to_definable

instance translateRel.definable' : Γᴬ_[m + 1]-Function₄[V] translateRel L₁ L₂ :=
  translateRel.definable.of_sigmaOne

namespace Translate

variable (L₁ L₂)

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := translateRelGraph L₁ L₂
  nrel := .mkSigma “y tbl k R v. ∃ r, !(translateRelGraph L₁ L₂) r tbl k R v ∧ !(negGraph L₁) y r”
  verum := .mkSigma “y tbl. !qqVerumDef y”
  falsum := .mkSigma “y tbl. !qqFalsumDef y”
  and := .mkSigma “y tbl p q p' q'. !qqAndDef y p' q'”
  or := .mkSigma “y tbl p q p' q'. !qqOrDef y p' q'”
  all := .mkSigma
    “y tbl p ys. ∃ d, !(domainAtGraph L₁) d tbl 0 ∧ ∃ p', !nthDef p' ys 0 ∧
      ∃ i, !(impGraph L₁) i d p' ∧ !qqAllDef y i”
  exs := .mkSigma
    “y tbl p ys. ∃ d, !(domainAtGraph L₁) d tbl 0 ∧ ∃ p', !nthDef p' ys 0 ∧
      ∃ c, !qqAndDef c d p' ∧ !qqExsDef y c”

noncomputable def construction : UformulaRec1.Construction V (blueprint L₁ L₂) where
  rel tbl := fun k R v ↦ translateRel L₁ L₂ tbl k R v
  nrel tbl := fun k R v ↦ neg L₁ (translateRel L₁ L₂ tbl k R v)
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ := fun _ _ p q ↦ p ^⋏ q
  or _ := fun _ _ p q ↦ p ^⋎ q
  all tbl := fun _ ys ↦ ^∀ imp L₁ (domainAt L₁ tbl 0) ys.[0]
  exs tbl := fun _ ys ↦ ^∃ (domainAt L₁ tbl 0 ^⋏ ys.[0])
  rel_defined := translateRel.defined
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end Translate

open Translate

variable (L₁ L₂)

/-- `translate L₁ L₂ tbl p` is the translation along `tbl` of the coded `L₂`-formula `p` into a
coded `L₁`-formula, with quantifiers relativized to the domain formula of `tbl`. -/
noncomputable def translate (tbl p : V) : V := (construction L₁ L₂).result L₂ tbl p

/-- The `𝚺ᴬ₁` graph of `translate`, with argument order `(y, tbl, p)`. -/
noncomputable def translateGraph : 𝚺ᴬ₁.Semisentence 3 := (blueprint L₁ L₂).result L₂

variable {L₁ L₂}

instance translate.defined : 𝚺ᴬ₁-Function₂[V] translate L₁ L₂ via translateGraph L₁ L₂ :=
  (construction L₁ L₂).result_defined

instance translate.definable : 𝚺ᴬ₁-Function₂[V] translate L₁ L₂ := translate.defined.to_definable

instance translate.definable' : Γᴬ_[m + 1]-Function₂[V] translate L₁ L₂ :=
  translate.definable.of_sigmaOne

@[simp]
lemma translate_rel {tbl k R v : V} (hR : L₂.IsRel k R) (hv : IsUTermVec L₂ k v) :
    translate L₁ L₂ tbl (^rel k R v) = translateRel L₁ L₂ tbl k R v := by
  simp [translate, hR, hv, construction]

@[simp]
lemma translate_nrel {tbl k R v : V} (hR : L₂.IsRel k R) (hv : IsUTermVec L₂ k v) :
    translate L₁ L₂ tbl (^nrel k R v) = neg L₁ (translateRel L₁ L₂ tbl k R v) := by
  simp [translate, hR, hv, construction]

@[simp]
lemma translate_verum (tbl : V) : translate L₁ L₂ tbl ^⊤ = ^⊤ := by
  simp [translate, construction]

@[simp]
lemma translate_falsum (tbl : V) : translate L₁ L₂ tbl ^⊥ = ^⊥ := by
  simp [translate, construction]

@[simp]
lemma translate_and {tbl p q : V} (hp : IsUFormula L₂ p) (hq : IsUFormula L₂ q) :
    translate L₁ L₂ tbl (p ^⋏ q) = translate L₁ L₂ tbl p ^⋏ translate L₁ L₂ tbl q := by
  simp [translate, hp, hq, construction]

@[simp]
lemma translate_or {tbl p q : V} (hp : IsUFormula L₂ p) (hq : IsUFormula L₂ q) :
    translate L₁ L₂ tbl (p ^⋎ q) = translate L₁ L₂ tbl p ^⋎ translate L₁ L₂ tbl q := by
  simp [translate, hp, hq, construction]

@[simp]
lemma translate_all {tbl p : V} (hp : IsUFormula L₂ p) :
    translate L₁ L₂ tbl (^∀ p) = ^∀ imp L₁ (domainAt L₁ tbl 0) (translate L₁ L₂ tbl p) := by
  simp [translate, hp, construction]

@[simp]
lemma translate_exs {tbl p : V} (hp : IsUFormula L₂ p) :
    translate L₁ L₂ tbl (^∃ p) = ^∃ (domainAt L₁ tbl 0 ^⋏ translate L₁ L₂ tbl p) := by
  simp [translate, hp, construction]

@[simp]
lemma translate_qqVerums (tbl k : V) : translate L₁ L₂ tbl (qqVerums k) = qqVerums k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    rw [qqVerums_succ, translate_and (by simp) (IsSemiformula.qqVerums (n := 0) k).isUFormula, ih]
    simp

end translate

/-! ## Quoted formulas -/

section relocateQuote

variable {L : Language} [L.Encodable] [L.LORDefinable]

lemma relocate_quote {m l : ℕ} (ψ : Semiproposition L (m + 1)) (x : Fin l) (s : ℕ)
    (y : Fin m → Fin l) (hy : ∀ j, (y j : ℕ) = s + j) :
    relocate L (x : V) (s : V) ⌜ψ⌝ =
      ⌜(Rew.subst (#x :> fun j ↦ #(y j)) ▹ ψ : Semiproposition L l)⌝ := by
  have hψ : IsSemiformula L ((m : V) + 1) (⌜ψ⌝ : V) := by
    simpa using Semiformula.quote_isSemiformula (V := V) ψ
  rw [relocate_eq_subst hψ, Semiformula.quote_substs]
  congr 1
  rw [eq_matrixToVec_iff]
  constructor
  · simp
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [nth_bvarVec _ _ _ (show (j : V) < m by simp), hy]

lemma isUTermVec_matrixToVec_quote {n k : ℕ} (v : Fin k → SyntacticSemiterm L n) :
    IsUTermVec L (k : V) (matrixToVec fun i ↦ (⌜v i⌝ : V)) :=
  (SemitermVec.isSemitermVec fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V L n)).isUTerm

lemma bvarVec_zero_eq_matrixToVec (l k : ℕ) :
    bvarVec (0 : V) k =
      matrixToVec fun i : Fin k ↦ (⌜(#(i.addCast l) : SyntacticSemiterm L (l + k))⌝ : V) := by
  simp [bvarVec_eq_matrixToVec]

end relocateQuote

section DirectTranslationTables

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq] {T : Theory L₁} [𝗘𝗤 _ ⪯ T]

/-- `tbl` is a table of the direct translation `π`: it lists the codes of the domain formula of
`π`, of the formulas interpreting the relation symbols and of the formulas of the graphs of the
function symbols. -/
structure IsTableOf (π : DirectTranslation T L₂) (tbl : V) : Prop where
  domain : tableDomain tbl = ⌜π.domain.sentence⌝
  rel {k : ℕ} (R : L₂.Rel k) : tableRel tbl k ⌜R⌝ = ⌜(π.rel R).sentence⌝
  func {k : ℕ} (f : L₂.Func k) : tableFunc tbl k ⌜f⌝ = ⌜(π.func f).sentence⌝

namespace IsTableOf

variable {π : DirectTranslation T L₂} {tbl : V}

section

omit [L₂.LORDefinable]

lemma domainAt_quote (h : IsTableOf π tbl) {l : ℕ} (x : Fin l) :
    domainAt L₁ tbl (x : V) = ⌜(π.domain.operator ![#x] : Semiproposition L₁ l)⌝ := by
  rw [domainAt, h.domain, Semiformula.Operator.operator, Semiformula.quote_substs,
    Sentence.quote_def]
  simp [Matrix.vecHead, Matrix.vecTail]

lemma guardVec_quote (h : IsTableOf π tbl) {m l k : ℕ} (ψ : Fin k → Semiproposition L₁ (m + 1))
    (s : ℕ) (y : Fin m → Fin (l + k)) (hy : ∀ j, (y j : ℕ) = s + j) :
    guardVec L₁ tbl (s : V) (matrixToVec fun i ↦ (⌜ψ i⌝ : V)) (k : V) =
      matrixToVec fun i ↦ (⌜π.domain.operator ![#(i.addCast l)] ⋏
        Rew.subst (#(i.addCast l) :> fun j ↦ #(y j)) ▹ ψ i⌝ : V) := by
  rw [eq_matrixToVec_iff]
  constructor
  · simp
  · intro i
    have hd := h.domainAt_quote (i.addCast l)
    have hr := relocate_quote (V := V) (ψ i) (i.addCast l) s y hy
    simp only [Fin.addCast_val] at hd hr
    rw [nth_guardVec _ _ _ _ _ (by simp), matrixToVec_nth, Semiformula.quote_and, hd, hr]

lemma tableRel_eq_quote (h : IsTableOf π tbl) {n k : ℕ} (R : L₂.Rel k) :
    tableRel tbl (k : V) ⌜R⌝ =
      ⌜((π.rel R).operator fun i ↦ #(i.addCast n) : Semiproposition L₁ (n + k))⌝ := by
  rw [h.rel, Semiformula.Operator.operator, Semiformula.quote_substs,
    ← bvarVec_zero_eq_matrixToVec, Sentence.quote_def,
    subst_eq_self (Semiformula.quote_isSemiformula _) (IsSemitermVec.bvarVec (by simp))
      (fun i hi ↦ by simp [nth_bvarVec _ _ _ hi])]

lemma funcTail_eq_quote (h : IsTableOf π tbl) {n k : ℕ} (f : L₂.Func k) :
    funcTail L₁ tbl (k : V) ⌜f⌝ = ⌜((π.func f).operator
      (#((0 : Fin (n + 1)).addNat k) :> fun i ↦ #(i.addCast (n + 1))) :
        Semiproposition L₁ (n + 1 + k))⌝ := by
  rw [funcTail, h.func, Semiformula.Operator.operator, Semiformula.quote_substs,
    Sentence.quote_def, matrixToVec_succ, bvarVec_zero_eq_matrixToVec (L := L₁) (n + 1) k]
  simp [Matrix.vecHead, Matrix.vecTail, Function.comp_def]

end

private lemma varEqualVec_quote_of {n k : ℕ} {v : Fin k → SyntacticSemiterm L₂ n}
    (H : ∀ i, varEqual L₁ L₂ tbl (⌜v i⌝ : V) = ⌜π.varEqual (v i)⌝) :
    varEqualVec L₁ L₂ tbl (k : V) (matrixToVec fun i ↦ (⌜v i⌝ : V)) =
      matrixToVec fun i ↦ (⌜π.varEqual (v i)⌝ : V) := by
  have hv := isUTermVec_matrixToVec_quote (V := V) v
  rw [eq_matrixToVec_iff]
  constructor
  · exact (len_varEqualVec hv).symm
  · intro i
    rw [nth_varEqualVec hv (by simp), matrixToVec_nth, H]

lemma varEqual_quote (h : IsTableOf π tbl) {n : ℕ} (t : SyntacticSemiterm L₂ n) :
    varEqual L₁ L₂ tbl (⌜t⌝ : V) = ⌜π.varEqual t⌝ := by
  induction t with
  | bvar x =>
    simp [DirectTranslation.varEqual, Semiformula.Operator.operator,
      Semiformula.Operator.Eq.sentence_eq, Matrix.vecHead, Matrix.vecTail, quote_rel_def]
  | fvar x =>
    simp [DirectTranslation.varEqual, Semiformula.Operator.operator,
      Semiformula.Operator.Eq.sentence_eq, Matrix.vecHead, Matrix.vecTail, quote_rel_def]
  | func f v ih =>
    rename_i k
    have hG := h.guardVec_quote (fun i ↦ π.varEqual (v i)) (k + 1)
      (fun j ↦ (j.addNat 1).addNat k) (fun j ↦ by simp [add_comm, add_left_comm])
    rw [Nat.cast_succ] at hG
    change varEqual L₁ L₂ tbl (^func (k : V) ⌜f⌝ (matrixToVec fun i ↦ (⌜v i⌝ : V))) = _
    rw [varEqual_func (by simp) (isUTermVec_matrixToVec_quote v), varEqualVec_quote_of ih, hG,
      h.funcTail_eq_quote, DirectTranslation.varEqual, Semiformula.quote_allItr,
      Semiformula.quote_imp, Semiformula.quote_conj]

lemma translateRel_quote (h : IsTableOf π tbl) {n k : ℕ} (R : L₂.Rel k)
    (v : Fin k → SyntacticSemiterm L₂ n) :
    translateRel L₁ L₂ tbl (k : V) ⌜R⌝ (matrixToVec fun i ↦ (⌜v i⌝ : V)) =
      ⌜π.translateRel R v⌝ := by
  rw [translateRel, varEqualVec_quote_of fun i ↦ h.varEqual_quote (v i),
    h.guardVec_quote (fun i ↦ π.varEqual (v i)) k (fun j ↦ j.addNat k)
      (fun j ↦ by simp [add_comm]),
    h.tableRel_eq_quote (n := n) R, DirectTranslation.translateRel, Semiformula.quote_allItr,
    Semiformula.quote_imp, Semiformula.quote_conj]

lemma translate_quote (h : IsTableOf π tbl) {n : ℕ} (φ : Semiproposition L₂ n) :
    translate L₁ L₂ tbl (⌜φ⌝ : V) = ⌜π.translate φ⌝ := by
  induction φ using Semiformula.rec' with
  | hrel R v =>
    change translate L₁ L₂ tbl (^rel _ ⌜R⌝ (matrixToVec fun i ↦ (⌜v i⌝ : V))) = _
    rw [translate_rel (by simp) (isUTermVec_matrixToVec_quote v), h.translateRel_quote,
      DirectTranslation.translate_rel]
  | hnrel R v =>
    change translate L₁ L₂ tbl (^nrel _ ⌜R⌝ (matrixToVec fun i ↦ (⌜v i⌝ : V))) = _
    rw [translate_nrel (by simp) (isUTermVec_matrixToVec_quote v), h.translateRel_quote,
      DirectTranslation.translate_nrel, Semiformula.quote_neg]
  | hverum => simp
  | hfalsum => simp
  | hand φ ψ ihφ ihψ =>
    rw [Semiformula.quote_and, translate_and (Semiformula.quote_isSemiformula φ).isUFormula
      (Semiformula.quote_isSemiformula ψ).isUFormula, ihφ, ihψ]
    simp
  | hor φ ψ ihφ ihψ =>
    rw [Semiformula.quote_or, translate_or (Semiformula.quote_isSemiformula φ).isUFormula
      (Semiformula.quote_isSemiformula ψ).isUFormula, ihφ, ihψ]
    simp
  | hall φ ih =>
    rw [Semiformula.quote_all, translate_all (Semiformula.quote_isSemiformula φ).isUFormula, ih]
    simp [DirectTranslation.translate_all, DirectTranslation.fal, ball,
      ← h.domainAt_quote (0 : Fin (_ + 1))]
  | hexs φ ih =>
    rw [Semiformula.quote_ex, translate_exs (Semiformula.quote_isSemiformula φ).isUFormula, ih]
    simp [DirectTranslation.translate_ex, DirectTranslation.exs, bexs,
      ← h.domainAt_quote (0 : Fin (_ + 1))]

lemma translate_quote_sentence (h : IsTableOf π tbl) {n : ℕ} (σ : Semisentence L₂ n) :
    translate L₁ L₂ tbl (⌜σ⌝ : V) = ⌜π.translate σ⌝ := by
  rw [Sentence.quote_def, h.translate_quote, DirectTranslation.translate_emb, Sentence.quote_def]

omit [L₂.LORDefinable] in
lemma of_ofWeakerThan {T' : Theory L₁} [𝗘𝗤 _ ⪯ T'] [T ⪯ T']
    (h : IsTableOf (π.ofWeakerThan (T' := T')) tbl) : IsTableOf π tbl where
  domain := h.domain
  rel R := h.rel R
  func f := h.func f

end IsTableOf

/-! ## Tables of translations of finite languages -/

lemma exists_nth_pair_encode_eq {ι : ℕ → Type*} [∀ k, Encodable (ι k)] [Finite ((k : ℕ) × ι k)]
    (g : (k : ℕ) → ι k → V) :
    ∃ w : V, ∀ k (i : ι k), w.[⟪(k : V), (Encodable.encode i : V)⟫] = g k i := by
  let c : (k : ℕ) × ι k → ℕ := fun x ↦ Nat.pair x.1 (Encodable.encode x.2)
  have hc : Function.Injective c := by
    rintro ⟨k, i⟩ ⟨l, j⟩ h
    obtain ⟨rfl, h⟩ := Nat.pair_eq_pair.mp h
    simpa using h
  obtain ⟨N, hN⟩ := (Set.finite_range c).bddAbove
  let u : Fin (N + 1) → V := fun j ↦ Function.extend c (fun x ↦ g x.1 x.2) 0 j
  use matrixToVec u
  intro k i
  have h : c ⟨k, i⟩ < N + 1 := Nat.lt_succ_of_le <| hN <| Set.mem_range_self _
  rw [← coe_pair_eq_pair_coe]
  exact (matrixToVec_nth u ⟨c ⟨k, i⟩, h⟩).trans <| hc.extend_apply (fun x ↦ g x.1 x.2) 0 ⟨k, i⟩

omit [L₂.LORDefinable] in
lemma exists_isTableOf [L₂.Finite] (π : DirectTranslation T L₂) : ∃ tbl : V, IsTableOf π tbl := by
  have : Fintype ((k : ℕ) × L₂.Func k) := Language.Finite.func
  have : Fintype ((k : ℕ) × L₂.Rel k) := Language.Finite.rel
  obtain ⟨r, hr⟩ := exists_nth_pair_encode_eq fun k (R : L₂.Rel k) ↦ (⌜(π.rel R).sentence⌝ : V)
  obtain ⟨f, hf⟩ := exists_nth_pair_encode_eq fun k (f : L₂.Func k) ↦ (⌜(π.func f).sentence⌝ : V)
  have h₁ : (?[⌜π.domain.sentence⌝, r, f] : V).[1] = r := by simp
  have h₂ : (?[⌜π.domain.sentence⌝, r, f] : V).[2] = f := by simp [← one_add_one_eq_two]
  use ?[⌜π.domain.sentence⌝, r, f]
  constructor
  · simp [tableDomain]
  · intro k R
    rw [tableRel, h₁]
    exact hr k R
  · intro k F
    rw [tableFunc, h₂]
    exact hf k F

/-! ## Tables of translations of arithmetic -/

/-- The entries of `arithmeticTable π` for relation symbols, indexed by the codes `⟪k, r⟫`. -/
noncomputable def arithmeticRelationTable (π : DirectTranslation T ℒₒᵣ) : Fin 8 → V
  | 6 => ⌜(π.rel Language.ORing.Rel.eq).sentence⌝
  | 7 => ⌜(π.rel Language.ORing.Rel.lt).sentence⌝
  | _ => 0

/-- The entries of `arithmeticTable π` for function symbols, indexed by the codes `⟪k, f⟫`. -/
noncomputable def arithmeticFunctionTable (π : DirectTranslation T ℒₒᵣ) : Fin 8 → V
  | 0 => ⌜(π.func Language.ORing.Func.zero).sentence⌝
  | 1 => ⌜(π.func Language.ORing.Func.one).sentence⌝
  | 6 => ⌜(π.func Language.ORing.Func.add).sentence⌝
  | 7 => ⌜(π.func Language.ORing.Func.mul).sentence⌝
  | _ => 0

/-- A table of the direct translation `π` of the language of arithmetic. -/
noncomputable def arithmeticTable (π : DirectTranslation T ℒₒᵣ) : V :=
  ?[⌜π.domain.sentence⌝, matrixToVec (arithmeticRelationTable π),
    matrixToVec (arithmeticFunctionTable π)]

lemma natCast_arithmeticTable {T : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T]
    (π : DirectTranslation T ℒₒᵣ) : ((arithmeticTable π : ℕ) : V) = arithmeticTable π := by
  have e₁ : (fun i ↦ ((arithmeticRelationTable π i : ℕ) : V)) = arithmeticRelationTable π := by
    funext i
    unfold arithmeticRelationTable
    split <;> simp
  have e₂ : (fun i ↦ ((arithmeticFunctionTable π i : ℕ) : V)) = arithmeticFunctionTable π := by
    funext i
    unfold arithmeticFunctionTable
    split <;> simp
  rw [arithmeticTable, arithmeticTable, natCast_adjoin, natCast_adjoin, natCast_adjoin,
    natCast_matrixToVec, natCast_matrixToVec, e₁, e₂, Sentence.coe_quote_eq_quote, Nat.cast_zero]

private lemma nth_matrixToVec_pair {N : ℕ} (v : Fin N → V) (k r : ℕ) (h : Nat.pair k r < N) :
    (matrixToVec v).[⟪(k : V), (r : V)⟫] = v ⟨Nat.pair k r, h⟩ := by
  rw [← coe_pair_eq_pair_coe]
  exact matrixToVec_nth v ⟨Nat.pair k r, h⟩

theorem isTableOf_arithmeticTable (π : DirectTranslation T ℒₒᵣ) :
    IsTableOf π (arithmeticTable (V := V) π) where
  domain := by simp [tableDomain, arithmeticTable]
  rel R := by
    have h : (arithmeticTable (V := V) π).[1] = matrixToVec (arithmeticRelationTable π) := by
      simp [arithmeticTable]
    rw [tableRel, h]
    cases R
    · exact nth_matrixToVec_pair (V := V) (arithmeticRelationTable π) 2 0 (by decide)
    · exact nth_matrixToVec_pair (V := V) (arithmeticRelationTable π) 2 1 (by decide)
  func f := by
    have h : (arithmeticTable (V := V) π).[2] = matrixToVec (arithmeticFunctionTable π) := by
      simp [arithmeticTable, ← one_add_one_eq_two]
    rw [tableFunc, h]
    cases f
    · exact nth_matrixToVec_pair (V := V) (arithmeticFunctionTable π) 0 0 (by decide)
    · exact nth_matrixToVec_pair (V := V) (arithmeticFunctionTable π) 0 1 (by decide)
    · exact nth_matrixToVec_pair (V := V) (arithmeticFunctionTable π) 2 0 (by decide)
    · exact nth_matrixToVec_pair (V := V) (arithmeticFunctionTable π) 2 1 (by decide)

end DirectTranslationTables

section Commutation

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ## Well-formed tables -/

/-- `tbl` lists, for the languages `L₁` and `L₂`, sentences with the right numbers of
bound variables. -/
structure IsTable (L₁ L₂ : Language) [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq] [L₂.Encodable]
    [L₂.LORDefinable] (tbl : V) : Prop where
  domain : L₁.IsSemisentence 1 (tableDomain tbl)
  rel {k r : V} : L₂.IsRel k r → L₁.IsSemisentence k (tableRel tbl k r)
  func {k f : V} : L₂.IsFunc k f → L₁.IsSemisentence (k + 1) (tableFunc tbl k f)

lemma IsSemiformula.relocate {n m i s p : V} (hp : IsSemiformula L (n + 1) p) (hi : i < m)
    (hs : s + n ≤ m) : IsSemiformula L m (relocate L i s p) := by
  rw [relocate_eq_subst hp]
  exact hp.subst (IsSemitermVec.adjoin (IsSemitermVec.bvarVec hs) (IsSemiterm.bvar.mpr hi))

lemma shift_relocate {n m i s p : V} (hp : IsSemiformula L (n + 1) p) (hi : i < m)
    (hs : s + n ≤ m) : shift L (relocate L i s p) = relocate L i s (shift L p) := by
  have h₁ : IsSemitermVec L (n + 1) m (^#i ∷ bvarVec s n) :=
    IsSemitermVec.adjoin (IsSemitermVec.bvarVec hs) (IsSemiterm.bvar.mpr hi)
  rw [relocate_eq_subst hp, relocate_eq_subst hp.shift, shift_substs hp h₁,
    termShiftVec_bvarVec_cons]

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable]

lemma IsTable.lt_len_rel {tbl : V} (hT : IsTable L₁ L₂ tbl) {k r : V} (h : L₂.IsRel k r) :
    ⟪k, r⟫ < len tbl.[1] := by
  by_contra hlt
  have := (hT.rel h).isSemiformula.isUFormula.pos
  rw [tableRel, nth_lt_len (not_lt.mp hlt)] at this
  simp at this

lemma IsTable.lt_len_func {tbl : V} (hT : IsTable L₁ L₂ tbl) {k f : V} (h : L₂.IsFunc k f) :
    ⟪k, f⟫ < len tbl.[2] := by
  by_contra hlt
  have := (hT.func h).isSemiformula.isUFormula.pos
  rw [tableFunc, nth_lt_len (not_lt.mp hlt)] at this
  simp at this

lemma IsTable.isSemiformula_domainAt {tbl : V} (hT : IsTable L₁ L₂ tbl) {m i : V} (hi : i < m) :
    IsSemiformula L₁ m (domainAt L₁ tbl i) :=
  hT.domain.isSemiformula.subst (IsSemitermVec.singleton.mpr (IsSemiterm.bvar.mpr hi))

lemma IsTable.isSemiformula_domainAt_zero {tbl : V} (hT : IsTable L₁ L₂ tbl) (n : V) :
    IsSemiformula L₁ (n + 1) (domainAt L₁ tbl 0) := hT.isSemiformula_domainAt (by simp)

lemma IsTable.isSemisentence_domainAt {tbl m i : V} (hT : IsTable L₁ L₂ tbl) (hi : i < m) :
    L₁.IsSemisentence m (domainAt L₁ tbl i) := by
  apply Language.IsSemisentence.of_shift_eq (hT.isSemiformula_domainAt hi)
  have h₁ : IsSemitermVec L₁ 1 (i + 1) ?[^#i] :=
    IsSemitermVec.singleton.mpr (IsSemiterm.bvar.mpr (by simp))
  rw [domainAt, shift_substs hT.domain.isSemiformula h₁, hT.domain.shift_eq,
    termShiftVec_cons₁ (show IsUTerm L₁ ^#i by simp), termShift_bvar]

lemma IsTable.isSemiformula_funcTail {tbl k f m : V} (hT : IsTable L₁ L₂ tbl) (hf : L₂.IsFunc k f)
    (hk : k < m) : IsSemiformula L₁ m (funcTail L₁ tbl k f) := by
  have h₁ : IsSemitermVec L₁ (k + 1) m (^#k ∷ bvarVec 0 k) :=
    IsSemitermVec.adjoin (IsSemitermVec.bvarVec (by simpa using hk.le)) (IsSemiterm.bvar.mpr hk)
  rw [funcTail]
  exact (hT.func hf).isSemiformula.subst h₁

lemma IsTable.isSemisentence_funcTail {tbl k f m : V} (hT : IsTable L₁ L₂ tbl)
    (hf : L₂.IsFunc k f) (hk : k < m) : L₁.IsSemisentence m (funcTail L₁ tbl k f) := by
  apply Language.IsSemisentence.of_shift_eq (hT.isSemiformula_funcTail hf hk)
  have h₁ : IsSemitermVec L₁ (k + 1) (k + 1) (^#k ∷ bvarVec 0 k) :=
    IsSemitermVec.adjoin (IsSemitermVec.bvarVec (by simp)) (IsSemiterm.bvar.mpr (by simp))
  rw [funcTail, shift_substs (hT.func hf).isSemiformula h₁, termShiftVec_bvarVec_cons,
    (hT.func hf).shift_eq]

lemma IsTable.isSemiformula_guardVec {tbl n m k s w j : V} (hT : IsTable L₁ L₂ tbl) (hk : k ≤ m)
    (hs : s + n ≤ m) (hw : ∀ i < k, IsSemiformula L₁ (n + 1) w.[i]) (hj : j < k) :
    IsSemiformula L₁ m (guardVec L₁ tbl s w k).[j] := by
  rw [nth_guardVec tbl s w k j hj]
  exact IsSemiformula.and.mpr
    ⟨hT.isSemiformula_domainAt (lt_of_lt_of_le hj hk), (hw j hj).relocate (lt_of_lt_of_le hj hk) hs⟩

lemma IsSemiformula.qqConj_guardVec {tbl n m k s w : V} (hT : IsTable L₁ L₂ tbl) (hk : k ≤ m)
    (hs : s + n ≤ m) (hw : ∀ i < k, IsSemiformula L₁ (n + 1) w.[i]) :
    IsSemiformula L₁ m (^⋀ guardVec L₁ tbl s w k) :=
  qqConj_semiformula.mpr fun j hj ↦ hT.isSemiformula_guardVec hk hs hw (by simpa using hj)

lemma IsTable.map_qqConj_guardVec {f : V → V} [𝚺ᴬ₁-Function₁ f] {tbl n m k s u u' : V}
    (hT : IsTable L₁ L₂ tbl)
    (hand : ∀ p q, IsUFormula L₁ p → IsUFormula L₁ q → f (p ^⋏ q) = f p ^⋏ f q)
    (hverum : f ^⊤ = ^⊤) (hk : k ≤ m) (hs : s + n ≤ m)
    (hu : ∀ i < k, IsSemiformula L₁ (n + 1) u.[i])
    (hdomain : ∀ i < k, f (domainAt L₁ tbl i) = domainAt L₁ tbl i)
    (hrelocate : ∀ i < k, f (relocate L₁ i s u.[i]) = relocate L₁ i s u'.[i]) :
    f (^⋀ guardVec L₁ tbl s u k) = ^⋀ guardVec L₁ tbl s u' k := by
  obtain ⟨qs, hlen, hq, hsh⟩ := exists_map_qqConj hand hverum (guardVec L₁ tbl s u k)
    (n := m) fun j hj ↦ hT.isSemiformula_guardVec hk hs hu (by simpa using hj)
  rw [hsh]
  congr 1
  apply nth_ext' k (by simp [hlen]) (by simp)
  intro i hi
  rw [hq i (by simpa using hi), nth_guardVec tbl s u k i hi, nth_guardVec tbl s u' k i hi,
    hand _ _ (hT.isSemiformula_domainAt (lt_of_lt_of_le hi hk)).isUFormula
      ((hu i hi).relocate (lt_of_lt_of_le hi hk) hs).isUFormula, hdomain i hi, hrelocate i hi]

lemma IsTable.shift_qqConj_guardVec {tbl n m k s w w' : V} (hT : IsTable L₁ L₂ tbl) (hk : k ≤ m)
    (hs : s + n ≤ m) (hw : ∀ i < k, IsSemiformula L₁ (n + 1) w.[i])
    (hw' : ∀ i < k, w'.[i] = shift L₁ w.[i]) :
    shift L₁ (^⋀ guardVec L₁ tbl s w k) = ^⋀ guardVec L₁ tbl s w' k :=
  hT.map_qqConj_guardVec (fun _ _ ↦ shift_and) (by simp) hk hs hw
    (fun i hi ↦ (hT.isSemisentence_domainAt (lt_of_lt_of_le hi hk)).shift_eq)
    fun i hi ↦ by rw [shift_relocate (hw i hi) (lt_of_lt_of_le hi hk) hs, hw' i hi]

@[simp]
lemma isRel_eq_quote : L₁.IsRel 2 (Encodable.encode (Language.Eq.eq : L₁.Rel 2) : V) :=
  codeIn_rel_quote (V := V) Language.Eq.eq

lemma IsTable.isSemiformula_funcBody {tbl n k f v : V} (hT : IsTable L₁ L₂ tbl) (hf : L₂.IsFunc k f)
    (hv : IsSemitermVec L₂ k n v)
    (H : ∀ i < k, IsSemiformula L₁ (n + 1) (varEqual L₁ L₂ tbl v.[i])) :
    IsSemiformula L₁ (n + 1 + k)
      (imp L₁ (^⋀ guardVec L₁ tbl (k + 1) (varEqualVec L₁ L₂ tbl k v) k)
        (funcTail L₁ tbl k f)) := by
  have h₁ : ∀ i < k, IsSemiformula L₁ (n + 1) (varEqualVec L₁ L₂ tbl k v).[i] := by
    intro i hi
    rw [nth_varEqualVec hv.isUTerm hi]
    exact H i hi
  have h₂ : k ≤ n + 1 + k := by simp
  have h₃ : k + 1 + n ≤ n + 1 + k := (add_arity_comm k n).le
  exact IsSemiformula.imp.mpr
    ⟨IsSemiformula.qqConj_guardVec hT h₂ h₃ h₁, hT.isSemiformula_funcTail hf (by simp)⟩

lemma IsSemiformula.varEqual {tbl n t : V} (hT : IsTable L₁ L₂ tbl) (ht : IsSemiterm L₂ n t) :
    IsSemiformula L₁ (n + 1) (Bootstrapping.varEqual L₁ L₂ tbl t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    simp [hz]
  | fvar x =>
    simp
  | func k f v hf hv ih =>
    rw [varEqual_func hf hv.isUTerm]
    exact IsSemiformula.qqAlls (hT.isSemiformula_funcBody hf hv ih)

lemma IsTable.isSemiformula_varEqualVec_nth {tbl n k v i : V} (hT : IsTable L₁ L₂ tbl)
    (hv : IsSemitermVec L₂ k n v) (hi : i < k) :
    IsSemiformula L₁ (n + 1) (varEqualVec L₁ L₂ tbl k v).[i] := by
  rw [nth_varEqualVec hv.isUTerm hi]
  exact IsSemiformula.varEqual hT (hv.nth hi)

lemma IsTable.isSemiformula_relBody {tbl n k R v : V} (hT : IsTable L₁ L₂ tbl) (hR : L₂.IsRel k R)
    (hv : IsSemitermVec L₂ k n v) :
    IsSemiformula L₁ (n + k)
      (imp L₁ (^⋀ guardVec L₁ tbl k (varEqualVec L₁ L₂ tbl k v) k) (tableRel tbl k R)) :=
  IsSemiformula.imp.mpr
    ⟨IsSemiformula.qqConj_guardVec hT (by simp) (add_comm k n).le
      fun i hi ↦ hT.isSemiformula_varEqualVec_nth hv hi, (hT.rel hR).isSemiformula.weaken (by simp)⟩

lemma IsSemiformula.translateRel {tbl n k R v : V} (hT : IsTable L₁ L₂ tbl) (hR : L₂.IsRel k R)
    (hv : IsSemitermVec L₂ k n v) :
    IsSemiformula L₁ n (Bootstrapping.translateRel L₁ L₂ tbl k R v) :=
  IsSemiformula.qqAlls (hT.isSemiformula_relBody hR hv)

lemma IsSemiformula.translate {tbl n p : V} (hT : IsTable L₁ L₂ tbl) (hp : IsSemiformula L₂ n p) :
    IsSemiformula L₁ n (Bootstrapping.translate L₁ L₂ tbl p) := by
  have hd := hT.isSemiformula_domainAt_zero
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    simpa [hR, hv.isUTerm] using IsSemiformula.translateRel hT hR hv
  | nrel n k R v hR hv =>
    simpa [hR, hv.isUTerm] using (IsSemiformula.translateRel hT hR hv).neg
  | verum n =>
    simp
  | falsum n =>
    simp
  | and n p q hp hq ihp ihq =>
    simp [*, hp.isUFormula, hq.isUFormula]
  | or n p q hp hq ihp ihq =>
    simp [*, hp.isUFormula, hq.isUFormula]
  | all n p hp ih =>
    simp [*, hp.isUFormula]
  | exs n p hp ih =>
    simp [*, hp.isUFormula]

lemma IsUFormula.translate {tbl p : V} (hT : IsTable L₁ L₂ tbl) (hp : IsUFormula L₂ p) :
    IsUFormula L₁ (Bootstrapping.translate L₁ L₂ tbl p) :=
  (IsSemiformula.translate hT hp.isSemiformula).isUFormula

lemma translate_neg {tbl n p : V} (hT : IsTable L₁ L₂ tbl) (hp : IsSemiformula L₂ n p) :
    translate L₁ L₂ tbl (neg L₂ p) = neg L₁ (translate L₁ L₂ tbl p) := by
  have hd := (hT.isSemiformula_domainAt_zero 0).isUFormula
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    simp [hR, hv.isUTerm]
  | nrel n k R v hR hv =>
    simp [hR, hv.isUTerm, (IsSemiformula.translateRel hT hR hv).isUFormula]
  | verum n =>
    simp
  | falsum n =>
    simp
  | and n p q hp hq ihp ihq =>
    simp [*, hp.isUFormula, hq.isUFormula, IsUFormula.translate hT]
  | or n p q hp hq ihp ihq =>
    simp [*, hp.isUFormula, hq.isUFormula, IsUFormula.translate hT]
  | all n p hp ih =>
    simp [*, imp, hp.isUFormula, IsUFormula.translate hT]
  | exs n p hp ih =>
    simp [*, imp, hp.isUFormula, IsUFormula.translate hT]

lemma nth_varEqualVec_map {tbl k v v' : V} {F : V → V} (hv : IsUTermVec L₂ k v)
    (hv' : IsUTermVec L₂ k v')
    (H : ∀ i < k, varEqual L₁ L₂ tbl v'.[i] = F (varEqual L₁ L₂ tbl v.[i])) :
    ∀ i < k, (varEqualVec L₁ L₂ tbl k v').[i] = F (varEqualVec L₁ L₂ tbl k v).[i] := by
  intro i hi
  rw [nth_varEqualVec hv' hi, nth_varEqualVec hv hi, H i hi]

lemma varEqual_termShift {tbl n t : V} (hT : IsTable L₁ L₂ tbl) (ht : IsSemiterm L₂ n t) :
    varEqual L₁ L₂ tbl (termShift L₂ t) = shift L₁ (varEqual L₁ L₂ tbl t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    simp
  | fvar x =>
    simp
  | func k f v hf hv ih =>
    have h₂ :=
      hT.isSemiformula_funcBody hf hv (fun i hi ↦ IsSemiformula.varEqual hT (hv.nth hi))
    obtain ⟨h₃, h₄⟩ := IsSemiformula.imp.mp h₂
    have h₅ := nth_varEqualVec_map (tbl := tbl) (F := shift L₁) hv.isUTerm
      hv.termShiftVec.isUTerm fun i hi ↦ by rw [nth_termShiftVec hv.isUTerm hi]; exact ih i hi
    rw [termShift_func hf hv.isUTerm, varEqual_func hf hv.termShiftVec.isUTerm,
      varEqual_func hf hv.isUTerm, shift_qqAlls h₂.isUFormula k, shift_imp h₃ h₄,
      hT.shift_qqConj_guardVec (by simp) (add_arity_comm k n).le
        (fun i hi ↦ hT.isSemiformula_varEqualVec_nth hv hi) h₅,
      (hT.isSemisentence_funcTail hf (lt_add_one k)).shift_eq]

lemma shift_translateRel {tbl n k R v : V} (hT : IsTable L₁ L₂ tbl) (hR : L₂.IsRel k R)
    (hv : IsSemitermVec L₂ k n v) :
    shift L₁ (Bootstrapping.translateRel L₁ L₂ tbl k R v) =
      Bootstrapping.translateRel L₁ L₂ tbl k R (termShiftVec L₂ k v) := by
  obtain ⟨h₁, h₂⟩ := IsSemiformula.imp.mp (hT.isSemiformula_relBody hR hv)
  have h₃ := nth_varEqualVec_map (tbl := tbl) (F := shift L₁) hv.isUTerm hv.termShiftVec.isUTerm
    fun i hi ↦ by rw [nth_termShiftVec hv.isUTerm hi]; exact varEqual_termShift hT (hv.nth hi)
  unfold Bootstrapping.translateRel
  rw [shift_qqAlls (hT.isSemiformula_relBody hR hv).isUFormula k, shift_imp h₁ h₂,
    hT.shift_qqConj_guardVec (by simp) (add_comm k n).le
      (fun i hi ↦ hT.isSemiformula_varEqualVec_nth hv hi) h₃, (hT.rel hR).shift_eq]

lemma translate_shift {tbl n p : V} (hT : IsTable L₁ L₂ tbl) (hp : IsSemiformula L₂ n p) :
    translate L₁ L₂ tbl (shift L₂ p) = shift L₁ (translate L₁ L₂ tbl p) := by
  have hd := hT.isSemiformula_domainAt_zero
  have hdu := (hd 0).isUFormula
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    simp [hR, hv.isUTerm, hv.termShiftVec.isUTerm, shift_translateRel hT hR hv]
  | nrel n k R v hR hv =>
    simp [hR, hv.isUTerm, hv.termShiftVec.isUTerm, shift_neg (IsSemiformula.translateRel hT hR hv),
      shift_translateRel hT hR hv]
  | verum n =>
    simp
  | falsum n =>
    simp
  | and n p q hp hq ihp ihq =>
    simp [*, hp.isUFormula, hq.isUFormula, IsUFormula.translate hT]
  | or n p q hp hq ihp ihq =>
    simp [*, hp.isUFormula, hq.isUFormula, IsUFormula.translate hT]
  | all n p hp ih =>
    simp [*, hp.isUFormula, IsUFormula.translate hT,
      (hT.isSemisentence_domainAt (i := 0) (m := n + 1) (by simp)).shift_eq,
      shift_imp (hd n) (IsSemiformula.translate hT hp)]
  | exs n p hp ih =>
    simp [*, hp.isUFormula, IsUFormula.translate hT,
      (hT.isSemisentence_domainAt (i := 0) (m := n + 1) (by simp)).shift_eq]

variable [L₂.Eq] in
lemma IsTableOf.isTable {T : Theory L₁} [𝗘𝗤 _ ⪯ T] {π : DirectTranslation T L₂} {tbl : V}
    (h : IsTableOf π tbl) (hL₂ : L₂.SymbolsStandard V) : IsTable L₁ L₂ tbl where
  domain := by
    rw [h.domain]
    simpa using Language.IsSemisentence.quote (V := V) π.domain.sentence
  rel hr := by
    obtain ⟨k', R, rfl, rfl⟩ := hL₂.1 _ _ hr
    rw [h.rel R]
    exact .quote _
  func hf := by
    obtain ⟨k', F, rfl, rfl⟩ := hL₂.2 _ _ hf
    rw [h.func F]
    simpa using Language.IsSemisentence.quote (V := V) (π.func F).sentence

/-! ## Substitution of variables -/

lemma subst_relocate_qVec {a b c j s v w E : V} (hw : IsSemitermVec L a c w)
    (hE : IsSemiformula L (a + 1) E) (hv : IsSemitermVec L (s + a) b v) (hj : j < s)
    (hvj : v.[j] = ^#j) (hvs : ∀ z < a, v.[s + z] = termSubst L (bvarVec s c) w.[z]) :
    subst L v (relocate L j s E) = relocate L j s (subst L (qVec L w) E) := by
  have hqw : IsSemitermVec L (a + 1) (c + 1) (qVec L w) := hw.qVec
  have hσ : IsSemitermVec L (a + 1) (s + a) (^#j ∷ bvarVec s a) :=
    IsSemitermVec.adjoin (IsSemitermVec.bvarVec le_rfl)
      (IsSemiterm.bvar.mpr (lt_of_lt_of_le hj le_self_add))
  have hτ : IsSemitermVec L (c + 1) (s + c) (^#j ∷ bvarVec s c) :=
    IsSemitermVec.adjoin (IsSemitermVec.bvarVec le_rfl)
      (IsSemiterm.bvar.mpr (lt_of_lt_of_le hj le_self_add))
  rw [relocate_eq_subst hE, relocate_eq_subst (hE.subst hqw), substs_substs hE hv hσ,
    substs_substs hE hτ hqw]
  apply subst_congr hE (hv.termSubstVec hσ).isUTerm (hτ.termSubstVec hqw).isUTerm le_rfl le_rfl
  intro i hi
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · simp [nth_termSubstVec hσ.isUTerm hi, nth_termSubstVec hqw.isUTerm hi, nth_qVec_zero, hvj]
  · have hi' : i < a := by simpa using hi
    rw [nth_termSubstVec hσ.isUTerm hi, nth_adjoin_succ, nth_bvarVec _ _ _ hi', termSubst_bvar,
      hvs i hi', nth_termSubstVec hqw.isUTerm hi, nth_qVec_succ hw.isUTerm hi',
      substs_cons_bShift (hw.nth hi')]

lemma IsTable.subst_domainAt {tbl i l v : V} (hT : IsTable L₁ L₂ tbl) (hv : IsUTermVec L₁ l v)
    (hk : i + 1 ≤ l) (H : ∀ x < i + 1, v.[x] = ^#x) :
    subst L₁ v (domainAt L₁ tbl i) = domainAt L₁ tbl i :=
  subst_eq_self_of_le (hT.isSemiformula_domainAt (lt_add_one i)) hv hk H

lemma IsTable.subst_qVec_domainAt {tbl n m w : V} (hT : IsTable L₁ L₂ tbl)
    (hw : IsSemitermVec L₁ n m w) :
    subst L₁ (qVec L₁ w) (domainAt L₁ tbl 0) = domainAt L₁ tbl 0 :=
  hT.subst_domainAt hw.qVec.isUTerm (by simp) fun x hx ↦ by
    obtain rfl : x = 0 := by simpa using hx
    exact nth_qVec_zero w

lemma IsTable.subst_funcTail {tbl k f l v : V} (hT : IsTable L₁ L₂ tbl) (hf : L₂.IsFunc k f)
    (hv : IsUTermVec L₁ l v) (hk : k + 1 ≤ l) (H : ∀ x < k + 1, v.[x] = ^#x) :
    subst L₁ v (funcTail L₁ tbl k f) = funcTail L₁ tbl k f :=
  subst_eq_self_of_le (hT.isSemiformula_funcTail hf (lt_add_one k)) hv hk H

lemma IsTable.subst_qqConj_guardVec {tbl n m k s N b w v u u' : V} (hT : IsTable L₁ L₂ tbl)
    (hw : IsSemitermVec L₁ n m w) (hv : IsSemitermVec L₁ (s + n) b v) (hks : k ≤ s) (hkt : k ≤ N)
    (hst : s + n ≤ N) (hvj : ∀ j < k, v.[j] = ^#j)
    (hvs : ∀ z < n, v.[s + z] = termSubst L₁ (bvarVec s m) w.[z])
    (hu : ∀ i < k, IsSemiformula L₁ (n + 1) u.[i])
    (hu' : ∀ i < k, u'.[i] = subst L₁ (qVec L₁ w) u.[i]) :
    subst L₁ v (^⋀ guardVec L₁ tbl s u k) = ^⋀ guardVec L₁ tbl s u' k :=
  haveI : 𝚺ᴬ₁-Function₁ (subst L₁ v) := by definability
  hT.map_qqConj_guardVec (fun _ _ ↦ substs_and) (by simp) hkt hst hu
    (fun i hi ↦ hT.subst_domainAt hv.isUTerm
      (succ_le_iff_lt.mpr (lt_of_lt_of_le (lt_of_lt_of_le hi hks) le_self_add))
      fun x hx ↦ hvj x (lt_of_le_of_lt (lt_succ_iff_le.mp hx) hi))
    fun i hi ↦ by
      rw [subst_relocate_qVec hw (hu i hi) hv (lt_of_lt_of_le hi hks) (hvj i hi) hvs, hu' i hi]

lemma varEqual_termSubst {tbl : V} (hT : IsTable L₁ L₂ tbl) {n m w t : V}
    (hw : IsSemitermVec L₂ n m w)
    (hvar : ∀ i < n, (∃ z, w.[i] = ^#z) ∨ (∃ x, w.[i] = ^&x)) (ht : IsSemiterm L₂ n t) :
    varEqual L₁ L₂ tbl (termSubst L₂ w t) = subst L₁ (qVec L₁ w) (varEqual L₁ L₂ tbl t) := by
  have hw₁ : IsSemitermVec L₁ n m w := hw.of_var hvar
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    rcases hvar z hz with ⟨y, hy⟩ | ⟨x, hx⟩
    · simp [hy, nth_qVec_succ hw₁.isUTerm hz]
    · simp [hx, nth_qVec_succ hw₁.isUTerm hz]
  | fvar x =>
    simp
  | func k f v hf hv ih =>
    have h₂ := hT.isSemiformula_funcBody hf hv (fun i hi ↦ IsSemiformula.varEqual hT (hv.nth hi))
    obtain ⟨h₃, h₄⟩ := IsSemiformula.imp.mp h₂
    have hvw : IsUTermVec L₂ k (termSubstVec L₂ k w v) :=
      (IsSemitermVec.termSubstVec hw hv).isUTerm
    have h₅ := nth_varEqualVec_map (tbl := tbl) (F := subst L₁ (qVec L₁ w)) hv.isUTerm hvw
      fun i hi ↦ by rw [nth_termSubstVec hv.isUTerm hi]; exact ih i hi
    obtain ⟨v', hv', h₆, h₇⟩ := exists_vec_shift hw₁.qVec k
    have hk0 : v'.[k] = ^#k := by
      have h₈ := h₇ 0 (by simp)
      rw [nth_qVec_zero, termSubst_bvar, nth_bvarVec _ _ _ (by simp)] at h₈
      simpa using h₈
    have hvs : ∀ z < n, v'.[k + 1 + z] = termSubst L₁ (bvarVec (k + 1) m) w.[z] := by
      intro z hz
      have e : k + 1 + z = k + (z + 1) := by simp only [add_comm, add_left_comm]
      rw [e, h₇ (z + 1) (by simpa using hz), nth_qVec_succ hw₁.isUTerm hz,
        termSubst_bvarVec_termBShift k (hw₁.nth hz)]
    have hv₁ : IsSemitermVec L₁ (k + 1 + n) (m + 1 + k) v' := by
      rwa [add_arity_comm k n]
    rw [termSubst_func hf hv.isUTerm, varEqual_func hf hvw, varEqual_func hf hv.isUTerm,
      subst_qqAlls_vec hw₁.qVec h₂.isUFormula hv' h₆ h₇, subst_imp hv' h₃ h₄,
      hT.subst_qqConj_guardVec hw₁ hv₁ le_self_add le_add_self (add_arity_comm k n).le h₆ hvs
        (fun i hi ↦ hT.isSemiformula_varEqualVec_nth hv hi) h₅,
      hT.subst_funcTail hf hv'.isUTerm (le_self_add.trans (add_arity_comm k n).le)
        (fun x hx ↦ by
        rcases lt_or_ge x k with hxk | hxk
        · exact h₆ x hxk
        · obtain rfl : x = k := le_antisymm (lt_succ_iff_le.mp hx) hxk
          exact hk0)]

lemma subst_translateRel {tbl n m k R v w : V} (hT : IsTable L₁ L₂ tbl)
    (hw : IsSemitermVec L₂ n m w) (hvar : ∀ i < n, (∃ z, w.[i] = ^#z) ∨ (∃ x, w.[i] = ^&x))
    (hR : L₂.IsRel k R) (hv : IsSemitermVec L₂ k n v) :
    subst L₁ w (Bootstrapping.translateRel L₁ L₂ tbl k R v) =
      Bootstrapping.translateRel L₁ L₂ tbl k R (termSubstVec L₂ k w v) := by
  have hw₁ : IsSemitermVec L₁ n m w := hw.of_var hvar
  obtain ⟨h₁, h₂⟩ := IsSemiformula.imp.mp (hT.isSemiformula_relBody hR hv)
  have h₃ := nth_varEqualVec_map (tbl := tbl) (F := subst L₁ (qVec L₁ w)) hv.isUTerm
    (IsSemitermVec.termSubstVec hw hv).isUTerm fun i hi ↦ by
      rw [nth_termSubstVec hv.isUTerm hi]; exact varEqual_termSubst hT hw hvar (hv.nth hi)
  obtain ⟨v', hv', h₆, h₇⟩ := exists_vec_shift hw₁ k
  have hv'' : IsSemitermVec L₁ (k + n) (m + k) v' := by
    rwa [add_comm k n]
  unfold Bootstrapping.translateRel
  rw [subst_qqAlls_vec hw₁ (hT.isSemiformula_relBody hR hv).isUFormula hv' h₆ h₇,
    subst_imp hv' h₁ h₂,
    hT.subst_qqConj_guardVec hw₁ hv'' le_rfl (by simp) (add_comm k n).le h₆ h₇
      (fun i hi ↦ hT.isSemiformula_varEqualVec_nth hv hi) h₃,
    subst_eq_self_of_le (hT.rel hR).isSemiformula hv'.isUTerm (by simp) h₆]

lemma translate_subst {tbl : V} (hT : IsTable L₁ L₂ tbl) {n m w p : V} (hw : IsSemitermVec L₂ n m w)
    (hvar : ∀ i < n, (∃ z, w.[i] = ^#z) ∨ (∃ x, w.[i] = ^&x)) (hp : IsSemiformula L₂ n p) :
    translate L₁ L₂ tbl (subst L₂ w p) = subst L₁ w (translate L₁ L₂ tbl p) := by
  suffices H : ∀ m w : V, IsSemitermVec L₂ n m w →
      (∀ i < n, (∃ z, w.[i] = ^#z) ∨ (∃ x, w.[i] = ^&x)) →
        translate L₁ L₂ tbl (subst L₂ w p) = subst L₁ w (translate L₁ L₂ tbl p) from
    H m w hw hvar
  clear hw hvar m w
  have hd := hT.isSemiformula_domainAt_zero
  have hdu := (hd 0).isUFormula
  induction hp using IsSemiformula.pi1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    intro m w hw hvar
    simp [hR, hv.isUTerm, (IsSemitermVec.termSubstVec hw hv).isUTerm,
      subst_translateRel hT hw hvar hR hv]
  | nrel n k R v hR hv =>
    intro m w hw hvar
    simp [hR, hv.isUTerm, (IsSemitermVec.termSubstVec hw hv).isUTerm,
      substs_neg (IsSemiformula.translateRel hT hR hv) (hw.of_var hvar),
      subst_translateRel hT hw hvar hR hv]
  | verum n =>
    intro m w hw hvar
    simp
  | falsum n =>
    intro m w hw hvar
    simp
  | and n p q hp hq ihp ihq =>
    intro m w hw hvar
    simp [*, hp.isUFormula, hq.isUFormula, IsUFormula.translate hT, (hp.subst hw).isUFormula,
      (hq.subst hw).isUFormula, ihp m w hw hvar, ihq m w hw hvar]
  | or n p q hp hq ihp ihq =>
    intro m w hw hvar
    simp [*, hp.isUFormula, hq.isUFormula, IsUFormula.translate hT, (hp.subst hw).isUFormula,
      (hq.subst hw).isUFormula, ihp m w hw hvar, ihq m w hw hvar]
  | all n p hp ih =>
    intro m w hw hvar
    have hq := qVec_eq_of_var (L' := L₁) hw hvar
    have hw₁ : IsSemitermVec L₁ n m w := hw.of_var hvar
    have hw' : IsSemitermVec L₂ (n + 1) (m + 1) (qVec L₁ w) := by rw [← hq]; exact hw.qVec
    have ih' := ih (m + 1) (qVec L₁ w) hw' (by rw [← hq]; exact hvar_qVec hw hvar)
    simp [*, hp.isUFormula, IsUFormula.translate hT, (hp.subst hw').isUFormula,
      subst_imp hw₁.qVec (hd n) (IsSemiformula.translate hT hp), hT.subst_qVec_domainAt hw₁]
  | exs n p hp ih =>
    intro m w hw hvar
    have hq := qVec_eq_of_var (L' := L₁) hw hvar
    have hw₁ : IsSemitermVec L₁ n m w := hw.of_var hvar
    have hw' : IsSemitermVec L₂ (n + 1) (m + 1) (qVec L₁ w) := by rw [← hq]; exact hw.qVec
    have ih' := ih (m + 1) (qVec L₁ w) hw' (by rw [← hq]; exact hvar_qVec hw hvar)
    simp [*, hp.isUFormula, IsUFormula.translate hT, (hp.subst hw').isUFormula,
      hT.subst_qVec_domainAt hw₁]

lemma translate_substs1_fvar {tbl : V} (hT : IsTable L₁ L₂ tbl) {p : V} (x : V)
    (hp : IsSemiformula L₂ 1 p) :
    translate L₁ L₂ tbl (substs1 L₂ (^&x) p) = substs1 L₁ (^&x) (translate L₁ L₂ tbl p) := by
  have hw : IsSemitermVec L₂ 1 0 (?[^&x] : V) := IsSemitermVec.singleton.mpr (IsSemiterm.fvar _ _)
  have hvar : ∀ i < 1, (∃ z, (?[^&x] : V).[i] = ^#z) ∨ (∃ y, (?[^&x] : V).[i] = ^&y) := by
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    exact Or.inr ⟨x, by simp⟩
  unfold substs1
  exact translate_subst hT hw hvar hp

/-! ## Substitution of free variables -/

lemma fvSubst_relocate {w n i s p : V} (hw : IsSemitermVec L (len w) 0 w)
    (hp : IsSemiformula L (n + 1) p) :
    fvSubst L w (relocate L i s p) = relocate L i s (fvSubst L w p) := by
  have hw₁ : IsSemitermVec L (len w) (n + 1) w := hw.weaken (by simp)
  have hv : IsSemitermVec L (n + 1) (i + (s + n) + 1) (^#i ∷ bvarVec s n) :=
    IsSemitermVec.adjoin (IsSemitermVec.bvarVec (le_trans le_add_self le_self_add))
      (IsSemiterm.bvar.mpr (lt_of_le_of_lt le_self_add (lt_add_one _)))
  rw [relocate_eq_subst hp, relocate_eq_subst (hp.fvSubst hw₁), fvSubst_subst hw hv hp,
    termFvSubstVec_bvar_cons]

lemma IsTable.fvSubst_qqConj_guardVec {tbl n m k s w u u' : V} (hT : IsTable L₁ L₂ tbl)
    (hw : ∀ i < len w, ∃ x, w.[i] = ^&x) (hk : k ≤ m) (hs : s + n ≤ m)
    (hu : ∀ i < k, IsSemiformula L₁ (n + 1) u.[i]) (hu' : ∀ i < k, u'.[i] = fvSubst L₁ w u.[i]) :
    fvSubst L₁ w (^⋀ guardVec L₁ tbl s u k) = ^⋀ guardVec L₁ tbl s u' k :=
  haveI : 𝚺ᴬ₁-Function₁ (fvSubst L₁ w) := by definability
  hT.map_qqConj_guardVec (fun _ _ ↦ fvSubst_and) (by simp) hk hs hu
    (fun i hi ↦ (hT.isSemisentence_domainAt (lt_of_lt_of_le hi hk)).fvSubst_eq_self)
    fun i hi ↦ by
      rw [fvSubst_relocate (isSemitermVec_of_fvar (L := L₁) 0 hw) (hu i hi), hu' i hi]

lemma varEqual_termFvSubst {tbl w n t : V} (hT : IsTable L₁ L₂ tbl)
    (hw : ∀ i < len w, ∃ x, w.[i] = ^&x) (ht : IsSemiterm L₂ n t) :
    varEqual L₁ L₂ tbl (termFvSubst L₂ w t) = fvSubst L₁ w (varEqual L₁ L₂ tbl t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z _ =>
    simp [termFvSubstVec_pair]
  | fvar x =>
    by_cases hx : x < len w
    · obtain ⟨y, hy⟩ := hw x hx
      simp [termFvSubstVec_pair, hx, hy]
    · simp [termFvSubstVec_pair, hx]
  | func k f v hf hv ih =>
    have h₂ := hT.isSemiformula_funcBody hf hv (fun i hi ↦ IsSemiformula.varEqual hT (hv.nth hi))
    obtain ⟨h₃, h₄⟩ := IsSemiformula.imp.mp h₂
    have hvw : IsUTermVec L₂ k (termFvSubstVec L₂ k w v) :=
      (IsSemitermVec.termFvSubstVec (isSemitermVec_of_fvar n hw) hv).isUTerm
    have h₅ := nth_varEqualVec_map (tbl := tbl) (F := fvSubst L₁ w) hv.isUTerm hvw
      fun i hi ↦ by rw [nth_termFvSubstVec hv.isUTerm hi]; exact ih i hi
    rw [termFvSubst_func hf hv.isUTerm, varEqual_func hf hvw, varEqual_func hf hv.isUTerm,
      fvSubst_qqAlls h₂.isUFormula k,
      fvSubst_imp (isSemitermVec_of_fvar (L := L₁) (n + 1 + k) hw) h₃ h₄,
      (hT.isSemisentence_funcTail hf (show k < n + 1 + k by simp)).fvSubst_eq_self,
      hT.fvSubst_qqConj_guardVec hw (by simp) (add_arity_comm k n).le
        (fun i hi ↦ hT.isSemiformula_varEqualVec_nth hv hi) h₅]

lemma fvSubst_translateRel {tbl n k R v w : V} (hT : IsTable L₁ L₂ tbl)
    (hw : ∀ i < len w, ∃ x, w.[i] = ^&x) (hR : L₂.IsRel k R) (hv : IsSemitermVec L₂ k n v) :
    fvSubst L₁ w (Bootstrapping.translateRel L₁ L₂ tbl k R v) =
      Bootstrapping.translateRel L₁ L₂ tbl k R (termFvSubstVec L₂ k w v) := by
  obtain ⟨h₁, h₂⟩ := IsSemiformula.imp.mp (hT.isSemiformula_relBody hR hv)
  have h₃ := nth_varEqualVec_map (tbl := tbl) (F := fvSubst L₁ w) hv.isUTerm
    (IsSemitermVec.termFvSubstVec (isSemitermVec_of_fvar n hw) hv).isUTerm fun i hi ↦ by
      rw [nth_termFvSubstVec hv.isUTerm hi]; exact varEqual_termFvSubst hT hw (hv.nth hi)
  unfold Bootstrapping.translateRel
  rw [fvSubst_qqAlls (hT.isSemiformula_relBody hR hv).isUFormula k,
    fvSubst_imp (isSemitermVec_of_fvar (L := L₁) (n + k) hw) h₁ h₂,
    hT.fvSubst_qqConj_guardVec hw (by simp) (add_comm k n).le
      (fun i hi ↦ hT.isSemiformula_varEqualVec_nth hv hi) h₃,
    (hT.rel hR).fvSubst_eq_self]

lemma translate_fvSubst {tbl w n p : V} (hT : IsTable L₁ L₂ tbl)
    (hw : ∀ i < len w, ∃ x, w.[i] = ^&x) (hp : IsSemiformula L₂ n p) :
    translate L₁ L₂ tbl (fvSubst L₂ w p) = fvSubst L₁ w (translate L₁ L₂ tbl p) := by
  have hd := hT.isSemiformula_domainAt_zero
  have hdu := (hd 0).isUFormula
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    simp [hR, hv.isUTerm, (IsSemitermVec.termFvSubstVec (isSemitermVec_of_fvar n hw) hv).isUTerm,
      fvSubst_translateRel hT hw hR hv]
  | nrel n k R v hR hv =>
    simp [hR, hv.isUTerm, (IsSemitermVec.termFvSubstVec (isSemitermVec_of_fvar n hw) hv).isUTerm,
      fvSubst_neg (isSemitermVec_of_fvar (L := L₁) n hw) (IsSemiformula.translateRel hT hR hv),
      fvSubst_translateRel hT hw hR hv]
  | verum n =>
    simp
  | falsum n =>
    simp
  | and n p q hp hq ihp ihq =>
    simp [*, hp.isUFormula, hq.isUFormula, IsUFormula.translate hT,
      (hp.fvSubst (isSemitermVec_of_fvar n hw)).isUFormula,
      (hq.fvSubst (isSemitermVec_of_fvar n hw)).isUFormula]
  | or n p q hp hq ihp ihq =>
    simp [*, hp.isUFormula, hq.isUFormula, IsUFormula.translate hT,
      (hp.fvSubst (isSemitermVec_of_fvar n hw)).isUFormula,
      (hq.fvSubst (isSemitermVec_of_fvar n hw)).isUFormula]
  | all n p hp ih =>
    simp [*, hp.isUFormula, IsUFormula.translate hT,
      (hp.fvSubst (isSemitermVec_of_fvar (n + 1) hw)).isUFormula,
      fvSubst_imp (isSemitermVec_of_fvar (L := L₁) (n + 1) hw) (hd n)
        (IsSemiformula.translate hT hp),
      (hT.isSemisentence_domainAt (i := 0) (m := n + 1) (by simp)).fvSubst_eq_self]
  | exs n p hp ih =>
    simp [*, hp.isUFormula, IsUFormula.translate hT,
      (hp.fvSubst (isSemitermVec_of_fvar (n + 1) hw)).isUFormula,
      (hT.isSemisentence_domainAt (i := 0) (m := n + 1) (by simp)).fvSubst_eq_self]

end Commutation

section TranslationTable

attribute [local simp] Semiformula.substs_substs

/-! ## Vectors of domain formulas and of equations -/

section vectors

variable (L : Language) [L.Encodable] [L.LORDefinable]

noncomputable def domainVec.blueprint : PR.Blueprint 2 where
  zero := .mkSigma “y tbl s. y = 0”
  succ := .mkSigma
    “y ih k tbl s. ∃ d, !(domainAtGraph L) d tbl (s + k) ∧ !concatDef y ih d”

noncomputable def domainVec.construction : PR.Construction V (domainVec.blueprint L) where
  zero := fun _ ↦ 0
  succ := fun x k ih ↦ concat ih (domainAt L (x 0) (x 1 + k))
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

/-- `domainVec L tbl s k` is the vector whose `j`-th entry, for `j < k`, is the domain formula of
`tbl` at `^#(s + j)`. -/
noncomputable def domainVec (tbl s k : V) : V := (domainVec.construction L).result ![tbl, s] k

/-- The `𝚺ᴬ₁` graph of `domainVec`, with argument order `(y, tbl, s, k)`. -/
noncomputable def domainVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (domainVec.blueprint L).resultDef |>.rew (Rew.subst ![#0, #3, #1, #2])

variable [L.Eq]

noncomputable def equationVec.blueprint : PR.Blueprint 2 where
  zero := .mkSigma “y a b. y = 0”
  succ := .mkSigma
    “y ih k a b. ∃ x, !qqBvarDef x (a + k) ∧ ∃ z, !qqBvarDef z (b + k) ∧ ∃ e, !mkVec₂Def e x z ∧
      ∃ r, !qqRelDef r 2 ↑(Encodable.encode (Language.Eq.eq : L.Rel 2)) e ∧ !concatDef y ih r”

noncomputable def equationVec.construction : PR.Construction V (equationVec.blueprint L) where
  zero := fun _ ↦ 0
  succ := fun x k ih ↦
    concat ih (^rel 2 (Encodable.encode (Language.Eq.eq : L.Rel 2) : V) ?[^#(x 0 + k), ^#(x 1 + k)])
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, numeral_eq_natCast]

/-- `equationVec L a b k` is the vector whose `j`-th entry, for `j < k`, is the equation
`^#(a + j) = ^#(b + j)`. -/
noncomputable def equationVec (a b k : V) : V := (equationVec.construction L).result ![a, b] k

/-- The `𝚺ᴬ₁` graph of `equationVec`, with argument order `(y, a, b, k)`. -/
noncomputable def equationVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (equationVec.blueprint L).resultDef |>.rew (Rew.subst ![#0, #3, #1, #2])

variable {L}

omit [L.Eq] in
instance domainVec.defined : 𝚺ᴬ₁-Function₃[V] domainVec L via domainVecGraph L := .mk fun v ↦ by
  simp [(domainVec.construction L).result_defined_iff, domainVecGraph]; rfl

omit [L.Eq] in
instance domainVec.definable : 𝚺ᴬ₁-Function₃[V] domainVec L := domainVec.defined.to_definable

omit [L.Eq] in
instance domainVec.definable' : Γᴬ_[m + 1]-Function₃[V] domainVec L :=
  domainVec.definable.of_sigmaOne

instance equationVec.defined : 𝚺ᴬ₁-Function₃[V] equationVec L via equationVecGraph L :=
  .mk fun v ↦ by simp [(equationVec.construction L).result_defined_iff, equationVecGraph]; rfl

instance equationVec.definable : 𝚺ᴬ₁-Function₃[V] equationVec L :=
  equationVec.defined.to_definable

instance equationVec.definable' : Γᴬ_[m + 1]-Function₃[V] equationVec L :=
  equationVec.definable.of_sigmaOne

omit [L.Eq] in
@[simp]
lemma domainVec_zero (tbl s : V) : domainVec L tbl s 0 = 0 := by
  simp [domainVec, domainVec.construction]

omit [L.Eq] in
@[simp]
lemma domainVec_succ (tbl s k : V) :
    domainVec L tbl s (k + 1) = concat (domainVec L tbl s k) (domainAt L tbl (s + k)) := by
  simp [domainVec, domainVec.construction]

omit [L.LORDefinable] in
@[simp]
lemma equationVec_zero (a b : V) : equationVec L a b 0 = 0 := by
  simp [equationVec, equationVec.construction]

omit [L.LORDefinable] in
@[simp]
lemma equationVec_succ (a b k : V) :
    equationVec L a b (k + 1) = concat (equationVec L a b k)
      (^rel 2 (Encodable.encode (Language.Eq.eq : L.Rel 2) : V) ?[^#(a + k), ^#(b + k)]) := by
  simp [equationVec, equationVec.construction]

omit [L.Eq] in
@[simp]
lemma len_domainVec (tbl s k : V) : len (domainVec L tbl s k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => simp [ih]

omit [L.Eq] in
lemma nth_domainVec (tbl s k : V) :
    ∀ j < k, (domainVec L tbl s k).[j] = domainAt L tbl (s + j) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    intro j hj
    rcases (lt_succ_iff_le.mp hj).lt_or_eq with hlt | rfl
    · rw [domainVec_succ, concat_nth_lt _ _ (by simpa using hlt)]
      exact ih j hlt
    · rw [domainVec_succ, concat_nth_len' _ _ (by simp)]

omit [L.LORDefinable] in
@[simp]
lemma len_equationVec (a b k : V) : len (equationVec L a b k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => simp [ih]

omit [L.LORDefinable] in
lemma nth_equationVec (a b k : V) : ∀ j < k, (equationVec L a b k).[j] =
    ^rel 2 (Encodable.encode (Language.Eq.eq : L.Rel 2) : V) ?[^#(a + j), ^#(b + j)] := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    intro j hj
    rcases (lt_succ_iff_le.mp hj).lt_or_eq with hlt | rfl
    · rw [equationVec_succ, concat_nth_lt _ _ (by simpa using hlt)]
      exact ih j hlt
    · rw [equationVec_succ, concat_nth_len' _ _ (by simp)]

end vectors

/-! ## Codes of the conditions on a table -/

section codes

variable (L : Language) [L.Encodable] [L.LORDefinable] [L.Eq]

/-- The code of `⋀ i, δ(^#i) → ∃ y, δ(y) ∧ γ(y, ^#0, …, ^#(k - 1))` (with `k` free bound
variables), where `δ` is the domain formula of `tbl` and `γ` the graph of the `k`-ary function
symbol `f`. -/
noncomputable def funcExistsCode (tbl k f : V) : V :=
  imp L (^⋀ domainVec L tbl 0 k)
    (^∃ (domainAt L tbl 0 ^⋏ subst L (^#0 ∷ bvarVec 1 k) (tableFunc tbl k f)))

/-- The code of the uniqueness of the value of the graph `γ` of `f` on the domain `δ`, with `k + 2`
free bound variables: `⋀ i, δ(^#(i + 2)) ∧ δ(^#0) ∧ δ(^#1) ∧ γ(^#0, …) ∧ γ(^#1, …) → ^#0 = ^#1`. -/
noncomputable def funcUniqueCode (tbl k f : V) : V :=
  imp L ((^⋀ domainVec L tbl 2 k) ^⋏ domainAt L tbl 0 ^⋏ domainAt L tbl 1 ^⋏
      subst L (^#0 ∷ bvarVec 2 k) (tableFunc tbl k f) ^⋏
        subst L (^#1 ∷ bvarVec 2 k) (tableFunc tbl k f))
    (^rel 2 (Encodable.encode (Language.Eq.eq : L.Rel 2) : V) ?[^#0, ^#1])

/-- The code of the invariance of the graph `γ` of `f` under equality, with `2(k + 1)` free bound
variables: `⋀ j ≤ k, ^#j = ^#(k + 1 + j) → (γ(^#0, …, ^#k) → γ(^#(k + 1), …, ^#(2k + 1)))`. -/
noncomputable def funcCongrCode (tbl k f : V) : V :=
  imp L (^⋀ equationVec L 0 (k + 1) (k + 1))
    (imp L (subst L (bvarVec 0 (k + 1)) (tableFunc tbl k f))
      (subst L (bvarVec (k + 1) (k + 1)) (tableFunc tbl k f)))

instance funcExistsCode.definable : 𝚺ᴬ₁-Function₃[V] funcExistsCode L := by
  unfold funcExistsCode
  definability

instance funcUniqueCode.definable : 𝚺ᴬ₁-Function₃[V] funcUniqueCode L := by
  unfold funcUniqueCode
  definability

instance funcCongrCode.definable : 𝚺ᴬ₁-Function₃[V] funcCongrCode L := by
  unfold funcCongrCode
  definability

end codes

section preserveEqCode

variable (L₁ L₂ : Language) [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq]

/-- The code of `δ(^#1) → δ(^#0) → (ε(^#1, ^#0) ↔ ^#1 = ^#0)` (with two free bound variables),
where `δ` is the domain formula of `tbl` and `ε` the formula interpreting equality. -/
noncomputable def preserveEqCode (tbl : V) : V :=
  imp L₁ (domainAt L₁ tbl 1) (imp L₁ (domainAt L₁ tbl 0)
    (iff L₁ (subst L₁ ?[^#1, ^#0]
        (tableRel tbl 2 (Encodable.encode (Language.Eq.eq : L₂.Rel 2) : V)))
      (^rel 2 (Encodable.encode (Language.Eq.eq : L₁.Rel 2) : V) ?[^#1, ^#0])))

instance preserveEqCode.definable : 𝚺ᴬ₁-Function₁[V] preserveEqCode L₁ L₂ := by
  unfold preserveEqCode
  definability

end preserveEqCode

/-! ## Typed formulas of a table -/

section typed

section typedVal

variable {L : Language} [L.Encodable] [L.LORDefinable]

lemma val_allItr {n k : ℕ} (φ : Semiformula V L (n + k)) :
    (∀¹^[k] φ).val = qqAlls φ.val k := by
  induction k with
  | zero => simp
  | succ k ih => simpa [allItr_succ, qqAlls_all] using ih (∀¹ φ)

lemma val_conj_typed {n m : ℕ} (v : Fin m → Semiformula V L n) :
    (Matrix.conj v).val = ^⋀ matrixToVec fun i ↦ (v i).val := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Matrix.conj, ih, matrixToVec_succ, qqConj_cons, Semiformula.val_and]
    rfl

lemma val_allItr_imp_conj {n k : ℕ} (d : Semiformula V L 1) (A : Fin k → Semiformula V L 1)
    (C : Semiformula V L (n + k)) :
    (∀¹^[k] (Matrix.conj (fun i : Fin k ↦
        d.subst ![Semiterm.bvar (i.addCast n)] ⋏ (A i).subst ![Semiterm.bvar (i.addCast n)])
          🡒 C)).val =
      qqAlls (imp L (^⋀ matrixToVec fun i ↦
        (d.subst ![Semiterm.bvar (i.addCast n)] ⋏ (A i).subst ![Semiterm.bvar (i.addCast n)]).val)
          C.val) k := by
  rw [val_allItr, Semiformula.val_imp, val_conj_typed]

end typedVal

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] {tbl : V}

namespace IsTable

variable (hT : IsTable L₁ L₂ tbl)

/-- The domain formula of the table, as a typed formula. -/
noncomputable def domT : Semiformula V L₁ 1 :=
  ⟨tableDomain tbl, by simpa using hT.domain.isSemiformula⟩

/-- The formula of the graph of the function symbol `F`, as a typed formula. -/
noncomputable def funcT {k : ℕ} (F : L₂.Func k) : Semiformula V L₁ (k + 1) :=
  ⟨tableFunc tbl k ⌜F⌝, by simpa using (hT.func (codeIn_func_quote F)).isSemiformula⟩

/-- The formula interpreting the relation symbol `R`, as a typed formula. -/
noncomputable def relT {k : ℕ} (R : L₂.Rel k) : Semiformula V L₁ k :=
  ⟨tableRel tbl k ⌜R⌝, (hT.rel (codeIn_rel_quote R)).isSemiformula⟩

@[simp]
lemma domT_val : hT.domT.val = tableDomain tbl := rfl

@[simp]
lemma funcT_val {k : ℕ} (F : L₂.Func k) : (hT.funcT F).val = tableFunc tbl k ⌜F⌝ := rfl

@[simp]
lemma relT_val {k : ℕ} (R : L₂.Rel k) : (hT.relT R).val = tableRel tbl k ⌜R⌝ := rfl

lemma domT_shift : hT.domT.IsSemisentence := by
  ext
  simp [hT.domain.shift_eq]

lemma funcT_shift {k : ℕ} (F : L₂.Func k) : (hT.funcT F).IsSemisentence := by
  ext
  simp [(hT.func (codeIn_func_quote F)).shift_eq]

lemma relT_shift {k : ℕ} (R : L₂.Rel k) : (hT.relT R).IsSemisentence := by
  ext
  simp [(hT.rel (codeIn_rel_quote R)).shift_eq]

end IsTable

section bodies

variable {L : Language} [L.Encodable] [L.LORDefinable] [L.Eq] {k : ℕ} {f : V}

/-- `⋀ i, d(#i) → ∃ y, d(y) ∧ g(y, #0, …, #(k - 1))`. -/
noncomputable def funcExistsBody (d : Semiformula V L 1) (g : Semiformula V L (k + 1)) :
    Semiformula V L k :=
  Matrix.conj (fun i ↦ d.subst ![Semiterm.bvar i]) 🡒
    ∃¹ (d.subst ![Semiterm.bvar 0] ⋏ g.subst (Semiterm.bvar 0 :> fun i ↦ Semiterm.bvar i.succ))

/-- `⋀ i, d(#(i + 2)) ∧ d(#0) ∧ d(#1) ∧ g(#0, …) ∧ g(#1, …) → #0 = #1`. -/
noncomputable def funcUniqueBody (d : Semiformula V L 1) (g : Semiformula V L (k + 1)) :
    Semiformula V L (k + 2) :=
  (Matrix.conj (fun i ↦ d.subst ![Semiterm.bvar i.succ.succ]) ⋏
    d.subst ![Semiterm.bvar 0] ⋏ d.subst ![Semiterm.bvar 1] ⋏
    g.subst (Semiterm.bvar 0 :> fun i ↦ Semiterm.bvar i.succ.succ) ⋏
    g.subst (Semiterm.bvar 1 :> fun i ↦ Semiterm.bvar i.succ.succ)) 🡒
      Semiformula.equal (Semiterm.bvar 0) (Semiterm.bvar 1)

/-- `⋀ j, #j = #(k + 1 + j) → (g(#0, …, #k) → g(#(k + 1), …, #(2k + 1)))`. -/
noncomputable def funcCongrBody (g : Semiformula V L (k + 1)) :
    Semiformula V L ((k + 1) + (k + 1)) :=
  Matrix.conj (fun j : Fin (k + 1) ↦
      Semiformula.equal (Semiterm.bvar (Fin.castAdd (k + 1) j))
        (Semiterm.bvar (Fin.natAdd (k + 1) j))) 🡒
    (g.subst (fun j ↦ Semiterm.bvar (Fin.castAdd (k + 1) j)) 🡒
      g.subst (fun j ↦ Semiterm.bvar (Fin.natAdd (k + 1) j)))

omit [L.Eq] in
lemma val_conj_domainAt (d : Semiformula V L 1) (hd : d.val = tableDomain tbl) {n : ℕ} (s : ℕ)
    (f : Fin k → Fin n) (hf : ∀ i, (f i : ℕ) = s + i) :
    (Matrix.conj fun i ↦ d.subst ![Semiterm.bvar (f i)]).val = ^⋀ domainVec L tbl s k := by
  rw [val_conj_typed]
  congr 1
  symm
  rw [eq_matrixToVec_iff]
  constructor
  · simp
  · intro i
    rw [nth_domainVec _ _ _ _ (by simp), Semiformula.val_substs, hd, domainAt]
    simp [hf]

lemma val_conj_equation {n : ℕ} (a b : ℕ) (f g : Fin k → Fin n) (hf : ∀ i, (f i : ℕ) = a + i)
    (hg : ∀ i, (g i : ℕ) = b + i) :
    (Matrix.conj fun i ↦ Semiformula.equal (L := L) (Semiterm.bvar (f i))
      (Semiterm.bvar (g i)) : Semiformula V L n).val =
        ^⋀ equationVec L (a : V) (b : V) (k : V) := by
  rw [val_conj_typed]
  congr 1
  symm
  rw [eq_matrixToVec_iff]
  constructor
  · simp
  · intro i
    rw [nth_equationVec _ _ _ _ (by simp)]
    simp [Semiformula.equal, hf, hg, quote_rel_def]

omit [L.Eq] in
lemma val_subst_funcArgs (g : Semiformula V L (k + 1)) (hg : g.val = tableFunc tbl k f) {n : ℕ}
    (a : Fin n) (s : ℕ) (b : Fin k → Fin n) (hb : ∀ i, (b i : ℕ) = s + i) :
    (g.subst (Semiterm.bvar a :> fun i ↦ Semiterm.bvar (b i))).val =
      subst L (^#(a : V) ∷ bvarVec (s : V) k) (tableFunc tbl k f) := by
  rw [Semiformula.val_substs, hg, SemitermVec.val_cons, bvarVec_eq_matrixToVec]
  change subst L (^#(a : V) ∷ matrixToVec fun i ↦ (Semiterm.bvar (b i) : Semiterm V L n).val) _ = _
  congr 3
  funext i
  simp [hb, add_comm]

omit [L.Eq] in
private lemma isSemisentence_subst {k n : ℕ} {φ : Semiformula V L k} (hφ : φ.IsSemisentence)
    {w : SemitermVec V L k n} (hw : ∀ i, (w i).shift = w i) : (φ.subst w).IsSemisentence := by
  have : Semiterm.shift ⨟ w = w := funext hw
  rw [Semiformula.IsSemisentence, Semiformula.shift_substs, hφ.shift_eq, this]

omit [L.Eq] in
lemma funcExistsBody_val (d : Semiformula V L 1) (hd : d.val = tableDomain tbl)
    (g : Semiformula V L (k + 1)) (hg : g.val = tableFunc tbl k f) :
    (funcExistsBody d g).val = funcExistsCode L tbl k f := by
  have hc := val_conj_domainAt d hd (n := k) 0 (fun i ↦ i) (by simp)
  rw [funcExistsBody, Semiformula.val_imp, hc,
    Semiformula.val_exs, Semiformula.val_and,
    val_subst_funcArgs g hg 0 1 Fin.succ (by simp [add_comm]), Semiformula.val_substs, hd]
  simp [funcExistsCode, domainAt]

lemma funcUniqueBody_val (d : Semiformula V L 1) (hd : d.val = tableDomain tbl)
    (g : Semiformula V L (k + 1)) (hg : g.val = tableFunc tbl k f) :
    (funcUniqueBody d g).val = funcUniqueCode L tbl k f := by
  rw [funcUniqueBody, Semiformula.val_imp, Semiformula.val_and,
    val_conj_domainAt d hd 2 (fun i ↦ i.succ.succ) (fun i ↦ by simp; omega), Semiformula.val_and,
    Semiformula.val_and, Semiformula.val_and,
    val_subst_funcArgs g hg 0 2 (fun i ↦ i.succ.succ) (fun i ↦ by simp; omega),
    val_subst_funcArgs g hg 1 2 (fun i ↦ i.succ.succ) (fun i ↦ by simp; omega),
    Semiformula.val_substs, Semiformula.val_substs, hd]
  simp [funcUniqueCode, domainAt, Semiformula.equal, quote_rel_def]

lemma funcCongrBody_val (g : Semiformula V L (k + 1)) (hg : g.val = tableFunc tbl k f) :
    (funcCongrBody g).val = funcCongrCode L tbl k f := by
  have hc := val_conj_equation (V := V) (L := L) (k := k + 1) (n := k + 1 + (k + 1)) 0 (k + 1)
    (fun j ↦ Fin.castAdd (k + 1) j) (fun j ↦ Fin.natAdd (k + 1) j) (by simp) (by simp [add_comm])
  have h₀ := bvarVec_eq_matrixToVec (V := V) 0 (k + 1)
  have h₁ := bvarVec_eq_matrixToVec (V := V) ((k + 1 : ℕ) : V) (k + 1)
  push_cast at hc h₀ h₁
  rw [funcCongrBody, Semiformula.val_imp, Semiformula.val_imp, funcCongrCode, hc,
    Semiformula.val_substs, Semiformula.val_substs, hg, h₀, h₁]
  congr 3 <;>
  · change matrixToVec (fun j ↦ (Semiterm.bvar _ : Semiterm V L (k + 1 + (k + 1))).val) = _
    congr 1
    funext j
    simp

omit [L.Eq] in
lemma funcExistsBody_shift {d : Semiformula V L 1} {g : Semiformula V L (k + 1)}
    (hd : d.IsSemisentence) (hg : g.IsSemisentence) : (funcExistsBody d g).IsSemisentence := by
  apply Semiformula.IsSemisentence.imp
  · exact .conj fun i ↦ isSemisentence_subst hd (by simp)
  · exact .exs (.and (isSemisentence_subst hd (by simp))
      (isSemisentence_subst hg (by simp)))

lemma funcUniqueBody_shift {d : Semiformula V L 1} {g : Semiformula V L (k + 1)}
    (hd : d.IsSemisentence) (hg : g.IsSemisentence) : (funcUniqueBody d g).IsSemisentence := by
  simp [Semiformula.IsSemisentence, funcUniqueBody, Semiformula.shift_substs, hd.shift_eq,
    hg.shift_eq]

lemma funcCongrBody_shift {g : Semiformula V L (k + 1)} (hg : g.IsSemisentence) :
    (funcCongrBody g).IsSemisentence := by
  simp [Semiformula.IsSemisentence, funcCongrBody, Semiformula.shift_substs, hg.shift_eq]

end bodies

/-- `d(#1) → d(#0) → (e(#1, #0) ↔ #1 = #0)`. -/
noncomputable def preserveEqBody (d : Semiformula V L₁ 1) (e : Semiformula V L₁ 2) :
    Semiformula V L₁ 2 :=
  d.subst ![Semiterm.bvar 1] 🡒 d.subst ![Semiterm.bvar 0] 🡒
    (e.subst ![Semiterm.bvar 1, Semiterm.bvar 0] 🡘
      Semiformula.equal (Semiterm.bvar 1) (Semiterm.bvar 0))

omit [L₂.LORDefinable] in
lemma preserveEqBody_val [L₂.Eq] (d : Semiformula V L₁ 1) (hd : d.val = tableDomain tbl)
    (e : Semiformula V L₁ 2)
    (he : e.val = tableRel tbl 2 (Encodable.encode (Language.Eq.eq : L₂.Rel 2) : V)) :
    (preserveEqBody d e).val = preserveEqCode L₁ L₂ tbl := by
  simp [preserveEqBody, preserveEqCode, Semiformula.val_substs, hd, he, domainAt,
    Semiformula.equal, quote_rel_def]

lemma preserveEqBody_shift {d : Semiformula V L₁ 1} {e : Semiformula V L₁ 2}
    (hd : d.IsSemisentence) (he : e.IsSemisentence) : (preserveEqBody d e).IsSemisentence := by
  simp [Semiformula.IsSemisentence, preserveEqBody, Semiformula.shift_substs, hd.shift_eq,
    he.shift_eq]

end typed

/-! ## Tables of translations -/

section translationTable

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq] {tbl : V}

variable (L₂) in
/-- `tbl` is a table of a translation of `L₂` in `S`: its entries are formulas of the right
arities without free variables, and `S` proves that the domain formula is nonempty, that the
graph of each function symbol defines a unique value on the domain and respects equality, and
that the formula interpreting equality agrees with equality on the domain. -/
structure IsTranslationTable (S : Theory L₁) [S.Presentation 𝚺 1] (tbl : V) :
    Prop extends IsTable L₁ L₂ tbl where
  exs_domain : Provable S (^∃ tableDomain tbl)
  func_exists {k f : V} : L₂.IsFunc k f → Provable S (qqAlls (funcExistsCode L₁ tbl k f) k)
  func_unique {k f : V} : L₂.IsFunc k f → Provable S (qqAlls (funcUniqueCode L₁ tbl k f) (k + 2))
  func_congr {k f : V} : L₂.IsFunc k f →
    Provable S (qqAlls (funcCongrCode L₁ tbl k f) (k + 1 + (k + 1)))
  preserve_eq : Provable S (qqAlls (preserveEqCode L₁ L₂ tbl) 2)

section

variable {L : Language} [L.Encodable] [L.LORDefinable] {S : Theory L} [S.Presentation 𝚺 1]

lemma tprovable_subst_of_provable_qqAlls :
    ∀ {n : ℕ} (φ : Semiformula V L n) (w : SemitermVec V L n 0),
      Provable S (qqAlls φ.val n) → S.internalize V ⊢ φ.subst w
  | 0, φ, w, h => by
    rw [Semiformula.subst_nil_eq_self]
    exact tprovable_iff_provable.mpr (by simpa using h)
  | n + 1, φ, w, h => by
    have h₁ := tprovable_subst_of_provable_qqAlls (∀¹ φ) (Matrix.vecTail w)
      (by simpa [qqAlls_all] using h)
    rw [Semiformula.substs_all] at h₁
    have h₂ := TProof.specialize! h₁ (w 0)
    rwa [Semiformula.substs_q_substs_single,
      show (w 0 :> Matrix.vecTail w) = w from Matrix.cons_head_tail w] at h₂

lemma provable_qqAlls_of_forall_tprovable :
    ∀ {n : ℕ} (φ : Semiformula V L n), φ.IsSemisentence →
      (∀ w : SemitermVec V L n 0, S.internalize V ⊢ φ.subst w) → Provable S (qqAlls φ.val n)
  | 0, φ, _, h => by
    have h₁ := h ![]
    rw [Semiformula.subst_nil_eq_self] at h₁
    simpa using tprovable_iff_provable.mp h₁
  | n + 1, φ, hφ, h => by
    have h₁ := provable_qqAlls_of_forall_tprovable (∀¹ φ) hφ.all
      fun w ↦ by
        rw [Semiformula.substs_all]
        apply TProof.all!
        simp only [Semiformula.free, Semiformula.shift_substs, hφ.shift_eq,
          Semiformula.substs_substs]
        exact h _
    simpa [qqAlls_all] using h₁

end

namespace IsTranslationTable

variable {S : Theory L₁} [S.Presentation 𝚺 1] (h : IsTranslationTable L₂ S tbl) {k : ℕ}

include h

lemma tprovable_func_exists (F : L₂.Func k) (w : Fin k → Term V L₁) :
    S.internalize V ⊢ Matrix.conj (fun i ↦ h.domT.subst ![w i]) 🡒
      ∃¹ (h.domT ⋏ (h.funcT F).subst (Semiterm.bvar 0 :> fun i ↦ (w i).bShift)) := by
  have h₁ := tprovable_subst_of_provable_qqAlls (S := S) (funcExistsBody h.domT (h.funcT F)) w
    (by rw [funcExistsBody_val _ rfl _ rfl]; exact h.func_exists (codeIn_func_quote F))
  simpa [funcExistsBody, SemitermVec.q_eq_cons] using h₁

lemma tprovable_func_unique (F : L₂.Func k) (y z : Term V L₁) (w : Fin k → Term V L₁) :
    S.internalize V ⊢ Matrix.conj (fun i ↦ h.domT.subst ![w i]) ⋏ h.domT.subst ![y] ⋏
      h.domT.subst ![z] ⋏ (h.funcT F).subst (y :> w) ⋏ (h.funcT F).subst (z :> w) 🡒
        Semiformula.equal y z := by
  have h₁ := tprovable_subst_of_provable_qqAlls (S := S) (funcUniqueBody h.domT (h.funcT F))
    (y :> z :> w)
    (by
      rw [funcUniqueBody_val _ rfl _ rfl]
      simpa [add_assoc, one_add_one_eq_two] using h.func_unique (codeIn_func_quote F))
  simpa [funcUniqueBody] using h₁

lemma tprovable_func_congr (F : L₂.Func k) (y z : Term V L₁) (w w' : Fin k → Term V L₁) :
    S.internalize V ⊢ Semiformula.equal y z ⋏
      Matrix.conj (fun i ↦ Semiformula.equal (w i) (w' i)) 🡒
        (h.funcT F).subst (y :> w) 🡒 (h.funcT F).subst (z :> w') := by
  have h₁ := tprovable_subst_of_provable_qqAlls (S := S) (funcCongrBody (h.funcT F))
    (Fin.append (y :> w) (z :> w'))
    (by
      rw [funcCongrBody_val _ rfl]
      simpa using h.func_congr (codeIn_func_quote F))
  simpa [funcCongrBody, Matrix.conj, Matrix.vecTail, Function.comp_def, Fin.append_addNat] using h₁

lemma tprovable_preserve_eq (y z : Term V L₁) :
    S.internalize V ⊢ h.domT.subst ![y] 🡒 h.domT.subst ![z] 🡒
      ((h.relT (Language.Eq.eq : L₂.Rel 2)).subst ![y, z] 🡘 Semiformula.equal y z) := by
  have h₁ := tprovable_subst_of_provable_qqAlls (S := S)
    (preserveEqBody h.domT (h.relT (Language.Eq.eq : L₂.Rel 2))) ![z, y]
    (by rw [preserveEqBody_val _ rfl _ rfl]; simpa using h.preserve_eq)
  simp only [preserveEqBody, LogicalConnective.iff, Semiformula.substs_imp,
    Semiformula.substs_and, Semiformula.substs_substs, Semiformula.substs_equal] at h₁
  convert h₁ using 3 <;> simp [LogicalConnective.iff, Matrix.vecMap_cons']

end IsTranslationTable

/-! ## Tables of direct translations -/

section directTranslation

variable {S : Theory L₁} [S.Presentation 𝚺 1] [𝗘𝗤 _ ⪯ S] (π : DirectTranslation S L₂) {k : ℕ}

omit [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq] in
lemma operator_bvar_eq_sentence (o : Semiformula.Operator L₁ 1) :
    (o.operator ![#0] : Semisentence L₁ 1) = o.sentence := by
  simp [Semiformula.Operator.operator, Rewriting.emb]

omit [L₁.Eq] in
lemma quote_operator_bvar {m n : ℕ} (o : Semiformula.Operator L₁ m) (f : Fin m → Fin n) :
    (⌜(o.operator (fun i ↦ #(f i)) : Semisentence L₁ n)⌝ : Semiformula V L₁ n) =
      (⌜o.sentence⌝ : Semiformula V L₁ m).subst (fun i ↦ Semiterm.bvar (f i)) := by
  rw [Sentence.typed_quote_def, Sentence.typed_quote_def]
  simp [Semiformula.Operator.operator, Rewriting.emb]

omit [L₁.Eq] in
lemma quote_operator_cons {m n : ℕ} (o : Semiformula.Operator L₁ (m + 1)) (a : Fin n)
    (f : Fin m → Fin n) :
    (⌜(o.operator (#a :> fun i ↦ #(f i)) : Semisentence L₁ n)⌝ : Semiformula V L₁ n) =
      (⌜o.sentence⌝ : Semiformula V L₁ (m + 1)).subst
        (Semiterm.bvar a :> fun i ↦ Semiterm.bvar (f i)) := by
  have h : (#a :> fun i : Fin m ↦ (#(f i) : FirstOrder.Semiterm L₁ Empty n)) =
      fun j ↦ #((a :> f : Fin (m + 1) → Fin n) j) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [h, quote_operator_bvar]
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

omit [L₂.Encodable] [L₂.LORDefinable] [S.Presentation 𝚺 1] in
lemma quote_domain_bvar {n : ℕ} (i : Fin n) :
    (⌜(π.domain.operator ![#i] : Semisentence L₁ n)⌝ : Semiformula V L₁ n) =
      (⌜π.domain.sentence⌝ : Semiformula V L₁ 1).subst ![Semiterm.bvar i] := by
  have h : (![#i] : Fin 1 → FirstOrder.Semiterm L₁ Empty n) = fun j ↦ #((fun _ ↦ i) j) := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  rw [h, quote_operator_bvar]
  congr 1
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

lemma quote_eq_bvar {n : ℕ} (i j : Fin n) :
    (⌜(op(=).operator ![#i, #j] : Semisentence L₁ n)⌝ : Semiformula V L₁ n) =
      Semiformula.equal (Semiterm.bvar i) (Semiterm.bvar j) := by
  rw [Sentence.typed_quote_def]
  simp only [Semiformula.Operator.operator, Semiformula.Operator.Eq.sentence_eq,
    Semiformula.rew_rel_eq_comp, Rew.emb_eq_id, Semiformula.typed_quote_rel, Function.comp_apply,
    Rew.id_app, Rew.subst_bvar, Semiformula.equal]
  congr 1
  funext t
  match t with
  | 0 => rfl
  | 1 => rfl

noncomputable abbrev funcExistsSent (F : L₂.Func k) : Semisentence L₁ k :=
  (Matrix.conj fun i : Fin k ↦ π.domain.operator ![#i]) 🡒
    ∃¹ (π.domain.operator ![#0] ⋏ (π.func F).operator (#0 :> fun i ↦ #i.succ))

omit [L₁.Encodable] [L₁.LORDefinable] [L₂.Encodable] [L₂.LORDefinable] [S.Presentation 𝚺 1] in
lemma funcExists_external (F : L₂.Func k) : S ⊢ ∀¹* (funcExistsSent π F) := by
  apply Theory.Proof.complete_on_eq_models.{_, 0}
  intro M _ _ _ hT
  have h := (DirectTranslation.models_funcDefined_iff _ _).mp
    (models_of_provable hT (π.func_defined F))
  simpa [models_iff, funcExistsSent, Function.comp_def, Matrix.constant_eq_singleton] using
    fun e' hD ↦ (h e' hD).exists

omit [L₂.Encodable] [L₂.LORDefinable] [S.Presentation 𝚺 1] in
lemma quote_funcExistsSent (F : L₂.Func k) :
    (⌜funcExistsSent π F⌝ : Semiformula V L₁ k) =
      funcExistsBody ⌜π.domain.sentence⌝ (⌜(π.func F).sentence⌝ : Semiformula V L₁ (k + 1)) := by
  unfold funcExistsBody
  simp only [funcExistsSent, LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.exs,
    LCWQIsoGödelQuote.and, quote_conj, quote_domain_bvar, quote_operator_cons]

noncomputable abbrev uniqSent (F : L₂.Func k) : Semisentence L₁ (k + 2) :=
  (Matrix.conj (fun i : Fin k ↦ π.domain.operator ![#i.succ.succ]) ⋏ π.domain.operator ![#0] ⋏
    π.domain.operator ![#1] ⋏ (π.func F).operator (#0 :> fun i ↦ #i.succ.succ) ⋏
    (π.func F).operator (#1 :> fun i ↦ #i.succ.succ)) 🡒 op(=).operator ![#0, #1]

omit [L₂.Encodable] [L₂.LORDefinable] [S.Presentation 𝚺 1] in
lemma quote_uniqSent (F : L₂.Func k) :
    (⌜uniqSent π F⌝ : Semiformula V L₁ (k + 2)) =
      funcUniqueBody ⌜π.domain.sentence⌝ (⌜(π.func F).sentence⌝ : Semiformula V L₁ (k + 1)) := by
  unfold funcUniqueBody
  simp only [uniqSent, LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, quote_conj,
    quote_domain_bvar, quote_operator_cons, quote_eq_bvar]

omit [L₁.Encodable] [L₁.LORDefinable] [L₂.Encodable] [L₂.LORDefinable] [S.Presentation 𝚺 1] in
lemma uniqSent_external (F : L₂.Func k) : S ⊢ ∀¹* (uniqSent π F) := by
  apply Theory.Proof.complete_on_eq_models.{_, 0}
  intro M _ _ _ hT
  have h := (DirectTranslation.models_funcDefined_iff _ _).mp
    (models_of_provable hT (π.func_defined F))
  have key (e' : Fin (k + 2) → M) (a : Fin (k + 2)) :
      (FirstOrder.Semiterm.val (L := L₁) (M := M) e' Empty.elim ∘
        (#a :> fun i : Fin k ↦ #i.succ.succ) : Fin (k + 1) → M) =
          (e' a :> fun i ↦ e' i.succ.succ) := by
    funext j
    cases j using Fin.cases <;> simp
  suffices H : ∀ e' : Fin (k + 2) → M, (∀ i : Fin k, π.domain.val ![e' i.succ.succ]) →
      π.domain.val ![e' 0] → π.domain.val ![e' 1] →
      (π.func F).val (e' 0 :> fun i ↦ e' i.succ.succ) →
      (π.func F).val (e' 1 :> fun i ↦ e' i.succ.succ) → e' 0 = e' 1 by
    simpa [models_iff, uniqSent, key] using H
  intro e' hW hD0 hD1 hG0 hG1
  obtain ⟨x, -, hu⟩ := h (fun i ↦ e' i.succ.succ) hW
  exact (hu _ ⟨hD0, hG0⟩).trans (hu _ ⟨hD1, hG1⟩).symm

noncomputable abbrev congrSent (F : L₂.Func k) : Semisentence L₁ ((k + 1) + (k + 1)) :=
  (op(=).operator ![#(Fin.castAdd (k + 1) 0), #(Fin.natAdd (k + 1) 0)] ⋏
    Matrix.conj (fun i : Fin k ↦
      op(=).operator ![#(Fin.castAdd (k + 1) i.succ), #(Fin.natAdd (k + 1) i.succ)])) 🡒
    ((π.func F).operator (fun j ↦ #(Fin.castAdd (k + 1) j)) 🡒
      (π.func F).operator (fun j ↦ #(Fin.natAdd (k + 1) j)))

omit [L₁.Encodable] [L₁.LORDefinable] [L₂.Encodable] [L₂.LORDefinable] [S.Presentation 𝚺 1] in
lemma congrSent_external (F : L₂.Func k) : S ⊢ ∀¹* (congrSent π F) := by
  apply Theory.Proof.complete_on_eq_models.{_, 0}
  intro M _ _ _ hT
  simp only [congrSent, Fin.natAdd_eq_addNat, models_iff, Semiformula.eval_allClosure,
    LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and,
    Semiformula.eval_operator, Matrix.comp₂, Nat.succ_eq_add_one, Nat.reduceAdd,
    Semiterm.val_bvar, Tarski.Structure.eq_iff_eq, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.Fin1.eq_one, Matrix.cons_val_fin_one, Matrix.conj_hom_prop,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.arrow_eq, and_imp]
  intro e' h0 hconj hG
  have hv : (fun j : Fin (k + 1) ↦ e' (j.addNat (k + 1))) =
      (fun j ↦ e' (Fin.castAdd (k + 1) j)) := by
    funext j
    cases j using Fin.cases with
    | zero => exact h0.symm
    | succ i => exact (hconj i).symm
  simpa [Function.comp_def, hv] using hG

omit [L₂.Encodable] [L₂.LORDefinable] [S.Presentation 𝚺 1] in
lemma quote_congrSent (F : L₂.Func k) :
    (⌜congrSent π F⌝ : Semiformula V L₁ ((k + 1) + (k + 1))) =
      funcCongrBody (⌜(π.func F).sentence⌝ : Semiformula V L₁ (k + 1)) := by
  unfold funcCongrBody
  simp only [congrSent, LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, quote_conj,
    quote_eq_bvar, quote_operator_bvar]
  rfl

noncomputable abbrev preserveEqSent : Semisentence L₁ 2 :=
  π.domain.operator ![#1] 🡒 π.domain.operator ![#0] 🡒
    ((π.rel Language.Eq.eq).operator ![#1, #0] 🡘 op(=).operator ![#1, #0])

omit [L₁.Encodable] [L₁.LORDefinable] [L₂.Encodable] [L₂.LORDefinable] [S.Presentation 𝚺 1] in
lemma preserveEq_external : S ⊢ ∀¹* (preserveEqSent π) := by
  apply Theory.Proof.complete_on_eq_models.{_, 0}
  intro M _ _ _ hT
  have h : ∀ x y : M, π.domain.val ![x] → π.domain.val ![y] →
      ((π.rel Language.Eq.eq).val ![x, y] ↔ x = y) := by
    simpa [models_iff, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using
      models_of_provable hT π.preserve_eq
  simpa [models_iff, preserveEqSent, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using
    fun e' : Fin 2 → M ↦ h (e' 1) (e' 0)

omit [L₂.Encodable] [L₂.LORDefinable] [S.Presentation 𝚺 1] in
lemma quote_preserveEqSent :
    (⌜preserveEqSent π⌝ : Semiformula V L₁ 2) =
      preserveEqBody ⌜π.domain.sentence⌝
        (⌜(π.rel Language.Eq.eq).sentence⌝ : Semiformula V L₁ 2) := by
  have h : (![#1, #0] : Fin 2 → FirstOrder.Semiterm L₁ Empty 2) =
      fun i ↦ #((![1, 0] : Fin 2 → Fin 2) i) := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  have h' : (![Semiterm.bvar 1, Semiterm.bvar 0] : Fin 2 → Semiterm V L₁ 2) =
      fun i ↦ Semiterm.bvar ((![1, 0] : Fin 2 → Fin 2) i) := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  unfold preserveEqBody
  simp only [preserveEqSent, LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.iff, quote_domain_bvar,
    quote_eq_bvar]
  rw [h, quote_operator_bvar, h']

omit [L₁.LORDefinable] [L₁.Eq] in
lemma quote_allClosure_semisentence {L : Language} [L.Encodable] [L.LORDefinable] {m : ℕ}
    (θ : Semisentence L m) : (⌜∀¹* θ⌝ : V) = qqAlls (⌜θ⌝ : V) (m : V) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (∀¹* θ : Sentence L) = ∀¹* (∀¹ θ) from rfl]
    simpa [Sentence.quote_all, qqAlls_all] using ih (∀¹ θ)

variable {π} in
/-- A table of a direct translation `π` is a table of a translation. -/
theorem IsTableOf.isTranslationTable (h : IsTableOf π tbl) (hL₂ : L₂.SymbolsStandard V) :
    IsTranslationTable L₂ S tbl where
  toIsTable := h.isTable hL₂
  exs_domain := by
    have h₁ := internalize_provability (V := V) π.domain_nonempty
    rw [Sentence.quote_ex, operator_bvar_eq_sentence] at h₁
    rw [h.domain]
    exact h₁
  func_exists hf := by
    obtain ⟨k, F, rfl, rfl⟩ := hL₂.2 _ _ hf
    have hd : (h.isTable hL₂).domT = ⌜π.domain.sentence⌝ := Semiformula.ext h.domain
    have hg : (h.isTable hL₂).funcT F = ⌜(π.func F).sentence⌝ := Semiformula.ext (h.func F)
    rw [← funcExistsBody_val (h.isTable hL₂).domT rfl ((h.isTable hL₂).funcT F) rfl, hd, hg,
      ← quote_funcExistsSent]
    have h₁ := internalize_provability (V := V) (funcExists_external π F)
    rwa [quote_allClosure_semisentence] at h₁
  func_unique hf := by
    obtain ⟨k, F, rfl, rfl⟩ := hL₂.2 _ _ hf
    have hd : (h.isTable hL₂).domT = ⌜π.domain.sentence⌝ := Semiformula.ext h.domain
    have hg : (h.isTable hL₂).funcT F = ⌜(π.func F).sentence⌝ := Semiformula.ext (h.func F)
    rw [← funcUniqueBody_val (h.isTable hL₂).domT rfl ((h.isTable hL₂).funcT F) rfl, hd, hg,
      ← quote_uniqSent]
    have h₁ := internalize_provability (V := V) (uniqSent_external π F)
    rwa [quote_allClosure_semisentence, Nat.cast_add, Nat.cast_ofNat] at h₁
  func_congr hf := by
    obtain ⟨k, F, rfl, rfl⟩ := hL₂.2 _ _ hf
    have hg : (h.isTable hL₂).funcT F = ⌜(π.func F).sentence⌝ := Semiformula.ext (h.func F)
    rw [← funcCongrBody_val ((h.isTable hL₂).funcT F) rfl, hg, ← quote_congrSent]
    have h₁ := internalize_provability (V := V) (congrSent_external π F)
    rwa [quote_allClosure_semisentence, Nat.cast_add, Nat.cast_succ] at h₁
  preserve_eq := by
    have hd : (h.isTable hL₂).domT = ⌜π.domain.sentence⌝ := Semiformula.ext h.domain
    have he : (h.isTable hL₂).relT (Language.Eq.eq : L₂.Rel 2) =
        ⌜(π.rel Language.Eq.eq).sentence⌝ := Semiformula.ext (h.rel _)
    rw [← preserveEqBody_val (h.isTable hL₂).domT rfl
      ((h.isTable hL₂).relT (Language.Eq.eq : L₂.Rel 2)) rfl, hd, he, ← quote_preserveEqSent]
    have h₁ := internalize_provability (V := V) (preserveEq_external π)
    rwa [quote_allClosure_semisentence] at h₁

end directTranslation

end translationTable

end TranslationTable

end FFL.FirstOrder.Arithmetic.Bootstrapping
