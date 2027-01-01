module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FreeVariables
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Closure
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Language
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.RelSubst

/-!
# Substitution of coded formulas for a predicate symbol

The function `substPredicateᵢ L k` maps the code `x` of a formula and the code `p` of a formula with
an additional predicate symbol of arity `k`, inside a model of `𝗜𝚺₁`, to the code of `p` with the
formula coded by `x` substituted for the predicate symbol. It commutes with shift, substitution of
terms, `free` and universal closure.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open _root_.FFL.FirstOrder.Language (predicate)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable] {k : ℕ}

/-! ### Terms -/

namespace TermDropPredicate

def blueprint : Language.TermRec.Blueprint 0 where
  bvar := .mkSigma “y z. !qqBvarDef y z”
  fvar := .mkSigma “y x. !qqFvarDef y x”
  func := .mkSigma “y n f v v'. ∃ g, !divDef g f 2 ∧ !qqFuncDef y n g v'”

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar (_ z) := ^#z
  fvar (_ x) := ^&x
  func (_ n f _ v') := ^func n (f / 2) v'
  bvar_defined := .mk fun v ↦ by simp [blueprint]
  fvar_defined := .mk fun v ↦ by simp [blueprint]
  func_defined := .mk fun v ↦ by simp [blueprint]

end TermDropPredicate

section termDropPredicate

open TermDropPredicate

variable (L k)

/-- The code of a term of `L.add (predicate k)` as a term of `L`: a function symbol with code `f` in
`L` has the code `2 * f` in the sum. -/
noncomputable def termDropPredicate (t : V) : V :=
  construction.result (L.add (predicate k)) ![] t

noncomputable def termDropPredicateVec (n v : V) : V :=
  construction.resultVec (L.add (predicate k)) ![] n v

noncomputable def termDropPredicateGraph : 𝚺ᴬ₁.Semisentence 2 :=
  blueprint.result (L.add (predicate k))

noncomputable def termDropPredicateVecGraph : 𝚺ᴬ₁.Semisentence 3 :=
  blueprint.resultVec (L.add (predicate k))

variable {L k}

instance termDropPredicate.defined :
    𝚺ᴬ₁-Function₁[V] termDropPredicate L k via termDropPredicateGraph L k :=
  .mk fun v ↦ by simpa [termDropPredicateGraph] using! construction.result_defined.defined v

instance termDropPredicate.definable : 𝚺ᴬ₁-Function₁[V] termDropPredicate L k :=
  termDropPredicate.defined.to_definable

instance termDropPredicate.definable' (Γ m) : Γᴬ_[m + 1]-Function₁[V] termDropPredicate L k :=
  termDropPredicate.definable.of_sigmaOne

instance termDropPredicateVec.defined :
    𝚺ᴬ₁-Function₂[V] termDropPredicateVec L k via termDropPredicateVecGraph L k :=
  .mk fun v ↦ by
    simpa [termDropPredicateVecGraph] using! construction.resultVec_defined.defined v

instance termDropPredicateVec.definable : 𝚺ᴬ₁-Function₂[V] termDropPredicateVec L k :=
  termDropPredicateVec.defined.to_definable

instance termDropPredicateVec.definable' (Γ m) :
    Γᴬ_[m + 1]-Function₂[V] termDropPredicateVec L k :=
  termDropPredicateVec.definable.of_sigmaOne

variable {f i m n l t v w : V}

@[grind =]
lemma isFunc_add_predicate_iff :
    (L.add (predicate k)).IsFunc n f ↔ ∃ g, f = 2 * g ∧ L.IsFunc n g := by
  simp [isFunc_add_iff]

@[simp, grind =]
lemma termDropPredicate_bvar (z : V) : termDropPredicate L k ^#z = ^#z := by
  simp [termDropPredicate, construction]

@[simp, grind =]
lemma termDropPredicate_fvar (x : V) : termDropPredicate L k ^&x = ^&x := by
  simp [termDropPredicate, construction]

@[simp, grind =]
lemma termDropPredicate_func (hf : L.IsFunc n f) (hv : IsUTermVec (L.add (predicate k)) n v) :
    termDropPredicate L k (^func n (2 * f) v) = ^func n f (termDropPredicateVec L k n v) := by
  have hf' : (L.add (predicate k)).IsFunc n (2 * f) := isFunc_add_predicate_iff.mpr ⟨f, rfl, hf⟩
  simp [termDropPredicate, construction, hf', hv]
  rfl

@[simp, grind =]
lemma len_termDropPredicateVec (hv : IsUTermVec (L.add (predicate k)) n v) :
    len (termDropPredicateVec L k n v) = n :=
  construction.resultVec_lh _ _ hv

@[simp, grind =]
lemma nth_termDropPredicateVec (hv : IsUTermVec (L.add (predicate k)) n v) (hi : i < n) :
    (termDropPredicateVec L k n v).[i] = termDropPredicate L k v.[i] :=
  construction.nth_resultVec _ _ hv hi

@[simp]
lemma termDropPredicateVec_nil : termDropPredicateVec L k (0 : V) 0 = 0 :=
  construction.resultVec_nil _ _

lemma termDropPredicateVec_cons (ht : IsUTerm (L.add (predicate k)) t)
    (hv : IsUTermVec (L.add (predicate k)) n v) :
    termDropPredicateVec L k (n + 1) (t ∷ v) =
      termDropPredicate L k t ∷ termDropPredicateVec L k n v :=
  construction.resultVec_cons _ ![] hv ht

@[simp]
lemma termDropPredicateVec_singleton (ht : IsUTerm (L.add (predicate k)) t) :
    termDropPredicateVec L k 1 (?[t] : V) = ?[termDropPredicate L k t] := by
  rw [show (1 : V) = 0 + 1 by simp, termDropPredicateVec_cons ht (by simp)]
  simp

@[simp, grind →]
lemma IsSemiterm.termDropPredicate (ht : IsSemiterm (L.add (predicate k)) n t) :
    IsSemiterm L n (termDropPredicate L k t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz => simpa
  | fvar x => simp
  | func m f v hf hv ih =>
    obtain ⟨g, rfl, hg⟩ := isFunc_add_predicate_iff.mp hf
    simp only [hg, hv.isUTerm, termDropPredicate_func, IsSemiterm.func, true_and]
    exact IsSemitermVec.iff.mpr
      ⟨by simp [hv.isUTerm], fun i hi ↦ by simpa [hv.isUTerm, hi] using ih i hi⟩

@[simp, grind →]
lemma IsUTerm.termDropPredicate (ht : IsUTerm (L.add (predicate k)) t) :
    IsUTerm L (termDropPredicate L k t) :=
  ht.isSemiterm.termDropPredicate.isUTerm

@[simp, grind →]
lemma IsSemitermVec.termDropPredicateVec (hv : IsSemitermVec (L.add (predicate k)) n m v) :
    IsSemitermVec L n m (termDropPredicateVec L k n v) :=
  IsSemitermVec.iff.mpr
    ⟨by simp [hv.isUTerm], fun i hi ↦ by simpa [hv.isUTerm, hi] using (hv.nth hi).termDropPredicate⟩

@[simp, grind →]
lemma IsUTermVec.termDropPredicateVec (hv : IsUTermVec (L.add (predicate k)) n v) :
    IsUTermVec L n (termDropPredicateVec L k n v) :=
  hv.isSemitermVec.termDropPredicateVec.isUTerm

lemma termDropPredicate_termSubst (hw : IsSemitermVec (L.add (predicate k)) n m w)
    (ht : IsSemiterm (L.add (predicate k)) n t) :
    termDropPredicate L k (termSubst (L.add (predicate k)) w t) =
      termSubst L (termDropPredicateVec L k n w) (termDropPredicate L k t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz => simp [hw.isUTerm, hz]
  | fvar x => simp
  | func l f v hf hv ih =>
    have hv' := (hw.termSubstVec hv).isUTerm
    obtain ⟨g, rfl, hg⟩ := isFunc_add_predicate_iff.mp hf
    rw [termSubst_func hf hv.isUTerm, termDropPredicate_func hg hv',
      termDropPredicate_func hg hv.isUTerm, termSubst_func hg hv.isUTerm.termDropPredicateVec]
    congr 1
    apply nth_ext' l (by simp [hv']) (by simp [hv.isUTerm])
    intro i hi
    simp [hv', hv.isUTerm, hi, ih i hi]

lemma termDropPredicateVec_termSubstVec (hw : IsSemitermVec (L.add (predicate k)) n m w)
    (hv : IsSemitermVec (L.add (predicate k)) l n v) :
    termDropPredicateVec L k l (termSubstVec (L.add (predicate k)) l w v) =
      termSubstVec L l (termDropPredicateVec L k n w) (termDropPredicateVec L k l v) := by
  have hv' := (hw.termSubstVec hv).isUTerm
  apply nth_ext' l (by simp [hv']) (by simp [hv.isUTerm])
  intro i hi
  simp [hv', hv.isUTerm, hi, termDropPredicate_termSubst hw (hv.nth hi)]

@[simp, grind =]
lemma termDropPredicate_termShift (ht : IsUTerm (L.add (predicate k)) t) :
    termDropPredicate L k (termShift (L.add (predicate k)) t) =
      termShift L (termDropPredicate L k t) := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x => simp
  | func l f v hf hv ih =>
    obtain ⟨g, rfl, hg⟩ := isFunc_add_predicate_iff.mp hf
    rw [termShift_func hf hv, termDropPredicate_func hg hv.termShiftVec,
      termDropPredicate_func hg hv, termShift_func hg hv.termDropPredicateVec]
    congr 1
    apply nth_ext' l (by simp [hv]) (by simp [hv])
    intro i hi
    simp [hv, hi, ih i hi]

@[simp, grind =]
lemma termDropPredicateVec_termShiftVec (hv : IsUTermVec (L.add (predicate k)) n v) :
    termDropPredicateVec L k n (termShiftVec (L.add (predicate k)) n v) =
      termShiftVec L n (termDropPredicateVec L k n v) := by
  apply nth_ext' n (by simp [hv]) (by simp [hv])
  intro i hi
  simp [hv, hi, hv.nth hi]

@[simp, grind =]
lemma termDropPredicate_termBShift (ht : IsUTerm (L.add (predicate k)) t) :
    termDropPredicate L k (termBShift (L.add (predicate k)) t) =
      termBShift L (termDropPredicate L k t) := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x => simp
  | func l f v hf hv ih =>
    obtain ⟨g, rfl, hg⟩ := isFunc_add_predicate_iff.mp hf
    rw [termBShift_func hf hv, termDropPredicate_func hg hv.termBShiftVec,
      termDropPredicate_func hg hv, termBShift_func hg hv.termDropPredicateVec]
    congr 1
    apply nth_ext' l (by simp [hv.termBShiftVec]) (by simp [hv])
    intro i hi
    simp [hv.termBShiftVec, hv, hi, ih i hi]

@[simp]
lemma termDropPredicateVec_qVec (hw : IsSemitermVec (L.add (predicate k)) n m w) :
    termDropPredicateVec L k (n + 1) (qVec (L.add (predicate k)) w) =
      qVec L (termDropPredicateVec L k n w) := by
  have h := hw.isUTerm
  apply nth_ext' (n + 1) (by simp [hw.qVec.isUTerm]) (by simp [qVec, h])
  intro i hi
  rw [nth_termDropPredicateVec hw.qVec.isUTerm hi]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp [qVec]
  · have hi : i < n := by simpa using hi
    rw [nth_qVec_succ h hi, nth_qVec_succ h.termDropPredicateVec hi,
      termDropPredicate_termBShift (h.nth hi), nth_termDropPredicateVec h hi]

@[simp, grind =]
lemma termDropPredicateVec_fvarVec (n : V) :
    termDropPredicateVec L k n (fvarVec n) = fvarVec n := by
  have h := (isSemitermVec_fvarVec (L := L.add (predicate k)) n 0).isUTerm
  apply nth_ext' n (by simp [h]) (by simp)
  intro i hi
  simp [h, hi, nth_fvarVec]

end termDropPredicate

/-! ### Formulas -/

namespace SubstPredicateᵢ

variable (L k)

noncomputable def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y x n R v. ∃ w, !(termDropPredicateVecGraph L k) w n v ∧
    ∃ S, !divDef S R 2 ∧
      ((R = 2 * S ∧ !qqRelDef y n S w) ∨ (R ≠ 2 * S ∧ !(substᵢGraph L) y w x))”
  falsum := .mkSigma “y x. !qqFalsumDef y”
  and := .mkSigma “y x p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y x p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  imp := .mkSigma “y x p₁ p₂ y₁ y₂. !qqImpDef y y₁ y₂”
  all := .mkSigma “y x p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqAllDef y y₁”
  exs := .mkSigma “y x p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”

open Classical in
noncomputable def construction : UformulaRec1ᵢ.Construction V (blueprint L k) where
  rel x := fun n R v ↦
    if R = 2 * (R / 2) then ^rel n (R / 2) (termDropPredicateVec L k n v)
    else substᵢ L (termDropPredicateVec L k n v) x
  falsum _ := ^⊥
  and _ := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or _ := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  imp _ := fun _ _ y₁ y₂ ↦ y₁ ^🡒 y₂
  all _ := fun _ ys ↦ ^∀ ys.[0]
  exs _ := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint, eq_ite_iff]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end SubstPredicateᵢ

open SubstPredicateᵢ

variable (L k)

/-- `substPredicateᵢ L k x p` replaces every atomic formula `X t₁ … tₖ` of the predicate symbol `X`
in the formula with code `p` of `L.add (predicate k)` by the formula with code `x` of `L`, applied
to `t₁ … tₖ`. -/
noncomputable def substPredicateᵢ (x p : V) : V :=
  (construction L k).result (L.add (predicate k)) x p

noncomputable def substPredicateᵢGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (blueprint L k).result (L.add (predicate k))

variable {L k}

instance substPredicateᵢ.defined :
    𝚺ᴬ₁-Function₂[V] substPredicateᵢ L k via substPredicateᵢGraph L k :=
  (construction L k).result_defined

instance substPredicateᵢ.definable : 𝚺ᴬ₁-Function₂[V] substPredicateᵢ L k :=
  substPredicateᵢ.defined.to_definable

instance substPredicateᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₂[V] substPredicateᵢ L k :=
  substPredicateᵢ.definable.of_sigmaOne

section

variable {n m p q v w R t x : V}

lemma isRel_add_predicate_iff : (L.add (predicate k)).IsRel n R ↔
    (∃ S, R = 2 * S ∧ L.IsRel n S) ∨ n = k ∧ R = 1 := by
  rw [isRel_add_iff]
  simp [exists_or, and_comm]

@[simp, grind =]
lemma substPredicateᵢ_rel (hR : L.IsRel n R) (hv : IsUTermVec (L.add (predicate k)) n v) :
    substPredicateᵢ L k x (^rel n (2 * R) v) = ^rel n R (termDropPredicateVec L k n v) := by
  have hR' : (L.add (predicate k)).IsRel n (2 * R) :=
    isRel_add_predicate_iff.mpr <| .inl ⟨R, rfl, hR⟩
  simp [substPredicateᵢ, hR', hv, construction]

@[simp, grind =]
lemma substPredicateᵢ_rel_predicate (hv : IsUTermVec (L.add (predicate k)) ↑k v) :
    substPredicateᵢ L k x (^rel ↑k 1 v) = substᵢ L (termDropPredicateVec L k ↑k v) x := by
  have hR : (L.add (predicate k)).IsRel (k : V) 1 := isRel_add_predicate_iff.mpr <| .inr ⟨rfl, rfl⟩
  simp [substPredicateᵢ, hR, hv, construction]

@[simp, grind =]
lemma substPredicateᵢ_falsum : substPredicateᵢ L k x ^⊥ = ^⊥ := by
  simp [substPredicateᵢ, construction]

@[simp, grind =]
lemma substPredicateᵢ_and (hp : IsUFormulaᵢ (L.add (predicate k)) p)
    (hq : IsUFormulaᵢ (L.add (predicate k)) q) :
    substPredicateᵢ L k x (p ^⋏ q) = substPredicateᵢ L k x p ^⋏ substPredicateᵢ L k x q := by
  simp [substPredicateᵢ, hp, hq, construction]

@[simp, grind =]
lemma substPredicateᵢ_or (hp : IsUFormulaᵢ (L.add (predicate k)) p)
    (hq : IsUFormulaᵢ (L.add (predicate k)) q) :
    substPredicateᵢ L k x (p ^⋎ q) = substPredicateᵢ L k x p ^⋎ substPredicateᵢ L k x q := by
  simp [substPredicateᵢ, hp, hq, construction]

@[simp, grind =]
lemma substPredicateᵢ_imp (hp : IsUFormulaᵢ (L.add (predicate k)) p)
    (hq : IsUFormulaᵢ (L.add (predicate k)) q) :
    substPredicateᵢ L k x (p ^🡒 q) = substPredicateᵢ L k x p ^🡒 substPredicateᵢ L k x q := by
  simp [substPredicateᵢ, hp, hq, construction]

@[simp, grind =]
lemma substPredicateᵢ_all (hp : IsUFormulaᵢ (L.add (predicate k)) p) :
    substPredicateᵢ L k x (^∀ p) = ^∀ (substPredicateᵢ L k x p) := by
  simp [substPredicateᵢ, hp, construction]

@[simp, grind =]
lemma substPredicateᵢ_exs (hp : IsUFormulaᵢ (L.add (predicate k)) p) :
    substPredicateᵢ L k x (^∃ p) = ^∃ (substPredicateᵢ L k x p) := by
  simp [substPredicateᵢ, hp, construction]

@[simp, grind .]
lemma IsSemiformulaᵢ.substPredicate (hp : IsSemiformulaᵢ (L.add (predicate k)) n p)
    (hx : IsSemiformulaᵢ L ↑k x) : IsSemiformulaᵢ L n (substPredicateᵢ L k x p) := by
  induction hp using IsSemiformulaᵢ.sigma1_structural_induction with
  | definable => definability
  | rel n l R v hR hv =>
    rcases isRel_add_predicate_iff.mp hR with ⟨S, rfl, hS⟩ | ⟨rfl, rfl⟩
    · simp [hS, hv.isUTerm]
    · simp [hv.isUTerm, hx.subst hv.termDropPredicateVec]
  | falsum n => simp
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq | imp n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp, ihq]
  | all n p hp ih | exs n p hp ih => simp [hp.isUFormulaᵢ, ih]

@[simp, grind .]
lemma IsUFormulaᵢ.substPredicate (hp : IsUFormulaᵢ (L.add (predicate k)) p)
    (hx : IsSemiformulaᵢ L ↑k x) : IsUFormulaᵢ L (substPredicateᵢ L k x p) :=
  (hp.isSemiformulaᵢ.substPredicate hx).isUFormulaᵢ

@[grind =]
lemma shiftᵢ_substPredicateᵢ (hx : IsSemiformulaᵢ L ↑k x)
    (hp : IsUFormulaᵢ (L.add (predicate k)) p) :
    shiftᵢ L (substPredicateᵢ L k x p) =
      substPredicateᵢ L k (shiftᵢ L x) (shiftᵢ (L.add (predicate k)) p) := by
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel l R v hR hv =>
    rcases isRel_add_predicate_iff.mp hR with ⟨S, rfl, hS⟩ | ⟨rfl, rfl⟩
    · simp [hS, hR, hv]
    · rw [substPredicateᵢ_rel_predicate hv, shiftᵢ_rel hR hv,
        substPredicateᵢ_rel_predicate hv.termShiftVec, termDropPredicateVec_termShiftVec hv,
        shiftᵢ_substᵢ hx hv.isSemitermVec.termDropPredicateVec]
  | falsum => simp
  | and p q hp hq ihp ihq | or p q hp hq ihp ihq | imp p q hp hq ihp ihq =>
    simp [hp, hq, hp.substPredicate hx, hq.substPredicate hx, ihp, ihq]
  | all p hp ih | exs p hp ih => simp [hp, hp.substPredicate hx, ih]

lemma substᵢ_substPredicateᵢ (hx : IsSemiformulaᵢ L ↑k x)
    (hp : IsSemiformulaᵢ (L.add (predicate k)) n p) :
    IsSemitermVec (L.add (predicate k)) n m w →
    substᵢ L (termDropPredicateVec L k n w) (substPredicateᵢ L k x p) =
      substPredicateᵢ L k x (substᵢ (L.add (predicate k)) w p) := by
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing m w with
  | definable => definability
  | rel n l R v hR hv =>
    intro hw
    have hw' := hw.termDropPredicateVec
    have hv' := (hw.termSubstVec hv).isUTerm
    rw [substᵢ_rel hR hv.isUTerm]
    rcases isRel_add_predicate_iff.mp hR with ⟨S, rfl, hS⟩ | ⟨rfl, rfl⟩
    · rw [substPredicateᵢ_rel hS hv.isUTerm, substPredicateᵢ_rel hS hv',
        substᵢ_rel hS hv.termDropPredicateVec.isUTerm, termDropPredicateVec_termSubstVec hw hv]
    · rw [substPredicateᵢ_rel_predicate hv.isUTerm, substPredicateᵢ_rel_predicate hv',
        substᵢ_substᵢ hx hw' hv.termDropPredicateVec, termDropPredicateVec_termSubstVec hw hv]
  | falsum n => simp
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq | imp n p q hp hq ihp ihq =>
    intro hw
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.subst hw).isUFormulaᵢ, (hq.subst hw).isUFormulaᵢ,
      hp.isUFormulaᵢ.substPredicate hx, hq.isUFormulaᵢ.substPredicate hx, ihp hw, ihq hw]
  | all n p hp ih | exs n p hp ih =>
    intro hw
    simp [hp.isUFormulaᵢ, (hp.subst hw.qVec).isUFormulaᵢ, hp.isUFormulaᵢ.substPredicate hx,
      ← ih hw.qVec, termDropPredicateVec_qVec hw]

lemma substs1ᵢ_substPredicateᵢ (hx : IsSemiformulaᵢ L ↑k x)
    (ht : IsSemiterm (L.add (predicate k)) n t) (hp : IsSemiformulaᵢ (L.add (predicate k)) 1 p) :
    substs1ᵢ L (termDropPredicate L k t) (substPredicateᵢ L k x p) =
      substPredicateᵢ L k x (substs1ᵢ (L.add (predicate k)) t p) := by
  rw [substs1ᵢ, substs1ᵢ, ← substᵢ_substPredicateᵢ hx hp (m := n) (by simp [ht]),
    termDropPredicateVec_singleton ht.isUTerm]

@[grind =]
lemma freeᵢ_substPredicateᵢ (hx : IsSemiformulaᵢ L ↑k x)
    (hp : IsSemiformulaᵢ (L.add (predicate k)) 1 p) :
    freeᵢ L (substPredicateᵢ L k x p) =
      substPredicateᵢ L k (shiftᵢ L x) (freeᵢ (L.add (predicate k)) p) := by
  have h := substs1ᵢ_substPredicateᵢ (n := 0) (t := ^&0) hx.shift (by simp) hp.shift
  rw [termDropPredicate_fvar] at h
  rw [freeᵢ, shiftᵢ_substPredicateᵢ hx hp.isUFormulaᵢ, h, freeᵢ]

@[simp, grind =]
lemma substPredicateᵢ_qqAlls (hp : IsUFormulaᵢ (L.add (predicate k)) p) (n : V) :
    substPredicateᵢ L k x (qqAlls p n) = qqAlls (substPredicateᵢ L k x p) n := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ n ih => simp [hp, ih]

@[grind .]
lemma IsSentenceᵢ.substPredicate (hp : IsSentenceᵢ (L.add (predicate k)) p)
    (hx : IsSemiformulaᵢ L ↑k x) (hsh : shiftᵢ L x = x) :
    IsSentenceᵢ L (substPredicateᵢ L k x p) := by
  have h := hp.isFormulaᵢ.substPredicate hx
  use h
  apply (shiftᵢ_eq_self_iff h.isUFormulaᵢ).mp
  rw [shiftᵢ_substPredicateᵢ hx hp.isFormulaᵢ.isUFormulaᵢ, hsh, hp.shift_eq]

end

/-! ### Sets of formulas -/

section setSubstPredicateᵢ

instance substPredicateᵢ.definable₁ (x : V) : 𝚺ᴬ₁-Function₁ (substPredicateᵢ L k x) := by
  definability

variable (L k) in
/-- The image of a coded set of formulas under `substPredicateᵢ L k x`. -/
noncomputable def setSubstPredicateᵢ (x s : V) : V := hfsImage (substPredicateᵢ L k x) s

variable {p s t x : V}

@[simp, grind =]
lemma mem_setSubstPredicateᵢ_iff :
    p ∈ setSubstPredicateᵢ L k x s ↔ ∃ q ∈ s, p = substPredicateᵢ L k x q :=
  mem_hfsImage_iff

instance setSubstPredicateᵢ.definable : 𝚺ᴬ₁-Function₂[V] setSubstPredicateᵢ L k := by
  have h : 𝚺ᴬ₁-Relation₃[V] fun t x s ↦ (∀ y ∈ t, ∃ p ∈ s, y = substPredicateᵢ L k x p) ∧
      ∀ p ∈ s, substPredicateᵢ L k x p ∈ t := by
    definability
  exact h.of_iff fun _ ↦ eq_hfsImage_iff

@[grind ←]
lemma substPredicateᵢ_mem_setSubstPredicateᵢ (h : p ∈ s) :
    substPredicateᵢ L k x p ∈ setSubstPredicateᵢ L k x s :=
  app_mem_hfsImage h

@[grind ←]
lemma setSubstPredicateᵢ_subset_of_subset (h : s ⊆ t) :
    setSubstPredicateᵢ L k x s ⊆ setSubstPredicateᵢ L k x t :=
  hfsImage_subset_of_subset h

@[simp, grind =]
lemma setSubstPredicateᵢ_insert :
    setSubstPredicateᵢ L k x (insert p s) =
      insert (substPredicateᵢ L k x p) (setSubstPredicateᵢ L k x s) :=
  mem_hfsImage_insert

@[simp, grind .]
lemma IsFormulaSetᵢ.substPredicate (hs : IsFormulaSetᵢ (L.add (predicate k)) s)
    (hx : IsSemiformulaᵢ L ↑k x) : IsFormulaSetᵢ L (setSubstPredicateᵢ L k x s) := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := mem_setSubstPredicateᵢ_iff.mp hy
  exact (hs q hq).substPredicate hx

@[grind =]
lemma setShiftᵢ_setSubstPredicateᵢ (hx : IsSemiformulaᵢ L ↑k x)
    (hs : IsFormulaSetᵢ (L.add (predicate k)) s) :
    setShiftᵢ L (setSubstPredicateᵢ L k x s) =
      setSubstPredicateᵢ L k (shiftᵢ L x) (setShiftᵢ (L.add (predicate k)) s) := by
  have e (q : V) (hq : q ∈ s) := shiftᵢ_substPredicateᵢ hx (hs q hq).isUFormulaᵢ
  apply mem_ext
  intro y
  simp only [mem_setShiftᵢ_iff, mem_setSubstPredicateᵢ_iff]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, e q hq⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (e q hq).symm⟩

end setSubstPredicateᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ### Quotes -/

namespace FFL.FirstOrder

open Arithmetic Bootstrapping Language Semiformulaᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable] {j k m n : ℕ}

private lemma termDropPredicateVec_val {v : Fin m → SyntacticSemiterm (L.add (predicate k)) n}
    {w : Fin m → SyntacticSemiterm L n}
    (h : ∀ i, (⌜w i⌝ : V) = termDropPredicate L k ⌜v i⌝) :
    (SemitermVec.val fun i ↦ (⌜w i⌝ : Bootstrapping.Semiterm V L n)) = termDropPredicateVec L k ↑m
      (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V (L.add (predicate k)) n)) := by
  have hv : IsUTermVec (L.add (predicate k)) (m : V)
      (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V (L.add (predicate k)) n)) := by
    simp
  apply nth_ext' (m : V) (by simp) (by simp [hv])
  intro i hi
  obtain ⟨i, rfl⟩ := eq_nat_of_lt_nat hi
  have hi' : i < m := by simpa using hi
  have e₁ := SemitermVec.val_nth_eq
    (fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V (L.add (predicate k)) n)) ⟨i, hi'⟩
  have e₂ := SemitermVec.val_nth_eq (fun i ↦ (⌜w i⌝ : Bootstrapping.Semiterm V L n)) ⟨i, hi'⟩
  simp only at e₁ e₂
  rw [nth_termDropPredicateVec hv hi, e₁, e₂]
  exact h ⟨i, hi'⟩

/-- The code of a term of `L.add (predicate k)` as a term of `L` is the code of the term. -/
lemma Semiterm.quote_mapFunc_ofPredicate (Ξ : Semisentenceᵢ L k)
    (t : SyntacticSemiterm (L.add (predicate k)) n) :
    (⌜t.mapFunc (RelSubst.ofPredicate (.id L) Ξ).func⌝ : V) = termDropPredicate L k ⌜t⌝ := by
  induction t with
  | bvar x => simp
  | fvar x => simp
  | @func l f v ih =>
    obtain ⟨f, rfl⟩ : ∃ g, (Hom.add₁ L (predicate k)).func g = f := by
      rcases f with f | ⟨⟨⟩⟩
      exact ⟨f, rfl⟩
    have e : (RelSubst.ofPredicate (.id L) Ξ).func ((Hom.add₁ L (predicate k)).func f) = f := rfl
    rw [mapFunc_func, quote_func, quote_func, quote_func_add_inl, e,
      termDropPredicate_func (by simp) (by simp), termDropPredicateVec_val ih]

@[simp, grind =]
lemma Semiterm.termDropPredicate_quote_lMap (t : SyntacticSemiterm L n) :
    termDropPredicate L k (⌜t.lMap (Hom.add₁ L (predicate k))⌝ : V) = ⌜t⌝ := by
  rw [← quote_mapFunc_ofPredicate ⊥, ← mapFunc_eq_lMap, mapFunc_mapFunc]
  exact congrArg _ t.mapFunc_id

omit [L.Encodable] [L.LORDefinable] in
private lemma rel_cases {motive : ∀ {m}, (L.add (predicate k)).Rel m → Prop}
    (inl : ∀ {m} (R : L.Rel m), motive ((Hom.add₁ L (predicate k)).rel R))
    (pred : motive ((Hom.add₂ L (predicate k)).rel .pred)) :
    ∀ {m} (R : (L.add (predicate k)).Rel m), motive R
  | _, .inl R => inl R
  | _, .inr .pred => pred

omit [L.LORDefinable] in
private lemma quote_rel_pred :
    (⌜(Hom.add₂ L (predicate k)).rel PredicateRel.pred⌝ : V) = 1 := by
  rw [quote_rel_add_inr (S := predicate k), quote_rel_def (L := predicate k),
    show Encodable.encode (α := (predicate k).Rel k) .pred = 0 from rfl]
  simp

private lemma quote_embSubsts (Ξ : Semisentenceᵢ L k) (w : Fin k → SyntacticSemiterm L n) :
    (⌜(Rew.embSubsts w ▹ Ξ : Semipropositionᵢ L n)⌝ : V) =
      substᵢ L (SemitermVec.val fun i ↦ (⌜w i⌝ : Bootstrapping.Semiterm V L n)) ⌜Ξ⌝ := by
  rw [Sentenceᵢ.quote_def, ← quote_subst, Rewriting.subst, ← TransitiveRewriting.comp_app]
  congr 3
  ext x
  · simp [Rew.comp_app]
  · exact x.elim

@[grind =]
lemma Semiformulaᵢ.quote_substPredicate (Ξ : Semisentenceᵢ L k)
    (φ : Semipropositionᵢ (L.add (predicate k)) n) :
    (⌜substPredicate (.id L) Ξ φ⌝ : V) = substPredicateᵢ L k ⌜Ξ⌝ ⌜φ⌝ := by
  induction φ using rec' with
  | @hRel n m R v =>
    have h : (SemitermVec.val fun i ↦ (⌜(v i).mapFunc (RelSubst.ofPredicate (.id L) Ξ).func⌝ :
        Bootstrapping.Semiterm V L n)) = _ :=
      termDropPredicateVec_val fun i ↦ (v i).quote_mapFunc_ofPredicate Ξ
    induction R using rel_cases with
    | inl R =>
      rw [substPredicate_rel_inl, quote_rel, quote_rel, quote_rel_add_inl,
        substPredicateᵢ_rel (by simp) (by simp), h]
      rfl
    | pred =>
      rw [substPredicate_rel_pred, quote_rel, quote_rel_pred,
        substPredicateᵢ_rel_predicate (by simp), quote_embSubsts, h]
  | _ => simp [*]

@[grind =]
lemma Sentenceᵢ.quote_substPredicate (Ξ : Semisentenceᵢ L k)
    (σ : Semisentenceᵢ (L.add (predicate k)) n) :
    (⌜substPredicate (.id L) Ξ σ⌝ : V) = substPredicateᵢ L k ⌜Ξ⌝ ⌜σ⌝ := by
  rw [Sentenceᵢ.quote_def, ← substRel_emb, Semiformulaᵢ.quote_substPredicate,
    Sentenceᵢ.quote_def (L := L.add (predicate k))]

/-- A formula without the predicate symbol is not changed by a substitution for it, whether the
substituted code is standard or not. -/
@[simp, grind =]
lemma Semiformulaᵢ.substPredicateᵢ_quote_lMap (x : V) (φ : Semipropositionᵢ L n) :
    substPredicateᵢ L k x ⌜lMap (Hom.add₁ L (predicate k)) φ⌝ = ⌜φ⌝ := by
  induction φ using rec' with
  | @hRel n m R v =>
    have h : (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V L n)) = _ :=
      termDropPredicateVec_val (k := k) fun i ↦ (v i).termDropPredicate_quote_lMap.symm
    rw [lMap_rel, quote_rel, quote_rel, quote_rel_add_inl,
      substPredicateᵢ_rel (by simp) (by simp), h]
  | _ => simp_all [lMap]

@[simp, grind =]
lemma Sentenceᵢ.substPredicateᵢ_quote_lMap (x : V) (σ : Semisentenceᵢ L n) :
    substPredicateᵢ L k x ⌜lMap (Hom.add₁ L (predicate k)) σ⌝ = ⌜σ⌝ := by
  rw [Sentenceᵢ.quote_def, ← substRel_emb, Semiformulaᵢ.substPredicateᵢ_quote_lMap,
    Sentenceᵢ.quote_def]

private lemma quote_emb_eq_termDropPredicate (t : ClosedSemiterm L n) :
    (⌜(Rew.emb t : SyntacticSemiterm L n)⌝ : V) = termDropPredicate L k
      ⌜(Rew.emb (t.lMap (Hom.add₁ L (predicate k))) : SyntacticSemiterm _ n)⌝ := by
  rw [← Semiterm.mapFunc_eq_lMap, ← Rew.mapFunc_emb (Hom.add₁ L (predicate k)).func,
    ← Semiterm.mapFunc_rew, Semiterm.mapFunc_eq_lMap, Semiterm.termDropPredicate_quote_lMap]

/-- The atomic formulas of the predicate symbol go to the instances of the substituted code. -/
lemma Sentenceᵢ.substPredicateᵢ_quote_rel_pred (x : V) (v : Fin k → ClosedSemiterm L n) :
    substPredicateᵢ L k x ⌜(rel ((Hom.add₂ L (predicate k)).rel .pred) fun i ↦
      (v i).lMap (Hom.add₁ L (predicate k)) : Semisentenceᵢ (L.add (predicate k)) n)⌝ =
      substᵢ L (matrixToVec fun i ↦ ⌜v i⌝) x := by
  rw [Sentenceᵢ.quote_def, Rewriting.emb, rew_rel, Semiformulaᵢ.quote_rel, quote_rel_pred,
    substPredicateᵢ_rel_predicate (by simp),
    ← termDropPredicateVec_val fun i ↦ quote_emb_eq_termDropPredicate (v i)]
  rfl

lemma Sentenceᵢ.substPredicateᵢ_quote_subst {x : V} (hx : IsSemiformulaᵢ L ↑k x)
    (σ : Semisentenceᵢ (L.add (predicate k)) m) (v : Fin m → ClosedSemiterm L n) :
    substPredicateᵢ L k x ⌜σ ⇜ fun i ↦ (v i).lMap (Hom.add₁ L (predicate k))⌝ =
      substᵢ L (matrixToVec fun i ↦ ⌜v i⌝) (substPredicateᵢ L k x ⌜σ⌝) := by
  rw [Sentenceᵢ.quote_def, Rewriting.emb_subst_eq_subst_emb, Semiformulaᵢ.quote_subst,
    ← substᵢ_substPredicateᵢ (n := (m : V)) (m := (n : V)) hx (by simp) (by simp),
    ← Sentenceᵢ.quote_def,
    ← termDropPredicateVec_val fun i ↦ quote_emb_eq_termDropPredicate (v i)]
  rfl

lemma Sentenceᵢ.substPredicateᵢ_quote_subst₁ {x : V} (hx : IsSemiformulaᵢ L ↑k x)
    (σ : Semisentenceᵢ (L.add (predicate k)) 1) (t : ClosedSemiterm L n) :
    substPredicateᵢ L k x ⌜σ/[t.lMap (Hom.add₁ L (predicate k))]⌝ =
      substs1ᵢ L ⌜t⌝ (substPredicateᵢ L k x ⌜σ⌝) := by
  simpa [substs1ᵢ, Matrix.constant_eq_singleton] using substPredicateᵢ_quote_subst hx σ fun _ ↦ t

/-- Substituting `Ξ` for a predicate symbol and then the formula with code `x` for the predicate
symbol of `Ξ` is substituting the image of `Ξ`. -/
lemma Semiformulaᵢ.substPredicateᵢ_quote_substPredicate {x : V} (hx : IsSemiformulaᵢ L ↑k x)
    (Ξ : Semisentenceᵢ (L.add (predicate k)) j) (φ : Semipropositionᵢ (L.add (predicate j)) n) :
    substPredicateᵢ L k x ⌜substPredicate (Hom.add₁ L (predicate k)) Ξ φ⌝ =
      substPredicateᵢ L j (substPredicateᵢ L k x ⌜Ξ⌝) ⌜φ⌝ := by
  induction φ using rec' with
  | @hRel n m R v =>
    have h : termDropPredicateVec L k ↑m (SemitermVec.val fun i ↦
          (⌜(v i).mapFunc (RelSubst.ofPredicate (Hom.add₁ L (predicate k)) Ξ).func⌝ :
            Bootstrapping.Semiterm V (L.add (predicate k)) n)) =
        termDropPredicateVec L j ↑m (SemitermVec.val fun i ↦
          (⌜v i⌝ : Bootstrapping.Semiterm V (L.add (predicate j)) n)) := by
      rw [← termDropPredicateVec_val fun i ↦ (v i).quote_mapFunc_ofPredicate ⊥]
      symm
      apply termDropPredicateVec_val
      intro i
      rw [← Semiterm.quote_mapFunc_ofPredicate ⊥, Semiterm.mapFunc_mapFunc]
      congr 2
      funext l f
      rcases f with f | ⟨⟨⟩⟩
      rfl
    induction R using rel_cases with
    | inl R =>
      rw [substPredicate_rel_inl, quote_rel, quote_rel, quote_rel_add_inl, quote_rel_add_inl,
        substPredicateᵢ_rel (by simp) (by simp), substPredicateᵢ_rel (by simp) (by simp), h]
    | pred =>
      rw [substPredicate_rel_pred, quote_rel, quote_rel_pred,
        substPredicateᵢ_rel_predicate (by simp), quote_embSubsts, ← h]
      exact (substᵢ_substPredicateᵢ (m := (n : V)) hx (by simp) (by simp)).symm
  | _ => simp [*]

lemma Sentenceᵢ.substPredicateᵢ_quote_substPredicate {x : V} (hx : IsSemiformulaᵢ L ↑k x)
    (Ξ : Semisentenceᵢ (L.add (predicate k)) j) (σ : Semisentenceᵢ (L.add (predicate j)) n) :
    substPredicateᵢ L k x ⌜substPredicate (Hom.add₁ L (predicate k)) Ξ σ⌝ =
      substPredicateᵢ L j (substPredicateᵢ L k x ⌜Ξ⌝) ⌜σ⌝ := by
  rw [Sentenceᵢ.quote_def, ← substRel_emb, Semiformulaᵢ.substPredicateᵢ_quote_substPredicate hx,
    Sentenceᵢ.quote_def (L := L.add (predicate j))]

end FFL.FirstOrder
