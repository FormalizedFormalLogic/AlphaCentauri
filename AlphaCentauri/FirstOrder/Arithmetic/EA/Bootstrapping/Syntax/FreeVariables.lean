module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.Syntax.Formula.Functions
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.FreeVariables

/-! # Free variables of coded terms and formulas in models of `𝗘𝗔` -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace EA.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
  {L : Language} [L.Encodable] [L.LORDefinable] {k n p t v : V}

/-! ## Terms -/

section termFreeVariables

lemma lt_exp_of_le_exp {a b s : V} (h : s ≤ Exp.exp a) (hab : a < b) : s < Exp.exp b :=
  h.trans_lt (exp_monotone.mpr hab)

lemma union_le_exp {a b c s u : V} (hs : s ≤ Exp.exp a) (hu : u ≤ Exp.exp b)
    (ha : a < c) (hb : b < c) : s ∪ u ≤ Exp.exp c := by
  have hs := lt_exp_iff.mp (lt_exp_of_le_exp hs ha)
  have hu := lt_exp_iff.mp (lt_exp_of_le_exp hu hb)
  exact (lt_exp_iff.mpr fun i hi ↦ (mem_cup_iff.mp hi).elim (hs i) (hu i)).le

namespace TermFreeVariables

open _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.TermFreeVariables (blueprint) in
/-- The recursion on terms computing the set of their free variables. -/
noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar _ _ := ∅
  fvar _ x := {x}
  func _ _ _ _ v' := listUnion v'
  bvar_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  fvar_defined := .mk fun v ↦ by simp [blueprint, singleton_eq_insert, emptyset_def]
  func_defined := .mk fun v ↦ by
    -- The proof found by a single `simp` takes the kernel gigabytes of memory to check.
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  bvar_locallyDelta0 := LocallyDelta0Function.const ∅
  fvar_locallyDelta0 := LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.var 0)
  func_locallyDelta0 := listUnion_locallyDelta0.comp₁ (LocallyDelta0Function.var 3)
  bound _ t := Exp.exp t
  bvar_le_bound _ _ := by simp [emptyset_def]
  fvar_le_bound _ x := exp_monotone_le.mpr (var_lt_qqFvar x).le
  func_le_bound _ k f v w hv hw h := by
    apply le_of_lt
    apply listUnion_lt_exp
    intro i hi
    exact lt_exp_of_le_exp (h i (hw ▸ hi)) ((nth_le v i).trans_lt (terms_lt_qqFunc k f v))
  bound_monotone _ _ _ h := exp_monotone_le.mpr h
  bound_locallyDelta0 := LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.var 0)

end TermFreeVariables

open TermFreeVariables

open _root_.FFL.FirstOrder.Arithmetic.Bootstrapping (termFreeVariablesGraph
  termFreeVariablesVecGraph)

variable (L)

/-- The set of the free variables of the code `t` of a term. -/
noncomputable def termFreeVariables (t : V) : V := construction.result L ![] t

/-- The list of the values of `termFreeVariables` on the list `v` of `k` terms. -/
noncomputable def termFreeVariablesVec (k v : V) : V := construction.resultVec L ![] k v

variable {L}

@[simp]
lemma nth_termFreeVariablesVec (hv : IsUTermVec L k v) {i} (hi : i < k) :
    (termFreeVariablesVec L k v).[i] = termFreeVariables L v.[i] :=
  construction.nth_resultVec L _ hv hi

@[simp]
lemma len_termFreeVariablesVec (hv : IsUTermVec L k v) :
    len (termFreeVariablesVec L k v) = k := construction.resultVec_lh L _ hv

lemma termFreeVariables_le_exp : termFreeVariables L t ≤ Exp.exp t :=
  construction.result_le_bound L ![] t

lemma listUnion_termFreeVariablesVec_lt_exp (k v : V) :
    listUnion (termFreeVariablesVec L k v) < Exp.exp (v + 1) := by
  apply listUnion_lt_exp
  intro i hi
  by_cases hv : IsUTermVec L k v
  · rw [nth_termFreeVariablesVec hv (by simpa [hv] using hi)]
    exact lt_exp_of_le_exp termFreeVariables_le_exp (lt_succ_iff_le.mpr (nth_le v i))
  · simp [termFreeVariablesVec, construction.resultVec_of_not L _ hv] at hi

instance termFreeVariablesVec.defined :
    𝚺ᴬ₁-Function₂ (termFreeVariablesVec (V := V) L) via termFreeVariablesVecGraph L :=
  construction.resultVec_defined

lemma termFreeVariablesVec_locallyDelta0 :
    LocallyDelta0Function₂ (termFreeVariablesVec (V := V) L) := by
  have := (construction (V := V)).resultVec_locallyDelta0 L
  convert this using 2 with w
  simp [termFreeVariablesVec, Matrix.empty_eq]

end termFreeVariables

/-! ## Formulas -/

section freeVariables

namespace FreeVariables

open _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.FreeVariables (blueprint) in
variable (L) in
/-- The recursion on formulas computing the set of their free variables. -/
noncomputable def construction : UformulaRec1.Construction V (blueprint L) where
  rel _ k _ v := listUnion (termFreeVariablesVec L k v)
  nrel _ k _ v := listUnion (termFreeVariablesVec L k v)
  verum _ := ∅
  falsum _ := ∅
  and _ _ _ y₁ y₂ := y₁ ∪ y₂
  or _ _ _ y₁ y₂ := y₁ ∪ y₂
  all _ _ ys := ys.[0]
  exs _ _ ys := ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  falsum_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]
  rel_locallyDelta0 := listUnion_locallyDelta0.comp₁ (termFreeVariablesVec_locallyDelta0.comp₂
    (LocallyDelta0Function.var (1 : Fin 4)) (LocallyDelta0Function.var (3 : Fin 4)))
  nrel_locallyDelta0 := listUnion_locallyDelta0.comp₁ (termFreeVariablesVec_locallyDelta0.comp₂
    (LocallyDelta0Function.var (1 : Fin 4)) (LocallyDelta0Function.var (3 : Fin 4)))
  verum_locallyDelta0 := LocallyDelta0Function.const ∅
  falsum_locallyDelta0 := LocallyDelta0Function.const ∅
  and_locallyDelta0 := LocallyDelta0Function.union.comp₂ (LocallyDelta0Function.var (3 : Fin 5))
    (LocallyDelta0Function.var (4 : Fin 5))
  or_locallyDelta0 := LocallyDelta0Function.union.comp₂ (LocallyDelta0Function.var (3 : Fin 5))
    (LocallyDelta0Function.var (4 : Fin 5))
  all_locallyDelta0 := nth_locallyDelta0.comp₂ (LocallyDelta0Function.var (2 : Fin 3))
    (LocallyDelta0Function.const 0)
  exs_locallyDelta0 := nth_locallyDelta0.comp₂ (LocallyDelta0Function.var (2 : Fin 3))
    (LocallyDelta0Function.const 0)
  bound _ p := Exp.exp p
  rel_le_bound _ k R v := (listUnion_termFreeVariablesVec_lt_exp k v).le.trans <|
    exp_monotone_le.mpr <| succ_le_iff_lt.mpr <| v_lt_rel k R v
  nrel_le_bound _ k R v := (listUnion_termFreeVariablesVec_lt_exp k v).le.trans <|
    exp_monotone_le.mpr <| succ_le_iff_lt.mpr <| v_lt_nrel k R v
  verum_le_bound _ := by simp [emptyset_def]
  falsum_le_bound _ := by simp [emptyset_def]
  and_le_bound _ p₁ p₂ _ _ h₁ h₂ := union_le_exp h₁ h₂ (lt_K!_left p₁ p₂) (lt_K!_right p₁ p₂)
  or_le_bound _ p₁ p₂ _ _ h₁ h₂ := union_le_exp h₁ h₂ (lt_or_left p₁ p₂) (lt_or_right p₁ p₂)
  all_le_bound _ p₁ y h := by simpa using h.trans (exp_monotone_le.mpr (lt_forall p₁).le)
  exs_le_bound _ p₁ y h := by simpa using h.trans (exp_monotone_le.mpr (lt_exists p₁).le)
  bound_monotone _ _ _ h := exp_monotone_le.mpr h
  bound_locallyDelta0 := LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.var (1 : Fin 2))

end FreeVariables

open FreeVariables

open _root_.FFL.FirstOrder.Arithmetic.Bootstrapping (freeVariablesGraph)

variable (L)

/-- The set of the free variables of the code `p` of a formula. -/
noncomputable def freeVariables (p : V) : V := (construction L).result L 0 p

variable {L}

instance freeVariables.defined : 𝚺ᴬ₁-Function₁[V] freeVariables L via freeVariablesGraph L :=
  .mk fun v ↦ by
    simpa [freeVariablesGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! (construction L).result_defined.defined ![v 0, 0, v 1]

lemma freeVariables_locallyDelta0 : LocallyDelta0Function₁ (freeVariables (V := V) L) :=
  ((construction L).result_locallyDelta0 L).comp₂ (LocallyDelta0Function.const 0)
    (LocallyDelta0Function.var 0)

end freeVariables

/-! ## Sentences -/

section sentence

open _root_.FFL.FirstOrder.Arithmetic.Bootstrapping (isSemisentence isSentence)

variable (L)

/-- `p` is the code of a formula without free variables whose bound variables are below `n`. -/
structure IsSemisentence (n p : V) : Prop where
  isSemiformula : IsSemiformula L n p
  freeVariables_eq : freeVariables L p = ∅

abbrev IsSentence (p : V) : Prop := IsSemisentence L 0 p

variable {L}

lemma isSemisentence_iff : IsSemisentence L n p ↔ IsSemiformula L n p ∧ freeVariables L p = ∅ :=
  ⟨fun h ↦ ⟨h.isSemiformula, h.freeVariables_eq⟩, fun ⟨hp, h⟩ ↦ ⟨hp, h⟩⟩

instance IsSemisentence.defined :
    𝚫ᴬ₁-Relation (IsSemisentence (V := V) L) via isSemisentence L := .mk <| by
  constructor
  · intro v
    simp [isSemisentence, Bounding.HierarchySymbol.Semiformula.val_sigma, IsSemiformula.defined.iff,
      freeVariables.defined.iff, eq_comm]
  · intro v
    simp [isSemisentence, Bounding.HierarchySymbol.Semiformula.val_sigma, IsSemiformula.defined.iff,
      freeVariables.defined.iff, isSemisentence_iff, emptyset_def, eq_comm]

instance IsSentence.defined : 𝚫ᴬ₁-Predicate (IsSentence (V := V) L) via isSentence L := .mk <| by
  constructor
  · intro v
    simp [isSentence, Bounding.HierarchySymbol.Semiformula.val_sigma]
  · intro v
    simp [isSentence, Bounding.HierarchySymbol.Semiformula.val_sigma]

lemma isSentence_locallyDelta0 : LocallyDelta0Pred (IsSentence (V := V) L) :=
  ((isSemiformula_locallyDelta0.rel_comp₂ (LocallyDelta0Function.const 0)
    (LocallyDelta0Function.var 0)).and
      (LocallyDelta0.eq freeVariables_locallyDelta0 (LocallyDelta0Function.const ∅))).of_iff
        fun _ ↦ isSemisentence_iff

end sentence

end EA.Bootstrapping
end FFL.FirstOrder.Arithmetic
