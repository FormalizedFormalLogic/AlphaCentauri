import BoundedPrimes.Target

/-!
The language of the relativized draft. The arithmetic reduct has its usual
interpretation. There is exactly one new symbol, a binary predicate, with
no definability requirement on its interpretation.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

inductive Relation : ℕ → Type
  | old {n : ℕ} (r : Language.ORing.Rel n) : Relation n
  | query : Relation 2

abbrev lang : Language := ⟨Language.ORing.Func, Relation⟩

instance : Language.ORing lang where
  eq := .old .eq
  lt := .old .lt
  zero := .zero
  one := .one
  add := .add
  mul := .mul

def embed : ℒₒᵣ →ᵥ lang where
  func := id
  rel := Relation.old

abbrev level := 𝚺-[ℬ[<, lang], 0]

/-- Induction with parameters for precisely the bounded formulas of the expansion. -/
def scheme : Theory lang := InductionScheme lang (ℬ[<, lang].Hierarchy 𝚺 0)

/-- Include the usual equality axioms, also for the additional relation. -/
def theory : Theory lang := 𝗘𝗤 lang ∪ (Theory.lMap embed 𝗜𝚺₀ ∪ scheme)

class Oracle (V : Type*) where
  rel : V → V → Prop

export Oracle (rel)

variable {V : Type*} [ORingStructure V] [Oracle V]

instance expansion : Tarski.Structure lang V where
  func := (standardModel V).func
  rel := fun _ r => match r with
    | .old r => (standardModel V).rel r
    | .query => fun v => Oracle.rel (v 0) (v 1)

instance : Tarski.Structure.Eq lang V := ⟨fun _ _ => Iff.rfl⟩
instance : Tarski.Structure.LT lang V := ⟨fun _ _ => Iff.rfl⟩
instance : Tarski.Structure.Zero lang V := ⟨rfl⟩
instance : Tarski.Structure.One lang V := ⟨rfl⟩
instance : Tarski.Structure.Add lang V := ⟨fun _ _ => rfl⟩
instance : Tarski.Structure.Mul lang V := ⟨fun _ _ => rfl⟩

/-- An atomic query, available in the expanded hierarchy. -/
def atom {ξ : Type*} : Semiformula lang ξ 2 := .rel Relation.query ![#0, #1]

@[simp] theorem eval_atom {ξ : Type*} (v : Fin 2 → V) (e : ξ → V) :
    atom.Eval v e ↔ rel (v 0) (v 1) := Iff.rfl

instance query_defined : level.DefinableRel (rel : V → V → Prop) :=
  .mkPolarity (atom (ξ := V)) (show ℬ[<, lang].Hierarchy 𝚺 0 _ from .rel _ _ _ _) fun _ => Iff.rfl

/-- The arithmetic terms are unchanged on passing to the expansion. -/
theorem val_embed {n : ℕ} {ξ : Type*} (t : ArithmeticSemiterm ξ n)
    (v : Fin n → V) (e : ξ → V) : (t.lMap embed).val v e = t.val v e :=
  Semiterm.val_lMap embed expansion v e

theorem eval_embed {n : ℕ} {ξ : Type*} (φ : ArithmeticSemiformula ξ n)
    (v : Fin n → V) (e : ξ → V) : (Semiformula.lMap embed φ).Eval v e ↔ φ.Eval v e :=
  Semiformula.eval_lMap

private theorem map_lt {ξ : Type*} {n : ℕ} (t : ArithmeticSemiterm ξ (n+1)) :
    Semiformula.lMap embed (“#0 < !!t”) = (“#0 < !!(t.lMap embed)”) := by
  change Semiformula.lMap embed (.rel Language.ORing.Rel.lt ![#0,t]) =
    Semiformula.rel (Relation.old .lt) ![#0,t.lMap embed]
  rw [Semiformula.lMap_rel]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => have : i = 0 := Subsingleton.elim _ _; subst i; rfl

theorem lift_bounded {n : ℕ} {ξ : Type*} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (Semiformula.lMap embed φ) := by
  replace h := Bounding.Hierarchy.zero_iff_bounded.mp h
  induction h with
  | verum | falsum | rel | nrel | and | or => simp_all
  | @ball n R φ t hr ht _ ih =>
    obtain rfl : R = Semiformula.Operator.LT.lt := hr
    rw [Semiformula.lMap_ball]
    rw [map_lt]
    exact .arithmetic_ball (t := t.lMap embed) (by simpa using ht) ih
  | @bexs n R φ t hr ht _ ih =>
    obtain rfl : R = Semiformula.Operator.LT.lt := hr
    rw [Semiformula.lMap_bexs]
    rw [map_lt]
    exact .arithmetic_bexs (t := t.lMap embed) (by simpa using ht) ih

/-- Reuse any bounded arithmetic definition in the expanded language. -/
instance (priority := low) of_arithmetic {k : ℕ} {P : (Fin k → V) → Prop}
    [h : 𝚺ᴬ₀.Definable P] : level.Definable P := by
  obtain ⟨φ,hφ⟩ := h
  exact .mkPolarity _ (lift_bounded φ.sigma_prop)
    fun w => hφ.iff.symm.trans (eval_embed φ.val w id).symm

/-- Parameter enumeration reduces a semantic bounded predicate to one
instance of the first-order induction scheme. -/
@[elab_as_elim]
theorem succ_induction [hV : V↓[lang] ⊧* scheme] {P : V → Prop}
    (hP : level.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x+1)) : ∀ x, P x := by
  classical
  let : Inhabited V := ⟨0⟩
  obtain ⟨φ,hφ⟩ := hP
  let ψ := (Rew.rewriteMap φ.val.idxOfFVar) ▹ φ.val
  have hp : ℬ[<, lang].Hierarchy 𝚺 0 ψ := by simp [ψ]
  have h : V↓[lang] ⊧ .univCl (succInd ψ) :=
    Theory.models (T := scheme) V ⟨ψ,hp,rfl⟩
  have aux (e : ℕ → V) : ψ.Eval ![0] e →
      (∀ x, ψ.Eval ![x] e → ψ.Eval ![x+1] e) → ∀ x, ψ.Eval ![x] e := by
    revert e
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using h
  have step : P 0 → (∀ x, P x → P (x+1)) → ∀ x, P x := by
    simpa [ψ, Semiformula.eval_rewriteMap, hφ.iff] using aux φ.val.enumerateFVar
  exact step zero succ

/-- Bounded minimization in the expanded language. -/
theorem least_number [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme] {P : V → Prop}
    (hP : level.DefinablePred P) {x : V} (hx : P x) :
    ∃ y, P y ∧ ∀ z < y, ¬P z := by
  by_contra! no
  suffices ∀ a : V, ∀ z < a, ¬P z from this (x+1) x (by simp) hx
  apply succ_induction
  · have hn : level.DefinablePred (fun z => ¬P z) :=
      .of_zero hP.notSigma
    have d := Bounding.HierarchySymbol.Definable.ball (ℬ := ℬ[<, lang])
      (R := Semiformula.Operator.LT.lt) (by rfl)
      (P := fun (_ : Fin 1 → V) z => ¬P z)
      (hn.retraction ![0]) (#0)
    exact d
  · simp
  · intro a ih z hz h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hz) with lt | rfl
    · exact ih z lt h
    · obtain ⟨w, hw, hp⟩ := no _ h
      exact ih w hw hp

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
