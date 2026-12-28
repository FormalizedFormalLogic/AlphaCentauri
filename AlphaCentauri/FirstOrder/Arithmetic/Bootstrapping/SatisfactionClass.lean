module

public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
public import AlphaCentauri.FirstOrder.Syntax
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Bounded

/-! # Satisfaction classes

Truth for formulas in the sense of a model of arithmetic, given from outside the model.

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping Bootstrapping.Arithmetic

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `S` is a relation between formulas in `D` and assignments which satisfies the clauses of
Tarski's definition of truth for the formulas in `D`. The formulas are those in the sense of `M`,
in negation normal form.
- [Kay91] -/
structure IsSatisfactionClassOn (D : M → Prop) (S : M → M → Prop) : Prop where
  dom {p e : M} : S p e → IsUFormula ℒₒᵣ p ∧ D p
  verum (e : M) : D ^⊤ → S ^⊤ e
  falsum (e : M) : ¬S ^⊥ e
  eq {t u : M} (e : M) : IsUTerm ℒₒᵣ t → IsUTerm ℒₒᵣ u → D (t ^= u) →
    (S (t ^= u) e ↔ termVal e t = termVal e u)
  neq {t u : M} (e : M) : IsUTerm ℒₒᵣ t → IsUTerm ℒₒᵣ u → D (t ^≠ u) →
    (S (t ^≠ u) e ↔ termVal e t ≠ termVal e u)
  lt {t u : M} (e : M) : IsUTerm ℒₒᵣ t → IsUTerm ℒₒᵣ u → D (t ^< u) →
    (S (t ^< u) e ↔ termVal e t < termVal e u)
  nlt {t u : M} (e : M) : IsUTerm ℒₒᵣ t → IsUTerm ℒₒᵣ u → D (t ^≮ u) →
    (S (t ^≮ u) e ↔ ¬termVal e t < termVal e u)
  and {p q : M} (e : M) : IsUFormula ℒₒᵣ (p ^⋏ q) → D (p ^⋏ q) → (S (p ^⋏ q) e ↔ S p e ∧ S q e)
  or {p q : M} (e : M) : IsUFormula ℒₒᵣ (p ^⋎ q) → D (p ^⋎ q) → (S (p ^⋎ q) e ↔ S p e ∨ S q e)
  all {p : M} (e : M) : IsUFormula ℒₒᵣ (^∀ p) → D (^∀ p) → (S (^∀ p) e ↔ ∀ x, S p (x ∷ e))
  exs {p : M} (e : M) : IsUFormula ℒₒᵣ (^∃ p) → D (^∃ p) → (S (^∃ p) e ↔ ∃ x, S p (x ∷ e))
  neg {p : M} (e : M) : IsUFormula ℒₒᵣ p → D p → D (Bootstrapping.neg ℒₒᵣ p) →
    (S (Bootstrapping.neg ℒₒᵣ p) e ↔ ¬S p e)

namespace IsSatisfactionClassOn

variable {D : M → Prop} {S : M → M → Prop} (hS : IsSatisfactionClassOn D S)

include hS

/-- The restriction of a satisfaction class to the formulas with code below `a`. -/
lemma restrict {a : M} (ha : ∀ p < a, D p) :
    IsSatisfactionClassOn (· < a) fun p e ↦ p < a ∧ S p e where
  dom h := ⟨(hS.dom h.2).1, h.1⟩
  verum e h := ⟨h, hS.verum e (ha _ h)⟩
  falsum e h := hS.falsum e h.2
  eq e ht hu h := by simp [h, hS.eq e ht hu (ha _ h)]
  neq e ht hu h := by simp [h, hS.neq e ht hu (ha _ h)]
  lt e ht hu h := by simp [h, hS.lt e ht hu (ha _ h)]
  nlt e ht hu h := by simp [h, hS.nlt e ht hu (ha _ h)]
  and {p q} e hp h := by
    simp [h, hS.and e hp (ha _ h), (lt_K!_left p q).trans h, (lt_K!_right p q).trans h]
  or {p q} e hp h := by
    simp [h, hS.or e hp (ha _ h), (lt_or_left p q).trans h, (lt_or_right p q).trans h]
  all {p} e hp h := by simp [h, hS.all e hp (ha _ h), (lt_forall p).trans h]
  exs {p} e hp h := by simp [h, hS.exs e hp (ha _ h), (lt_exists p).trans h]
  neg e hp h h' := by simp [h, h', hS.neg e hp (ha _ h) (ha _ h')]

variable (hD : ∀ {k : ℕ} (φ : ArithmeticSemisentence k), D ⌜φ⌝)

include hD

/-- A satisfaction class for a class of formulas which contains the standard ones agrees with truth
on them.
- [Kay91] -/
theorem quote_iff {k : ℕ} (φ : ArithmeticSemisentence k) (v : Fin k → M) :
    S ⌜φ⌝ (matrixToVec v) ↔ M ⊧/v φ := by
  induction φ using Semiformula.rec' with
  | hverum => exact iff_of_true (hS.verum _ <| hD (k := k) ⊤) trivial
  | hfalsum => exact iff_of_false (hS.falsum _) id
  | hrel r w =>
    cases r
    all_goals obtain ⟨t, u, rfl⟩ : ∃ t u, w = ![t, u] := ⟨w 0, w 1, Matrix.fun_eq_vec_two w⟩
    · have h := hS.eq (t := ⌜t⌝) (u := ⌜u⌝) (matrixToVec v) (by simp) (by simp) <|
        hD (.rel Language.Eq.eq ![t, u])
      rwa [termVal_quote, termVal_quote] at h
    · have h := hS.lt (t := ⌜t⌝) (u := ⌜u⌝) (matrixToVec v) (by simp) (by simp) <|
        hD (.rel Language.LT.lt ![t, u])
      rwa [termVal_quote, termVal_quote] at h
  | hnrel r w =>
    cases r
    all_goals obtain ⟨t, u, rfl⟩ : ∃ t u, w = ![t, u] := ⟨w 0, w 1, Matrix.fun_eq_vec_two w⟩
    · have h := hS.neq (t := ⌜t⌝) (u := ⌜u⌝) (matrixToVec v) (by simp) (by simp) <|
        hD (.nrel Language.Eq.eq ![t, u])
      rwa [termVal_quote, termVal_quote] at h
    · have h := hS.nlt (t := ⌜t⌝) (u := ⌜u⌝) (matrixToVec v) (by simp) (by simp) <|
        hD (.nrel Language.LT.lt ![t, u])
      rwa [termVal_quote, termVal_quote] at h
  | hand φ ψ ihφ ihψ =>
    simpa [ihφ, ihψ] using
      hS.and (p := ⌜φ⌝) (q := ⌜ψ⌝) (matrixToVec v) (by simp) (by simpa using hD (φ ⋏ ψ))
  | hor φ ψ ihφ ihψ =>
    simpa [ihφ, ihψ] using
      hS.or (p := ⌜φ⌝) (q := ⌜ψ⌝) (matrixToVec v) (by simp) (by simpa using hD (φ ⋎ ψ))
  | hall φ ih =>
    simpa [← ih] using hS.all (p := ⌜φ⌝) (matrixToVec v) (by simp) (by simpa using hD (∀¹ φ))
  | hexs φ ih =>
    simpa [← ih] using hS.exs (p := ⌜φ⌝) (matrixToVec v) (by simp) (by simpa using hD (∃¹ φ))

/-- A satisfaction class for a class of formulas which contains the standard ones is not definable,
even with parameters.
- [Kay91] -/
theorem not_definable : ¬ℒₒᵣ-relation S := by
  classical
  intro h
  have : Inhabited M := ⟨0⟩
  have h₁ : ℒₒᵣ-function₁ (pi₁ : M → M) := Defined.to_definable ⟨pi₁_defined.df⟩
  have h₂ : ℒₒᵣ-function₁ (pi₂ : M → M) := Defined.to_definable ⟨pi₂_defined.df⟩
  have h₃ : ℒₒᵣ-function₂ (adjoin : M → M → M) := Defined.to_definable ⟨adjoin_defined.df⟩
  obtain ⟨φ, hφ⟩ : ℒₒᵣ-predicate fun x ↦ ¬S (π₁ x) (x ∷ π₂ x) :=
    (h.comp h₁ <| h₃.comp (.projection 0) h₂).not
  let ψ := Rew.rewriteMap φ.idxOfFVar ▹ φ
  let f := φ.enumerateFVar
  have h₄ (x : M) : ψ.Eval ![x] f ↔ ¬S (π₁ x) (x ∷ π₂ x) := by
    simp [ψ, f, Semiformula.eval_rewriteMap, hφ.iff]
  let v : M := matrixToVec fun i : Fin ψ.fvSup ↦ f i
  let x : M := ⟪⌜ψ.toSemisentence ![#0]⌝, v⟫
  have h₅ : S (π₁ x) (x ∷ π₂ x) ↔ ψ.Eval ![x] f := by
    rw [pi₁_pair, pi₂_pair, show x ∷ v = matrixToVec (x :> fun i : Fin ψ.fvSup ↦ f i) by simp [v],
      hS.quote_iff hD]
    exact Semiformula.eval_toSemisentence_one ψ x f
  grind

end IsSatisfactionClassOn

/-- `S` is a satisfaction class for all formulas in the sense of `M`.
- [Kay91] -/
abbrev IsFullSatisfactionClass (S : M → M → Prop) : Prop := IsSatisfactionClassOn (fun _ ↦ True) S

/-- `S` is a satisfaction class for the formulas with code below a nonstandard element.
- [Kay91] -/
def IsPartialSatisfactionClass (S : M → M → Prop) : Prop :=
  ∃ a : NonstandardElement M, IsSatisfactionClassOn (· < a.val) S

variable {S : M → M → Prop}

lemma IsFullSatisfactionClass.isPartialSatisfactionClass (hS : IsFullSatisfactionClass S)
    (a : NonstandardElement M) : IsPartialSatisfactionClass fun p e ↦ p < a.val ∧ S p e :=
  ⟨a, hS.restrict fun _ _ ↦ trivial⟩

namespace IsPartialSatisfactionClass

variable (hS : IsPartialSatisfactionClass S)

include hS

/-- A partial nonstandard satisfaction class agrees with truth on the standard formulas.
- [Kay91] -/
theorem quote_iff {k : ℕ} (φ : ArithmeticSemisentence k) (v : Fin k → M) :
    S ⌜φ⌝ (matrixToVec v) ↔ M ⊧/v φ := by
  obtain ⟨a, hS⟩ := hS
  exact hS.quote_iff (fun φ ↦ by simp [Sentence.quote_eq_encode, a.natCast_lt]) φ v

/-- A partial nonstandard satisfaction class is not definable, even with parameters.
- [Kay91] -/
theorem not_definable : ¬ℒₒᵣ-relation S := by
  obtain ⟨a, hS⟩ := hS
  exact hS.not_definable fun φ ↦ by simp [Sentence.quote_eq_encode, a.natCast_lt]

end IsPartialSatisfactionClass

end FFL.FirstOrder.Arithmetic
