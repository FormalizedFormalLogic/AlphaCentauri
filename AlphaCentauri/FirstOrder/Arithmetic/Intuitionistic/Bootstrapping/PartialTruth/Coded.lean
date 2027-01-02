module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.PredicateSubstitution
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.PartialTruth

/-!
# Partial truth predicates as a function of the depth

Inside a model of `𝗜𝚺₁`, the function that maps a number `n`, standard or not, to the code of the
truth predicate for the formulas of depth at most `n`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Bootstrapping.Arithmetic HeytingArithmetic Semiformulaᵢ

open _root_.FFL.FirstOrder.Language (Hom ORing.embedding ORing.embedding_add predicate)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The binary predicate symbol of `𝗛𝗔ˣ[2]`. -/
local notation "𝗫" => predicateAtom ℒₒᵣ 2

namespace QQPartialTrueᵢ

noncomputable def blueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = ↑(⌜(truthStepᵢ ⊥ : Semisentenceᵢ ℒₒᵣ 2)⌝ : ℕ)”
  succ := .mkSigma “y ih n. !(substPredicateᵢGraph ℒₒᵣ 2) y ih ↑(⌜truthStepᵢ 𝗫⌝ : ℕ)”

noncomputable def construction : PR.Construction V blueprint where
  zero _ := ⌜(truthStepᵢ ⊥ : Semisentenceᵢ ℒₒᵣ 2)⌝
  succ _ _ ih := substPredicateᵢ ℒₒᵣ 2 ih ⌜truthStepᵢ 𝗫⌝
  zero_defined := .mk fun v ↦ by
    simp [blueprint, Sentenceᵢ.coe_quote_eq_quote, -Sentenceᵢ.coe_quote]
  succ_defined := .mk fun v ↦ by
    simp [blueprint, Sentenceᵢ.coe_quote_eq_quote, -Sentenceᵢ.coe_quote]

end QQPartialTrueᵢ

open QQPartialTrueᵢ

/-- The code of `partialTrueᵢ n`, for a number `n` of the model that need not be standard. -/
noncomputable def qqPartialTrueᵢ (n : V) : V := construction.result ![] n

noncomputable def qqPartialTrueᵢGraph : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

instance qqPartialTrueᵢ.defined :
    𝚺ᴬ₁-Function₁ (qqPartialTrueᵢ : V → V) via qqPartialTrueᵢGraph := .mk fun v ↦ by
  simp [construction.result_defined_iff, qqPartialTrueᵢGraph]
  rfl

instance qqPartialTrueᵢ.definable : 𝚺ᴬ₁-Function₁ (qqPartialTrueᵢ : V → V) :=
  qqPartialTrueᵢ.defined.to_definable

instance qqPartialTrueᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (qqPartialTrueᵢ : V → V) :=
  qqPartialTrueᵢ.definable.of_sigmaOne

@[simp, grind =]
lemma qqPartialTrueᵢ_zero : qqPartialTrueᵢ (0 : V) = ⌜partialTrueᵢ 0⌝ := by
  simp [qqPartialTrueᵢ, construction, partialTrueᵢ]

@[grind =]
lemma qqPartialTrueᵢ_succ (n : V) :
    qqPartialTrueᵢ (n + 1) = substPredicateᵢ ℒₒᵣ 2 (qqPartialTrueᵢ n) ⌜truthStepᵢ 𝗫⌝ := by
  simp [qqPartialTrueᵢ, construction]

@[simp, grind .]
lemma isSemiformulaᵢ_qqPartialTrueᵢ (n : V) : IsSemiformulaᵢ ℒₒᵣ 2 (qqPartialTrueᵢ n) := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa using Sentenceᵢ.quote_isSemiformulaᵢ (V := V) (partialTrueᵢ 0)
  | succ n ih =>
    have h := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) (truthStepᵢ 𝗫)
    rw [qqPartialTrueᵢ_succ]
    exact h.substPredicate (by simpa using ih)

/-- The formula coded by `qqPartialTrueᵢ n` has no other variables than its two arguments. -/
@[simp, grind =]
lemma shiftᵢ_qqPartialTrueᵢ (n : V) : shiftᵢ ℒₒᵣ (qqPartialTrueᵢ n) = qqPartialTrueᵢ n := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ n ih =>
    rw [qqPartialTrueᵢ_succ, shiftᵢ_substPredicateᵢ (by simp) (by simp), ih, shiftᵢ_quote]

@[simp, grind =]
lemma qqPartialTrueᵢ_natCast (k : ℕ) : qqPartialTrueᵢ (k : V) = ⌜partialTrueᵢ k⌝ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, qqPartialTrueᵢ_succ, ih, ← Sentenceᵢ.quote_substPredicate,
      substPredicate_truthStepᵢ, substPredicate_predicateAtom, partialTrueᵢ]

private lemma fefermanProvableᵢ_truthClausesᵢ_natCast (k : ℕ) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (substs1ᵢ ℒₒᵣ (numeral (k : V))
      (substPredicateᵢ ℒₒᵣ 2 (qqPartialTrueᵢ (k : V)) ⌜truthClausesᵢ 𝗫⌝)) := by
  have e : (⌜((truthClausesᵢ (partialTrueᵢ k))/[↑k] : Sentenceᵢ ℒₒᵣ)⌝ : V) =
      substs1ᵢ ℒₒᵣ (numeral ↑k) ⌜truthClausesᵢ (partialTrueᵢ k)⌝ := by
    simpa [substNumeralsᵢ, substs1ᵢ, Matrix.constant_eq_singleton] using
      (substNumeralsᵢ_app_quote (V := V) (truthClausesᵢ (partialTrueᵢ k)) fun _ ↦ k).symm
  rw [qqPartialTrueᵢ_natCast, ← Sentenceᵢ.quote_substPredicate, substPredicate_truthClausesᵢ,
    substPredicate_predicateAtom, ← e]
  exact .of_presentation (T := 𝗛𝗔) (provable_truthClausesᵢ_partialTrueᵢ k)

private lemma substs1ᵢ_numeral_quote_subst_add_one {n x : V} (hn : 0 < n)
    (hx : IsSemiformulaᵢ ℒₒᵣ ↑(2 : ℕ) x)
    (φ : Semisentenceᵢ (Language.add ℒₒᵣ (predicate 2)) 1) :
    substs1ᵢ ℒₒᵣ (numeral n) (substPredicateᵢ ℒₒᵣ 2 x ⌜φ/[(‘#0 + 1’ : ClosedSemiterm _ 1)]⌝) =
      substs1ᵢ ℒₒᵣ (numeral (n + 1)) (substPredicateᵢ ℒₒᵣ 2 x ⌜φ⌝) := by
  have e₁ : (‘#0 + 1’ : ClosedSemiterm ℒₒᵣ 1).lMap (Hom.add₁ ℒₒᵣ (predicate 2)) = ‘#0 + 1’ := by
    simp [Semiterm.Operator.operator, Semiterm.Operator.numeral_one, Semiterm.Operator.One.term_eq,
      Semiterm.Operator.Add.term_eq, Rew.func, Matrix.fun_eq_vec_two, Matrix.empty_eq]
  have e₂ : (⌜(‘#0 + 1’ : ClosedSemiterm ℒₒᵣ 1)⌝ : V) = ^#0 ^+ numeral 1 := by
    rw [Semiterm.empty_quote_eq]
    simp
  have e₃ : termSubst ℒₒᵣ ?[numeral n] (^#0 ^+ numeral 1) = numeral (n + 1) := by
    rw [termSubst_qqAdd (by simp) (numeral_uterm 1), numeral_substs (n := 1) (m := 0) (by simp),
      numeral_succ_pos hn]
    simp
  have ht : IsSemiterm ℒₒᵣ 1 (^#0 ^+ numeral 1 : V) := by simp
  rw [← e₁, Sentenceᵢ.substPredicateᵢ_quote_subst₁ hx, e₂, substs1ᵢ, substs1ᵢ, substs1ᵢ,
    substᵢ_substᵢ (n := 1) (m := 0) (l := 1) (.substPredicate (by simp) hx) (by simp)
      (by simp), termSubstVec_cons₁ ht.isUTerm, e₃]

/-- Inside a model of `𝗜𝚺₁`, and for every number `n` of it, `𝗛𝗔` proves that the truth predicate
with code `qqPartialTrueᵢ n` satisfies the clauses of truth at the formulas of depth at most `n`.

- [Vis02]
-/
theorem fefermanProvableᵢ_truthClausesᵢ_qqPartialTrueᵢ (n : V) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val
      (substs1ᵢ ℒₒᵣ (numeral n) (substPredicateᵢ ℒₒᵣ 2 (qqPartialTrueᵢ n) ⌜truthClausesᵢ 𝗫⌝)) := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa using fefermanProvableᵢ_truthClausesᵢ_natCast (V := V) 0
  | succ n ih =>
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · simpa using fefermanProvableᵢ_truthClausesᵢ_natCast (V := V) 1
    have e : truthClausesᵢ (truthStepᵢ 𝗫) =
        substPredicate (Hom.add₁ ℒₒᵣ (predicate 2)) (truthStepᵢ 𝗫) (truthClausesᵢ 𝗫) := by
      simp
    have hx : IsSemiformulaᵢ ℒₒᵣ ↑(2 : ℕ) (qqPartialTrueᵢ (n + 1)) := by simp
    have h := ih.substPredicate_numeral_mp hx (by simp) provable_truthClausesᵢ_succ
    rwa [substs1ᵢ_numeral_quote_subst_add_one (by simp) hx, e,
      Sentenceᵢ.substPredicateᵢ_quote_substPredicate hx, ← qqPartialTrueᵢ_succ] at h

/-- What `𝗛𝗔ˣ[2]` derives about `k` from the clauses of truth at the formulas of depth at most `k`,
without mentioning the predicate symbol, is provable in `𝗛𝗔` at the numeral of every number of a
model of `𝗜𝚺₁`. -/
lemma fefermanProvableAtᵢ_of_provable_truthClausesᵢ_imply {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝗛𝗔ˣ[2] ⊢ ∀¹ (truthClausesᵢ 𝗫 🡒 φ.lMap (ORing.embedding _))) (v : Fin 1 → V) :
    FefermanProvableAtᵢ HeytingArithmetic.isAxiom.val φ v := by
  replace h := FefermanProvableᵢ.substPredicate_numeral_mp (by simp) (by simp) h
    (fefermanProvableᵢ_truthClausesᵢ_qqPartialTrueᵢ (v 0))
  rw [ORing.embedding_add, Sentenceᵢ.substPredicateᵢ_quote_lMap] at h
  simpa [FefermanProvableAtᵢ, ProvableAtᵢ, substNumeralsᵢ, substs1ᵢ,
    Matrix.constant_eq_singleton] using h

end FFL.FirstOrder.Arithmetic.Bootstrapping
