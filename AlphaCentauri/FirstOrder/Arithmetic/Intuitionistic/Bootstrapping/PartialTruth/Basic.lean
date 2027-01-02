module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.PartialTruth.Evaluation
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Kripke.PeanoExtension
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Substitution

/-!
# Partial truth predicates for intuitionistic formulas of bounded depth

`truthClausesᵢ Ξ` says that `Ξ(e, p)` satisfies the clauses of truth at the coded formulas `p` of
depth at most `k`, and `truthStepᵢ Ξ` extends such a `Ξ` to the formulas of depth at most `k + 1`.
Both are read here at the worlds of a Kripke model, where facts about codes are evaluated in the
models of `𝗣𝗔` of a `PeanoExtension`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

open Kripke.Structure PeanoExtension Semiformulaᵢ Bootstrapping.Arithmetic

/-! ## Definitions -/

section

variable {L : Language} [L.ORing] {n : ℕ}

variable (Ξ : Semisentenceᵢ L 2)

/-- `Ξ(e, p)`, for the formula with code `p` under the assignment `e`, commutes with the connectives
and the quantifiers at the formulas of depth at most `k`, the free variable. -/
noncomputable def truthClausesᵢ : Semisentenceᵢ L 1 :=
  (∀¹ ∀¹ ∀¹ ∀¹ (liftᵢ L “r u t e k. !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma u ∧
      !qqEQDef r t u” 🡒
    (Ξ ⇜ ![#3, #0] 🡘 liftᵢ L “r u t e k. ∃ a, !evalTermDef a e t ∧ !evalTermDef a e u”))) ⋏
  (∀¹ ∀¹ ∀¹ ∀¹ (liftᵢ L “r u t e k. !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma u ∧
      !qqLTDef r t u” 🡒
    (Ξ ⇜ ![#3, #0] 🡘
      liftᵢ L “r u t e k. ∃ a b, !evalTermDef a e t ∧ !evalTermDef b e u ∧ a < b”))) ⋏
  (∀¹ ∀¹ (liftᵢ L “r e k. !qqFalsumDef r” 🡒 ∼(Ξ ⇜ ![#1, #0]))) ⋏
  (∀¹ ∀¹ ∀¹ ∀¹ (liftᵢ L “r q p e k. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ !(isUFormulaᵢ ℒₒᵣ).sigma q ∧
      !qqAndDef r p q ∧ ∃ d, !(depthᵢGraph ℒₒᵣ) d r ∧ d ≤ k” 🡒
    (Ξ ⇜ ![#3, #0] 🡘 Ξ ⇜ ![#3, #2] ⋏ Ξ ⇜ ![#3, #1]))) ⋏
  (∀¹ ∀¹ ∀¹ ∀¹ (liftᵢ L “r q p e k. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ !(isUFormulaᵢ ℒₒᵣ).sigma q ∧
      !qqOrDef r p q ∧ ∃ d, !(depthᵢGraph ℒₒᵣ) d r ∧ d ≤ k” 🡒
    (Ξ ⇜ ![#3, #0] 🡘 Ξ ⇜ ![#3, #2] ⋎ Ξ ⇜ ![#3, #1]))) ⋏
  (∀¹ ∀¹ ∀¹ ∀¹ (liftᵢ L “r q p e k. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ !(isUFormulaᵢ ℒₒᵣ).sigma q ∧
      !qqImpDef r p q ∧ ∃ d, !(depthᵢGraph ℒₒᵣ) d r ∧ d ≤ k” 🡒
    (Ξ ⇜ ![#3, #0] 🡘 (Ξ ⇜ ![#3, #2] 🡒 Ξ ⇜ ![#3, #1])))) ⋏
  (∀¹ ∀¹ ∀¹ (liftᵢ L “r p e k. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ !qqAllDef r p ∧
      ∃ d, !(depthᵢGraph ℒₒᵣ) d r ∧ d ≤ k” 🡒
    (Ξ ⇜ ![#2, #0] 🡘
      ∀¹ ∀¹ (liftᵢ L “e' x r p e k. !consBoundDef e' x e” 🡒 Ξ ⇜ ![#0, #3])))) ⋏
  (∀¹ ∀¹ ∀¹ (liftᵢ L “r p e k. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ !qqExsDef r p ∧
      ∃ d, !(depthᵢGraph ℒₒᵣ) d r ∧ d ≤ k” 🡒
    (Ξ ⇜ ![#2, #0] 🡘
      ∃¹ ∃¹ (liftᵢ L “e' x r p e k. !consBoundDef e' x e” ⋏ Ξ ⇜ ![#0, #3]))))

/-- The block with code `b` is true under the assignment `e`, the immediate subformulas of an
implication or a quantified formula being evaluated by `Ξ`. -/
noncomputable def blockTruthᵢ : Semisentenceᵢ L 2 :=
  liftᵢ L “e b. ∃ t u v w, !(isUTerm ℒₒᵣ).sigma t ∧ !(isUTerm ℒₒᵣ).sigma u ∧
    !evalTermDef v e t ∧ !evalTermDef w e u ∧
    ((!qqEQDef b t u ∧ v = w) ∨ (!qqLTDef b t u ∧ v < w))” ⋎
  (∃¹ ∃¹ (liftᵢ L “q p e b. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ !(isUFormulaᵢ ℒₒᵣ).sigma q ∧
      !qqImpDef b p q” ⋏ (Ξ ⇜ ![#2, #1] 🡒 Ξ ⇜ ![#2, #0]))) ⋎
  (∃¹ (liftᵢ L “p e b. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ !qqAllDef b p” ⋏
      (∀¹ ∀¹ (liftᵢ L “e' x p e b. !consBoundDef e' x e” 🡒 Ξ ⇜ ![#0, #2])))) ⋎
  (∃¹ (liftᵢ L “p e b. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ !qqExsDef b p” ⋏
      (∃¹ ∃¹ (liftᵢ L “e' x p e b. !consBoundDef e' x e” ⋏ Ξ ⇜ ![#0, #2]))))

/-- The formula with code `p` follows by the rules for `⋏` and `⋎` from true blocks. This extends a
truth predicate `Ξ` for the formulas of depth at most `k` to those of depth at most `k + 1`. -/
noncomputable def truthStepᵢ : Semisentenceᵢ L 2 :=
  ∃¹ (liftᵢ L “c e p. !blockCoverᵢ c p” ⋏
    (∀¹ (liftᵢ L “b c e p. b ∈ c” 🡒 blockTruthᵢ Ξ ⇜ ![#2, #0])))

end

section

variable {j n m : ℕ} (Ξ : Semisentenceᵢ ℒₒᵣ m)
  (Ξ' : Semisentenceᵢ (Language.add ℒₒᵣ (Language.predicate j)) m)
  {Θ : Semisentenceᵢ (Language.add ℒₒᵣ (Language.predicate m)) 2}

@[simp, grind =]
lemma substPredicate_liftᵢ (φ : ArithmeticSemisentence n) :
    substPredicate (.id ℒₒᵣ) Ξ (liftᵢ (Language.add ℒₒᵣ (Language.predicate m)) φ) =
      liftᵢ ℒₒᵣ φ := by
  rw [liftᵢ, liftᵢ, Language.ORing.embedding_add, Language.ORing.embedding_oRing,
    substPredicate_lMap_add₁]

@[simp, grind =]
lemma substPredicate_add₁_liftᵢ (φ : ArithmeticSemisentence n) :
    substPredicate (Language.Hom.add₁ ℒₒᵣ (Language.predicate j)) Ξ'
      (liftᵢ (Language.add ℒₒᵣ (Language.predicate m)) φ) =
      liftᵢ (Language.add ℒₒᵣ (Language.predicate j)) φ := by
  rw [liftᵢ, liftᵢ, Language.ORing.embedding_add, Language.ORing.embedding_add,
    substPredicate_lMap_add₁]

private lemma substPredicate_subst_bvar {M : Language} (Φ : ℒₒᵣ →ᵥ M) (Ξ : Semisentenceᵢ M m)
    {i j : Fin n} :
    substPredicate Φ Ξ (Θ ⇜ ![#i, #j]) = substPredicate Φ Ξ Θ ⇜ ![#i, #j] := by
  rw [substRel_subst]
  congr 2
  funext i
  cases i using Fin.cases <;> simp

@[simp, grind =]
lemma substPredicate_truthClausesᵢ : substPredicate (.id ℒₒᵣ) Ξ (truthClausesᵢ Θ) =
    truthClausesᵢ (substPredicate (.id ℒₒᵣ) Ξ Θ) := by
  simp only [truthClausesᵢ, substRel_all, substRel_exs, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_neg, substPredicate_liftᵢ,
    substPredicate_subst_bvar]

@[simp, grind =]
lemma substPredicate_add₁_truthClausesᵢ :
    substPredicate (Language.Hom.add₁ ℒₒᵣ (Language.predicate j)) Ξ' (truthClausesᵢ Θ) =
      truthClausesᵢ (substPredicate (Language.Hom.add₁ ℒₒᵣ (Language.predicate j)) Ξ' Θ) := by
  simp only [truthClausesᵢ, substRel_all, substRel_exs, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_neg,
    substPredicate_add₁_liftᵢ, substPredicate_subst_bvar]

private lemma substPredicate_blockTruthᵢ : substPredicate (.id ℒₒᵣ) Ξ (blockTruthᵢ Θ) =
    blockTruthᵢ (substPredicate (.id ℒₒᵣ) Ξ Θ) := by
  simp only [blockTruthᵢ, substRel_all, substRel_exs, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_imply, substPredicate_liftᵢ,
    substPredicate_subst_bvar]

@[simp, grind =]
lemma substPredicate_truthStepᵢ : substPredicate (.id ℒₒᵣ) Ξ (truthStepᵢ Θ) =
    truthStepᵢ (substPredicate (.id ℒₒᵣ) Ξ Θ) := by
  simp only [truthStepᵢ, substRel_all, substRel_exs, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_imply, substPredicate_liftᵢ, substPredicate_subst_bvar,
    substPredicate_blockTruthᵢ]

end

/-! ## Forcing -/

section

universe u

variable {L : Language} [L.ORing] {K : Kripke.Structure.{0, u} L} (P : PeanoExtension K)
  {x : K.World} {n : ℕ} {bv : Fin n → K.Carrier} {Ξ : Semisentenceᵢ L 2}

/-- The clauses of `truthClausesᵢ`, read at the worlds of a Kripke model. -/
@[mk_iff]
structure IsTruthAt (Ξ : Semisentenceᵢ L 2) (x : K.World) (k : K.Carrier) : Prop where
  eq : ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ t ∈ K.Domain y, ∀ u ∈ K.Domain y, ∀ r ∈ K.Domain y,
    IsUTerm ℒₒᵣ (P.toModel y t) ∧ IsUTerm ℒₒᵣ (P.toModel y u) ∧
      P.toModel y r = (P.toModel y t) ^= (P.toModel y u) →
    (y ⊩[![e, r]|Empty.elim] Ξ ↔
      evalTerm (P.toModel y e) (P.toModel y t) = evalTerm (P.toModel y e) (P.toModel y u))
  lt : ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ t ∈ K.Domain y, ∀ u ∈ K.Domain y, ∀ r ∈ K.Domain y,
    IsUTerm ℒₒᵣ (P.toModel y t) ∧ IsUTerm ℒₒᵣ (P.toModel y u) ∧
      P.toModel y r = (P.toModel y t) ^< (P.toModel y u) →
    (y ⊩[![e, r]|Empty.elim] Ξ ↔
      evalTerm (P.toModel y e) (P.toModel y t) < evalTerm (P.toModel y e) (P.toModel y u))
  falsum : ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ r ∈ K.Domain y, P.toModel y r = ^⊥ →
    y ⊮[![e, r]|Empty.elim] Ξ
  and : ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ p ∈ K.Domain y, ∀ q ∈ K.Domain y, ∀ r ∈ K.Domain y,
    IsUFormulaᵢ ℒₒᵣ (P.toModel y p) ∧ IsUFormulaᵢ ℒₒᵣ (P.toModel y q) ∧
      P.toModel y r = P.toModel y p ^⋏ P.toModel y q ∧
      depthᵢ ℒₒᵣ (P.toModel y r) ≤ P.toModel y k →
    (y ⊩[![e, r]|Empty.elim] Ξ ↔ y ⊩[![e, p]|Empty.elim] Ξ ∧ y ⊩[![e, q]|Empty.elim] Ξ)
  or : ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ p ∈ K.Domain y, ∀ q ∈ K.Domain y, ∀ r ∈ K.Domain y,
    IsUFormulaᵢ ℒₒᵣ (P.toModel y p) ∧ IsUFormulaᵢ ℒₒᵣ (P.toModel y q) ∧
      P.toModel y r = P.toModel y p ^⋎ P.toModel y q ∧
      depthᵢ ℒₒᵣ (P.toModel y r) ≤ P.toModel y k →
    (y ⊩[![e, r]|Empty.elim] Ξ ↔ y ⊩[![e, p]|Empty.elim] Ξ ∨ y ⊩[![e, q]|Empty.elim] Ξ)
  imp : ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ p ∈ K.Domain y, ∀ q ∈ K.Domain y, ∀ r ∈ K.Domain y,
    IsUFormulaᵢ ℒₒᵣ (P.toModel y p) ∧ IsUFormulaᵢ ℒₒᵣ (P.toModel y q) ∧
      P.toModel y r = P.toModel y p ^🡒 P.toModel y q ∧
      depthᵢ ℒₒᵣ (P.toModel y r) ≤ P.toModel y k →
    (y ⊩[![e, r]|Empty.elim] Ξ ↔
      ∀ z, y ≼ z → z ⊩[![e, p]|Empty.elim] Ξ → z ⊩[![e, q]|Empty.elim] Ξ)
  all : ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ p ∈ K.Domain y, ∀ r ∈ K.Domain y,
    IsUFormulaᵢ ℒₒᵣ (P.toModel y p) ∧ P.toModel y r = ^∀ (P.toModel y p) ∧
      depthᵢ ℒₒᵣ (P.toModel y r) ≤ P.toModel y k →
    (y ⊩[![e, r]|Empty.elim] Ξ ↔
      ∀ z, y ≼ z → ∀ a ∈ K.Domain z, ∀ e' ∈ K.Domain z,
        P.toModel z e' = consBound (P.toModel z a) (P.toModel z e) → z ⊩[![e', p]|Empty.elim] Ξ)
  exs : ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ p ∈ K.Domain y, ∀ r ∈ K.Domain y,
    IsUFormulaᵢ ℒₒᵣ (P.toModel y p) ∧ P.toModel y r = ^∃ (P.toModel y p) ∧
      depthᵢ ℒₒᵣ (P.toModel y r) ≤ P.toModel y k →
    (y ⊩[![e, r]|Empty.elim] Ξ ↔
      ∃ a ∈ K.Domain y, ∃ e' ∈ K.Domain y,
        P.toModel y e' = consBound (P.toModel y a) (P.toModel y e) ∧ y ⊩[![e', p]|Empty.elim] Ξ)

lemma forces_truthClausesᵢ_iff {k : K.Carrier} (hk : k ∈ K.Domain x) :
    x ⊩[![k]|Empty.elim] (truthClausesᵢ Ξ) ↔ IsTruthAt P Ξ x k := by
  have hk : ∀ i, ![k] i ∈ K.Domain x := by simpa using hk
  rw [isTruthAt_iff, truthClausesᵢ]
  simp only [Forces.and]
  apply and_congr
  · exact forces_all_iff hk fun y _ e h ↦ forces_all_iff h fun y _ t h ↦
      forces_all_iff h fun y _ u h ↦ forces_all_iff h fun y _ r h ↦
        forces_lift_imp_iff P h (by simp) (by intro z; simp) fun y hy ↦
          Forces.iff.trans <| forall₂_congr fun z hz ↦ iff_congr forces_subst_iff <|
            forces_lift_iff P (by simp) (fun i ↦ K.domain_monotone (K.rel_trans hy hz) (h i))
              (by simp)
  apply and_congr
  · exact forces_all_iff hk fun y _ e h ↦ forces_all_iff h fun y _ t h ↦
      forces_all_iff h fun y _ u h ↦ forces_all_iff h fun y _ r h ↦
        forces_lift_imp_iff P h (by simp) (by intro z; simp) fun y hy ↦
          Forces.iff.trans <| forall₂_congr fun z hz ↦ iff_congr forces_subst_iff <|
            forces_lift_iff P (by simp) (fun i ↦ K.domain_monotone (K.rel_trans hy hz) (h i))
              (by simp)
  apply and_congr
  · exact forces_all_iff hk fun y _ e h ↦ forces_all_iff h fun y _ r h ↦
      forces_lift_imp_iff P h (by simp) (by intro z; simp) fun y hy ↦
        Forces.not.trans <| forall₂_congr fun z hz ↦ not_congr forces_subst_iff
  apply and_congr
  · exact forces_all_iff hk fun y _ e h ↦ forces_all_iff h fun y _ p h ↦
      forces_all_iff h fun y _ q h ↦ forces_all_iff h fun y _ r h ↦
        forces_lift_imp_iff P h (by simp) (by intro z; simp) fun y hy ↦
          Forces.iff.trans <| forall₂_congr fun z hz ↦ iff_congr forces_subst_iff <|
            Forces.and.trans <| and_congr forces_subst_iff forces_subst_iff
  apply and_congr
  · exact forces_all_iff hk fun y _ e h ↦ forces_all_iff h fun y _ p h ↦
      forces_all_iff h fun y _ q h ↦ forces_all_iff h fun y _ r h ↦
        forces_lift_imp_iff P h (by simp) (by intro z; simp) fun y hy ↦
          Forces.iff.trans <| forall₂_congr fun z hz ↦ iff_congr forces_subst_iff <|
            Forces.or.trans <| or_congr forces_subst_iff forces_subst_iff
  apply and_congr
  · exact forces_all_iff hk fun y _ e h ↦ forces_all_iff h fun y _ p h ↦
      forces_all_iff h fun y _ q h ↦ forces_all_iff h fun y _ r h ↦
        forces_lift_imp_iff P h (by simp) (by intro z; simp) fun y hy ↦
          Forces.iff.trans <| forall₂_congr fun z hz ↦ iff_congr forces_subst_iff <|
            Forces.imply.trans <| forall₂_congr fun w _ ↦
              imp_congr forces_subst_iff forces_subst_iff
  apply and_congr
  · exact forces_all_iff hk fun y _ e h ↦ forces_all_iff h fun y _ p h ↦
      forces_all_iff h fun y _ r h ↦
        forces_lift_imp_iff P h (by simp) (by intro z; simp) fun y hy ↦
          Forces.iff.trans <| forall₂_congr fun z hz ↦ iff_congr forces_subst_iff <|
            forces_all_iff (fun i ↦ K.domain_monotone (K.rel_trans hy hz) (h i)) fun w _ a h ↦
              forces_all_iff h fun w _ e' h ↦
                forces_lift_imp_iff P h (by simp) (by intro z; simp) fun v hv ↦
                  (forces_iff_forall fun i ↦ K.domain_monotone hv (h i)).trans <|
                    forall₂_congr fun u _ ↦ forces_subst_iff
  · exact forces_all_iff hk fun y _ e h ↦ forces_all_iff h fun y _ p h ↦
      forces_all_iff h fun y _ r h ↦
        forces_lift_imp_iff P h (by simp) (by intro z; simp) fun y hy ↦
          Forces.iff.trans <| forall₂_congr fun z hz ↦ iff_congr forces_subst_iff <|
            Forces.ex.trans <| exists_congr fun a ↦ and_congr_right fun ha ↦
              Forces.ex.trans <| exists_congr fun e' ↦ and_congr_right fun he' ↦
                Forces.and.trans <| and_congr
                (forces_lift_iff P (by simp) (Fin.cases he' <| Fin.cases ha fun i ↦
                  K.domain_monotone (K.rel_trans hy hz) (h i)) (by simp)) forces_subst_iff

variable {P} in
lemma IsTruthAt.mono {k : K.Carrier} (hk : k ∈ K.Domain x) (h : IsTruthAt P Ξ x k) {y : K.World}
    (hxy : x ≼ y) : IsTruthAt P Ξ y k :=
  (forces_truthClausesᵢ_iff P (K.domain_monotone hxy hk)).mp <|
    ((forces_truthClausesᵢ_iff P hk).mpr h).monotone (by simpa using hk) (fun i ↦ i.elim) hxy

lemma forces_blockTruthᵢ_iff {e b : K.Carrier} (he : e ∈ K.Domain x)
    (hb : b ∈ K.Domain x) : x ⊩[![e, b]|Empty.elim] (blockTruthᵢ Ξ) ↔
      (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧
        ((P.toModel x b = t ^= u ∧
            evalTerm (P.toModel x e) t = evalTerm (P.toModel x e) u) ∨
          (P.toModel x b = t ^< u ∧
            evalTerm (P.toModel x e) t < evalTerm (P.toModel x e) u))) ∨
      (∃ p ∈ K.Domain x, ∃ q ∈ K.Domain x,
        (IsUFormulaᵢ ℒₒᵣ (P.toModel x p) ∧ IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧
          P.toModel x b = P.toModel x p ^🡒 P.toModel x q) ∧
        ∀ y, x ≼ y → y ⊩[![e, p]|Empty.elim] Ξ → y ⊩[![e, q]|Empty.elim] Ξ) ∨
      (∃ p ∈ K.Domain x,
        (IsUFormulaᵢ ℒₒᵣ (P.toModel x p) ∧ P.toModel x b = ^∀ (P.toModel x p)) ∧
        ∀ y, x ≼ y → ∀ a ∈ K.Domain y, ∀ e' ∈ K.Domain y,
          P.toModel y e' = consBound (P.toModel y a) (P.toModel y e) →
            y ⊩[![e', p]|Empty.elim] Ξ) ∨
      ∃ p ∈ K.Domain x,
        (IsUFormulaᵢ ℒₒᵣ (P.toModel x p) ∧ P.toModel x b = ^∃ (P.toModel x p)) ∧
        ∃ a ∈ K.Domain x, ∃ e' ∈ K.Domain x,
          P.toModel x e' = consBound (P.toModel x a) (P.toModel x e) ∧
            x ⊩[![e', p]|Empty.elim] Ξ := by
  have h : ∀ i, ![e, b] i ∈ K.Domain x := Fin.forall_fin_two.mpr ⟨he, hb⟩
  rw [blockTruthᵢ]
  simp only [Forces.or]
  apply or_congr
  · exact forces_lift_iff P (by simp) h (by simp)
  apply or_congr
  · exact Forces.ex.trans <| exists_congr fun p ↦ and_congr_right fun hp ↦
      Forces.ex.trans <| exists_congr fun q ↦ and_congr_right fun hq ↦
        Forces.and.trans <| and_congr
          (forces_lift_iff P (by simp) (Fin.cases hq <| Fin.cases hp h) (by simp)) <|
            Forces.imply.trans <| forall₂_congr fun y _ ↦
              imp_congr forces_subst_iff forces_subst_iff
  apply or_congr
  · exact Forces.ex.trans <| exists_congr fun p ↦ and_congr_right fun hp ↦
      Forces.and.trans <| and_congr
      (forces_lift_iff P (by simp) (Fin.cases hp h) (by simp)) <|
        forces_all_iff (Fin.cases hp h) fun w _ a h ↦ forces_all_iff h fun w _ e' h ↦
          forces_lift_imp_iff P h (by simp) (by intro z; simp) fun v hv ↦
            (forces_iff_forall fun i ↦ K.domain_monotone hv (h i)).trans <|
              forall₂_congr fun u _ ↦ forces_subst_iff
  · exact Forces.ex.trans <| exists_congr fun p ↦ and_congr_right fun hp ↦
      Forces.and.trans <| and_congr
      (forces_lift_iff P (by simp) (Fin.cases hp h) (by simp)) <|
        Forces.ex.trans <| exists_congr fun a ↦ and_congr_right fun ha ↦
          Forces.ex.trans <| exists_congr fun e' ↦ and_congr_right fun he' ↦
            Forces.and.trans <| and_congr
            (forces_lift_iff P (by simp) (Fin.cases he' <| Fin.cases ha <| Fin.cases hp h)
              (by simp)) forces_subst_iff

lemma forces_truthStepᵢ_iff {e p : K.Carrier} (he : e ∈ K.Domain x)
    (hp : p ∈ K.Domain x) : x ⊩[![e, p]|Empty.elim] (truthStepᵢ Ξ) ↔
      ∃ c ∈ K.Domain x, BlockCoverᵢ (P.toModel x c) (P.toModel x p) ∧
        ∀ y, x ≼ y → ∀ b ∈ K.Domain y, P.toModel y b ∈ P.toModel y c →
          y ⊩[![e, b]|Empty.elim] (blockTruthᵢ Ξ) := by
  have h : ∀ i, ![e, p] i ∈ K.Domain x := Fin.forall_fin_two.mpr ⟨he, hp⟩
  rw [truthStepᵢ]
  exact Forces.ex.trans <| exists_congr fun c ↦ and_congr_right fun hc ↦
    Forces.and.trans <| and_congr
    (forces_lift_iff P (by simp) (Fin.cases hc h) (by simp)) <|
      forces_all_iff (Fin.cases hc h) fun y _ b h ↦
        forces_lift_imp_iff P h (by simp) (by intro z; simp) fun z hz ↦
          (forces_iff_forall fun i ↦ K.domain_monotone hz (h i)).trans <|
            forall₂_congr fun u _ ↦ forces_subst_iff

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
