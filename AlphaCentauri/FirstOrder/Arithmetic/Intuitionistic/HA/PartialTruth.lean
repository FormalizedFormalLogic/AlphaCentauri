module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.PartialTruth.Substitution
public import AlphaCentauri.FirstOrder.Kripke.Completeness

/-!
# Partial truth predicates in `𝗛𝗔`

`partialTrueᵢ k` is a truth predicate for the intuitionistic formulas of depth at most `k`. The step
from `k` to `k + 1` is a theorem of `𝗛𝗔ˣ[2]` about the predicate symbol, with `k` a variable.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.KripkeStructure

open Bootstrapping Bootstrapping.Arithmetic Kripke.Structure Language PeanoExtension Semiformulaᵢ

/-! ## Definitions -/

section

variable {L : Language} [L.ORing] {n : ℕ}

/-- `Ξ(⟨v⟩, ⌜A⌝)`, for the tuple `v` of the free variables of `A`. -/
noncomputable def truthOfᵢ (Ξ : Semisentenceᵢ L 2) (A : Semisentenceᵢ ℒₒᵣ n) : Semisentenceᵢ L n :=
  ∀¹ (liftᵢ L (assignmentOfDef n) 🡒
    Ξ ⇜ ![#0, (⌜A⌝ : ClosedSemiterm ℒₒᵣ (n + 1)).lMap (ORing.embedding L)])

@[simp, grind =]
lemma substPredicate_truthOfᵢ {k : ℕ} (Ξ : Semisentenceᵢ ℒₒᵣ k)
    (Θ : Semisentenceᵢ (Language.add ℒₒᵣ (predicate k)) 2) (A : Semisentenceᵢ ℒₒᵣ n) :
    substPredicate (.id ℒₒᵣ) Ξ (truthOfᵢ Θ A) =
      truthOfᵢ (substPredicate (.id ℒₒᵣ) Ξ Θ) A := by
  rw [truthOfᵢ, truthOfᵢ, substRel_all, LogicalConnective.HomClass.map_imply,
    substPredicate_liftᵢ, substRel_subst]
  congr 4
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    obtain rfl := Fin.fin_one_eq_zero i
    change Semiterm.mapFunc _ (Semiterm.lMap _ _) = Semiterm.lMap _ _
    rw [ORing.embedding_add, ORing.embedding_oRing, mapFunc_ofPredicate_lMap_add₁,
      Semiterm.mapFunc_eq_lMap]

/-- The truth predicate for the intuitionistic formulas of depth at most `k`. -/
noncomputable def partialTrueᵢ : ℕ → Semisentenceᵢ ℒₒᵣ 2
  | 0 => truthStepᵢ ⊥
  | k + 1 => truthStepᵢ (partialTrueᵢ k)

end

namespace HeytingArithmetic

/-- The binary predicate symbol of `𝗛𝗔ˣ[2]`. -/
local notation "𝗫" => predicateAtom ℒₒᵣ 2

local notation "ℒₒᵣˣ[" k "]" => Language.add ℒₒᵣ (Language.predicate k)

/-! ## Forcing in the models of `𝗛𝗔ˣ[k]` -/

/-- A sentence is a theorem of `𝗛𝗔ˣ[k]` if it is true in the Kripke models whose worlds extend to
models of `𝗣𝗔`. -/
lemma provable_predicate_of_peanoExtension {k : ℕ} {σ : Sentenceᵢ ℒₒᵣˣ[k]}
    (h : ∀ (K : Kripke.Structure.{0, 0} ℒₒᵣˣ[k]) (_ : PeanoExtension K),
      K.lMap (ORing.embedding ℒₒᵣˣ[k]) ⊧* 𝗛𝗔 → K ⊧* 𝗘𝗤ᵢ ℒₒᵣˣ[k] →
      K ⊧* InductionSchemeᵢ ℒₒᵣˣ[k] (fun _ ↦ True) → K ⊧ σ) : 𝗛𝗔ˣ[k] ⊢ σ := by
  apply Theoryᵢ.complete.{0}
  intro K hK
  have hHA : K.lMap (ORing.embedding ℒₒᵣˣ[k]) ⊧* 𝗛𝗔 := by
    apply Semantics.modelsSet_iff.mpr
    intro τ hτ
    rw [← models_lMap, ORing.embedding_add]
    exact K.sound_theory (provable_lMap_add₁_iff.mpr <| Entailment.by_axm hτ) hK
  obtain ⟨P⟩ := PeanoExtension.exists_of_models hHA
  exact h K P hHA (hK.of_subset <| Set.subset_union_right.trans Set.subset_union_left)
    (hK.of_subset Set.subset_union_right)

section

variable {L : Language} [L.ORing] {K : Kripke.Structure.{0, 0} L} (P : PeanoExtension K)
  {x : K.World} {Ξ : Semisentenceᵢ L 2} {n : ℕ}

private lemma forces_truthClausesᵢ_subst {bv : Fin n → K.Carrier} (hbv : ∀ i, bv i ∈ K.Domain x)
    (t : ClosedSemiterm L n) : x ⊩[bv|Empty.elim] ((truthClausesᵢ Ξ)/[t]) ↔
      IsTruthAt P Ξ x (K.val x bv Empty.elim t) :=
  (Forces.subst₁ <| stable_of_mem hbv (fun i ↦ i.elim) t).trans <|
    forces_truthClausesᵢ_iff P <| val_mem hbv (fun i ↦ i.elim) t

include P in
lemma forces_all_truthClausesᵢ_imply {φ : Semisentenceᵢ L 1}
    (h : ∀ y k, k ∈ K.Domain y → IsTruthAt P Ξ y k → y ⊩[![k]|Empty.elim] φ) :
    x ⊩ ∀¹ (truthClausesᵢ Ξ 🡒 φ) := by
  apply Forces.all.mpr
  intro y _ k hk
  apply Forces.imply.mpr
  intro z hz h'
  have hk := K.domain_monotone hz hk
  exact h z k hk <| (forces_truthClausesᵢ_iff P hk).mp h'

private lemma forces_truthOfᵢ_iff {k : K.Carrier} (hk : k ∈ K.Domain x) (h : IsTruthAt P Ξ x k)
    {A : Semisentenceᵢ ℒₒᵣ n} {v : Fin n → K.Carrier} (hv : ∀ i, v i ∈ K.Domain x)
    (hd : ∀ y, x ≼ y → depthᵢ ℒₒᵣ (⌜A⌝ : P.Model y) ≤ P.toModel y k) :
    x ⊩[v|Empty.elim] (truthOfᵢ Ξ A) ↔ x ⊩[v|Empty.elim] (A.lMap (ORing.embedding L)) := by
  let t : ClosedSemiterm L (n + 1) := (⌜A⌝ : ClosedSemiterm ℒₒᵣ (n + 1)).lMap (ORing.embedding L)
  have hA (y) (hy : x ≼ y) (e) (he : e ∈ K.Domain y)
      (he' : P.toModel y e = assignmentOf (P.toModel y ∘ v)) :
      y ⊩[e :> v|Empty.elim] (Ξ ⇜ ![#0, t]) ↔
        y ⊩[v|Empty.elim] (A.lMap (ORing.embedding L)) := by
    have hv := fun i ↦ K.domain_monotone hy (hv i)
    have hev : ∀ i, (e :> v) i ∈ K.Domain y := Fin.cases he hv
    have hp : P.toModel y (K.val y (e :> v) Empty.elim t) = ⌜A⌝ :=
      (P.toModel_val hev _).trans (by simp)
    rw [← h.forces_quote_iff hk A hy hv he (val_mem hev (fun i ↦ i.elim) _) he' hp
      (by simpa [hp] using hd y hy)]
    apply (Forces.rew (Fin.forall_fin_two.mpr ⟨by simp, by
      simpa using stable_of_mem hev (fun i ↦ i.elim) _⟩) fun i ↦ i.elim).trans
    apply iff_of_eq
    congr 1
    funext i
    cases i using Fin.cases <;> simp [val]
  have hx : x ⊩[v|Empty.elim] (truthOfᵢ Ξ A) ↔ ∀ y, x ≼ y → ∀ e ∈ K.Domain y,
      P.toModel y e = assignmentOf (P.toModel y ∘ v) → y ⊩[e :> v|Empty.elim] (Ξ ⇜ ![#0, t]) :=
    forces_all_iff hv fun y _ e hev ↦ forces_lift_imp_iff P hev (by simp)
      (by intro z; simp [Function.comp_def]) fun _ hz ↦
        forces_iff_forall fun i ↦ K.domain_monotone hz (hev i)
  rw [hx]
  constructor
  · intro h'
    obtain ⟨e, he, he'⟩ := P.exists_models (φ := (assignmentOfDef n).val) (by simp) hv
      ⟨assignmentOf (P.toModel x ∘ v), by simp [Function.comp_def]⟩
    have he' : P.toModel x e = assignmentOf (P.toModel x ∘ v) := by
      simpa [Matrix.comp_vecCons'', Function.comp_def] using he'
    exact (hA x (K.rel_refl x) e he he').mp <| h' x (K.rel_refl x) e he he'
  · intro h' y hy e he he'
    exact (hA y hy e he he').mpr <| h'.monotone hv (fun i ↦ i.elim) hy

end

/-! ## The theorems of `𝗛𝗔ˣ[2]` -/

/-- `truthStepᵢ X` satisfies the clauses of truth at the formulas of depth `0`. -/
theorem provable_truthClausesᵢ_zero : 𝗛𝗔ˣ[2] ⊢ (truthClausesᵢ (truthStepᵢ 𝗫))/[‘0’] := by
  apply provable_predicate_of_peanoExtension
  intro K P _ hEq hInd x
  have h : ∀ i, (![] : Fin 0 → K.Carrier) i ∈ K.Domain x := fun i ↦ i.elim0
  apply (forces_truthClausesᵢ_subst P h _).mpr
  exact isTruthAt_truthStepᵢ_zero hEq (val_mem h (fun i ↦ i.elim) _) <|
    P.toModel_val_zero h (fun i ↦ i.elim) (K.rel_refl x)

/-- If `X` satisfies the clauses of truth at the formulas of depth at most `k`, then `truthStepᵢ X`
satisfies them at the formulas of depth at most `k + 1`. -/
theorem provable_truthClausesᵢ_succ :
    𝗛𝗔ˣ[2] ⊢ ∀¹ (truthClausesᵢ 𝗫 🡒 (truthClausesᵢ (truthStepᵢ 𝗫))/[‘#0 + 1’]) := by
  apply provable_predicate_of_peanoExtension
  intro K P _ hEq hInd x
  apply forces_all_truthClausesᵢ_imply P
  intro y k hk h
  have hk : ∀ i, ![k] i ∈ K.Domain y := by simpa using hk
  apply (forces_truthClausesᵢ_subst P hk _).mpr
  apply h.truthStepᵢ_succ hEq hInd (hk 0) (val_mem hk (fun i ↦ i.elim) _)
  exact P.toModel_val_add_one hk (fun i ↦ i.elim) (K.rel_refl y) #0

/-- A predicate satisfying the clauses of truth respects substitution. -/
theorem provable_truthClausesᵢ_subst : 𝗛𝗔ˣ[2] ⊢ ∀¹ (truthClausesᵢ 𝗫 🡒 ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ (
    liftᵢ ℒₒᵣˣ[2] “e' q t p e k. !(isSemiformulaᵢ ℒₒᵣ).sigma 1 p ∧ !(isUTerm ℒₒᵣ).sigma t ∧
      !(substs1ᵢGraph ℒₒᵣ) q t p ∧ (∃ a, !evalTermDef a e t ∧ !consBoundDef e' a e) ∧
        ∃ d, !(depthᵢGraph ℒₒᵣ) d p ∧ d ≤ k” 🡒
      (𝗫 ⇜ ![#4, #1] 🡘 𝗫 ⇜ ![#0, #3]))) := by
  apply provable_predicate_of_peanoExtension
  intro K P _ hEq hInd x
  apply forces_all_truthClausesᵢ_imply P
  intro y k hk h
  have hk : ∀ i, ![k] i ∈ K.Domain y := by simpa using hk
  suffices ∀ z, y ≼ z → ∀ e ∈ K.Domain z, ∀ p ∈ K.Domain z, ∀ t ∈ K.Domain z, ∀ q ∈ K.Domain z,
      ∀ e' ∈ K.Domain z,
        IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel z p) ∧ IsUTerm ℒₒᵣ (P.toModel z t) ∧
          P.toModel z q = substs1ᵢ ℒₒᵣ (P.toModel z t) (P.toModel z p) ∧
          P.toModel z e' =
            consBound (evalTerm (P.toModel z e) (P.toModel z t)) (P.toModel z e) ∧
          depthᵢ ℒₒᵣ (P.toModel z p) ≤ P.toModel z k →
        (z ⊩[![e, q]|Empty.elim] 𝗫 ↔ z ⊩[![e', p]|Empty.elim] 𝗫) from
    (forces_all_iff hk fun y _ e h ↦ forces_all_iff h fun y _ p h ↦ forces_all_iff h
    fun y _ t h ↦ forces_all_iff h fun y _ q h ↦ forces_all_iff h fun y _ e' h ↦
      forces_lift_imp_iff P h (by simp) (by intro z; simp) fun y hy ↦ Forces.iff.trans <|
        forall₂_congr fun z hz ↦ iff_congr forces_subst_iff forces_subst_iff).mpr this
  intro y hy e he p hp t _ q hq e' he' ⟨hp', ht', hq', hee', hd⟩
  exact h.forces_substs1ᵢ_iff hInd (hk 0) hy he hp hq he' hp' ht' hq' hee' hd

/-- A predicate satisfying the clauses of truth respects the shift of the free variables. -/
theorem provable_truthClausesᵢ_shift : 𝗛𝗔ˣ[2] ⊢ ∀¹ (truthClausesᵢ 𝗫 🡒 ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ (
    liftᵢ ℒₒᵣˣ[2] “e' q a p e k. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ !(shiftᵢGraph ℒₒᵣ) q p ∧
      !consFreeDef e' a e ∧ ∃ d, !(depthᵢGraph ℒₒᵣ) d p ∧ d ≤ k” 🡒
      (𝗫 ⇜ ![#0, #1] 🡘 𝗫 ⇜ ![#4, #3]))) := by
  apply provable_predicate_of_peanoExtension
  intro K P _ hEq hInd x
  apply forces_all_truthClausesᵢ_imply P
  intro y k hk h
  have hk : ∀ i, ![k] i ∈ K.Domain y := by simpa using hk
  suffices ∀ z, y ≼ z → ∀ e ∈ K.Domain z, ∀ p ∈ K.Domain z, ∀ a ∈ K.Domain z, ∀ q ∈ K.Domain z,
      ∀ e' ∈ K.Domain z,
        IsUFormulaᵢ ℒₒᵣ (P.toModel z p) ∧ P.toModel z q = shiftᵢ ℒₒᵣ (P.toModel z p) ∧
          P.toModel z e' = consFree (P.toModel z a) (P.toModel z e) ∧
          depthᵢ ℒₒᵣ (P.toModel z p) ≤ P.toModel z k →
        (z ⊩[![e', q]|Empty.elim] 𝗫 ↔ z ⊩[![e, p]|Empty.elim] 𝗫) from
    (forces_all_iff hk fun y _ e h ↦ forces_all_iff h fun y _ p h ↦ forces_all_iff h
    fun y _ a h ↦ forces_all_iff h fun y _ q h ↦ forces_all_iff h fun y _ e' h ↦
      forces_lift_imp_iff P h (by simp) (by intro z; simp) fun y hy ↦ Forces.iff.trans <|
        forall₂_congr fun z hz ↦ iff_congr forces_subst_iff forces_subst_iff).mpr this
  intro y hy e he p hp a _ q hq e' he' ⟨hp', hq', hee', hd⟩
  exact (h.forces_shiftᵢ_iff hInd (hk 0) hy he hp he' hq ⟨hp', hq', by simp [hee'], by simp [hee']⟩
    hd).symm

/-- A predicate satisfying the clauses of truth at the formulas of depth at most `k` satisfies the
equivalence `X(⟨v⟩, ⌜A⌝) 🡘 A(v)` for every formula `A` of depth at most `k`, where `k` is the last
variable of the sentence below. -/
theorem provable_truthClausesᵢ_quote {n : ℕ} (A : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔ˣ[2] ⊢ ∀¹* ((truthClausesᵢ 𝗫)/[#(Fin.last n)] 🡒
      (liftᵢ ℒₒᵣˣ[2] “k. ∃ d, !(depthᵢGraph ℒₒᵣ) d ⌜A⌝ ∧ d ≤ k”)/[#(Fin.last n)] 🡒
        (truthOfᵢ 𝗫 A 🡘 A.lMap (ORing.embedding ℒₒᵣˣ[2])) ⇜ fun i ↦ #(Fin.castSucc i)) := by
  apply provable_predicate_of_peanoExtension
  intro K P _ hEq hInd x
  apply Forces.allClosure
  intro y _ v hv
  have hlast (z) (hz : y ≼ z) := stable_of_mem (x := z) (bv := v) (fv := Empty.elim)
    (fun i ↦ K.domain_monotone hz (hv i)) (fun i ↦ i.elim) #(Fin.last n)
  apply Forces.imply.mpr
  intro z hz h
  have hv := fun i ↦ K.domain_monotone hz (hv i)
  have h : IsTruthAt P 𝗫 z (v (Fin.last n)) := (forces_truthClausesᵢ_subst P hv _).mp h
  apply Forces.imply.mpr
  intro w hw hd
  have hd (u) (hu : w ≼ u) : depthᵢ ℒₒᵣ (⌜A⌝ : P.Model u) ≤ P.toModel u (v (Fin.last n)) := by
    have hwv := fun i ↦ K.domain_monotone hw (hv i)
    have hd := (Forces.subst₁ (hlast u (K.rel_trans hz (K.rel_trans hw hu)))).mp <|
      hd.monotone hwv (fun i ↦ i.elim) hu
    simpa using (P.forces_iff (v := ![v (Fin.last n)]) (by simp)
      (by simpa using K.domain_monotone hu (hwv _))).mp hd
  apply (Forces.rew (fun i ↦ by simp) fun i ↦ i.elim).mpr
  apply Forces.iff.mpr
  intro u hu
  have hzu := K.rel_trans hw hu
  exact forces_truthOfᵢ_iff P (K.domain_monotone hzu (hv _)) (h.mono (hv _) hzu)
    (fun i ↦ K.domain_monotone hzu (hv (Fin.castSucc i))) fun t ht ↦ hd t (K.rel_trans hu ht)

/-! ## The truth predicates of `𝗛𝗔` -/

section

variable {k : ℕ} {Ξ : Semisentenceᵢ ℒₒᵣ k} {ξ : Type*} {n : ℕ}

private lemma mapFunc_ofPredicate_zero :
    Semiterm.mapFunc (RelSubst.ofPredicate (.id ℒₒᵣ) Ξ).func
      (‘0’ : Semiterm ℒₒᵣˣ[k] ξ n) = ‘0’ := by
  have h : (RelSubst.ofPredicate (.id ℒₒᵣ) Ξ).func (Language.Zero.zero : ℒₒᵣˣ[k].Func 0) =
      Language.Zero.zero := rfl
  simp [h, Semiterm.Operator.operator, Semiterm.Operator.numeral_zero,
    Semiterm.Operator.Zero.term_eq, Rew.func, Matrix.empty_eq]

private lemma mapFunc_ofPredicate_add_one :
    Semiterm.mapFunc (RelSubst.ofPredicate (.id ℒₒᵣ) Ξ).func
      (‘#0 + 1’ : Semiterm ℒₒᵣˣ[k] ξ (n + 1)) = ‘#0 + 1’ := by
  have h₁ : (RelSubst.ofPredicate (.id ℒₒᵣ) Ξ).func (Language.One.one : ℒₒᵣˣ[k].Func 0) =
      Language.One.one := rfl
  have h₂ : (RelSubst.ofPredicate (.id ℒₒᵣ) Ξ).func (Language.Add.add : ℒₒᵣˣ[k].Func 2) =
      Language.Add.add := rfl
  simp [h₁, h₂, Semiterm.Operator.operator, Semiterm.Operator.numeral_one,
    Semiterm.Operator.One.term_eq, Semiterm.Operator.Add.term_eq, Rew.func,
    Matrix.fun_eq_vec_two, Matrix.empty_eq]

variable {K : Kripke.Structure.{0, 0} ℒₒᵣ}

lemma models_lMap_embedding (hK : K ⊧* 𝗛𝗔) : K.lMap (ORing.embedding ℒₒᵣ) ⊧* 𝗛𝗔 := by
  apply Semantics.modelsSet_iff.mpr
  intro τ hτ
  rw [← models_lMap, ORing.embedding_oRing, lMap_id]
  exact hK.models_set hτ

lemma exists_peanoExtension (hK : K ⊧* 𝗛𝗔) : Nonempty (PeanoExtension K) :=
  PeanoExtension.exists_of_models <| models_lMap_embedding hK

lemma models_eqᵢ (hK : K ⊧* 𝗛𝗔) : K ⊧* 𝗘𝗤ᵢ ℒₒᵣ :=
  hK.of_subset fun σ h ↦ Set.mem_union_left _ <| IsIntuitionisticPeanoMinusAxiom.equal σ h

private lemma toModel_val_numeral (P : PeanoExtension K) {x : K.World} {v : Fin n → K.Carrier}
    (hv : ∀ i, v i ∈ K.Domain x) : P.toModel x (K.val x v Empty.elim ↑k) = ↑k := by
  have h := P.toModel_val hv ↑k
  rw [ORing.embedding_oRing, Semiterm.lMap_id] at h
  exact h.trans (by simp)

end

/-- `partialTrueᵢ k` satisfies the clauses of truth at the formulas of depth at most `k`. -/
theorem provable_truthClausesᵢ_partialTrueᵢ (k : ℕ) :
    𝗛𝗔 ⊢ (truthClausesᵢ (partialTrueᵢ k))/[↑k] := by
  induction k with
  | zero =>
    have h := provable_substPredicate ⊥ provable_truthClausesᵢ_zero
    rw [substRel_subst₁, mapFunc_ofPredicate_zero] at h
    simpa [partialTrueᵢ] using h
  | succ k ih =>
    have hsucc : 𝗛𝗔 ⊢ ∀¹ (truthClausesᵢ (partialTrueᵢ k) 🡒
        (truthClausesᵢ (partialTrueᵢ (k + 1)))/[‘#0 + 1’]) := by
      have h := provable_substPredicate (partialTrueᵢ k) provable_truthClausesᵢ_succ
      rw [substRel_all, LogicalConnective.HomClass.map_imply, substRel_subst₁,
        mapFunc_ofPredicate_add_one] at h
      simpa [partialTrueᵢ] using h
    apply Theoryᵢ.complete.{0}
    intro K hK x
    obtain ⟨P⟩ := exists_peanoExtension hK
    have hv : ∀ i, (![] : Fin 0 → K.Carrier) i ∈ K.Domain x := fun i ↦ i.elim0
    have hc := val_mem (fv := Empty.elim) hv (fun i ↦ i.elim) (↑k : ClosedSemiterm ℒₒᵣ 0)
    have h := Forces.imply.mp (Forces.all.mp (K.sound_theory hsucc hK x) x (K.rel_refl x) _ hc) x
      (K.rel_refl x) <| (Forces.subst₁ <| stable_of_mem hv (fun i ↦ i.elim) _).mp <|
        K.sound_theory ih hK x
    have hc' : ∀ i, (K.val x ![] Empty.elim (↑k : ClosedSemiterm ℒₒᵣ 0) :> ![]) i ∈ K.Domain x := by
      simpa using hc
    have hd := val_mem (fv := Empty.elim) hc' (fun i ↦ i.elim) ‘#0 + 1’
    have hd' := val_mem (fv := Empty.elim) hv (fun i ↦ i.elim) (↑(k + 1) : ClosedSemiterm ℒₒᵣ 0)
    have h := (Forces.subst₁ <| stable_of_mem hc' (fun i ↦ i.elim) _).mp h
    apply (Forces.subst₁ <| stable_of_mem hv (fun i ↦ i.elim) _).mpr
    apply (P.forces_congr (models_eqᵢ hK) (by simpa using hd) (by simpa using hd') _).mp h
    intro i
    simp only [Matrix.cons_val_fin_one]
    rw [P.toModel_val_add_one hc' (fun i ↦ i.elim) (K.rel_refl x), toModel_val_numeral P hv]
    exact (congrArg (· + 1) (toModel_val_numeral P hv)).trans (by simp)

lemma exists_isTruthAt_partialTrueᵢ {K : Kripke.Structure.{0, 0} ℒₒᵣ} (hK : K ⊧* 𝗛𝗔)
    (P : PeanoExtension K) (x : K.World) (k : ℕ) :
    ∃ c ∈ K.Domain x, P.toModel x c = ↑k ∧ IsTruthAt P (partialTrueᵢ k) x c := by
  have hv : ∀ i, (![] : Fin 0 → K.Carrier) i ∈ K.Domain x := fun i ↦ i.elim0
  have hc := val_mem (fv := Empty.elim) hv (fun i ↦ i.elim) (↑k : ClosedSemiterm ℒₒᵣ 0)
  use K.val x ![] Empty.elim (↑k : ClosedSemiterm ℒₒᵣ 0), hc, toModel_val_numeral P hv
  exact (forces_truthClausesᵢ_subst P hv _).mp <|
    K.sound_theory (provable_truthClausesᵢ_partialTrueᵢ k) hK x

/-- `partialTrueᵢ k` is a truth predicate for the formulas of depth at most `k`.

- [Vis02]
-/
theorem provable_truthOfᵢ_partialTrueᵢ_iff {k n : ℕ} {A : Semisentenceᵢ ℒₒᵣ n}
    (hA : A.depth ≤ k) : 𝗛𝗔 ⊢ ∀¹* (truthOfᵢ (partialTrueᵢ k) A 🡘 A) := by
  have h : 𝗛𝗔 ⊢ ∀¹* ((truthClausesᵢ (partialTrueᵢ k))/[#(Fin.last n)] 🡒
      (liftᵢ ℒₒᵣ “k. ∃ d, !(depthᵢGraph ℒₒᵣ) d ⌜A⌝ ∧ d ≤ k”)/[#(Fin.last n)] 🡒
        (truthOfᵢ (partialTrueᵢ k) A 🡘 A) ⇜ fun i ↦ #(Fin.castSucc i)) := by
    have h := provable_substPredicate (partialTrueᵢ k) (provable_truthClausesᵢ_quote A)
    rw [substRel_allClosure, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_imply, substRel_subst₁, substRel_subst₁, substRel_subst] at h
    simpa only [substPredicate_truthOfᵢ, LogicalConnective.HomClass.map_iff, substPredicate_liftᵢ,
      substPredicate_truthClausesᵢ, substPredicate_predicateAtom, ORing.embedding_add,
      substPredicate_lMap_add₁, lMap_id, Semiterm.mapFunc] using h
  apply Theoryᵢ.complete.{0}
  intro K hK x
  obtain ⟨P⟩ := exists_peanoExtension hK
  apply Forces.allClosure
  intro y _ v hv
  obtain ⟨c, hc, hc', hcl⟩ := exists_isTruthAt_partialTrueᵢ hK P y k
  have hvc : ∀ i, (v <: c) i ∈ K.Domain y := Fin.lastCases (by simpa using hc) (by simpa using hv)
  have hlast : K.val y (v <: c) Empty.elim #(Fin.last n) = c := by simp [val]
  have hs := stable_of_mem (fv := Empty.elim) hvc (fun i ↦ i.elim) #(Fin.last n)
  replace hcl := (forces_truthClausesᵢ_iff P hc).mpr hcl
  have hd : y ⊩[![c]|Empty.elim] (liftᵢ ℒₒᵣ “k. ∃ d, !(depthᵢGraph ℒₒᵣ) d ⌜A⌝ ∧ d ≤ k”) :=
    (P.forces_iff (by simp) (by simpa using hc)).mpr <| by
      simpa [hc'] using hA
  have h := Forces.of_allClosure (K.sound_theory h hK y) hvc
  have h := Forces.imply.mp h y (K.rel_refl y) <| (Forces.subst₁ hs).mpr <| by rwa [hlast]
  have h := Forces.imply.mp h y (K.rel_refl y) <| (Forces.subst₁ hs).mpr <| by rwa [hlast]
  have h := (Forces.rew (fun i ↦ by simp) fun i ↦ i.elim).mp h
  simpa [val] using h

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
