module

public meta import AlphaCentauri.Zoo.Attribute
public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Arithmetic.Prenex
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Incompleteness
public import AlphaCentauri.FirstOrder.Incompleteness.Second.ElementaryArithmetic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.Provable
public import AlphaCentauri.FirstOrder.Arithmetic.Schema.DeltaInduction
public import AlphaCentauri.FirstOrder.Arithmetic.Induction.ParameterFree
/-!
# Uniform reflection and induction

Uniform reflection and parameter-free induction.

- [AB05, §4.2, Lemma 22]
- [Bek99, Proposition 2.1, Proposition 2.2, Lemma 5.1]
-/

@[expose] public section

open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic

section

variable {T : ArithmeticTheory} [T.Δ₁] [𝗜𝚺₁ ⪯ T]

local instance : 𝗘𝗤 ℒₒᵣ ⪯ T := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans inferInstance

/-- `RFN` for `𝚷ᴬ₁` is equivalent to the consistency statement over `T`.
- [AB05, Lemma 22(i)] -/
theorem uniformReflectionOn_Pi_one_equiv_con :
    T ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T ≊ T ∪ T.Con := by
  apply Equiv.antisymm
  constructor
  · apply weakerThan_union_uniformReflectionOn inferInstance
    intro k φ hφ V _ _ hV v h
    by_contra hn
    have hc : T.Consistent V := by
      simpa [models_iff] using hV.models_set (Set.mem_union_right _ rfl)
    let ψ : 𝚺ᴬ₁.Semisentence k := .mkSigma (∼φ) (by simpa using hφ.hierarchy)
    have h₀ : V ⊧/v ψ.val := by simpa [ψ] using hn
    have h₁ : T.internalize V ⊢ (⌜φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ k).subst
        (fun i ↦ 𝕹 (v i)) :=
      tprovable_iff_provable.mpr (substNumerals_eq_subst φ v ▸ h)
    have h₂ : T.internalize V ⊢ ∼(⌜φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ k).subst
        (fun i ↦ 𝕹 (v i)) := by
      simpa [ψ] using tprovable_subst_numeral_of_sigma1 (T := T) ψ h₀
    have h₃ : T.internalize V ⊢ ⊥ := by cl_prover [h₁, h₂]
    apply hc
    simpa [Sentence.quote_def] using tprovable_iff_provable.mp h₃
  · apply WeakerThan.ofAxm!
    rintro _ (hσ | rfl)
    · exact by_axm (Set.mem_union_left _ hσ)
    · apply Arithmetic.complete.{0}
      intro V _ hV
      have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory hV
      have hφ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1 (∀¹ ⊥ : ArithmeticSentence) :=
        Bounding.PrenexHierarchy.all (Bounding.PrenexHierarchy.zero_iff.mpr (by simp))
      have h₁ := (models_uniformReflectionSchema_iff T _).mp
        (hV.models_set (Set.mem_union_right _ ⟨0, _, hφ, rfl⟩)) ![]
      have h₂ : T ⊢ ∀¹* ((⊥ : ArithmeticSentence) 🡒 ∀¹ ⊥) := by simp
      apply models_iff.mpr
      apply (consistent.defined T).mpr
      intro h
      simpa using h₁ (provable_substNumerals_of_provable_imp h₂ (by simpa using h))

/-- `RFN` for `𝚺ᴬ_[n]` and `RFN` for `𝚷ᴬ_[n + 1]` are equivalent over `T`.
- [AB05, Lemma 22(ii)] -/
theorem uniformReflectionOn_Sigma_equiv_Pi_succ {n : ℕ} :
    T ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] T ≊
      T ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] T := by
  apply Equiv.antisymm
  constructor
  · apply weakerThan_union_uniformReflectionOn inferInstance
    intro k φ hφ V _ _ hV v h
    have hψ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1) (∀¹ (Rew.bShift ▹ φ)) :=
      Bounding.PrenexHierarchy.all (hφ.rew _)
    have h₁ := (models_uniformReflectionSchema_iff T _).mp
      (hV.models_set (Set.mem_union_right _ ⟨k, _, hψ, rfl⟩)) v
    have h₂ : T ⊢ ∀¹* (φ 🡒 ∀¹ (Rew.bShift ▹ φ)) :=
      Arithmetic.complete.{0} T _ fun _ _ _ ↦ by simp [models_iff]
    exact (Semiformula.eval_bShift φ).mp
      (Semiformula.eval_all.mp (h₁ (provable_substNumerals_of_provable_imp h₂ h)) 0)
  · apply weakerThan_union_uniformReflectionOn inferInstance
    intro k φ hφ V _ _ hV v h
    obtain ⟨ψ, hψ, rfl⟩ := Bounding.PrenexHierarchy.pi_succ_iff.mp hφ
    have h₁ := (models_uniformReflectionSchema_iff T ψ).mp
      (hV.models_set (Set.mem_union_right _ ⟨k + 1, ψ, hψ, rfl⟩))
    apply Semiformula.eval_all.mpr
    intro x
    exact h₁ (x :> v) (provable_substNumerals_of_provable_substNumerals_all ψ h x)

end

/-- Uniform reflection of `𝗘𝗔` for prenex `Γ`-formulas of level `s'` proves it for every level
`s ≤ s'`. -/
theorem ElementaryArithmetic_union_uniformReflectionOn_prenexHierarchy_weakerThan_of_le
    {Γ : Polarity} {s s' : ℕ} (hs : s ≤ s') :
    𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s] 𝗘𝗔 ⪯ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s'] 𝗘𝗔 :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s'] 𝗘𝗔 :=
    (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔).trans inferInstance
  weakerThan_of_models.{0} _ _ fun V _ hV ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 :=
      ModelsTheory.of_add_left V 𝗘𝗔 (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s'] 𝗘𝗔)
    apply Semantics.ModelsSet.union_iff.mpr
    and_intros
    · infer_instance
    constructor
    rintro _ ⟨k, φ, hφ, rfl⟩
    obtain ⟨ψ, hψ, H⟩ := hφ.exists_eval_iff_of_le hs
    have himp : 𝗘𝗔 ⊢ ∀¹* (φ 🡒 ψ) := Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
      simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
        LogicalConnective.Prop.arrow_eq]
      intro e
      exact (H V e _).mp
    apply models_iff.mpr
    apply (EA.models_uniformReflectionSchema_iff 𝗘𝗔 φ).mpr
    intro v hv
    apply (H V v Empty.elim).mpr
    apply (EA.models_uniformReflectionSchema_iff 𝗘𝗔 ψ).mp
      (models_iff.mp <| hV.models_set (Set.mem_union_right _ ⟨k, ψ, hψ, rfl⟩)) v
    exact (Theory.ElementaryPresented.Coherent.provable_iff _).mp <|
      EA.Bootstrapping.provable_substNumerals_of_provable_imp himp
        ((Theory.ElementaryPresented.Coherent.provable_iff _).mpr hv)

@[zoo]
theorem ElementaryArithmetic_strictlyWeakerThan_ElementaryArithmetic_union_uniformReflectionOn_Pi1 :
    𝗘𝗔 ⪱ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗘𝗔 := by
  apply StrictlyWeakerThan.of_unprovable_provable (φ := 𝗘𝗔.consistent.val) fun h ↦
    ElementaryArithmetic_union_BSigma1.consistent_unprovable_of_weakerThan 𝗘𝗔
      (Theory.ElementaryPresented.Coherent.provable_consistent h)
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗘𝗔 :=
    (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔).trans inferInstance
  apply Arithmetic.complete.{0}
  intro V _ hV
  have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 :=
    ModelsTheory.of_add_left V 𝗘𝗔 (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗘𝗔)
  have hφ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1 (∀¹ ⊥ : ArithmeticSentence) :=
    Bounding.PrenexHierarchy.all (Bounding.PrenexHierarchy.zero_iff.mpr (by simp))
  have h₁ := (EA.models_uniformReflectionSchema_iff 𝗘𝗔 _).mp
    (models_iff.mp (hV.models_set (Set.mem_union_right _ ⟨0, _, hφ, rfl⟩))) ![]
  have h₂ : 𝗘𝗔 ⊢ ∀¹* ((⊥ : ArithmeticSentence) 🡒 ∀¹ ⊥) := by simp
  suffices ¬EA.Bootstrapping.Provable 𝗘𝗔 ((⌜(⊥ : ArithmeticSentence)⌝ : ℕ) : V) by
    have e : Semiterm.val (L := ℒₒᵣ) ![] Empty.elim
        (⌜(⊥ : ArithmeticSentence)⌝ : ArithmeticSemiterm Empty 0) =
          ((⌜(⊥ : ArithmeticSentence)⌝ : ℕ) : V) := by
      simp [Arithmetic.gödelNumber'_eq_coe_encode, Sentence.quote_eq_encode_nat,
        numeral_eq_natCast, -Sentence.coe_quote]
    simpa [models_iff, Theory.consistent, Bootstrapping.provabilityPred, e] using this
  intro h
  simpa using h₁ <| (Theory.ElementaryPresented.Coherent.provable_iff _).mp <|
    EA.Bootstrapping.provable_substNumerals_of_provable_imp h₂ <|
      EA.Bootstrapping.provable_substNumerals_of_provable_allClosure ⊥
        ((Theory.ElementaryPresented.Coherent.provable_iff _).mpr h) ![]

/-- The induction hypothesis of `φ`: `φ(0) ⋏ ∀ x, φ(x) 🡒 φ(x + 1)`. -/
def inductionHypothesis (φ : ArithmeticSemisentence 1) : ArithmeticSentence :=
  “!φ 0 ∧ ∀ x, !φ x → !φ(x + 1)”

/-- `∀ x, φ(x)` follows over `T₀` from `φ`'s induction hypothesis together with uniform reflection
for `T₀` and that induction hypothesis, provided `Γ` places `φ` in the reflection schema.
- [Bek99, Proposition 2.1] -/
theorem provable_all_of_uniformReflection {T₀ : ArithmeticTheory} [T₀.Δ₁] [𝗜𝚺₁ ⪯ T₀]
    {Γ : ∀ {k : ℕ}, ArithmeticSemisentence k → Prop} (φ : ArithmeticSemisentence 1) (hφ : Γ φ) :
    (T₀ ∪ {inductionHypothesis φ}) ∪ 𝗥𝗙𝗡[Γ] (T₀ ∪ {inductionHypothesis φ}) ⊢ ∀¹ φ := by
  set U : ArithmeticTheory := T₀ ∪ {inductionHypothesis φ}
  have hU : 𝗜𝚺₁ ⪯ U := Entailment.WeakerThan.trans ‹𝗜𝚺₁ ⪯ T₀› inferInstance
  have hUR : 𝗜𝚺₁ ⪯ (U ∪ 𝗥𝗙𝗡[Γ] U) := Entailment.WeakerThan.trans hU inferInstance
  have hEQ : 𝗘𝗤 ℒₒᵣ ⪯ (U ∪ 𝗥𝗙𝗡[Γ] U) :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁) hUR
  apply Arithmetic.complete.{0} (U ∪ 𝗥𝗙𝗡[Γ] U) (∀¹ φ)
  intro (V : Type) _ hVmod
  have hVI : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory hVmod
  have hIH : U ⊢ inductionHypothesis φ := Axiomatized.by_axm (Set.mem_union_right _ rfl)
  have hall (x : V) : Provable U (substNumerals (⌜φ⌝ : V) ![x]) := by
    have : 𝗣𝗔⁻ ⪯ U := Entailment.WeakerThan.trans (inferInstance : 𝗣𝗔⁻ ⪯ 𝗜𝚺₁) hU
    apply provable_substNumerals_of_provable_zero_of_provable_succ φ _ _ x ![]
    · simpa [inductionHypothesis] using K_left hIH
    · convert K_right hIH using 1
      simp [Rew.subst]
      rfl
  have hσmem : U.uniformReflectionSchema φ ∈ (U ∪ 𝗥𝗙𝗡[Γ] U) :=
    Set.mem_union_right _ ⟨1, φ, hφ, rfl⟩
  have hσmodel : V↓[ℒₒᵣ] ⊧ U.uniformReflectionSchema φ := hVmod.models_set hσmem
  have hrfn := (models_uniformReflectionSchema_iff U φ).mp (by simpa [models_iff] using hσmodel)
  apply models_iff.mpr
  apply Semiformula.eval_all.mpr
  intro x
  simpa using hrfn ![x] (hall x)

/-- The converse of `provable_all_of_uniformReflection`, quoted by Bek99 from Beklemishev 1997
without proof: every `𝚷ᴬ_[n + 2]` sentence `P` has a `𝚷ᴬ_[n + 1]` induction instance over `T₀`
proving `P 🡒 σ`, for every uniform `𝚷ᴬ_[n + 1]` reflection instance `σ` for `T₀ ∪ {P}`.
- [Bek99, Proposition 2.1, Lemma 5.1] -/
axiom uniformReflection_of_parameterFreeInduction {n : ℕ} {T₀ : ArithmeticTheory} [T₀.Δ₁]
    (hT₀ : 𝗜𝚺₁ ⪯ T₀) (P : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 2) Empty 0) :
    ∃ φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 1) Empty 1,
      ∀ σ ∈ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] (T₀ ∪ {P.val}),
        T₀ ∪ {parameterFreeSuccInd ℒₒᵣ φ.val} ⊢ P.val 🡒 σ

section inductionImplication

open Bounding

universe u

variable {ξ : Type*} {n m : ℕ}

/-- The induction instance of a prenex `𝚺ᴬ_[n]` formula `ψ(x, p⃗)` at `x` is equivalent, in every
model of `𝗜𝗢𝗽𝗲𝗻`, to a prenex `𝚷ᴬ_[n + 2]` formula. -/
lemma exists_inductionImplication (ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 n ξ (m + 1)) :
    ∃ θ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 2) ξ (m + 1),
      ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻] (f : ξ → V) (x : V) (p : Fin m → V),
        Semiformula.Eval (x :> p) f θ.val ↔
          (Semiformula.Eval (0 :> p) f ψ.val →
            (∀ y, Semiformula.Eval (y :> p) f ψ.val → Semiformula.Eval ((y + 1) :> p) f ψ.val) →
              Semiformula.Eval (x :> p) f ψ.val) := by
  obtain ⟨_, ⟨A, rfl⟩, hA⟩ := (PrenexHierarchy.rew (Rew.subst (‘0’ :> fun i ↦ #i.succ))
    ψ.val_prenexHierarchy).neg.exists_eval_iff_of_lt.{_, u} 𝚺 (Nat.lt_succ_self n)
  obtain ⟨_, ⟨B, rfl⟩, hB⟩ := (PrenexHierarchy.rew (Rew.subst (‘#0 + 1’ :> fun i ↦ #i.succ.succ))
    ψ.val_prenexHierarchy).neg.exists_eval_iff_of_lt.{_, u} 𝚺 (Nat.lt_succ_self n)
  obtain ⟨_, ⟨θ, rfl⟩, hθ⟩ := (Prenex.pairOr A <| Prenex.pairOr
      (Prenex.pairExs <| Prenex.pairAnd (ψ.rew (Rew.subst (#0 :> fun i ↦ #i.succ.succ))).succ B)
      ψ.succ).val_prenexHierarchy.exists_eval_iff_of_lt.{_, u} 𝚷 (Nat.lt_succ_self (n + 1))
  use θ
  intro V _ _ f x p
  have h₀ : (fun i ↦ Semiterm.val (x :> p) f
      ((‘0’ :> fun i ↦ #i.succ : Fin (m + 1) → ArithmeticSemiterm ξ (m + 1)) i)) = 0 :> p :=
    funext <| Fin.cases (by simp) (by simp)
  have h₁ (y : V) : (fun i ↦ Semiterm.val (y :> x :> p) f
      ((#0 :> fun i ↦ #i.succ.succ : Fin (m + 1) → ArithmeticSemiterm ξ (m + 2)) i)) = y :> p :=
    funext <| Fin.cases (by simp) (by simp)
  have h₂ (y : V) : (fun i ↦ Semiterm.val (y :> x :> p) f
      ((‘#0 + 1’ :> fun i ↦ #i.succ.succ : Fin (m + 1) → ArithmeticSemiterm ξ (m + 2)) i)) =
      (y + 1) :> p :=
    funext <| Fin.cases (by simp) (by simp)
  simp only [← hθ, Prenex.eval_pairOr, Prenex.eval_pairExs, Prenex.eval_pairAnd,
    Prenex.models_succ, ← hA, ← hB, LogicalConnective.HomClass.map_neg, Prenex.val_rew,
    Semiformula.eval_rew, Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
    h₀, h₁, h₂, LogicalConnective.Prop.neg_eq]
  grind

end inductionImplication

section

variable {m : ℕ} {ψ θ : ArithmeticSemisentence (m + 1)}


variable (hθ : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻] (f : Empty → V) (x : V)
  (p : Fin m → V), Semiformula.Eval (x :> p) f θ ↔
    (Semiformula.Eval (0 :> p) f ψ →
      (∀ y, Semiformula.Eval (y :> p) f ψ → Semiformula.Eval ((y + 1) :> p) f ψ) →
        Semiformula.Eval (x :> p) f ψ))
include hθ

lemma provable_inductionImplication_zero :
    𝗘𝗔 ⊢ ∀¹* (Rew.subst (‘0’ :> fun i ↦ #i) ▹ θ) := by
  apply Arithmetic.complete.{0}
  intro V _ _
  have h (p : Fin m → V) : (fun i ↦ Semiterm.val p Empty.elim
      ((‘0’ :> fun i ↦ #i : Fin (m + 1) → ArithmeticSemiterm Empty m) i)) = 0 :> p :=
    funext <| Fin.cases (by simp) (by simp)
  apply models_iff.mpr
  apply Semiformula.eval_allClosure.mpr
  intro p
  simp only [Semiformula.eval_rew, Function.comp_def, Rew.subst_bvar, h,
    show ∀ g : Empty → V, g = Empty.elim from fun _ ↦ funext (·.elim), hθ]
  intro h₀ _
  exact h₀

lemma provable_inductionImplication_succ :
    𝗘𝗔 ⊢ ∀¹* (θ 🡒 Rew.subst (‘#0 + 1’ :> fun i ↦ #i.succ) ▹ θ) := by
  apply Arithmetic.complete.{0}
  intro V _ _
  have h (x : V) (p : Fin m → V) : (fun i ↦ Semiterm.val (x :> p) Empty.elim
      ((‘#0 + 1’ :> fun i ↦ #i.succ : Fin (m + 1) → ArithmeticSemiterm Empty (m + 1)) i)) =
      (x + 1) :> p :=
    funext <| Fin.cases (by simp) (by simp)
  apply models_iff.mpr
  apply Semiformula.eval_allClosure.mpr
  intro e
  obtain ⟨x, p, rfl⟩ : ∃ x p, e = x :> p := ⟨_, _, (Matrix.cons_head_tail e).symm⟩
  simp only [LogicalConnective.HomClass.map_imply, Semiformula.eval_rew, Function.comp_def,
    Rew.subst_bvar, h, show ∀ g : Empty → V, g = Empty.elim from fun _ ↦ funext (·.elim),
    LogicalConnective.Prop.arrow_eq, hθ]
  intro hx h₀ hs
  exact hs _ (hx h₀ hs)

end

/-- - [AB05, Lemma 22(i)] -/
@[zoo]
theorem Peano_uniformReflectionOn_Pi1_equiv_con :
    𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗣𝗔 ≊ 𝗣𝗔 ∪ 𝗣𝗔.Con :=
  uniformReflectionOn_Pi_one_equiv_con

/-- - [AB05, Lemma 22(ii)] -/
theorem Peano_uniformReflectionOn_Sigma_equiv_Pi_succ (n : ℕ) :
    𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n] 𝗣𝗔 ≊
      𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] 𝗣𝗔 :=
  uniformReflectionOn_Sigma_equiv_Pi_succ

@[zoo]
instance :
    𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1] 𝗣𝗔 ≊
      𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗣𝗔 :=
  Peano_uniformReflectionOn_Sigma_equiv_Pi_succ 1

@[zoo]
instance :
    𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 2] 𝗣𝗔 ≊
      𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 3] 𝗣𝗔 :=
  Peano_uniformReflectionOn_Sigma_equiv_Pi_succ 2

@[zoo]
instance :
    𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗣𝗔 ⪯
      𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗣𝗔 :=
  union_uniformReflectionOn_prenexHierarchy_weakerThan_of_le one_le_two

@[zoo]
instance :
    𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗣𝗔 ⪯
      𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 3] 𝗣𝗔 :=
  union_uniformReflectionOn_prenexHierarchy_weakerThan_of_le (by decide)

@[zoo]
instance : 𝗣𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 2] 𝗣𝗔 ⪯ 𝗧𝗔 := inferInstance

end FFL.FirstOrder.Arithmetic
