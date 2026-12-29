module

public import AlphaCentauri.FirstOrder.Tarski.CompleteTheory
public import AlphaCentauri.FirstOrder.Tarski.Elementary
public import AlphaCentauri.FirstOrder.Axiomatizability
public import AlphaCentauri.FirstOrder.ConstantExtension
public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Hierarchy
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Absoluteness
public import Foundation.Vorspiel.Computability
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.DirectedInverseSystem

/-!
# Types and recursive saturation
-/

@[expose] public section

namespace FFL.FirstOrder

open Semiformula Tarski.Structure

universe u v w

variable {L : Language} {ℬ : Bounding L} {M : Type u} {N : Type v} {K : Type w}
  [Tarski.Structure L M] [Tarski.Structure L N] [Tarski.Structure L K] {T : Theory L}

/-! ## Types -/

/-- A `k`-type of `L` with parameters indexed by `ξ`: a set of formulas in `k` variables, whose
free variables are the parameters.
- [Kay91, §8.1] -/
abbrev _root_.FFL.FirstOrder.Type (L : Language) (ξ : Type*) (k : ℕ) := Set (Semiformula L ξ k)

namespace «Type»

open Semiformula

variable {ξ : Type*} {k : ℕ} {M : Type*} [Tarski.Structure L M]
  {p q : FirstOrder.Type L ξ k} {b : ξ → M}

/-- The tuple `a` realizes `p` with the parameters read as `b`.
- [Kay91, §8.1] -/
def RealizedBy (p : FirstOrder.Type L ξ k) (b : ξ → M) (a : Fin k → M) : Prop :=
  ∀ φ ∈ p, φ.Eval a b

/-- `p` is realized in `M` with the parameters read as `b`.
- [Kay91, §8.1] -/
def Realized (p : FirstOrder.Type L ξ k) (M : Type*) [Tarski.Structure L M] (b : ξ → M) : Prop :=
  ∃ a : Fin k → M, p.RealizedBy b a

/-- `M` omits `p` with the parameters read as `b`: no tuple of `M` realizes `p`.
- [Kay91, §8.1] -/
def Omitted (p : FirstOrder.Type L ξ k) (M : Type*) [Tarski.Structure L M] (b : ξ → M) : Prop :=
  ∀ a : Fin k → M, ¬p.RealizedBy b a

/-- Every finite subset of `p` is realized in `M` with the parameters read as `b`.
- [Kay91, §11.2] -/
def FinitelySatisfied (p : FirstOrder.Type L ξ k) (M : Type*) [Tarski.Structure L M]
    (b : ξ → M) : Prop :=
  ∀ s : Finset (Semiformula L ξ k), ↑s ⊆ p → Realized (s : Set (Semiformula L ξ k)) M b

/-- `p` decides every formula in `M` with the parameters read as `b`: some finite subset of `p`
implies the formula or its negation.
- [Kay91, §11.2] -/
def IsComplete (p : FirstOrder.Type L ξ k) (b : ξ → M) : Prop :=
  ∀ φ : Semiformula L ξ k, ∃ s : Finset (Semiformula L ξ k), ↑s ⊆ p ∧
    ((∀ a, RealizedBy (s : Set (Semiformula L ξ k)) b a → φ.Eval a b) ∨
      ∀ a, RealizedBy (s : Set (Semiformula L ξ k)) b a → ¬φ.Eval a b)

lemma RealizedBy.mono {a : Fin k → M} (h : p.RealizedBy b a) (hqp : q ⊆ p) : q.RealizedBy b a :=
  fun φ hφ ↦ h φ (hqp hφ)

lemma Realized.mono (h : p.Realized M b) (hqp : q ⊆ p) : q.Realized M b :=
  h.imp fun _ ha ↦ ha.mono hqp

lemma omitted_iff_not_realized : p.Omitted M b ↔ ¬p.Realized M b := by
  simp [Omitted, Realized]

lemma Realized.finitelySatisfied (h : p.Realized M b) : p.FinitelySatisfied M b :=
  fun _ hs ↦ h.mono hs

section theory

open _root_.FFL.Entailment

variable {L : Language.{u}} {T : Theory L} {p : FirstOrder.Type L Empty k}
  {N : Tarski.Struc.{w} L}

/-- `T + p(c̄)`: `T` together with the formulas of `p`, their variables filled by new constants.
- [Kay91, §8.1] -/
def _root_.FFL.FirstOrder.Theory.addType (T : Theory L) (p : FirstOrder.Type L Empty k) :
    Theory (L.add (Language.constant (Fin k))) :=
  T.lMap (Language.Hom.add₁ L (Language.constant (Fin k))) ∪ lift '' p

/-- `p` is a type over `T`: `T + p(c̄)` is consistent.
- [Kay91, §8.1] -/
def IsTypeOver (p : FirstOrder.Type L Empty k) (T : Theory L) : Prop :=
  Consistent (T.addType p)

/-- `p` is a complete type over `T`: `T + p(c̄)` is consistent and complete.
- [Kay91, §8.1] -/
def IsCompleteOver (p : FirstOrder.Type L Empty k) (T : Theory L) : Prop :=
  p.IsTypeOver T ∧ Entailment.Complete (T.addType p)

/-- `p` is a principal type over `T`: some `ψ` with `T + p(c̄) ⊢ ψ(c̄)` implies every formula of `p`
over `T`.
- [Kay91, §8.1] -/
def IsPrincipalOver (p : FirstOrder.Type L Empty k) (T : Theory L) : Prop :=
  ∃ ψ : Semisentence L k, T.addType p ⊢ lift ψ ∧ ∀ φ ∈ p, T ⊢ ∀¹* (ψ 🡒 φ)

lemma strucOfTuple_models_addType_iff {a : Fin k → N} :
    strucOfTuple N a ⊧* T.addType p ↔ N ⊧* T ∧ p.RealizedBy Empty.elim a := by
  have h₁ (σ : Sentence L) : strucOfTuple N a ⊧
      Semiformula.lMap (Language.Hom.add₁ L (Language.constant (Fin k))) σ ↔ N ⊧ σ :=
    Semiformula.models_lMap
  simp only [Theory.addType, Theory.lMap, Semantics.modelsSet_iff, Set.mem_union, Set.mem_image,
    or_imp, forall_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, h₁,
    strucOfTuple_models_lift_iff, RealizedBy]

/-- A type over `T` is realized in some model of `T`, and a set of formulas realized in a model of
`T` is a type over `T`.
- [Kay91, §8.1] -/
lemma isTypeOver_iff_exists_realized :
    p.IsTypeOver T ↔ ∃ N : Tarski.Struc.{u} L, N ⊧* T ∧ p.Realized N Empty.elim := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := Theory.satisfiable_iff_consistent.{u, u}.mpr h
    use N.reduct
    and_intros
    · apply Semantics.modelsSet_iff.mpr
      intro σ hσ
      exact (N.models_lMap_iff σ).mp <| Semantics.modelsSet_iff.mp hN <| Or.inl ⟨σ, hσ, rfl⟩
    · use N.cstVal
      intro φ hφ
      exact (N.models_lift_iff φ).mp <| Semantics.modelsSet_iff.mp hN <| Or.inr ⟨φ, hφ, rfl⟩
  · rintro ⟨N, hN, a, ha⟩
    apply Theory.consistent_of_satisfiable
    exact ⟨strucOfTuple N a, strucOfTuple_models_addType_iff.mpr ⟨hN, ha⟩⟩

/-- A principal type over a complete theory is realized in all models of the theory.
- [Kay91, §8.1] -/
lemma IsPrincipalOver.realized [Entailment.Complete T] (h : p.IsPrincipalOver T)
    (hp : p.IsTypeOver T) (hN : N ⊧* T) : p.Realized N Empty.elim := by
  obtain ⟨ψ, hψ, h⟩ := h
  obtain ⟨K, hK, a, ha⟩ := isTypeOver_iff_exists_realized.mp hp
  have h₁ : K ⊧ ∃¹* ψ := (models_iff (M := K)).mpr <| eval_exsClosure.mpr
    ⟨a, (strucOfTuple_models_lift_iff K a ψ).mp <|
      Theory.Proof.sound hψ <| strucOfTuple_models_addType_iff.mpr ⟨hK, ha⟩⟩
  obtain ⟨b, hb⟩ : ∃ b, ψ.Evalb b := eval_exsClosure.mp <| (models_iff (M := N)).mp <|
    (Theory.provable_iff_models hN).mp <| (Theory.provable_iff_models hK).mpr h₁
  use b
  intro φ hφ
  have h₂ := eval_allClosure.mp ((models_iff (M := N)).mp <| Theory.Proof.sound (h φ hφ) hN) b
  simpa [hb] using h₂

/-- A complete type over a complete theory is principal if it is realized in a model of the theory
by a tuple of definable elements. -/
lemma RealizedBy.isPrincipalOver [Entailment.Complete T] {a : Fin k → N}
    (ha : p.RealizedBy Empty.elim a)
    (hdef : ∀ i, ∃ θ : Semisentence L 1, ∀ x, N ⊧/![x] θ ↔ x = a i)
    (hN : N ⊧* T) (hp : p.IsCompleteOver T) : p.IsPrincipalOver T := by
  have := hp.2
  choose θ hθ using hdef
  let ψ : Semisentence L k := Matrix.conj fun i ↦ θ i ⇜ ![#i]
  have hψ (x : Fin k → N) : ψ.Evalb x ↔ x = a := by simp [ψ, hθ, funext_iff]
  use ψ
  and_intros
  · apply (Theory.provable_iff_models (strucOfTuple_models_addType_iff.mpr ⟨hN, ha⟩)).mpr
    exact (strucOfTuple_models_lift_iff N a ψ).mpr <| (hψ a).mpr rfl
  · intro φ hφ
    apply (Theory.provable_iff_models hN).mpr <| (models_iff (M := N)).mpr _
    simpa [hψ] using ha φ hφ

/-- A model of a complete theory in which every element is definable realizes exactly the principal
ones among the complete types over the theory.
- [Kay91] -/
theorem realized_iff_isPrincipalOver [Entailment.Complete T]
    (hdef : ∀ a : N, ∃ θ : Semisentence L 1, ∀ x, N ⊧/![x] θ ↔ x = a)
    (hN : N ⊧* T) (hp : p.IsCompleteOver T) :
    p.Realized N Empty.elim ↔ p.IsPrincipalOver T :=
  ⟨fun ⟨_, ha⟩ ↦ ha.isPrincipalOver (fun _ ↦ hdef _) hN hp, fun h ↦ h.realized hp.1 hN⟩

/-- A set of formulas with parameters `b` is finitely satisfied in `M` if and only if, with the
parameters read as constants, it is a type over the theory of `(M, b)`.
- [Kay91, §11.2] -/
lemma isTypeOver_theory_iff_finitelySatisfied {ι : Type*} {M : Type*} [Nonempty M]
    [Tarski.Structure L M] {p : FirstOrder.Type L ι k} {b : ι → M} :
    IsTypeOver (liftParameters '' p) (Semantics.theory (strucOfTuple M b)) ↔
      p.FinitelySatisfied M b := by
  constructor
  · intro h s hs
    obtain ⟨N, hN, a, ha⟩ := isTypeOver_iff_exists_realized.mp h
    let σ : Sentence (L.add (Language.constant ι)) := ∃¹* ⋀(s.toList.map liftParameters)
    have hσ : ∼σ ∉ Semantics.theory (strucOfTuple M b) := by
      intro hσ
      have : Semiformula.Eval (s := N.struc) ![] Empty.elim (∼σ) := Semantics.modelsSet_iff.mp hN hσ
      simp only [σ, LogicalConnective.HomClass.map_neg, eval_exsClosure] at this
      apply this
      use a
      simpa using fun φ hφ ↦ ha (liftParameters φ) ⟨φ, hs hφ, rfl⟩
    by_contra hM
    apply hσ
    change Semiformula.Eval (s := structureOfTuple M b) ![] Empty.elim (∼σ)
    simp only [σ, LogicalConnective.HomClass.map_neg, eval_exsClosure]
    rintro ⟨a, ha⟩
    apply hM
    use a
    intro φ hφ
    have := List.map_conj₂_prop.mp ha (liftParameters φ) <|
      List.mem_map.mpr ⟨φ, by simpa using hφ, rfl⟩
    simpa using this
  · intro h
    apply consistent_compact.mpr
    intro F hF hfin
    let A : Theory ((L.add (Language.constant ι)).add (Language.constant (Fin k))) :=
      Theory.lMap (Language.Hom.add₁ (L.add (Language.constant ι)) (Language.constant (Fin k)))
        (Semantics.theory (strucOfTuple M b))
    obtain ⟨t, htp, htfin, ht⟩ := Set.exists_subset_image_finite_and
      (f := lift ∘ liftParameters) (s := p) (p := fun u ↦ F ⊆ A ∪ u) |>.mp <| by
        use F \ A
        and_intros
        · intro σ ⟨hσF, hσA⟩
          simpa [Set.image_image] using (hF hσF).resolve_left hσA
        · exact Set.Finite.sdiff hfin
        · intro σ hσ
          by_cases hσA : σ ∈ A
          · exact Or.inl hσA
          · exact Or.inr ⟨hσ, hσA⟩
    obtain ⟨a, ha⟩ := h htfin.toFinset (by simpa using htp)
    let _ : Tarski.Structure (L.add (Language.constant ι)) M := structureOfTuple M b
    apply Theory.consistent_of_satisfiable
    use strucOfTuple M a
    apply Semantics.modelsSet_iff.mpr
    intro σ hσ
    rcases ht hσ with hσ | ⟨φ, hφ, rfl⟩
    · exact Semantics.modelsSet_iff.mp (strucOfTuple_models_lMap_image
        (T := Semantics.theory (strucOfTuple M b)) M a ⟨fun _ h ↦ h⟩) hσ
    · apply (strucOfTuple_models_lift_iff M a (liftParameters φ)).mpr
      simpa using ha φ (by simpa using hφ)

/-- A set of formulas with parameters from `M` which is finitely satisfied in `M` is realized in an
elementary extension of `M`. -/
theorem FinitelySatisfied.exists_realized [L.Eq] {M : Type v} [Nonempty M] [Tarski.Structure L M]
    [Tarski.Structure.Eq L M] {p : FirstOrder.Type L M k} (h : p.FinitelySatisfied M id) :
    ∃ (N : Type (max u v)) (_ : Tarski.Structure L N) (_ : Tarski.Structure.Eq L N)
      (e : M ≼ₑ[L] N), p.Realized N e := by
  let L' := L.add (Language.constant M)
  obtain ⟨N, _, hN, c, hc⟩ : ∃ N : Tarski.Struc.{max u v} L', Tarski.Structure.Eq L' N ∧
      N ⊧* Semantics.theory (strucOfTuple M id) ∧
        Realized (liftParameters '' p) N Empty.elim := by
    obtain ⟨K, hK, c, hc⟩ := isTypeOver_iff_exists_realized.mp <|
      isTypeOver_theory_iff_finitelySatisfied.mpr h
    have : K.Dom↓[L'] ⊧* 𝗘𝗤 L' := Semantics.modelsSet_iff.mpr fun σ hσ ↦
      Semantics.modelsSet_iff.mp hK <| Semantics.modelsSet_iff.mp (strucOfTuple_models_eq M id) hσ
    refine ⟨(Eq.QuotEq L' K)↓[L'], Eq.QuotEq.structureEq,
      (Eq.QuotEq.elementaryEquiv L' K).modelsTheory.mpr hK, (⟦c ·⟧), ?_⟩
    intro φ hφ
    have h₁ := Eq.QuotEq.eval_mk.mpr (hc φ hφ)
    rw [Empty.eq_elim fun x ↦ (⟦Empty.elim x⟧ : Eq.QuotEq L' K)] at h₁
    exact h₁
  let _ : Tarski.Structure L N := N.reduct.struc
  have : Tarski.Structure.Eq L N := ⟨Tarski.Structure.Eq.eq (L := L') (M := N)⟩
  replace hN (φ : Formula L M) : φ.Eval ![] N.cstVal ↔ φ.Eval ![] id := by
    have h₁ (φ : Formula L M) (hφ : φ.Eval ![] id) : φ.Eval ![] N.cstVal :=
      (N.eval_liftParameters_iff φ _).mp <| Semantics.modelsSet_iff.mp hN <|
        (eval_strucOfTuple_liftParameters M id φ _).mpr hφ
    constructor
    · intro hφ
      by_contra hn
      exact absurd hφ <| by simpa using h₁ (∼φ) (by simpa using hn)
    · exact h₁ φ
  have hr {l : ℕ} (r : L.Rel l) (v : Fin l → M) : rel r (N.cstVal ∘ v) ↔ rel r v := by
    simpa [Function.comp_def] using hN (.rel r fun i ↦ &(v i))
  use N, inferInstance, this, {
    emb := {
      toFun := N.cstVal
      func' f v := by
        simpa [Function.comp_def] using
          (hN “&(func f v) = !!(.func f fun i ↦ &(v i))”).mpr (by simp [Function.comp_def])
      rel' r v := (hr r v).mpr
      toFun_inj a b h := by simpa using (hN “&a = &b”).mp (by simpa using h)
      rel_inv' r v := (hr r v).mp }
    isElementary {n φ} _ e f := by
      have h₁ := hN (Rew.bind (fun i ↦ &(e i)) (fun i ↦ &(f i)) ▹ φ)
      simp only [eval_rew, Function.comp_def, Rew.bind_bvar, Rew.bind_fvar, Semiterm.val_fvar] at h₁
      exact h₁ }
  use c
  intro φ hφ
  exact (N.eval_liftParameters_iff φ c).mp <| hc _ ⟨φ, hφ, rfl⟩

end theory

end «Type»

/-! ## Recursive saturation -/

section

variable [L.Encodable]

/-- The set of codes of the formulas of `p` is recursive.
- [Kay91, §11.2] -/
def «Type».IsRecursive {ξ : Type*} [Encodable ξ] {k : ℕ} (p : FirstOrder.Type L ξ k) : Prop :=
  ComputablePred (· ∈ Encodable.encode '' p)

variable (M : Type*) [Tarski.Structure L M]

variable (L) in
/-- Every finitely satisfied recursive type over `M` with finitely many parameters is realized in
`M`.
- [Kay91, §11.2] -/
def RecursivelySaturated : Prop :=
  ∀ (k m : ℕ) (p : FirstOrder.Type L (Fin m) k) (b : Fin m → M),
    p.IsRecursive → p.FinitelySatisfied M b → p.Realized M b

/-- Every finitely satisfied recursive type over `M` of prenex `𝚺 n` formulas with finitely
many parameters is realized in `M`.
- [Kay91, §11.2] -/
def SigmaRecursivelySaturated (ℬ : Bounding L) (n : ℕ) : Prop :=
  ∀ (k m : ℕ) (p : FirstOrder.Type L (Fin m) k) (b : Fin m → M),
    (∀ φ ∈ p, ℬ.PrenexHierarchy 𝚺 n φ) → p.IsRecursive → p.FinitelySatisfied M b →
      p.Realized M b

end

end FFL.FirstOrder
