module

public import AlphaCentauri.ToFoundation.FirstOrder.Model.Elementary
public import AlphaCentauri.ToFoundation.FirstOrder.Axiomatizability
public import AlphaCentauri.ToFoundation.FirstOrder.ConstantExtension
public import AlphaCentauri.ToFoundation.FirstOrder.Hierarchy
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
  {Φ Ψ : FirstOrder.Type L ξ k} {b : ξ → M}

/-- The tuple `a` realizes `Φ` with the parameters read as `b`.
- [Kay91, §8.1] -/
def RealizedBy (Φ : FirstOrder.Type L ξ k) (b : ξ → M) (a : Fin k → M) : Prop :=
  ∀ φ ∈ Φ, φ.Eval a b

/-- `Φ` is realized in `M` with the parameters read as `b`.
- [Kay91, §8.1] -/
def Realized (Φ : FirstOrder.Type L ξ k) (M : Type*) [Tarski.Structure L M] (b : ξ → M) : Prop :=
  ∃ a : Fin k → M, Φ.RealizedBy b a

/-- `M` omits `Φ` with the parameters read as `b`: no tuple of `M` realizes `Φ`.
- [Kay91, §8.1] -/
def Omitted (Φ : FirstOrder.Type L ξ k) (M : Type*) [Tarski.Structure L M] (b : ξ → M) : Prop :=
  ∀ a : Fin k → M, ¬Φ.RealizedBy b a

/-- Every finite subset of `Φ` is realized in `M` with the parameters read as `b`.
- [Kay91, §11.2] -/
def FinitelySatisfied (Φ : FirstOrder.Type L ξ k) (M : Type*) [Tarski.Structure L M]
    (b : ξ → M) : Prop :=
  ∀ s : Finset (Semiformula L ξ k), ↑s ⊆ Φ → Realized (s : Set (Semiformula L ξ k)) M b

/-- `Φ` decides every formula in `M` with the parameters read as `b`: some finite subset of `Φ`
implies the formula or its negation.
- [Kay91, §11.2] -/
def IsComplete (Φ : FirstOrder.Type L ξ k) (b : ξ → M) : Prop :=
  ∀ φ : Semiformula L ξ k, ∃ s : Finset (Semiformula L ξ k), ↑s ⊆ Φ ∧
    ((∀ a, RealizedBy (s : Set (Semiformula L ξ k)) b a → φ.Eval a b) ∨
      ∀ a, RealizedBy (s : Set (Semiformula L ξ k)) b a → ¬φ.Eval a b)

lemma RealizedBy.mono {a : Fin k → M} (h : Φ.RealizedBy b a) (hΨΦ : Ψ ⊆ Φ) : Ψ.RealizedBy b a :=
  fun φ hφ ↦ h φ (hΨΦ hφ)

lemma Realized.mono (h : Φ.Realized M b) (hΨΦ : Ψ ⊆ Φ) : Ψ.Realized M b :=
  h.imp fun _ ha ↦ ha.mono hΨΦ

lemma omitted_iff_not_realized : Φ.Omitted M b ↔ ¬Φ.Realized M b := by
  simp [Omitted, Realized]

lemma Realized.finitelySatisfied (h : Φ.Realized M b) : Φ.FinitelySatisfied M b :=
  fun _ hs ↦ h.mono hs

section theory

open _root_.FFL.Entailment

variable {L : Language.{u}}

/-- `T + Φ(c̄)`: `T` together with the formulas of `Φ`, their variables filled by new constants.
- [Kay91, §8.1] -/
def _root_.FFL.FirstOrder.Theory.addType (T : Theory L) (Φ : FirstOrder.Type L Empty k) :
    Theory (L.add (Language.constant (Fin k))) :=
  T.lMap (Language.Hom.add₁ L (Language.constant (Fin k))) ∪ lift '' Φ

/-- `Φ` is a type over `T`: `T + Φ(c̄)` is consistent.
- [Kay91, §8.1] -/
def IsTypeOver (Φ : FirstOrder.Type L Empty k) (T : Theory L) : Prop :=
  Consistent (T.addType Φ)

/-- `Φ` is a complete type over `T`: `T + Φ(c̄)` is consistent and complete.
- [Kay91, §8.1] -/
def IsCompleteOver (Φ : FirstOrder.Type L Empty k) (T : Theory L) : Prop :=
  Φ.IsTypeOver T ∧ Entailment.Complete (T.addType Φ)

/-- `Φ` is a principal type over `T`: some `ψ` with `T + Φ(c̄) ⊢ ψ(c̄)` implies every formula of `Φ`
over `T`.
- [Kay91, §8.1] -/
def IsPrincipalOver (Φ : FirstOrder.Type L Empty k) (T : Theory L) : Prop :=
  ∃ ψ : Semisentence L k, T.addType Φ ⊢ lift ψ ∧ ∀ φ ∈ Φ, T ⊢ ∀¹* (ψ 🡒 φ)

/-- A type over `T` is realized in some model of `T`, and a set of formulas realized in a model of
`T` is a type over `T`.
- [Kay91, §8.1] -/
lemma isTypeOver_iff_exists_realized {T : Theory L} {Φ : FirstOrder.Type L Empty k} :
    Φ.IsTypeOver T ↔ ∃ N : Tarski.Struc.{u} L, N ⊧* T ∧ Φ.Realized N Empty.elim := by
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
    use strucOfTuple N a
    apply Semantics.modelsSet_iff.mpr
    rintro σ (hσ | ⟨φ, hφ, rfl⟩)
    · exact Semantics.modelsSet_iff.mp (strucOfTuple_models_lMap_image N a hN) hσ
    · exact (strucOfTuple_models_lift_iff N a φ).mpr <| ha φ hφ

/-- A set of formulas with parameters `b` is finitely satisfied in `M` if and only if, with the
parameters read as constants, it is a type over the theory of `(M, b)`.
- [Kay91, §11.2] -/
lemma isTypeOver_theory_iff_finitelySatisfied {ι : Type*} {M : Type*} [Nonempty M]
    [Tarski.Structure L M] {Φ : FirstOrder.Type L ι k} {b : ι → M} :
    IsTypeOver (liftParameters '' Φ) (Semantics.theory (strucOfTuple M b)) ↔
      Φ.FinitelySatisfied M b := by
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
    obtain ⟨t, htΦ, htfin, ht⟩ := Set.exists_subset_image_finite_and
      (f := lift ∘ liftParameters) (s := Φ) (p := fun u ↦ F ⊆ A ∪ u) |>.mp <| by
        use F \ A
        and_intros
        · intro σ ⟨hσF, hσA⟩
          simpa [Set.image_image] using (hF hσF).resolve_left hσA
        · exact Set.Finite.sdiff hfin
        · intro σ hσ
          by_cases hσA : σ ∈ A
          · exact Or.inl hσA
          · exact Or.inr ⟨hσ, hσA⟩
    obtain ⟨a, ha⟩ := h htfin.toFinset (by simpa using htΦ)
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

end theory

end «Type»

/-! ## Recursive saturation -/

section

variable [L.Encodable]

/-- The set of codes of the formulas of `Φ` is recursive.
- [Kay91, §11.2] -/
def «Type».IsRecursive {ξ : Type*} [Encodable ξ] {k : ℕ} (Φ : FirstOrder.Type L ξ k) : Prop :=
  ComputablePred (· ∈ Encodable.encode '' Φ)

variable (M : Type*) [Tarski.Structure L M]

variable (L) in
/-- Every finitely satisfied recursive type over `M` with finitely many parameters is realized in
`M`.
- [Kay91, §11.2] -/
def RecursivelySaturated : Prop :=
  ∀ (k m : ℕ) (Φ : FirstOrder.Type L (Fin m) k) (b : Fin m → M),
    Φ.IsRecursive → Φ.FinitelySatisfied M b → Φ.Realized M b

/-- Every finitely satisfied recursive type over `M` of prenex `𝚺 n` formulas with finitely
many parameters is realized in `M`.
- [Kay91, §11.2] -/
def SigmaRecursivelySaturated (ℬ : Bounding L) (n : ℕ) : Prop :=
  ∀ (k m : ℕ) (Φ : FirstOrder.Type L (Fin m) k) (b : Fin m → M),
    (∀ φ ∈ Φ, ℬ.PrenexHierarchy 𝚺 n φ) → Φ.IsRecursive → Φ.FinitelySatisfied M b →
      Φ.Realized M b

end

end FFL.FirstOrder
