module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.EA.ExponentialLanguage
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-!
# Theories whose axioms are locally `𝚺ᴬ₀` in models of `𝗘𝗔`
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic
namespace EA

open Bounding

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- In the model `V` of `𝗘𝗔`, the `𝚺` and `𝚷` parts of the `𝚫ᴬ₁` formula of
the axioms of `T` agree, and the codes of the axioms form a locally `𝚺ᴬ₀` set. -/
class LocallyDelta0Axioms (T : Theory L) [T.Δ₁] (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] : Prop where
  properOn : T.Δ₁ch.ProperOn V
  locallyDelta0 : LocallyDelta0Pred fun x : V ↦ x ∈ T.Δ₁Class

namespace LocallyDelta0Axioms

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] {T U : Theory L}

instance empty : LocallyDelta0Axioms (∅ : Theory L) V where
  properOn := HierarchySymbol.Semiformula.ProperOn.falsum
  locallyDelta0 := (LocallyDelta0.of_definable (R := fun _ : Fin 1 → V ↦ False)
    (by definability)).of_iff fun v ↦ by
      change V ⊧/![v 0] (⊥ : 𝚫ᴬ₁.Semisentence 1).val ↔ False
      simp

instance singleton (φ : Sentence L) : LocallyDelta0Axioms ({φ} : Theory L) V where
  properOn := by intro e; rfl
  locallyDelta0 := (LocallyDelta0.of_definable
    (R := fun v : Fin 1 → V ↦ v 0 = (Encodable.encode φ : V)) (by definability)).of_iff
      fun v ↦ by simp [Theory.Δ₁Class, numeral_eq_natCast]

/-- The class is preserved by the union of the `𝚫ᴬ₁` formulas. -/
lemma add (dT : T.Δ₁) (dU : U.Δ₁) [hT : @LocallyDelta0Axioms L _ _ T dT V _ _]
    [hU : @LocallyDelta0Axioms L _ _ U dU V _ _] :
    @LocallyDelta0Axioms L _ _ (T ∪ U) (dT.add dU) V _ _ := by
  let := dT
  let := dU
  exact ⟨hT.properOn.or hU.properOn,
    (hT.locallyDelta0.or hU.locallyDelta0).of_iff fun _ ↦ Theory.Δ₁Class.mem_union⟩

instance union [T.Δ₁] [U.Δ₁] [LocallyDelta0Axioms T V] [LocallyDelta0Axioms U V] :
    LocallyDelta0Axioms (T ∪ U) V :=
  add inferInstance inferInstance

/-- The class is preserved by rewriting the theory along an equality. -/
lemma ofEq (dT : T.Δ₁) (h : T = U) [hT : @LocallyDelta0Axioms L _ _ T dT V _ _] :
    @LocallyDelta0Axioms L _ _ U (dT.ofEq h) V _ _ := by
  subst h
  exact hT

lemma ofList (l : List (Sentence L)) :
    @LocallyDelta0Axioms L _ _ {φ | φ ∈ l} (Theory.Δ₁.ofList l) V _ _ := by
  induction l with
  | nil => exact ofEq (V := V) Theory.Δ₁.empty _
  | cons φ l ih =>
    have := add (V := V) (Theory.Δ₁.singleton φ) (Theory.Δ₁.ofList l)
    exact ofEq (V := V) _ _

instance ofFinite (T : Theory L) (h : Set.Finite T) :
    @LocallyDelta0Axioms L _ _ T (Theory.Δ₁.ofFinite T h) V _ _ :=
  haveI := ofList (V := V) h.toFinset.toList
  ofEq (V := V) _ _

instance insert {φ : Sentence L} [T.Δ₁] [LocallyDelta0Axioms T V] :
    LocallyDelta0Axioms (insert φ T) V :=
  haveI := add (V := V) (T := T) inferInstance (Theory.Δ₁.singleton φ)
  ofEq (V := V) _ (by ext; simp)

end LocallyDelta0Axioms

end EA
end FFL.FirstOrder.Arithmetic

namespace FFL.FirstOrder.Theory

open Arithmetic Bounding
open scoped Arithmetic.EA

/-- `T` is elementary presented by the bounded formula `ax` of `ℒₑₓₚ`: `ax(⌜φ⌝)` holds in `ℕ`, with
`exp` read as `x ↦ 2 ^ x`, if and only if `φ` is an axiom of `T`.
- [AB05, §3.2] -/
class ElementaryPresented (T : ArithmeticTheory) where
  ax : ℬ[<, ℒₑₓₚ].Semisentence 1
  mem_iff : ∀ φ : Proposition ℒₒᵣ, ℕ ⊧/![⌜φ⌝] ax.val ↔ ∃ σ ∈ T, φ = σ

namespace ElementaryPresented

variable (T : ArithmeticTheory) [T.ElementaryPresented]

/-- The `𝚫ᴬ₁` presentation given by an elementary presentation. -/
noncomputable abbrev toΔ₁ : T.Δ₁ where
  ch := EA.expDelta1 (ax T)
  mem_iff φ := (EA.eval_expDelta1 (ax T) ![⌜φ⌝]).trans (mem_iff φ)
  isDelta1 := HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
    fun _ _ _ ↦ EA.expDelta1_properOn (ax T)

/-- In every model of `𝗘𝗔`, the axioms of an elementary presented theory are locally `𝚺ᴬ₀`. -/
lemma locallyDelta0Axioms {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] :
    letI := toΔ₁ T; EA.LocallyDelta0Axioms T V :=
  letI := toΔ₁ T
  { properOn := EA.expDelta1_properOn (ax T)
    locallyDelta0 := (EA.LocallyDelta0.of_oRingExp (ax T)).of_iff fun v ↦ by
      rw [← EA.eval_expDelta1 (ax T) v, Matrix.fun_eq_vec_one v]
      rfl }

variable {T} {U : ArithmeticTheory}

/-- A finite extension of an elementary presented theory is elementary presented.
- [AB05, §3.2] -/
noncomputable instance insert (σ : ArithmeticSentence) : (insert σ T).ElementaryPresented where
  ax := ⟨“x. !(ax T).val x ∨ x = ↑(Encodable.encode σ)”, by
    simp [(ax T).bounded, Semiformula.Operator.eq_def]⟩
  mem_iff φ := by
    have h : (⌜φ⌝ : ℕ) = Encodable.encode σ ↔ φ = σ := by simp [Semiformula.quote_eq_encode]
    simp [mem_iff, h, or_comm]

noncomputable instance union [U.ElementaryPresented] : (T ∪ U).ElementaryPresented where
  ax := ⟨“x. !(ax T).val x ∨ !(ax U).val x”, by simp [(ax T).bounded, (ax U).bounded]⟩
  mem_iff φ := by simp [mem_iff, or_and_right, exists_or]

/-- A finite theory is elementary presented. -/
noncomputable abbrev ofFinite (T : ArithmeticTheory) (h : Set.Finite T) :
    T.ElementaryPresented where
  ax := ⟨(h.toFinset.toList.map fun σ ↦ “x. x = ↑(Encodable.encode σ)”).disj, by
    induction h.toFinset.toList with
    | nil => simp
    | cons σ l ih => exact .or (by simp [Semiformula.Operator.eq_def]) ih⟩
  mem_iff φ := by simp [Semiformula.quote_eq_encode]

end ElementaryPresented

end FFL.FirstOrder.Theory
