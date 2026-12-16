module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.Syntax.Formula.Functions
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

/-- `T` is elementary presented by the bounded formula `ax`: for `b` the `height`-th iterate of
`x ↦ 2 ^ x` at the code of `φ`, `ax(⌜φ⌝, b)` holds in `ℕ` if and only if `φ` is an axiom of `T`.
- [AB05, §3.2] -/
class ElementaryPresented (T : ArithmeticTheory) where
  ax : ℬ[<, ℒₒᵣ].Semisentence 2
  height : ℕ
  mem_iff : ∀ (φ : Proposition ℒₒᵣ) (b : ℕ), IteratedExponential height (⌜φ⌝ : ℕ) b →
    (ℕ ⊧/![⌜φ⌝, b] ax.val ↔ ∃ σ ∈ T, φ = σ)

namespace ElementaryPresented

variable (T : ArithmeticTheory) [T.ElementaryPresented]

/-- The `𝚫ᴬ₁` formula of the axioms of an elementary presented theory. -/
noncomputable def axiomsDef : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. ∃ b, !(iteratedExponentialDef (height T)) x b ∧ !(ax T).val x b”)
  (.mkPi “x. ∀ b, !(iteratedExponentialDef (height T)) x b → !(ax T).val x b”)

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private lemma exists_iteratedExponential_iff (P : V → Prop) (x : V) (k : ℕ) :
    (∃ b, IteratedExponential k x b ∧ P b) ↔ P (Exp.exp^[k] x) := by
  constructor
  · rintro ⟨b, hb, h⟩
    obtain rfl := hb.uniq (EA.iteratedExponential_iterate x k)
    exact h
  · intro h
    exact ⟨_, EA.iteratedExponential_iterate x k, h⟩

private lemma forall_iteratedExponential_iff (P : V → Prop) (x : V) (k : ℕ) :
    (∀ b, IteratedExponential k x b → P b) ↔ P (Exp.exp^[k] x) := by
  constructor
  · intro h
    exact h _ (EA.iteratedExponential_iterate x k)
  · intro h b hb
    obtain rfl := hb.uniq (EA.iteratedExponential_iterate x k)
    exact h

lemma models_axiomsDef_iff (x : V) :
    V ⊧/![x] (axiomsDef T).val ↔ (ax T).val.Evalb ![x, Exp.exp^[height T] x] := by
  simpa [axiomsDef, (IteratedExponential.defined _).iff] using
    exists_iteratedExponential_iff (fun b ↦ (ax T).val.Evalb ![x, b]) x (height T)

lemma axiomsDef_properOn : (axiomsDef T).ProperOn V := by
  intro e
  simp [axiomsDef, (IteratedExponential.defined _).iff,
    exists_iteratedExponential_iff (fun b ↦ (ax T).val.Evalb ![e 0, b]),
    forall_iteratedExponential_iff (fun b ↦ (ax T).val.Evalb ![e 0, b])]

end

/-- The `𝚫ᴬ₁` presentation given by an elementary presentation. Not an instance, as it would
conflict with the `Theory.Δ₁` instances of `𝗜𝚺 n` and `𝗣𝗔`.
- [AB05, §3.2] -/
noncomputable abbrev toΔ₁ : T.Δ₁ where
  ch := axiomsDef T
  mem_iff φ := (models_axiomsDef_iff T _).trans <| mem_iff φ _ (EA.iteratedExponential_iterate _ _)
  isDelta1 := HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
    fun _ _ _ ↦ axiomsDef_properOn T

/-- In every model of `𝗘𝗔`, the axioms of an elementary presented theory are locally `𝚺ᴬ₀`.
- [AB05, §3.2] -/
lemma locallyDelta0Axioms {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] :
    letI := toΔ₁ T; EA.LocallyDelta0Axioms T V :=
  letI := toΔ₁ T
  { properOn := axiomsDef_properOn T
    locallyDelta0 := by
      have := (EA.LocallyDelta0.of_definable (R := fun w : Fin 2 → V ↦ (ax T).val.Evalb w)
        (definable_of_hierarchy ((Hierarchy.zero_iff_bounded (Γ := 𝚺)).mpr (ax T).bounded)
          Empty.elim)).comp₂
        (EA.LocallyDelta0Function.var 0) (EA.LocallyDelta0Function.exp_iterate (height T))
      exact this.of_iff fun v ↦ models_axiomsDef_iff T (v 0) }

end ElementaryPresented

end FFL.FirstOrder.Theory
