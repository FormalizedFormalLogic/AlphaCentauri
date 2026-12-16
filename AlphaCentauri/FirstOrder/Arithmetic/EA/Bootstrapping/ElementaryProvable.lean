module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.EA.IteratedExponentialBound
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1
/-! # Provability as a strict `𝚺ᴬ₁` formula over `𝗘𝗔` -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open Arithmetic Bounding

namespace Theory

open ElementaryPresented

variable (T : ArithmeticTheory) [T.ElementaryPresented]

lemma ElementaryPresented.proof_properOn (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] :
    letI := toΔ₁ T; (Bootstrapping.proof T).ProperOn V :=
  letI := toΔ₁ T
  haveI := locallyDelta0Axioms T (V := V)
  HierarchySymbol.Defined.proper (R := fun v ↦ EA.Bootstrapping.Proof T (v 0) (v 1))

/-- A bounded formula `π₀(w, d, x)` such that, in every model of `𝗘𝗔`, `∃ w, π₀(w, d, x)` holds if
and only if `d` is a proof of `x` in `T`. -/
noncomputable def elementaryProofMatrix : ℬ[<, ℒₒᵣ].Semisentence 3 :=
  letI := toΔ₁ T
  (exists_strictSigma1_matrix_of_properOn (Bootstrapping.proof T) (proof_properOn T)).choose

/-- A bounded formula `θ(y, x)` such that, in every model of `𝗘𝗔`, `∃ y, θ(y, x)` holds if and only
if `x` is provable in `T`. -/
noncomputable def elementaryProvableMatrix : ℬ[<, ℒₒᵣ].Semisentence 2 :=
  ⟨“y x. ∃ d < y, ∃ w < y, !(elementaryProofMatrix T).val w d x”,
    (Hierarchy.zero_iff_bounded (Γ := 𝚺)).mp <| by
      simp [Hierarchy.zero_iff_bounded.mpr (elementaryProofMatrix T).bounded]⟩

/-- The provability predicate `∃ y, θ(y, x)` of an elementary presented theory `T`.
- [AB05, §3.2] -/
noncomputable def elementaryProvable : 𝚺ᴬ₁.Semisentence 1 :=
  .mkSigma (∃¹ (elementaryProvableMatrix T).val)

lemma elementaryProvable_val : (elementaryProvable T).val = ∃¹ (elementaryProvableMatrix T).val :=
  rfl

lemma exists_elementaryProofMatrix_iff_proof (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
    (d x : V) : letI := toΔ₁ T; haveI := locallyDelta0Axioms T (V := V)
    (∃ w, (elementaryProofMatrix T).val.Evalb ![w, d, x]) ↔ EA.Bootstrapping.Proof T d x := by
  let := toΔ₁ T
  have := locallyDelta0Axioms T (V := V)
  have : (Bootstrapping.proof T).val.Evalb ![d, x] ↔
      ∃ w, (elementaryProofMatrix T).val.Evalb (w :> ![d, x]) :=
    ((exists_strictSigma1_matrix_of_properOn _ (proof_properOn T)).choose_spec.choose_spec V
      ![d, x]).1
  simpa using this.symm

end Theory

namespace Arithmetic

open Theory ElementaryPresented

variable (T : ArithmeticTheory) [T.ElementaryPresented]

/-- In every model of `𝗘𝗔`, `∃ y, θ(y, x)` holds if and only if `x` is provable in `T`, for the
`𝚫ᴬ₁` presentation of `T` given by its elementary presentation.
- [AB05, §3.2]
- [HP98, §V.3(g)] -/
theorem ElementaryArithmetic.exists_elementaryProvableMatrix_iff_provable (V : Type)
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (x : V) :
    letI := toΔ₁ T; haveI := locallyDelta0Axioms T (V := V)
    (∃ y, (elementaryProvableMatrix T).val.Evalb ![y, x]) ↔ EA.Bootstrapping.Provable T x := by
  let := toΔ₁ T
  have := locallyDelta0Axioms T (V := V)
  have hθ (y : V) : (elementaryProvableMatrix T).val.Evalb ![y, x] ↔
      ∃ d < y, ∃ w < y, (elementaryProofMatrix T).val.Evalb ![w, d, x] := by
    simp [elementaryProvableMatrix, Function.comp_def, Semiterm.val_comp_vecCons,
      Matrix.constant_eq_singleton]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨d, -, w, -, h⟩ := (hθ y).mp hy
    exact ⟨d, (exists_elementaryProofMatrix_iff_proof T V d x).mp ⟨w, h⟩⟩
  · rintro ⟨d, hd⟩
    obtain ⟨w, hw⟩ := (exists_elementaryProofMatrix_iff_proof T V d x).mpr hd
    use d + w + 1
    apply (hθ _).mpr
    use d
    and_intros
    · exact lt_of_le_of_lt le_self_add (lt_add_one _)
    · use w
      exact ⟨lt_of_le_of_lt le_add_self (lt_add_one _), hw⟩

/-- `T.elementaryProvable` holds of `⌜σ⌝` in `ℕ` if and only if `T` proves `σ`. -/
theorem models_elementaryProvable_iff {σ : ArithmeticSentence} :
    ℕ↓[ℒₒᵣ] ⊧ (elementaryProvable T).val/[⌜σ⌝] ↔ T ⊢ σ := by
  let := toΔ₁ T
  have := locallyDelta0Axioms T (V := ℕ)
  calc
    _ ↔ ∃ y, (elementaryProvableMatrix T).val.Evalb ![y, (⌜σ⌝ : ℕ)] := by
      rw [models_iff, elementaryProvable_val, Semiformula.eval_substs]
      simp
    _ ↔ EA.Bootstrapping.Provable T (⌜σ⌝ : ℕ) :=
      ElementaryArithmetic.exists_elementaryProvableMatrix_iff_provable T ℕ _
    _ ↔ (Bootstrapping.provable T).val.Evalb ![(⌜σ⌝ : ℕ)] := by simp
    _ ↔ T ⊢ σ := (Bootstrapping.Provable.defined.df ![(⌜σ⌝ : ℕ)]).trans
      Bootstrapping.provable_iff_provable

end Arithmetic

end FFL.FirstOrder
