module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.Provable

/-! # Fixed points over `𝗘𝗔` -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace EA

open _root_.FFL.FirstOrder.Arithmetic.EA.Bootstrapping
  _root_.FFL.FirstOrder.Arithmetic.EA.Bootstrapping.Arithmetic

variable {k : ℕ}

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

lemma substNumeral_natCast_quote (σ π : ArithmeticSemisentence 1) :
    substNumeral ((⌜σ⌝ : ℕ) : V) ((⌜π⌝ : ℕ) : V) =
      ((⌜(σ/[⌜π⌝] : ArithmeticSentence)⌝ : ℕ) : V) := by
  simpa [Arithmetic.Bootstrapping.Arithmetic.substNumeral_app_quote] using
    natCast_apply_of_defined (V := V) (f := fun v ↦ substNumeral (v 0) (v 1))
      (g := fun v ↦ Arithmetic.Bootstrapping.Arithmetic.substNumeral (v 0) (v 1))
      substNumeral.defined Arithmetic.Bootstrapping.Arithmetic.substNumeral.defined ![⌜σ⌝, ⌜π⌝]

lemma substNumerals_natCast_quote (σ : ArithmeticSemisentence k)
    (π : Fin k → ArithmeticSemisentence k) :
    substNumerals ((⌜σ⌝ : ℕ) : V) (fun i ↦ ((⌜π i⌝ : ℕ) : V)) =
      ((⌜((Rew.subst fun i ↦ ⌜π i⌝) ▹ σ : ArithmeticSentence)⌝ : ℕ) : V) := by
  simpa [Arithmetic.Bootstrapping.Arithmetic.substNumerals_app_quote_quote] using
    natCast_apply_of_defined (V := V) (f := fun v ↦ substNumerals (v 0) (v ·.succ))
      (g := fun v ↦ Arithmetic.Bootstrapping.Arithmetic.substNumerals (v 0) (v ·.succ))
      substNumerals.defined Arithmetic.Bootstrapping.Arithmetic.substNumerals.defined
      (⌜σ⌝ :> fun i ↦ ⌜π i⌝)

end

variable {T : ArithmeticTheory} [𝗘𝗔 ⪯ T]

/-- The diagonal lemma over `𝗘𝗔`. -/
theorem diagonal (θ : ArithmeticSemisentence 1) : T ⊢ fixedpoint θ 🡘 θ/[⌜fixedpoint θ⌝] :=
  haveI : 𝗘𝗤 _ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance inferInstance
  complete.{0} T _ fun (V : Type) _ _ ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 := ModelsTheory.of_provably_subtheory V 𝗘𝗔 T inferInstance
    suffices V ⊧/![] (fixedpoint θ) ↔ V ⊧/![((⌜fixedpoint θ⌝ : ℕ) : V)] θ by
      simpa [models_iff, Matrix.constant_eq_singleton, val_quote_eq_natCast]
    let t : V := ((⌜diag θ⌝ : ℕ) : V)
    calc
      V ⊧/![] (fixedpoint θ)
    _ ↔ V ⊧/![t] (diag θ)                        := by
      simp [fixedpoint, t, val_quote_eq_natCast]
    _ ↔ V ⊧/![substNumeral t t] θ                := by simp [diag]
    _ ↔ V ⊧/![((⌜fixedpoint θ⌝ : ℕ) : V)] θ      := by rw [substNumeral_natCast_quote]; rfl

/-- The simultaneous diagonal lemma over `𝗘𝗔`. -/
theorem multidiagonal (θ : Fin k → ArithmeticSemisentence k) {i : Fin k} :
    T ⊢ multifixedpoint θ i 🡘 (Rew.subst fun j ↦ ⌜multifixedpoint θ j⌝) ▹ (θ i) :=
  haveI : 𝗘𝗤 _ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance inferInstance
  complete.{0} T _ fun (V : Type) _ _ ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 := ModelsTheory.of_provably_subtheory V 𝗘𝗔 T inferInstance
    suffices V ⊧/![] (multifixedpoint θ i) ↔
        V ⊧/(fun i ↦ ((⌜multifixedpoint θ i⌝ : ℕ) : V)) (θ i) by
      simpa [models_iff, Function.comp_def, Matrix.empty_eq, val_quote_eq_natCast]
    let t : Fin k → V := fun i ↦ ((⌜multidiag (θ i)⌝ : ℕ) : V)
    calc
      V ⊧/![] (multifixedpoint θ i)
        ↔ V ⊧/t (multidiag (θ i))                                 := by
          simp [t, multifixedpoint, Function.comp_def, val_quote_eq_natCast]
      _ ↔ V ⊧/(fun i ↦ substNumerals (t i) t) (θ i)               := by
          simp [multidiag, ← funext_iff, Function.comp_def]
      _ ↔ V ⊧/(fun i ↦ ((⌜multifixedpoint θ i⌝ : ℕ) : V)) (θ i) := by
          simp [t, substNumerals_natCast_quote, multifixedpoint]

/-- The simultaneous diagonal lemma over `𝗘𝗔` with pairwise distinct fixed points. -/
theorem exclusiveMultidiagonal (θ : Fin k → ArithmeticSemisentence k) {i : Fin k} :
    T ⊢ exclusiveMultifixedpoint θ i 🡘
      (Rew.subst fun j ↦ ⌜exclusiveMultifixedpoint θ j⌝) ▹ θ i := by
  have : T ⊢ exclusiveMultifixedpoint θ i 🡘
      ((Rew.subst fun j ↦ ⌜exclusiveMultifixedpoint θ j⌝) ▹ θ i).padding ↑i := by
    simpa using! multidiagonal (T := T) (fun j ↦ (θ j).padding j) (i := i)
  exact Entailment.E_trans this (Entailment.padding_iff _ _)

end EA
end FFL.FirstOrder.Arithmetic
