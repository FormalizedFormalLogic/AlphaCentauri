module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.FixedPoint
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.D3
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.ElementaryProvable
public import Foundation.FirstOrder.Incompleteness.StandardProvability

/-! # Provability over `𝗘𝗔` -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open ProvabilityAbstraction

noncomputable instance : Diagonalization 𝗘𝗔 where
  fixedpoint := fixedpoint
  diag θ := EA.diagonal θ

namespace ElementaryArithmetic

open EA EA.Bootstrapping EA.Bootstrapping.Arithmetic Theory.ElementaryPresented

attribute [local instance] toΔ₁ locallyDelta0Axioms

variable {T : ArithmeticTheory} [T.ElementaryPresented]

lemma models_elementaryProvable_iff_provable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
    {σ : ArithmeticSentence} :
    V↓[ℒₒᵣ] ⊧ T.elementaryProvable.val/[⌜σ⌝] ↔ Provable T ((⌜σ⌝ : ℕ) : V) := by
  rw [← exists_elementaryProvableMatrix_iff_provable T V, models_iff, Theory.elementaryProvable_val]
  simp only [Semiformula.eval_rew, Function.comp_def]
  simp [val_quote_eq_natCast, Matrix.constant_eq_singleton]

/-- Provable `𝚺₁`-completeness over `𝗘𝗔`.
- [AB05, Proposition 16 (i)] -/
theorem provable_sigma1_complete [𝗣𝗔⁻ ⪯ T] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ) : 𝗘𝗔 ⊢ σ 🡒 T.elementaryProvable.val/[⌜σ⌝] :=
  complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    apply Semantics.Imp.models_imply.mpr
    intro h
    apply models_elementaryProvable_iff_provable.mpr
    have := sigma1_complete_of_prenexHierarchy (T := T) hσ (v := ![])
      (by simpa [models_iff] using h)
    rwa [substNumerals, EA.matrixToVec_nil,
      subst_eq_self (by simpa using isSemiformula_natCast_quote (V := V) σ) (by simp) (by simp)]
      at this

variable (T) in
/-- The provability predicate `T.elementaryProvable` over `𝗘𝗔`. -/
noncomputable def _root_.FFL.FirstOrder.Theory.elementaryProvability : Provability 𝗘𝗔 T where
  prov := T.elementaryProvable.val
  bew_def h := complete.{0} 𝗘𝗔 _ fun _ _ _ ↦
    models_elementaryProvable_iff_provable.mpr (provable_natCast_quote_of_provable h)

lemma elementaryProvability_def (σ : ArithmeticSentence) :
    T.elementaryProvability σ = T.elementaryProvable.val/[⌜σ⌝] := rfl

lemma elementaryProvability_prenexHierarchy (σ : ArithmeticSentence) :
    ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 (T.elementaryProvability σ) :=
  Bounding.PrenexHierarchy.exs
    (Bounding.PrenexHierarchy.zero_iff_bounded.mpr (T.elementaryProvableMatrix.bounded.rew _))

instance : T.elementaryProvability.HBL2 := ⟨complete.{0} 𝗘𝗔 _ fun _ _ _ ↦ by
  apply Semantics.Imp.models_imply.mpr
  intro h₁
  apply Semantics.Imp.models_imply.mpr
  intro h₂
  exact models_elementaryProvable_iff_provable.mpr <| modus_ponens_sentence
    (models_elementaryProvable_iff_provable.mp h₁) (models_elementaryProvable_iff_provable.mp h₂)⟩

instance [𝗣𝗔⁻ ⪯ T] : T.elementaryProvability.HBL3 :=
  ⟨provable_sigma1_complete (elementaryProvability_prenexHierarchy _)⟩

instance [𝗣𝗔⁻ ⪯ T] : T.elementaryProvability.HBL where

instance : T.elementaryProvability.SoundOn ℕ := ⟨(models_elementaryProvable_iff T).mp⟩

instance [T.SoundOnHierarchy 𝚺 1] : T.elementaryProvability.Kreisel := ⟨fun h ↦
  T.elementaryProvability.sound_on <| T.soundOnHierarchy 𝚺 1 h
    (elementaryProvability_prenexHierarchy _).hierarchy⟩

section

variable [𝗘𝗔 ⪯ T]

/-- Löb's theorem over `𝗘𝗔`.
- [AB05, Theorem 18] -/
theorem löb_theorem {σ : ArithmeticSentence} : T ⊢ T.elementaryProvability σ 🡒 σ → T ⊢ σ :=
  haveI : 𝗣𝗔⁻ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance inferInstance
  ProvabilityAbstraction.löb_theorem

variable (T)

/-- Gödel's second incompleteness theorem over `𝗘𝗔`: a consistent `T` does not prove its own
consistency.
- [AB05, Theorem 19 (i)] -/
theorem consistent_unprovable [Entailment.Consistent T] : T ⊬ T.elementaryProvability.con :=
  haveI : 𝗣𝗔⁻ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance inferInstance
  ProvabilityAbstraction.con_unprovable

/-- A `𝚺₁`-sound `T` does not refute its own consistency.
- [AB05, Theorem 19 (ii)] -/
theorem inconsistent_unprovable [T.SoundOnHierarchy 𝚺 1] : T ⊬ ∼T.elementaryProvability.con :=
  haveI : 𝗣𝗔⁻ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance inferInstance
  ProvabilityAbstraction.con_unrefutable

end

end ElementaryArithmetic

end FFL.FirstOrder.Arithmetic
