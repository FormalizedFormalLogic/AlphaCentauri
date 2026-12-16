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

open EA EA.Bootstrapping EA.Bootstrapping.Arithmetic

section matrix

variable {T : ArithmeticTheory} [T.Δ₁]
  [∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔], LocallyDelta0Axioms T V]
  (θ : ℬ[<, ℒₒᵣ].Semisentence 2)
  (hθ : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (x : V),
    (∃ y, θ.val.Evalb ![y, x]) ↔ Provable T x)

include hθ in
lemma models_provable_iff {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
    (σ : ArithmeticSentence) :
    V ⊧/![] ((∃¹ θ.val : ArithmeticSemisentence 1)/[⌜σ⌝]) ↔ Provable T ((⌜σ⌝ : ℕ) : V) := by
  rw [← hθ V]
  simp only [Semiformula.eval_rew, Function.comp_def]
  simp [val_quote_eq_natCast, Matrix.constant_eq_singleton]

include hθ in
theorem provable_sigma1_complete_of_matrix [𝗣𝗔⁻ ⪯ T] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ) :
    𝗘𝗔 ⊢ σ 🡒 (∃¹ θ.val : ArithmeticSemisentence 1)/[⌜σ⌝] :=
  complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    apply Semantics.Imp.models_imply.mpr
    intro h
    rw [models_iff]
    apply (models_provable_iff θ hθ σ).mpr
    have := sigma1_complete_of_prenexHierarchy (T := T) hσ (v := ![])
      (by simpa [models_iff] using h)
    rwa [substNumerals, EA.matrixToVec_nil,
      subst_eq_self (by simpa using isSemiformula_natCast_quote (V := V) σ) (by simp) (by simp)]
      at this

/-- The provability predicate `∃ y, θ(y, x)` over `𝗘𝗔`. -/
noncomputable def matrixProvability : Provability 𝗘𝗔 T where
  prov := ∃¹ θ.val
  bew_def {σ} h := complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
    rw [models_iff]
    exact (models_provable_iff θ hθ σ).mpr (provable_natCast_quote_of_provable h)

lemma models_matrixProvability_iff {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
    {σ : ArithmeticSentence} :
    V↓[ℒₒᵣ] ⊧ matrixProvability θ hθ σ ↔ Provable T ((⌜σ⌝ : ℕ) : V) := by
  rw [models_iff]
  exact models_provable_iff θ hθ σ

lemma matrixProvability_prenexHierarchy (σ : ArithmeticSentence) :
    ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 (matrixProvability θ hθ σ) :=
  Bounding.PrenexHierarchy.exs (Bounding.PrenexHierarchy.zero_iff_bounded.mpr (θ.bounded.rew _))

instance : (matrixProvability θ hθ).HBL2 := ⟨complete.{0} 𝗘𝗔 _ fun V _ _ ↦ by
  simp only [Semantics.Imp.models_imply, models_matrixProvability_iff]
  exact modus_ponens_sentence⟩

instance [𝗣𝗔⁻ ⪯ T] : (matrixProvability θ hθ).HBL3 :=
  ⟨provable_sigma1_complete_of_matrix θ hθ (matrixProvability_prenexHierarchy θ hθ _)⟩

instance [𝗣𝗔⁻ ⪯ T] : (matrixProvability θ hθ).HBL where

instance : (matrixProvability θ hθ).SoundOn ℕ := ⟨fun {σ} h ↦ by
  replace h : Provable T (⌜σ⌝ : ℕ) := by simpa using (models_matrixProvability_iff θ hθ).mp h
  replace h := (Bounding.HierarchySymbol.Defined.iff
    (h := EA.Bootstrapping.Provable.defined (T := T) (V := ℕ)) (v := ![(⌜σ⌝ : ℕ)])).mpr h
  exact Arithmetic.Bootstrapping.provable_iff_provable.mp <| (Bounding.HierarchySymbol.Defined.iff
    (h := Arithmetic.Bootstrapping.Provable.defined (T := T) (V := ℕ)) (v := ![(⌜σ⌝ : ℕ)])).mp h⟩

instance [T.SoundOnHierarchy 𝚺 1] : (matrixProvability θ hθ).Kreisel := ⟨fun h ↦
  (matrixProvability θ hθ).sound_on <| T.soundOnHierarchy 𝚺 1 h
    (matrixProvability_prenexHierarchy θ hθ _).hierarchy⟩

end matrix

open Theory.ElementaryPresented

variable (T : ArithmeticTheory) [T.ElementaryPresented]

/-- The provability predicate `T.elementaryProvable` over `𝗘𝗔`. -/
noncomputable def _root_.FFL.FirstOrder.Theory.elementaryProvability : Provability 𝗘𝗔 T :=
  letI := toΔ₁ T
  haveI := fun V [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] ↦ locallyDelta0Axioms T (V := V)
  matrixProvability (T.elementaryProvableMatrix) (exists_elementaryProvableMatrix_iff_provable T)

variable {T}

lemma elementaryProvability_def (σ : ArithmeticSentence) :
    T.elementaryProvability σ = T.elementaryProvable.val/[⌜σ⌝] := rfl

/-- Provable `𝚺₁`-completeness over `𝗘𝗔`.
- [AB05, Proposition 16 (i)] -/
theorem provable_sigma1_complete [𝗣𝗔⁻ ⪯ T] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ) : 𝗘𝗔 ⊢ σ 🡒 T.elementaryProvable.val/[⌜σ⌝] :=
  letI := toΔ₁ T
  haveI := fun V [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] ↦ locallyDelta0Axioms T (V := V)
  provable_sigma1_complete_of_matrix _ (exists_elementaryProvableMatrix_iff_provable T) hσ

instance : T.elementaryProvability.HBL2 :=
  letI := toΔ₁ T
  haveI := fun V [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] ↦ locallyDelta0Axioms T (V := V)
  inferInstanceAs (matrixProvability _ (exists_elementaryProvableMatrix_iff_provable T)).HBL2

instance [𝗣𝗔⁻ ⪯ T] : T.elementaryProvability.HBL3 :=
  letI := toΔ₁ T
  haveI := fun V [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] ↦ locallyDelta0Axioms T (V := V)
  inferInstanceAs (matrixProvability _ (exists_elementaryProvableMatrix_iff_provable T)).HBL3

instance [𝗣𝗔⁻ ⪯ T] : T.elementaryProvability.HBL where

instance : T.elementaryProvability.SoundOn ℕ :=
  letI := toΔ₁ T
  haveI := fun V [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] ↦ locallyDelta0Axioms T (V := V)
  inferInstanceAs ((matrixProvability _ (exists_elementaryProvableMatrix_iff_provable T)).SoundOn ℕ)

instance [T.SoundOnHierarchy 𝚺 1] : T.elementaryProvability.Kreisel :=
  letI := toΔ₁ T
  haveI := fun V [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] ↦ locallyDelta0Axioms T (V := V)
  inferInstanceAs (matrixProvability _ (exists_elementaryProvableMatrix_iff_provable T)).Kreisel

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
