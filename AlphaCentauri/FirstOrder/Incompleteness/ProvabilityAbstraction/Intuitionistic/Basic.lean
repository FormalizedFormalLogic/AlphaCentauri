module

public import Foundation.FirstOrder.Syntax.Classical.Operator
public import Foundation.FirstOrder.Syntax.Intuitionistic.Rew
public import Foundation.Propositional.Entailment.Int

@[expose] public section
/-!
# Abstract provability and incompleteness over intuitionistic first-order logic

Provability predicates on intuitionistic sentences, their derivability conditions, the
diagonalization property, and Gödel's incompleteness theorems and Löb's theorem for them.
-/

namespace FFL

open FFL.Entailment

namespace FirstOrder

/-- Gödel numbering of the sentences of `L` by the terms of `L₀`. -/
abbrev Language.ReferenceableByᵢ (L L₀ : Language) :=
  Semiterm.Operator.GödelNumber L₀ (Sentenceᵢ L)

namespace ProvabilityAbstraction

variable {L₀ L : Language} {S₀ S : Type*}
  [Entailment S₀ (Sentenceᵢ L₀)] [Entailment S (Sentenceᵢ L)]

/-- A provability predicate of `𝓢` over `𝓢₀`. -/
structure Provabilityᵢ [L.ReferenceableByᵢ L₀] (𝓢₀ : S₀) (𝓢 : S) where
  prov : Semisentenceᵢ L₀ 1
  /-- Derivability condition `D1` -/
  bew_def {σ : Sentenceᵢ L} : 𝓢 ⊢ σ → 𝓢₀ ⊢ prov/[⌜σ⌝]

namespace Provabilityᵢ

section

variable [L.ReferenceableByᵢ L₀] {𝓢₀ : S₀} {𝓢 : S}

/-- The sentence stating that `σ` is provable. -/
@[coe] def pr (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) (σ : Sentenceᵢ L) : Sentenceᵢ L₀ := 𝔅.prov/[⌜σ⌝]
instance : CoeFun (Provabilityᵢ 𝓢₀ 𝓢) (fun _ ↦ Sentenceᵢ L → Sentenceᵢ L₀) := ⟨pr⟩

/-- The consistency statement of `𝔅`. -/
def con (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) : Sentenceᵢ L₀ := ∼𝔅 ⊥

@[grind <=]
lemma D1 {𝔅 : Provabilityᵢ 𝓢₀ 𝓢} {σ : Sentenceᵢ L} : 𝓢 ⊢ σ → 𝓢₀ ⊢ 𝔅 σ := fun h ↦ 𝔅.bew_def h

/-- Derivability condition `D2`. -/
class HBL2 (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) where
  D2 {σ τ : Sentenceᵢ L} : 𝓢₀ ⊢ 𝔅 (σ 🡒 τ) 🡒 𝔅 σ 🡒 𝔅 τ
export HBL2 (D2)

/-- `𝔅` is monotone with respect to provable implication. -/
class Mono (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) where
  mono {σ τ : Sentenceᵢ L} : 𝓢 ⊢ σ 🡒 τ → 𝓢₀ ⊢ 𝔅 σ 🡒 𝔅 τ
export Mono (mono)
attribute [grind <=] mono

/-- `𝔅` respects provable equivalence. -/
class Ext (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) where
  ext {σ τ : Sentenceᵢ L} : 𝓢 ⊢ σ 🡘 τ → 𝓢₀ ⊢ 𝔅 σ 🡘 𝔅 τ
export Ext (ext)
attribute [grind <=] ext

end

section

variable [L.ReferenceableByᵢ L₀] {𝓢₀ : S₀} {𝓢 : S} [Entailment.Int 𝓢₀] [Entailment.Int 𝓢]
  {𝔅 : Provabilityᵢ 𝓢₀ 𝓢}

instance [𝔅.HBL2] : 𝔅.Mono := ⟨fun h ↦ D2 ⨀ (D1 h)⟩
instance [𝔅.HBL2] : 𝔅.Ext :=
  ⟨fun h ↦ E_intro (mono <| K_left h) (mono <| K_right h)⟩

end

section

variable [L.ReferenceableByᵢ L] {S₀ S : Type*}
  [Entailment S₀ (Sentenceᵢ L)] [Entailment S (Sentenceᵢ L)] {𝓢₀ : S₀} {𝓢 : S}

/-- Derivability condition `D3`. -/
class HBL3 (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) where
  D3 {σ : Sentenceᵢ L} : 𝓢₀ ⊢ 𝔅 σ 🡒 𝔅 (𝔅 σ)
export HBL3 (D3)

/-- The Hilbert–Bernays–Löb derivability conditions `D2` and `D3`. -/
class HBL (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) extends 𝔅.HBL2, 𝔅.HBL3

/-- Formalized completeness of `𝔅` for `σ`. -/
class FormalizedCompleteOn (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) (σ : Sentenceᵢ L) where
  formalized_complete_on : 𝓢₀ ⊢ σ 🡒 𝔅 σ
export FormalizedCompleteOn (formalized_complete_on)
attribute [simp, grind .] formalized_complete_on

instance (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) [∀ σ, 𝔅.FormalizedCompleteOn (𝔅 σ)] : 𝔅.HBL3 :=
  ⟨formalized_complete_on⟩

/-- The reflection rule for `𝔅`. -/
class Reflection (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) where
  refl {σ : Sentenceᵢ L} : 𝓢 ⊢ 𝔅 σ → 𝓢 ⊢ σ
attribute [simp, grind .] Reflection.refl

/-- Markov's rule for the sentences `𝔅 σ`. -/
class MarkovRule (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) where
  MR {σ : Sentenceᵢ L} : 𝓢 ⊢ ∼∼𝔅 σ → 𝓢 ⊢ 𝔅 σ
export MarkovRule (MR)
attribute [grind <=] MR

end

end Provabilityᵢ

/-- `𝓢` has a fixed point of every formula with one variable. -/
class Diagonalizationᵢ [L.ReferenceableByᵢ L] (𝓢 : S) where
  fixedpoint : Semisentenceᵢ L 1 → Sentenceᵢ L
  diag (θ) : 𝓢 ⊢ fixedpoint θ 🡘 θ/[⌜fixedpoint θ⌝]

section

open Diagonalizationᵢ

variable {L : Language} [L.ReferenceableByᵢ L] {S₀ S : Type*}
  [Entailment S₀ (Sentenceᵢ L)] [Entailment S (Sentenceᵢ L)]
  {𝓢₀ : S₀} {𝓢 : S} [Entailment.Int 𝓢₀] [Entailment.Int 𝓢]

namespace Provabilityᵢ

variable {𝔅 : Provabilityᵢ 𝓢₀ 𝓢} {σ : Sentenceᵢ L}

section First

variable [Diagonalizationᵢ 𝓢₀]

/-- The Gödel sentence of `𝔅`. -/
def gödel (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) : Sentenceᵢ L :=
  fixedpoint 𝓢₀ (∼𝔅.prov)

omit [Entailment.Int 𝓢₀] [Entailment.Int 𝓢] in
lemma gödel_spec : 𝓢₀ ⊢ 𝔅.gödel 🡘 ∼𝔅 𝔅.gödel := by
  simpa [gödel, Provabilityᵢ.pr] using diag (𝓢 := 𝓢₀) (∼𝔅.prov)

/-- The Gödel sentence is unprovable in a consistent system.

- [Smo85]
-/
theorem unprovable_gödel [𝓢₀ ⪯ 𝓢] [Entailment.Consistent 𝓢] : 𝓢 ⊬ 𝔅.gödel := fun h ↦ by
  have h₁ : 𝓢 ⊢ ∼𝔅 𝔅.gödel := WeakerThan.pbl (K_left (gödel_spec (𝔅 := 𝔅))) ⨀ h
  have h₂ : 𝓢 ⊢ 𝔅 𝔅.gödel := WeakerThan.pbl (𝔅.D1 h)
  exact unprovable_bot (𝓢 := 𝓢) <| h₁ ⨀ h₂

end First

lemma formalized_consistent_of_existance_unprovable [𝔅.HBL2] : 𝓢₀ ⊢ ∼𝔅 σ 🡒 𝔅.con :=
  contra <| mono efq

section Second

variable [𝔅.HBL] [Diagonalizationᵢ 𝓢₀] [𝓢₀ ⪯ 𝓢]

omit [Entailment.Int 𝓢] in
/-- Formalized first incompleteness theorem.

- [Smo85]
-/
theorem formalized_unprovable_gödel : 𝓢₀ ⊢ 𝔅.con 🡒 ∼𝔅 𝔅.gödel := by
  have h₁ : 𝓢₀ ⊢ 𝔅 𝔅.gödel 🡒 𝔅 (𝔅 𝔅.gödel) := D3
  have h₂ : 𝓢₀ ⊢ 𝔅 𝔅.gödel 🡒 𝔅 (∼𝔅 𝔅.gödel) :=
    𝔅.mono <| WeakerThan.pbl <| K_left gödel_spec
  have h₃ : 𝓢₀ ⊢ 𝔅 (∼𝔅 𝔅.gödel) 🡒 𝔅 (𝔅 𝔅.gödel) 🡒 𝔅 ⊥ := D2
  exact contra <| mdp₁ (C_trans h₂ h₃) h₁

/-- The Gödel sentence is equivalent to the consistency statement.

- [Smo85]
-/
theorem gödel_iff_con : 𝓢₀ ⊢ 𝔅.gödel 🡘 𝔅.con :=
  E_intro
    (C_trans (K_left gödel_spec) formalized_consistent_of_existance_unprovable)
    (C_trans formalized_unprovable_gödel (K_right gödel_spec))

/-- Second incompleteness theorem.

- [Smo85]
-/
theorem con_unprovable [Entailment.Consistent 𝓢] : 𝓢 ⊬ 𝔅.con := fun h ↦
  unprovable_gödel (𝔅 := 𝔅) <| WeakerThan.pbl (K_right gödel_iff_con) ⨀ h

end Second

section Löb

variable [Diagonalizationᵢ 𝓢₀]

/-- The Kreisel sentence of `𝔅` for `σ`. -/
def kreisel (𝔅 : Provabilityᵢ 𝓢₀ 𝓢) (σ : Sentenceᵢ L) : Sentenceᵢ L :=
  fixedpoint 𝓢₀ (𝔅.prov 🡒 σ/[])

omit [Entailment.Int 𝓢₀] [Entailment.Int 𝓢] in
lemma kreisel_spec : 𝓢₀ ⊢ 𝔅.kreisel σ 🡘 (𝔅 (𝔅.kreisel σ) 🡒 σ) := by
  have := diag (𝓢 := 𝓢₀) (𝔅.prov 🡒 σ/[])
  simp only [LogicalConnective.HomClass.map_imply, ← TransitiveRewriting.comp_app,
    Rew.subst_comp_subst, Matrix.comp₀, Rew.subst_zero, ReflectiveRewriting.id_app] at this
  exact this

variable [𝔅.HBL] [𝓢₀ ⪯ 𝓢]

omit [Entailment.Int 𝓢] in
private lemma kreisel_specAux₁ : 𝓢₀ ⊢ 𝔅 (𝔅.kreisel σ) 🡒 𝔅 σ :=
  mdp₁ (C_trans (mono (WeakerThan.pbl <| K_left kreisel_spec)) D2) D3

/-- Löb's theorem.

- [Smo85]
-/
theorem löb_theorem (H : 𝓢 ⊢ 𝔅 σ 🡒 σ) : 𝓢 ⊢ σ := by
  have d₁ : 𝓢 ⊢ 𝔅 (𝔅.kreisel σ) 🡒 σ := C_trans (WeakerThan.pbl kreisel_specAux₁) H
  have d₂ : 𝓢 ⊢ 𝔅 (𝔅.kreisel σ) :=
    WeakerThan.pbl <| D1 <| WeakerThan.pbl (K_right kreisel_spec) ⨀ d₁
  exact d₁ ⨀ d₂

omit [Entailment.Int 𝓢] in
/-- Formalized Löb's theorem.

- [Smo85]
-/
theorem formalized_löb_theorem : 𝓢₀ ⊢ 𝔅 (𝔅 σ 🡒 σ) 🡒 𝔅 σ := by
  have h₁ : 𝓢₀ ⊢ 𝔅 (𝔅.kreisel σ) 🡒 𝔅 σ := kreisel_specAux₁
  have h₂ : 𝓢 ⊢ (𝔅 σ 🡒 σ) 🡒 𝔅.kreisel σ :=
    WeakerThan.pbl <| C_trans (CCC_of_C_left h₁) (K_right kreisel_spec)
  exact C_trans (mono h₂) h₁

omit [Entailment.Int 𝓢] in
/-- `𝓢₀` proves that a consistent system does not prove any unprovability statement.

- [Iem01A]
-/
theorem formalized_unprovable_unprovability : 𝓢₀ ⊢ 𝔅.con 🡒 ∼𝔅 (∼𝔅 σ) := by
  have h₁ : 𝓢₀ ⊢ 𝔅 (∼𝔅 σ) 🡒 𝔅 (𝔅 σ 🡒 σ) := 𝔅.mono <| WeakerThan.pbl (𝓢 := 𝓢₀) <|
    CCC_of_C_right efq
  have h₂ : 𝓢₀ ⊢ 𝔅 (∼𝔅 σ) 🡒 𝔅 (𝔅 σ) := C_trans (C_trans h₁ formalized_löb_theorem) D3
  have h₃ : 𝓢₀ ⊢ 𝔅 (∼𝔅 σ) 🡒 𝔅 (𝔅 σ) 🡒 𝔅 ⊥ := D2
  exact contra <| mdp₁ h₃ h₂

end Löb

section Unrefutability

/-- Under the reflection rule and Markov's rule, the Gödel sentence is irrefutable.

- [Vis82]
-/
theorem unrefutable_gödel [Diagonalizationᵢ 𝓢₀] [𝓢₀ ⪯ 𝓢] [Entailment.Consistent 𝓢]
    [𝔅.Reflection] [𝔅.MarkovRule] : 𝓢 ⊬ ∼𝔅.gödel := fun h ↦ by
  have h₁ : 𝓢 ⊢ ∼∼𝔅 𝔅.gödel :=
    contra (WeakerThan.pbl (K_right (gödel_spec (𝔅 := 𝔅)))) ⨀ h
  have h₂ : 𝓢 ⊢ 𝔅.gödel := Reflection.refl <| 𝔅.MR h₁
  exact unprovable_bot (𝓢 := 𝓢) <| h ⨀ h₂

omit [Entailment.Int 𝓢₀] in
/-- Under the reflection rule and Markov's rule, the consistency statement is irrefutable.

- [Vis82]
-/
theorem con_unrefutable [Entailment.Consistent 𝓢] [𝔅.Reflection] [𝔅.MarkovRule] :
    𝓢 ⊬ ∼𝔅.con := fun h ↦
  unprovable_bot (𝓢 := 𝓢) <| Reflection.refl <| 𝔅.MR h

end Unrefutability

end Provabilityᵢ

end

end ProvabilityAbstraction

end FirstOrder

end FFL

end
