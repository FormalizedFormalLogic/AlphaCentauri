module

public import AlphaCentauri.FirstOrder.LJ.Entailment
public import Foundation.FirstOrder.Syntax.Classical.Operator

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

variable {L₀ L : Language}

/-- A provability predicate of `T` over `T₀`. -/
structure Provabilityᵢ [L.ReferenceableByᵢ L₀] (T₀ : Theoryᵢ L₀) (T : Theoryᵢ L) where
  prov : Semisentenceᵢ L₀ 1

namespace Provabilityᵢ

section

variable [L.ReferenceableByᵢ L₀] {T₀ : Theoryᵢ L₀} {T : Theoryᵢ L}

/-- The sentence stating that `σ` is provable. -/
@[coe] def pr (𝔅 : Provabilityᵢ T₀ T) (σ : Sentenceᵢ L) : Sentenceᵢ L₀ := 𝔅.prov/[⌜σ⌝]
instance : CoeFun (Provabilityᵢ T₀ T) (fun _ ↦ Sentenceᵢ L → Sentenceᵢ L₀) := ⟨pr⟩

/-- The consistency statement of `𝔅`. -/
def con (𝔅 : Provabilityᵢ T₀ T) : Sentenceᵢ L₀ := ∼𝔅 ⊥

/-- Derivability condition `D1`. -/
class HBL1 (𝔅 : Provabilityᵢ T₀ T) where
  D1 {σ : Sentenceᵢ L} : T ⊢ σ → T₀ ⊢ 𝔅 σ
export HBL1 (D1)
attribute [grind <=] D1

/-- Derivability condition `D2`. -/
class HBL2 (𝔅 : Provabilityᵢ T₀ T) where
  D2 {σ τ : Sentenceᵢ L} : T₀ ⊢ 𝔅 (σ 🡒 τ) 🡒 𝔅 σ 🡒 𝔅 τ
export HBL2 (D2)

/-- `𝔅` is monotone with respect to provable implication. -/
class Mono (𝔅 : Provabilityᵢ T₀ T) where
  mono {σ τ : Sentenceᵢ L} : T ⊢ σ 🡒 τ → T₀ ⊢ 𝔅 σ 🡒 𝔅 τ
export Mono (mono)
attribute [grind <=] mono

/-- `𝔅` respects provable equivalence. -/
class Ext (𝔅 : Provabilityᵢ T₀ T) where
  ext {σ τ : Sentenceᵢ L} : T ⊢ σ 🡘 τ → T₀ ⊢ 𝔅 σ 🡘 𝔅 τ
export Ext (ext)
attribute [grind <=] ext

end

section

variable [L.ReferenceableByᵢ L₀] {T₀ : Theoryᵢ L₀} {T : Theoryᵢ L}
  {𝔅 : Provabilityᵢ T₀ T}

instance [𝔅.HBL1] [𝔅.HBL2] : 𝔅.Mono := ⟨fun h ↦ D2 ⨀ (D1 h)⟩
instance [𝔅.HBL1] [𝔅.HBL2] : 𝔅.Ext :=
  ⟨fun h ↦ E_intro (mono <| K_left h) (mono <| K_right h)⟩

section

variable [𝔅.HBL1] [𝔅.HBL2] {ρ : Sentenceᵢ L₀}

@[grind ←]
lemma provable_imp_pr_neg_or {σ τ : Sentenceᵢ L} (h₁ : T₀ ⊢ ρ 🡒 𝔅 (∼σ)) (h₂ : T₀ ⊢ ρ 🡒 𝔅 (∼τ)) :
    T₀ ⊢ ρ 🡒 𝔅 (∼(σ ⋎ τ)) :=
  mdp₁ (C_trans h₁ <| C_trans (𝔅.mono or₃) 𝔅.D2) h₂

lemma provable_imp_pr_neg_disj' {ι : Type*} {s : Finset ι} {σ : ι → Sentenceᵢ L}
    (h : ∀ i ∈ s, T₀ ⊢ ρ 🡒 𝔅 (∼σ i)) : T₀ ⊢ ρ 🡒 𝔅 (∼⩖ i ∈ s, σ i) := by
  have h' (l : List ι) (h : ∀ i ∈ l, T₀ ⊢ ρ 🡒 𝔅 (∼σ i)) : T₀ ⊢ ρ 🡒 𝔅 (∼l.disj' σ) := by
    induction l with
    | nil => exact dhyp <| 𝔅.D1 C_id
    | cons i l ih =>
      cases l with
      | nil => exact h i (by simp)
      | cons j l =>
        rw [List.disj'_cons]
        exact provable_imp_pr_neg_or (h i (by simp)) <| ih fun k hk ↦ h k (by simp [hk])
  exact h' _ fun i hi ↦ h i (by simpa using hi)

end

end

section

variable [L.ReferenceableByᵢ L] {T₀ T : Theoryᵢ L}

/-- Derivability condition `D3`. -/
class HBL3 (𝔅 : Provabilityᵢ T₀ T) where
  D3 {σ : Sentenceᵢ L} : T₀ ⊢ 𝔅 σ 🡒 𝔅 (𝔅 σ)
export HBL3 (D3)

/-- The Hilbert–Bernays–Löb derivability conditions. -/
class HBL (𝔅 : Provabilityᵢ T₀ T) extends 𝔅.HBL1, 𝔅.HBL2, 𝔅.HBL3

/-- Formalized completeness of `𝔅` for `σ`. -/
class FormalizedCompleteOn (𝔅 : Provabilityᵢ T₀ T) (σ : Sentenceᵢ L) where
  formalized_complete_on : T₀ ⊢ σ 🡒 𝔅 σ
export FormalizedCompleteOn (formalized_complete_on)
attribute [simp, grind .] formalized_complete_on

instance (𝔅 : Provabilityᵢ T₀ T) [∀ σ, 𝔅.FormalizedCompleteOn (𝔅 σ)] : 𝔅.HBL3 :=
  ⟨formalized_complete_on⟩

/-- The reflection rule of `U` for `𝔅`. -/
class Reflection (𝔅 : Provabilityᵢ T₀ T) (U : Theoryᵢ L) where
  refl {σ : Sentenceᵢ L} : U ⊢ 𝔅 σ → T ⊢ σ
attribute [simp, grind .] Reflection.refl

/-- Double negation elimination as a rule of `U` for the sentences `𝔅 σ`. -/
class DNERule (𝔅 : Provabilityᵢ T₀ T) (U : Theoryᵢ L) where
  dne {σ : Sentenceᵢ L} : U ⊢ ∼∼𝔅 σ → U ⊢ 𝔅 σ
export DNERule (dne)
attribute [grind <=] dne

end

end Provabilityᵢ

/-- `T` has a fixed point of every formula with one variable. -/
class Diagonalizationᵢ [L.ReferenceableByᵢ L] (T : Theoryᵢ L) where
  fixedpoint : Semisentenceᵢ L 1 → Sentenceᵢ L
  diag (θ) : T ⊢ fixedpoint θ 🡘 θ/[⌜fixedpoint θ⌝]

section

open Diagonalizationᵢ

variable {L : Language} [L.ReferenceableByᵢ L] {T₀ T : Theoryᵢ L}

namespace Provabilityᵢ

variable {𝔅 : Provabilityᵢ T₀ T} {σ : Sentenceᵢ L}

section First

variable [Diagonalizationᵢ T₀]

/-- The Gödel sentence of `𝔅`. -/
def gödel (𝔅 : Provabilityᵢ T₀ T) : Sentenceᵢ L :=
  fixedpoint T₀ (∼𝔅.prov)

lemma gödel_spec : T₀ ⊢ 𝔅.gödel 🡘 ∼𝔅 𝔅.gödel := by
  simpa [gödel, Provabilityᵢ.pr] using diag (T := T₀) (∼𝔅.prov)

/-- The Gödel sentence is unprovable in a consistent system. -/
theorem unprovable_gödel [𝔅.HBL1] [T₀ ⪯ T] [Entailment.Consistent T] : T ⊬ 𝔅.gödel := by
  by_contra h
  have h₁ : T ⊢ ∼𝔅 𝔅.gödel := WeakerThan.pbl (K_left (gödel_spec (𝔅 := 𝔅))) ⨀ h
  have h₂ : T ⊢ 𝔅 𝔅.gödel := WeakerThan.pbl (𝔅.D1 h)
  exact unprovable_bot (𝓢 := T) <| h₁ ⨀ h₂

end First

lemma formalized_consistent_of_existance_unprovable [𝔅.HBL1] [𝔅.HBL2] : T₀ ⊢ ∼𝔅 σ 🡒 𝔅.con :=
  contra <| mono efq

section Second

variable [𝔅.HBL] [Diagonalizationᵢ T₀] [T₀ ⪯ T]

/-- Formalized first incompleteness theorem. -/
theorem formalized_unprovable_gödel : T₀ ⊢ 𝔅.con 🡒 ∼𝔅 𝔅.gödel := by
  have h₁ : T₀ ⊢ 𝔅 𝔅.gödel 🡒 𝔅 (𝔅 𝔅.gödel) := D3
  have h₂ : T₀ ⊢ 𝔅 𝔅.gödel 🡒 𝔅 (∼𝔅 𝔅.gödel) :=
    𝔅.mono <| WeakerThan.pbl <| K_left gödel_spec
  have h₃ : T₀ ⊢ 𝔅 (∼𝔅 𝔅.gödel) 🡒 𝔅 (𝔅 𝔅.gödel) 🡒 𝔅 ⊥ := D2
  exact contra <| mdp₁ (C_trans h₂ h₃) h₁

/-- The Gödel sentence is equivalent to the consistency statement. -/
theorem gödel_iff_con : T₀ ⊢ 𝔅.gödel 🡘 𝔅.con :=
  E_intro
    (C_trans (K_left gödel_spec) formalized_consistent_of_existance_unprovable)
    (C_trans formalized_unprovable_gödel (K_right gödel_spec))

/-- Second incompleteness theorem. -/
theorem con_unprovable [Entailment.Consistent T] : T ⊬ 𝔅.con := by
  by_contra h
  exact unprovable_gödel (𝔅 := 𝔅) <| WeakerThan.pbl (K_right gödel_iff_con) ⨀ h

end Second

section Löb

variable [Diagonalizationᵢ T₀]

/-- The Kreisel sentence of `𝔅` for `σ`. -/
def kreisel (𝔅 : Provabilityᵢ T₀ T) (σ : Sentenceᵢ L) : Sentenceᵢ L :=
  fixedpoint T₀ (𝔅.prov 🡒 σ/[])

lemma kreisel_spec : T₀ ⊢ 𝔅.kreisel σ 🡘 (𝔅 (𝔅.kreisel σ) 🡒 σ) := by
  have := diag (T := T₀) (𝔅.prov 🡒 σ/[])
  simp only [LogicalConnective.HomClass.map_imply, ← TransitiveRewriting.comp_app,
    Rew.subst_comp_subst, Matrix.comp₀, Rew.subst_zero, ReflectiveRewriting.id_app] at this
  exact this

variable [𝔅.HBL] [T₀ ⪯ T]

private lemma kreisel_specAux₁ : T₀ ⊢ 𝔅 (𝔅.kreisel σ) 🡒 𝔅 σ :=
  mdp₁ (C_trans (mono (WeakerThan.pbl <| K_left kreisel_spec)) D2) D3

/-- Löb's theorem. -/
theorem löb_theorem (H : T ⊢ 𝔅 σ 🡒 σ) : T ⊢ σ := by
  have d₁ : T ⊢ 𝔅 (𝔅.kreisel σ) 🡒 σ := C_trans (WeakerThan.pbl kreisel_specAux₁) H
  have d₂ : T ⊢ 𝔅 (𝔅.kreisel σ) :=
    WeakerThan.pbl <| D1 <| WeakerThan.pbl (K_right kreisel_spec) ⨀ d₁
  exact d₁ ⨀ d₂

/-- Formalized Löb's theorem. -/
theorem formalized_löb_theorem : T₀ ⊢ 𝔅 (𝔅 σ 🡒 σ) 🡒 𝔅 σ := by
  have h₁ : T₀ ⊢ 𝔅 (𝔅.kreisel σ) 🡒 𝔅 σ := kreisel_specAux₁
  have h₂ : T ⊢ (𝔅 σ 🡒 σ) 🡒 𝔅.kreisel σ :=
    WeakerThan.pbl <| C_trans (CCC_of_C_left h₁) (K_right kreisel_spec)
  exact C_trans (mono h₂) h₁

/-- Formalized Löb's theorem with a sentence `σ` that implies its own provability as a further
assumption. -/
theorem formalized_löb_theorem_of_imp_pr {σ τ : Sentenceᵢ L} (h : T₀ ⊢ σ 🡒 𝔅 σ) :
    T₀ ⊢ 𝔅 (σ 🡒 𝔅 τ 🡒 τ) 🡒 σ 🡒 𝔅 τ :=
  C_trans D2 <| C_trans (CCC_of_C_left h) (CCC_of_C_right formalized_löb_theorem)

/-- `T₀` proves that a consistent system does not prove any unprovability statement. -/
theorem formalized_unprovable_unprovability : T₀ ⊢ 𝔅.con 🡒 ∼𝔅 (∼𝔅 σ) := by
  have h₁ : T₀ ⊢ 𝔅 (∼𝔅 σ) 🡒 𝔅 (𝔅 σ 🡒 σ) := 𝔅.mono <| WeakerThan.pbl (𝓢 := T₀) <|
    CCC_of_C_right efq
  have h₂ : T₀ ⊢ 𝔅 (∼𝔅 σ) 🡒 𝔅 (𝔅 σ) := C_trans (C_trans h₁ formalized_löb_theorem) D3
  have h₃ : T₀ ⊢ 𝔅 (∼𝔅 σ) 🡒 𝔅 (𝔅 σ) 🡒 𝔅 ⊥ := D2
  exact contra <| mdp₁ h₃ h₂

/-- If `T ⊬ 𝔅 ⊥`, the formalized disjunction property of `σ` and `τ` is unprovable in `T`, provided
that `T₀` proves that each of them implies its own provability and that of the other, that they
exclude each other, and that `𝔅 σ ⋎ 𝔅 τ` implies `σ ⋎ τ`. -/
theorem unprovable_formalized_disjunction {σ τ : Sentenceᵢ L}
    [𝔅.FormalizedCompleteOn σ] [𝔅.FormalizedCompleteOn τ]
    (hστ : T₀ ⊢ σ 🡒 𝔅 τ) (hτσ : T₀ ⊢ τ 🡒 𝔅 σ) (hn : T₀ ⊢ ∼(σ ⋏ τ))
    (hor : T₀ ⊢ 𝔅 σ ⋎ 𝔅 τ 🡒 σ ⋎ τ) (h : T ⊬ 𝔅 ⊥) : T ⊬ 𝔅 (σ ⋎ τ) 🡒 𝔅 σ ⋎ 𝔅 τ := by
  by_contra H
  have h₁ : T₀ ⊢ 𝔅 σ 🡒 𝔅 τ := C_trans (C_trans or₁ hor) <|
    CA_of_C_of_C hστ (formalized_complete_on (𝔅 := 𝔅))
  have h₂ : T₀ ⊢ 𝔅 τ 🡒 𝔅 σ := C_trans (C_trans or₂ hor) <|
    CA_of_C_of_C (formalized_complete_on (𝔅 := 𝔅)) hτσ
  have h₃ : T₀ ⊢ 𝔅 σ 🡒 𝔅 τ 🡒 𝔅 ⊥ :=
    C_trans (mono <| WeakerThan.pbl <| CC_of_CK hn) D2
  have h₄ : T₀ ⊢ 𝔅 σ 🡒 𝔅 ⊥ := mdp₁ h₃ h₁
  have h₅ : T₀ ⊢ 𝔅 τ 🡒 𝔅 ⊥ := C_trans h₂ h₄
  have h₆ : T₀ ⊢ 𝔅 ⊥ 🡒 σ ⋎ τ := C_trans (C_trans (mono efq) or₁) hor
  have h₇ : T₀ ⊢ 𝔅 (𝔅 ⊥) 🡒 𝔅 (σ ⋎ τ) := mono <| WeakerThan.pbl h₆
  apply h
  apply löb_theorem (𝔅 := 𝔅)
  exact C_trans (WeakerThan.pbl h₇) <|
    C_trans H <| CA_of_C_of_C (WeakerThan.pbl h₄) (WeakerThan.pbl h₅)

end Löb

section Unrefutability

variable {U : Theoryᵢ L}

/-- Under the reflection rule and double negation elimination, the Gödel sentence is irrefutable. -/
theorem unrefutable_gödel [Diagonalizationᵢ T₀] [T₀ ⪯ U] [U ⪯ T] [Entailment.Consistent T]
    [𝔅.Reflection U] [𝔅.DNERule U] : U ⊬ ∼𝔅.gödel := by
  by_contra h
  have h₁ : T ⊢ 𝔅.gödel := Reflection.refl <| 𝔅.dne <|
    contra (WeakerThan.pbl (K_right (gödel_spec (𝔅 := 𝔅)))) ⨀ h
  exact unprovable_bot (𝓢 := T) <| WeakerThan.pbl h ⨀ h₁

/-- Under the reflection rule and double negation elimination, the consistency statement is
irrefutable. -/
theorem con_unrefutable [Entailment.Consistent T] [𝔅.Reflection U] [𝔅.DNERule U] :
    U ⊬ ∼𝔅.con := fun h => unprovable_bot (𝓢 := T) <| Reflection.refl <| 𝔅.dne h

end Unrefutability

end Provabilityᵢ

end

end ProvabilityAbstraction

end FirstOrder

end FFL

end
