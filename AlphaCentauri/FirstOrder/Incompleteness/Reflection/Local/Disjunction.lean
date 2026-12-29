module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local

/-!
# Local reflection and disjunctions

Local reflection for the disjunctions of a sentence in one class and a sentence in another, and the
disjunctions of local reflection for the two sentences.
-/

@[expose] public section

open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

/-- `ρ` is a disjunction `σ ⋎ π` with `σ` in `C₁` and `π` in `C₂`. -/
def IsDisj (C₁ C₂ : ArithmeticSentence → Prop) (ρ : ArithmeticSentence) : Prop :=
  ∃ σ π, C₁ σ ∧ C₂ π ∧ ρ = σ ⋎ π

/-- `ρ` is a disjunction of a `𝚺ᴬ_[n]` and a `𝚷ᴬ_[n]` sentence. -/
abbrev IsDisjSigmaPi (n : ℕ) : ArithmeticSentence → Prop :=
  IsDisj (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) (ℬ[<, ℒₒᵣ].Hierarchy 𝚷 n)

/-- The disjunctions of local reflection of `T` for a sentence of `C₁` and for one of `C₂`. -/
def _root_.FFL.FirstOrder.Theory.disjLocalReflectionOn (T : ArithmeticTheory) [T.Presentation 𝚺 1]
    (C₁ C₂ : ArithmeticSentence → Prop) : Set ArithmeticSentence :=
  {ρ | ∃ σ π, C₁ σ ∧ C₂ π ∧ ρ = T.standardProvability.refl σ ⋎ T.standardProvability.refl π}

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] {C₁ C₂ : ArithmeticSentence → Prop}

lemma IsDisj.or {σ π : ArithmeticSentence} (hσ : C₁ σ) (hπ : C₂ π) : IsDisj C₁ C₂ (σ ⋎ π) :=
  ⟨σ, π, hσ, hπ, rfl⟩

lemma provable_localReflectionOn_isDisj_iff : U ⊢* 𝗥𝗳𝗻[IsDisj C₁ C₂] T ↔
    ∀ σ π, C₁ σ → C₂ π → U ⊢ T.standardProvability.refl (σ ⋎ π) := by
  simp only [provable_localReflectionOn_iff, IsDisj]
  grind

lemma provable_disjLocalReflectionOn_iff : U ⊢* T.disjLocalReflectionOn C₁ C₂ ↔
    ∀ σ π, C₁ σ → C₂ π → U ⊢ T.standardProvability.refl σ ⋎ T.standardProvability.refl π :=
  ⟨fun h σ π hσ hπ ↦ h ⟨σ, π, hσ, hπ, rfl⟩, fun h _ ⟨σ, π, hσ, hπ, e⟩ ↦ e ▸ h σ π hσ hπ⟩

lemma provable_disjLocalReflectionOn_of_left (h : U ⊢* 𝗥𝗳𝗻[C₁] T) :
    U ⊢* T.disjLocalReflectionOn C₁ C₂ := by
  rintro _ ⟨σ, π, hσ, -, rfl⟩
  exact or₁ ⨀ h ⟨σ, hσ, rfl⟩

lemma provable_disjLocalReflectionOn_of_right (h : U ⊢* 𝗥𝗳𝗻[C₂] T) :
    U ⊢* T.disjLocalReflectionOn C₁ C₂ := by
  rintro _ ⟨σ, π, -, hπ, rfl⟩
  exact or₂ ⨀ h ⟨π, hπ, rfl⟩

lemma provable_refl_of_disjLocalReflectionOn (h : U ⊢* T.disjLocalReflectionOn C₁ C₂)
    {σ : ArithmeticSentence} (h₁ : C₁ σ) (h₂ : C₂ σ) : U ⊢ T.standardProvability.refl σ := by
  have h₃ := provable_disjLocalReflectionOn_iff.mp h σ σ h₁ h₂
  cl_prover [h₃]

lemma provable_localReflectionOn_of_isDisj [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U]
    (h : U ⊢* 𝗥𝗳𝗻[IsDisj C₁ C₂] T) (h₂ : C₂ ⊥) : U ⊢* 𝗥𝗳𝗻[C₁] T := by
  apply provable_localReflectionOn_iff.mpr
  intro σ hσ
  exact provable_refl_congr (by cl_prover) <|
    provable_localReflectionOn_isDisj_iff.mp h σ ⊥ hσ h₂

end FFL.FirstOrder.Arithmetic
