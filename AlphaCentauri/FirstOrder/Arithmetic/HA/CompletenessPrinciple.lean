module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.SelfCompletion
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Slash

/-!
# The completeness principle in `𝗛𝗔⋆`

`𝗛𝗔⋆` proves that every formula implies its own provability in `𝗛𝗔⋆`, it is axiomatized over `𝗛𝗔` by
this principle, and it is conservative over `𝗛𝗔` for `𝚺ᴬ₁` sentences.

- [Vis82]
- [VZ19]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open FFL.Entailment Arithmetic Bootstrapping Theoryᵢ Kripke.Structure

/-- The completeness principle for `T`: every formula implies its own provability in `T`.

- [Vis82] -/
def Theoryᵢ.completenessPrinciple (T : ArithmeticTheoryᵢ) [T.Presentation 𝚺 1] :
    Set (Sentenceᵢ ℒₒᵣ) :=
  {σ | ∃ (n : ℕ) (φ : Semisentenceᵢ ℒₒᵣ n), σ = ∀¹* (φ 🡒 T.standardProvabilityAt φ)}

@[simp, grind .]
lemma Theoryᵢ.allClosure_mem_completenessPrinciple {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1]
    {n : ℕ} (φ : Semisentenceᵢ ℒₒᵣ n) :
    ∀¹* (φ 🡒 T.standardProvabilityAt φ) ∈ T.completenessPrinciple := ⟨n, φ, rfl⟩

namespace Arithmetic.HeytingArithmeticStar

variable {n : ℕ}

@[grind =]
lemma provable_allClosure_iff {φ : Semisentenceᵢ ℒₒᵣ n} :
    𝗛𝗔⋆ ⊢ ∀¹* φ ↔ 𝗛𝗔 ⊢ ∀¹* 𝗛𝗔.boxTranslation φ :=
  provable_iff.trans 𝗛𝗔.provable_boxTranslation_allClosure_iff

/-- `𝗛𝗔⋆` proves the completeness principle for its own provability.

- [Vis82]
- [VZ19] -/
@[simp, grind .]
theorem provable_imp_standardProvabilityAt (φ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔⋆ ⊢ ∀¹* (φ 🡒 𝗛𝗔⋆.standardProvabilityAt φ) := by
  rw [provable_allClosure_iff, 𝗛𝗔.provable_allClosure_boxTranslation_imp_iff]
  have h₁ := 𝗛𝗔.provable_boxTranslation_imp_standardProvabilityAt φ
  have h₂ := provable_standardProvabilityAt_iff φ
  have h₃ : 𝗛𝗔 ⊢ ∀¹* (𝗛𝗔.boxTranslation (𝗛𝗔⋆.standardProvabilityAt φ) 🡘
      𝗛𝗔⋆.standardProvabilityAt φ) :=
    𝗛𝗔.provable_boxTranslation_iff <|
      hierarchy_fefermanProvableAtᵢ (Presentation.formula 𝗛𝗔⋆).sigma_prop φ
  rw [provable_allClosure_iff_iff_kripke] at h₂ h₃
  rw [provable_allClosure_imp_iff_kripke] at h₁ ⊢
  grind

/-- `𝗛𝗔⋆` proves that a sentence implies its own provability in `𝗛𝗔⋆`.

- [Vis82]
- [VZ19] -/
@[simp, grind .]
theorem provable_imp_standardProvability (σ : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔⋆ ⊢ σ 🡒 𝗛𝗔⋆.standardProvability σ :=
  C_trans (provable_imp_standardProvabilityAt (n := 0) σ) <|
    K_left <| WeakerThan.pbl <| 𝗛𝗔⋆.provable_standardProvabilityAt_zero σ

private lemma provable_boxTranslation_iff_self {U : ArithmeticTheoryᵢ} [𝗛𝗔 ⪯ U]
    (hU : U ⊢* 𝗛𝗔⋆.completenessPrinciple) (φ : Semisentenceᵢ ℒₒᵣ n) :
    U ⊢ ∀¹* (𝗛𝗔.boxTranslation φ 🡘 φ) := by
  have hbox {n} {φ ψ : Semisentenceᵢ ℒₒᵣ n} (h₁ : U ⊢ ∀¹* (ψ 🡘 φ))
      (e : 𝗛𝗔.boxTranslation φ = ψ ⋏ 𝗛𝗔.standardProvabilityAt ψ) :
      U ⊢ ∀¹* (𝗛𝗔.boxTranslation φ 🡘 φ) := by
    have h₂ := hU <| allClosure_mem_completenessPrinciple φ
    have h₃ : U ⊢ _ := WeakerThan.pbl <| provable_standardProvabilityAt_iff φ
    have h₄ : U ⊢ _ := WeakerThan.pbl <| 𝗛𝗔.provable_standardProvabilityAt_and_iff ψ
      (𝗛𝗔.standardProvabilityAt ψ)
    rw [e] at h₃ ⊢
    rw [provable_allClosure_iff_iff_kripke] at h₁ h₃ h₄ ⊢
    rw [provable_allClosure_imp_iff_kripke] at h₂
    grind
  induction φ using Semiformulaᵢ.rec' with
  | hRel | hFalsum => exact WeakerThan.pbl <| 𝗛𝗔.provable_boxTranslation_iff_of_open (by simp)
  | hAnd φ ψ ihφ ihψ | hOr φ ψ ihφ ihψ =>
    rw [provable_allClosure_iff_iff_kripke] at ihφ ihψ ⊢
    grind
  | hImp φ ψ ihφ ihψ =>
    apply hbox _ 𝗛𝗔.boxTranslation_imp
    rw [provable_allClosure_iff_iff_kripke] at ihφ ihψ ⊢
    intro K hK x bv hbv
    apply forall₂_congr
    intro y hy
    have hbv' i := K.domain_monotone hy (hbv i)
    exact imp_congr (ihφ K hK y bv hbv') (ihψ K hK y bv hbv')
  | hAll φ ih =>
    apply hbox _ (𝗛𝗔.boxTranslation_all φ)
    rw [provable_allClosure_iff_iff_kripke] at ih ⊢
    intro K hK x bv hbv
    apply forall₂_congr
    intro y hy
    apply forall₂_congr
    intro a ha
    exact ih K hK y (a :> bv) <| Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i)
  | hExs φ ih =>
    rw [provable_allClosure_iff_iff_kripke] at ih ⊢
    intro K hK x bv hbv
    apply exists_congr
    intro a
    exact and_congr_right fun ha ↦ ih K hK x (a :> bv) <| Fin.cases ha hbv

/-- `𝗛𝗔⋆` is axiomatized over `𝗛𝗔` by its completeness principle.

- [Vis82] -/
theorem provable_iff_completenessPrinciple {σ : Sentenceᵢ ℒₒᵣ} :
    𝗛𝗔⋆ ⊢ σ ↔ (𝗛𝗔 ∪ 𝗛𝗔⋆.completenessPrinciple : ArithmeticTheoryᵢ) ⊢ σ := by
  have : 𝗛𝗔 ⪯ (𝗛𝗔 ∪ 𝗛𝗔⋆.completenessPrinciple : ArithmeticTheoryᵢ) :=
    WeakerThan.ofSubset Set.subset_union_left
  constructor
  · intro h
    exact K_left (provable_boxTranslation_iff_self (n := 0)
      (fun hσ ↦ by_axm <| Set.mem_union_right _ hσ) σ) ⨀ WeakerThan.pbl (provable_iff.mp h)
  · apply StrongCut.cut
    rintro _ (h | ⟨n, φ, rfl⟩)
    · exact WeakerThan.pbl <| by_axm h
    · exact provable_imp_standardProvabilityAt φ

/-- `𝗛𝗔⋆` is conservative over `𝗛𝗔` for `𝚺ᴬ₁` sentences. The class is that of `Hierarchy`, which
contains the sentences with bounded quantifiers.

- [Vis82]
- [VZ19] -/
@[grind =]
theorem provable_iff_of_sigma1 {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗛𝗔⋆ ⊢ σⁱ ↔ 𝗛𝗔 ⊢ σⁱ :=
  provable_iff.trans <| iff_of_E <| 𝗛𝗔.provable_boxTranslation_iff (n := 0) hσ

/-- `𝗛𝗔⋆` is sound for `𝚺ᴬ₁` sentences, and hence consistent. -/
instance : 𝗛𝗔⋆.HierarchyClassicalSoundOn 𝚺 1 where
  sound h hσ := ArithmeticTheoryᵢ.ClassicalSoundOn.sound ((provable_iff_of_sigma1 hσ).mp h) hσ

end Arithmetic.HeytingArithmeticStar

end FFL.FirstOrder
