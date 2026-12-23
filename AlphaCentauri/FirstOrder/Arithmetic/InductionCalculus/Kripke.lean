module

public import AlphaCentauri.FirstOrder.Kripke.Completeness
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Schema

@[expose] public section
/-!
# Kripke models of `InductionCalculus`
-/

namespace FFL.FirstOrder.Arithmetic.InductionCalculus

open scoped FFL.FirstOrder.KripkeStructure

/-- A Kripke model of `𝓢` forces the base theory and, at every world and under every assignment
into its domain, the induction axiom of every formula of the induction class. -/
def IsKripkeModel (𝓢 : InductionCalculus) (𝓚 : Kripke.Structure ℒₒᵣ) : Prop :=
  𝓚 ⊧* 𝓢.theory ∧ ∀ φ, 𝓢.inductionClass φ → ∀ (w : 𝓚) (fv : ℕ → 𝓚.Carrier),
    (∀ x, fv x ∈ 𝓚.Domain w) → w ⊩[![]|fv] (succIndᵢ φ)

/-- The Kripke models of `𝓢` are the Kripke models of its base theory together with the induction
scheme of its induction class. -/
@[grind =]
lemma isKripkeModel_iff_models_inductionScheme {𝓢 : InductionCalculus} {𝓚 : Kripke.Structure ℒₒᵣ} :
    𝓢.IsKripkeModel 𝓚 ↔ 𝓚 ⊧* (𝓢.theory ∪ InductionSchemeᵢ ℒₒᵣ 𝓢.inductionClass) := by
  constructor
  · rintro ⟨hT, hD⟩
    constructor
    intro σ hσ
    rcases hσ with hσ | ⟨φ, hφ, rfl⟩
    · exact hT.models_set hσ
    · exact Kripke.Structure.models_univCl (hD φ hφ)
  · intro h
    exact ⟨⟨fun σ hσ ↦ h.models_set (.inl hσ)⟩, fun φ hφ w fv hfv ↦
      Kripke.Structure.Forces.of_univCl (h.models_set (.inr ⟨φ, hφ, rfl⟩)) w hfv⟩

/-- A sentence provable in `𝓢` holds in every Kripke model of `𝓢`. -/
theorem kripke_sound {𝓢 : InductionCalculus} {σ : Sentenceᵢ ℒₒᵣ} (h : 𝓢 ⊢ σ)
    {𝓚 : Kripke.Structure ℒₒᵣ} (h𝓚 : 𝓢.IsKripkeModel 𝓚) : 𝓚 ⊧ σ :=
  Kripke.Structure.sound_theory (inductionScheme_provable_of_provable h) <|
    isKripkeModel_iff_models_inductionScheme.mp h𝓚

/-- If the induction class is closed under rewriting, a sentence holding in every Kripke model of
`𝓢` is provable in `𝓢`.
- [Tro73]
-/
theorem kripke_complete (𝓢 : InductionCalculus) [RewriteClosedᵢ 𝓢.inductionClass]
    {σ : Sentenceᵢ ℒₒᵣ}
    (h : ∀ 𝓚 : Kripke.Structure.{0, 0} ℒₒᵣ, 𝓢.IsKripkeModel 𝓚 → 𝓚 ⊧ σ) : 𝓢 ⊢ σ :=
  (provable_iff_inductionScheme 𝓢).mpr <| Theoryᵢ.complete fun 𝓚 h𝓚 ↦
    h 𝓚 <| isKripkeModel_iff_models_inductionScheme.mpr h𝓚

end FFL.FirstOrder.Arithmetic.InductionCalculus
