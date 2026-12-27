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
def IsKripkeModel (𝓢 : InductionCalculus) (K : Kripke.Structure ℒₒᵣ) : Prop :=
  K ⊧* 𝓢.theory ∧ ∀ φ, 𝓢.inductionClass φ → ∀ (x : K.World) (fv : ℕ → K.Carrier),
    (∀ i, fv i ∈ K.Domain x) → x ⊩[![]|fv] (succIndᵢ φ)

/-- The Kripke models of `𝓢` are the Kripke models of its base theory together with the induction
scheme of its induction class. -/
@[grind =]
lemma isKripkeModel_iff_models_inductionScheme {𝓢 : InductionCalculus} {K : Kripke.Structure ℒₒᵣ} :
    𝓢.IsKripkeModel K ↔ K ⊧* (𝓢.theory ∪ InductionSchemeᵢ ℒₒᵣ 𝓢.inductionClass) := by
  constructor
  · rintro ⟨hT, hD⟩
    constructor
    intro σ hσ
    rcases hσ with hσ | ⟨φ, hφ, rfl⟩
    · exact hT.models_set hσ
    · exact Kripke.Structure.models_univCl (hD φ hφ)
  · intro h
    exact ⟨⟨fun σ hσ ↦ h.models_set (.inl hσ)⟩, fun φ hφ x fv hfv ↦
      Kripke.Structure.Forces.of_univCl (h.models_set (.inr ⟨φ, hφ, rfl⟩)) x hfv⟩

/-- A sentence provable in `𝓢` holds in every Kripke model of `𝓢`. -/
theorem kripke_sound {𝓢 : InductionCalculus} {σ : Sentenceᵢ ℒₒᵣ} (h : 𝓢 ⊢ σ)
    {K : Kripke.Structure ℒₒᵣ} (hK : 𝓢.IsKripkeModel K) : K ⊧ σ :=
  Kripke.Structure.sound_theory (inductionScheme_provable_of_provable h) <|
    isKripkeModel_iff_models_inductionScheme.mp hK

/-- If the induction class is closed under rewriting, a sentence holding in every Kripke model of
`𝓢` is provable in `𝓢`.
- [Tro73]
-/
theorem kripke_complete (𝓢 : InductionCalculus) [RewriteClosedᵢ 𝓢.inductionClass]
    {σ : Sentenceᵢ ℒₒᵣ}
    (h : ∀ K : Kripke.Structure.{0, 0} ℒₒᵣ, 𝓢.IsKripkeModel K → K ⊧ σ) : 𝓢 ⊢ σ :=
  (provable_iff_inductionScheme 𝓢).mpr <| Theoryᵢ.complete fun K hK ↦
    h K <| isKripkeModel_iff_models_inductionScheme.mpr hK

end FFL.FirstOrder.Arithmetic.InductionCalculus
