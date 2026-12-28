module

public import AlphaCentauri.FirstOrder.Arithmetic.Model.BSigma

/-! # Prenex `𝚷ᴬ_[n + 2]`-conservativity of `𝗕𝚺 (n + 1)` over `𝗜𝚺 n`

Models of `𝗜𝚺 n` have cofinal extensions to models of `𝗕𝚺 (n + 1)` which are elementary for
prenex `𝚺ᴬ_[n + 1]` formulas.

- [HP98]
- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Semiformula Tarski.Structure
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

universe u

/-- Every model of `𝗜𝚺 n` has a cofinal extension to a model of `𝗕𝚺 (n + 1)` which is elementary
for prenex `𝚺ᴬ_[n + 1]` formulas.
- [HP98] -/
theorem exists_cofinal_elementarySubstructureOn_models_BSigma (n : ℕ) (M : Type u)
    [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺n] :
    ∃ (K : Type u) (_ : ORingStructure K)
      (e : M ≼ₑ[ℒₒᵣ; ℬ[<, ℒₒᵣ].PrenexHierarchyLE (n + 1)] K),
      K↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1) ∧ ∀ y, ∃ x, y < e x := by
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := n)
  obtain ⟨N, _, e, c, hc⟩ := exists_elementarySubstructure_forall_lt M
  have : N↓[ℒₒᵣ] ⊧* 𝗜𝚺n := ⟨fun σ hσ ↦
    (IsElementary.models_iff e.isElementary σ).mpr <| Semantics.ModelsSet.models _ hσ⟩
  have : N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := n)
  let I := ClosedCut.downwardClosure e.emb
  have hI : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE n) I.endExtension.emb :=
    ClosedCut.isElementary_downwardClosure fun _ ↦ e.isElementary trivial
  use I.carrier, inferInstance, {
    emb := I.codRestrict e.emb fun x ↦ ⟨x, le_rfl⟩
    isElementary := IsElementary.prenexHierarchyLE_succ_of_trans hI fun _ ↦ e.isElementary trivial }
  and_intros
  · exact I.models_BSigma_succ ⟨c, fun ⟨x, hx⟩ ↦ (hc x).not_ge hx⟩ hI
  · rintro ⟨y, x, hx⟩
    use x + 1
    change y < e (x + 1)
    simpa [lt_succ_iff_le] using hx

/-- Every prenex `𝚷ᴬ_[n + 2]` sentence provable in `𝗕𝚺 (n + 1)` is provable in `𝗜𝚺 n`.
- [HP98]
- [Kay91] -/
theorem BSigma_succ_conservative_ISigma (n : ℕ) :
    𝗕𝚺(n + 1) ⪯[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 2)] 𝗜𝚺n := by
  rintro _ ⟨σ, rfl⟩ hσ
  apply complete.{0}
  intro M _ _
  obtain ⟨K, _, e, hK, -⟩ := exists_cofinal_elementarySubstructureOn_models_BSigma n M
  exact IsElementary.models_of_prenexHierarchy_pi_succ e.isElementary σ.val_prenexHierarchy
    (models_of_provable hK hσ)

end FFL.FirstOrder.Arithmetic
