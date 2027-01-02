module

public import AlphaCentauri.FirstOrder.Arithmetic.Collection.Strong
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

/-- The downward closure of a model `M` of `𝗜𝚺 n` in an elementary extension of `M` is a
`𝚺ᴬ_[n]`-elementary cut of the extension. -/
lemma ClosedCut.isElementary_downwardClosure {n : ℕ} {M : Type*} {N : Type*} [ORingStructure M]
    [ORingStructure N] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺n] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (e : M ≼ₑ[ℒₒᵣ] N) :
    IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE n) (downwardClosure e.emb).endExtension.emb := by
  let I := downwardClosure e.emb
  apply IsElementary.prenexHierarchyLE_of_tarskiVaught
  · intro k φ hφ v f
    exact (Bounding.bounded_absolute I.endExtension.emb hφ v f).symm
  · rintro m hm k φ v f ⟨x, hx⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
    have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := m + n + 1)
    let l := φ.val.fvSup + k
    let ψ := φ.rew (φ.val.paramSubst fun i ↦ #(Fin.castLE (by omega) i))
    let w : Fin l → I.carrier := fun i ↦ if h : i < k then v ⟨i, h⟩ else f (i - k)
    have hψ (x : N) :
        N ⊧/(x :> Subtype.val ∘ w) ψ.val ↔ φ.val.Eval (x :> Subtype.val ∘ v) (Subtype.val ∘ f) := by
      rw [Bounding.Prenex.val_rew]
      apply eval_toSemisentence (φ := φ.val) _ (Fin.cases (by simp) fun i ↦ by simp [w])
      intro i
      change (x :> Subtype.val ∘ w) (Fin.succ ⟨i + k, by omega⟩) = (f i).val
      simp [w]
    obtain ⟨d, hd⟩ : ∃ d : M, ∀ i, (w i).val < e d := by
      choose g hg using fun i ↦ (w i).property
      obtain ⟨d, hd⟩ := (Set.finite_range g).bddAbove
      use d + 1
      intro i
      exact (hg i).trans_lt <| (EmbeddingClass.map_lt_map_iff e.emb).mpr <|
        lt_succ_iff_le.mpr <| hd <| Set.mem_range_self i
    obtain ⟨b, hb⟩ := strong_collection_tuple (n := m + n) (V := M)
      (R := fun w y ↦ M ⊧/(y :> w) ψ.val)
      ((Bounding.definable_of_hierarchy ((ψ.val_hierarchy.accum 𝚺).mono (by omega))
        Empty.elim).of_iff (by simp)) d
    let χ : ArithmeticSemiformula ℕ l :=
      (Matrix.conj fun i ↦ “#i < &0”) 🡒 (∃¹ Rew.emb ▹ ψ.val) 🡒 (Rew.emb ▹ ψ.val).bexsLT &1
    have h₁ : ∀ w : Fin l → N, (∀ i, w i < e d) → (∃ y, N ⊧/(y :> w) ψ.val) →
        ∃ y < e b, N ⊧/(y :> w) ψ.val := by
      simpa [χ, eval_emb] using (e.isElementary (φ := ∀¹* χ) trivial ![] (d :>ₙ fun _ ↦ b)).mpr <|
        by simpa [χ, eval_emb] using hb
    obtain ⟨y, hy, h₂⟩ := h₁ _ hd ⟨x, (hψ x).mpr hx⟩
    exact ⟨⟨y, b, hy.le⟩, (hψ y).mp h₂⟩

/-- The downward closure of a model of `𝗣𝗔` in an elementary extension is an elementary cut of the
extension. -/
lemma ClosedCut.isElementary_downwardClosure_of_peano {M N : Type*} [ORingStructure M]
    [ORingStructure N] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : M ≼ₑ[ℒₒᵣ] N) :
    IsElementary (fun _ ↦ True) (downwardClosure e.emb).endExtension.emb := by
  intro n φ _ v f
  obtain ⟨s, hs⟩ := ℬ[<, ℒₒᵣ].exists_prenexHierarchy_eval_iff φ
  obtain ⟨ψ, hψ⟩ := hs 𝚺 s le_rfl
  rw [hψ N, hψ (downwardClosure e.emb).carrier]
  exact isElementary_downwardClosure e ⟨s, le_rfl, 𝚺, ψ.val_prenexHierarchy⟩ v f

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
    ClosedCut.isElementary_downwardClosure e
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
  apply (σ.models_piInv ![]).mpr
  intro a
  have h₁ := (σ.models_piInv ![]).mp (models_of_provable hK hσ) (e a)
  have h₂ := e.isElementary ⟨n + 1, le_rfl, 𝚺, (σ.piInv.rew Rew.emb).val_prenexHierarchy⟩ ![a]
    fun _ ↦ a
  rw [Bounding.Prenex.val_rew, eval_emb, eval_emb, Matrix.comp_vecCons''] at h₂
  exact h₂.mp <| by simpa [Matrix.empty_eq] using h₁

end FFL.FirstOrder.Arithmetic
