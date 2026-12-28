module

public import AlphaCentauri.FirstOrder.Arithmetic.Collection.Strong
public import AlphaCentauri.FirstOrder.Arithmetic.Model.DefinableElements
import OpenProblem
/-! # Models of `𝗕𝚺 n`

Models of `𝗕𝚺 n` obtained from cuts and end extensions.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Semiformula Tarski.Structure

universe u

/-! ## Elementary cuts -/

section

variable {M : Type*} [ORingStructure M]

namespace ClosedCut

variable {j : ℕ} [M↓[ℒₒᵣ] ⊧* 𝗜𝚺j] (I : ClosedCut M)

private lemma exists_bound_of_isElementary (hI : ∃ c, c ∉ I.carrier)
    (hj : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE j)
      I.endExtension.emb) (ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 j ℕ 3) (e : ℕ → I.carrier) (a : I.carrier)
    (h : ∀ x < a, ∃ y z, ψ.val.Eval ![z, x, y] e) :
    ∃ b, ∀ x < a, ∃ y < b, ∃ z, ψ.val.Eval ![z, x, y] e := by
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺j)
  obtain ⟨c₀, hc₀⟩ := hI
  let ι : I.carrier ⊂ₑ M := { I.endExtension with
    not_surjective h := hc₀ <| by obtain ⟨x, rfl⟩ := h c₀; exact x.property }
  have hψ' (x y z : I.carrier) :
      ψ.val.Eval ![z.val, x.val, y.val] (I.endExtension.emb ∘ e) ↔ ψ.val.Eval ![z, x, y] e := by
    simpa [Matrix.comp_vecCons''] using hj ⟨j, le_rfl, 𝚷, ψ.val_prenexHierarchy⟩ ![z, x, y] e
  have hlt {y c : M} (hy : y ∈ I.carrier) (hc : c ∉ I.carrier) : y < c := by
    by_contra! h₁
    exact hc <| h₁.lt_or_eq.elim (I.mem_of_lt · hy) (· ▸ hy)
  let Θ : ArithmeticSemiformula ℕ 1 :=
    ((((Rew.rewriteMap Nat.succ ▹ ψ.val) ⇜ ![#0, #2, #1]).bexsLT #2).bexsLT #1).ballLT &0
  let g : ℕ → M := a.val :>ₙ (Subtype.val ∘ e)
  have hΘ (c : M) : Θ.Eval ![c] g ↔
      ∀ x < a.val, ∃ y < c, ∃ z < c, ψ.val.Eval ![z, x, y] fun i ↦ (e i).val := by
    simp [Θ, g, eval_rewriteMap, Matrix.comp_vecCons'']
  have h₁ {c : M} (hc : c ∉ I.carrier) : Θ.Eval ![c] g := by
    apply (hΘ c).mpr
    intro x hx
    obtain ⟨y, z, h₂⟩ := h ⟨x, I.mem_of_lt hx a.property⟩ hx
    use y
    and_intros
    · exact hlt y.property hc
    · use z
      and_intros
      · exact hlt z.property hc
      · exact (hψ' _ y z).mpr h₂
  obtain ⟨b, hb, h₂⟩ : ∃ b ∈ I.carrier, Θ.Eval ![b] g := by
    by_contra! h₂
    obtain ⟨c, hc, h₃⟩ := overspill ι 𝚺 j (.mkSigma (∼Θ) (by simp [Θ])) g <| by
      intro b
      simpa [ι] using h₂ b.val b.property
    have hc' : c ∉ I.carrier := by
      intro h
      exact hc ⟨⟨c, h⟩, rfl⟩
    obtain ⟨d, rfl⟩ := eq_succ_of_pos (hlt I.zero_mem hc')
    have h₄ : ¬Θ.Eval ![d] g := by simpa using h₃ d (lt_add_one d)
    exact h₄ <| h₁ <| by intro h; exact hc' (I.succ_mem h)
  use ⟨b, hb⟩
  intro x hx
  obtain ⟨y, hy, z, hz, h₃⟩ := (hΘ b).mp h₂ x.val hx
  use ⟨y, I.mem_of_lt hy hb⟩
  and_intros
  · exact hy
  · use ⟨z, I.mem_of_lt hz hb⟩
    exact (hψ' x ⟨y, _⟩ ⟨z, _⟩).mp h₃

/-- A proper cut of a model of `𝗜𝚺 j` which is closed under the operations and
`𝚺ᴬ_[j]`-elementary satisfies `𝗕𝚺 (j + 1)`.
- [HP98, Lemma IV.1.22] -/
theorem models_BSigma_succ (hI : ∃ c, c ∉ I.carrier)
    (hj : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE j) I.endExtension.emb) :
    I.carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺 (j + 1) := by
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_InductionOnPrenexHierarchy_of_le (Nat.zero_le j)
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact I.endExtension.models_ISigma0
  · apply Semantics.ModelsSet.setOf_iff.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    suffices ∀ (e : ℕ → I.carrier) (a : I.carrier), (∀ x < a, ∃ y, φ.Eval ![x, y] e) →
        ∃ b, ∀ x < a, ∃ y < b, φ.Eval ![x, y] e by
      simpa [models_iff, Semiformula.eval_univCl, collectionAxiom, Semiformula.eval_ballLT,
        Semiformula.eval_bexsLT, Semiformula.eval_substs] using this
    obtain ⟨φ, rfl⟩ := hφ
    simpa using I.exists_bound_of_isElementary hI hj φ.sigmaInv

omit [M↓[ℒₒᵣ] ⊧* 𝗜𝚺j] in
/-- A cut of a model of `𝗕𝚺 (j + 1)` which is closed under the operations and
`𝚺ᴬ_[j]`-elementary satisfies `𝗕𝚺 (j + 1)`. -/
lemma models_BSigma_succ_of_models [M↓[ℒₒᵣ] ⊧* 𝗕𝚺(j + 1)]
    (hj : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE j) I.endExtension.emb) :
    I.carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺 (j + 1) := by
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺j := models_IBroadSigma_of_models_BSigma_succ
  by_cases hI : ∃ c, c ∉ I.carrier
  · exact I.models_BSigma_succ hI hj
  · push Not at hI
    let f : I.carrier ≃ₛ[ℒₒᵣ] M := { I.endExtension.emb with
      toFun_bij := ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, hI x⟩, rfl⟩⟩ }
    exact IsElementary.modelsTheory f.toElementarySubstructure.isElementary

end ClosedCut

/-- Finitely many elements of the downward closure have a common strict bound in the image. -/
lemma ClosedCut.exists_forall_lt_of_downwardClosure {S : Type*} [ORingStructure S]
    [S↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {ι : S ↪ₛ[ℒₒᵣ] M} {k : ℕ}
    (w : Fin k → (downwardClosure ι).carrier) : ∃ d, ∀ i, (w i).val < ι d := by
  choose g hg using fun i ↦ (w i).property
  obtain ⟨d, hd⟩ := (Set.finite_range g).bddAbove
  use d + 1
  intro i
  exact (hg i).trans_lt <| (EmbeddingClass.map_lt_map_iff ι).mpr <|
    lt_succ_iff_le.mpr <| hd <| Set.mem_range_self i

/-- The downward closure of a `𝚺ᴬ_[n]`-elementary substructure is a `𝚺ᴬ_[n]`-elementary cut if both
structures are models of `𝗜𝚺 n`. -/
lemma ClosedCut.isElementary_downwardClosure {n : ℕ} {S : Type*} [ORingStructure S]
    [S↓[ℒₒᵣ] ⊧* 𝗜𝚺n] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺n] {ι : S ↪ₛ[ℒₒᵣ] M}
    (h : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE n) ι) :
    IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE n) (downwardClosure ι).endExtension.emb := by
  let I := downwardClosure ι
  apply IsElementary.prenexHierarchyLE_of_tarskiVaught
  · intro k φ hφ v f
    exact (Bounding.bounded_absolute I.endExtension.emb hφ v f).symm
  · rintro m hm k φ v f ⟨x, hx⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
    have : S↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := m + n + 1)
    have : S↓[ℒₒᵣ] ⊧* 𝗕𝚺(m + n + 1) :=
      models_of_subtheory (inferInstance : S↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + n + 1))
    have : M↓[ℒₒᵣ] ⊧* 𝗕𝚺(m + n + 1) :=
      models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + n + 1))
    let l := φ.val.fvSup + k
    let ψ := φ.rew (φ.val.paramSubst fun i ↦ #(Fin.castLE (by omega) i))
    let w : Fin l → I.carrier := fun i ↦ if h : i < k then v ⟨i, h⟩ else f (i - k)
    have hψ (x : M) :
        M ⊧/(x :> Subtype.val ∘ w) ψ.val ↔ φ.val.Eval (x :> Subtype.val ∘ v) (Subtype.val ∘ f) := by
      rw [Bounding.Prenex.val_rew]
      apply eval_toSemisentence (φ := φ.val) _ (Fin.cases (by simp) fun i ↦ by simp [w])
      intro i
      change (x :> Subtype.val ∘ w) (Fin.succ ⟨i + k, by omega⟩) = (f i).val
      simp [w]
    obtain ⟨d, hd⟩ := exists_forall_lt_of_downwardClosure w
    obtain ⟨b, hb⟩ := strong_collection_tuple (n := m + n) (V := S)
      (R := fun w y ↦ S ⊧/(y :> w) ψ.val)
      ((Bounding.definable_of_hierarchy ((ψ.val_hierarchy.accum 𝚺).mono (by omega))
        Empty.elim).of_iff (by simp)) d
    let χ : ArithmeticSemiformula ℕ l :=
      (Matrix.conj fun i ↦ “#i < &0”) 🡒 (∃¹ Rew.emb ▹ ψ.val) 🡒 (Rew.emb ▹ ψ.val).bexsLT &1
    have hχ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (m + n + 1) (∀¹* χ) := by
      apply Bounding.Hierarchy.allClosure_iff.mpr
      simp [χ, (ψ.val_hierarchy.accum 𝚺).mono (show m + 1 ≤ m + n + 1 by omega),
        ψ.val_hierarchy.mono (show m ≤ m + n + 1 by omega)]
    have h₁ : ∀ w : Fin l → M, (∀ i, w i < ι d) → (∃ y, M ⊧/(y :> w) ψ.val) →
        ∃ y < ι b, M ⊧/(y :> w) ψ.val := by
      simpa [χ, eval_emb] using (h.hierarchy_of_prenexHierarchyLE 𝚷 hχ ![] (d :>ₙ fun _ ↦ b)).mpr <|
        by simpa [χ, eval_emb] using hb
    obtain ⟨y, hy, h₂⟩ := h₁ _ hd ⟨x, (hψ x).mpr hx⟩
    exact ⟨⟨y, b, hy.le⟩, (hψ y).mp h₂⟩

end

/-! ## The cut below definable elements -/

section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {j : ℕ} {M : Type u} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {A : Set M}

/-- The elements of `M` below an element which is `𝚺ᴬ_[j + 1]`-definable over `A`.
- [HP98, Definition IV.1.32] -/
def definableCut (j : ℕ) (A : Set M) : ClosedCut M :=
  .downwardClosure (sigmaDefinableClosure.emb j A)

namespace definableCut

@[simp]
lemma mem_iff {a : M} :
    a ∈ (definableCut j A).carrier ↔ ∃ c ∈ sigmaDefinableClosure (j + 1) A, a ≤ c :=
  ⟨fun ⟨c, h⟩ ↦ ⟨c.val, c.property, h⟩, fun ⟨c, hc, h⟩ ↦ ⟨⟨c, hc⟩, h⟩⟩

variable (j A) in
lemma sigmaDefinableClosure_subset : sigmaDefinableClosure (j + 1) A ⊆ (definableCut j A).carrier :=
  fun c hc ↦ mem_iff.mpr ⟨c, hc, le_rfl⟩

variable (j A) in
/-- The cut below the elements `𝚺ᴬ_[j + 1]`-definable over `A` is a `𝚺ᴬ_[j]`-elementary substructure
of a model of `𝗜𝚺 j`.
- [HP98, Lemma IV.1.42] -/
theorem sigmaElementary [M↓[ℒₒᵣ] ⊧* 𝗜𝚺j] : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE j)
    (definableCut j A).endExtension.emb :=
  have : (sigmaDefinableClosure (j + 1) A)↓[ℒₒᵣ] ⊧* 𝗜𝚺 j := sigmaDefinableClosure.models_ISigma j A
  ClosedCut.isElementary_downwardClosure fun ⟨m, hm, hφ⟩ ↦
    sigmaDefinableClosure.sigmaElementary j A ⟨m, hm.trans j.le_succ, hφ⟩

variable (j A) in
/-- [HP98, Theorem IV.1.33(1)(ii)] -/
theorem models_ElementaryArithmetic [M↓[ℒₒᵣ] ⊧* 𝗜𝚺(j + 1)] :
    (definableCut j A).carrier↓[ℒₒᵣ] ⊧* 𝗘𝗔 := by
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_InductionOnPrenexHierarchy_of_le (Nat.le_add_left 1 j)
  have : (definableCut j A).carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := (definableCut j A).endExtension.models_ISigma0
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact this
  · apply Semantics.ModelsSet.singleton_iff.mpr
    apply models_expAxiom_iff.mpr
    rintro ⟨x, hx⟩
    obtain ⟨c, hc, hxc⟩ := mem_iff.mp hx
    use ⟨Exp.exp x, mem_iff.mpr ⟨Exp.exp c, sigmaDefinableClosure.exp_mem hc,
      Exponential.monotone_le (exponential_exp x) (exponential_exp c) hxc⟩⟩
    exact ((definableCut j A).exponential_val_iff _ _).mp (exponential_exp x)

section

variable [M↓[ℒₒᵣ] ⊧* 𝗕𝚺(j + 1)]

/-- If a `𝚷ᴬ_[j]` formula has a witness in `M` for every tuple, then the tuples below an element
which is `𝚺ᴬ_[j + 1]`-definable over `A` have witnesses below such an element. -/
private lemma exists_bound_of_forall_exists {k : ℕ} (ψ : 𝚷ᴬ_[j].Semiformula ℕ (k + 1))
    {f : ℕ → M} (hf : ∀ i, f i ∈ sigmaDefinableClosure (j + 1) A)
    (h : ∀ w : Fin k → M, ∃ z, ψ.val.Eval (z :> w) f) {c : M}
    (hc : c ∈ sigmaDefinableClosure (j + 1) A) :
    ∃ t ∈ sigmaDefinableClosure (j + 1) A,
      ∀ w : Fin k → M, (∀ i, w i < c) → ∃ z < t, ψ.val.Eval (z :> w) f := by
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺j := models_IBroadSigma_of_models_BSigma_succ
  induction k generalizing f with
  | zero =>
    obtain ⟨z, hz, hψz, -⟩ :=
      exists_least_mem_sigmaDefinableClosure ψ (e := ![]) (fun i ↦ i.elim0) hf (h ![])
    use (⟨z, hz⟩ + 1 : sigmaDefinableClosure (j + 1) A).val, Subtype.property _
    intro w _
    exact ⟨z, lt_add_one z, by simpa [Matrix.empty_eq] using hψz⟩
  | succ k ih =>
    let ψ' : 𝚷ᴬ_[j].Semiformula ℕ (k + 1) :=
      .mkPi ((((Rew.rewriteMap Nat.succ ▹ ψ.val) ⇜
        (#0 :> #1 :> fun i ↦ #i.succ.succ.succ)).bexsLT #1).ballLT &0) (by simp)
    have hψ' (u : M) (w : Fin k → M) :
        ψ'.val.Eval (u :> w) (c :>ₙ f) ↔ ∀ x < c, ∃ z < u, ψ.val.Eval (z :> x :> w) f := by
      have hv (z x : M) : Semiterm.val (z :> x :> u :> w) (c :>ₙ f) ∘
          (#0 :> #1 :> fun i ↦ #i.succ.succ.succ : Fin (k + 2) → ArithmeticSemiterm ℕ (k + 3)) =
            z :> x :> w := by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ i => cases i using Fin.cases <;> simp
      simp [ψ', Semiformula.eval_rewriteMap, Semiformula.eval_substs, hv]
    obtain ⟨t, ht, htw⟩ := ih ψ' (f := c :>ₙ f)
      (by intro i; cases i <;> simp [hc, hf]) <| by
        intro w
        obtain ⟨u, hu⟩ := CollectionOnPrenexHierarchy.collection_of_definable
          (Γ := 𝚺) (n := j + 1) (R := fun x z ↦ ψ.val.Eval (z :> x :> w) f)
          (((Bounding.definable_of_hierarchy (ψ.pi_prop.accum 𝚺) f).retractiont
            (#1 :> #0 :> fun i ↦ &(w i))).of_iff fun v ↦ by
              congr! 2
              ext i
              cases i using Fin.cases with
              | zero => simp
              | succ i => cases i using Fin.cases <;> simp) c (fun x _ ↦ h (x :> w))
        use u
        exact (hψ' u w).mpr hu
    use t, ht
    intro w hw
    obtain ⟨u, hut, hu⟩ := htw (Matrix.vecTail w) (fun i ↦ hw i.succ)
    obtain ⟨z, hzu, hz⟩ := (hψ' u _).mp hu (w 0) (hw 0)
    use z, hzu.trans hut
    rw [← Matrix.cons_head_tail w]
    exact hz

variable (j A) in
/-- The cut below the elements `𝚺ᴬ_[j + 1]`-definable over `A` in a model of `𝗕𝚺 (j + 1)`
satisfies `𝗕𝚺 (j + 1)`.
- [HP98, Lemma IV.1.44(1)] -/
theorem models_BSigma : (definableCut j A).carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺 (j + 1) :=
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺j := models_IBroadSigma_of_models_BSigma_succ
  (definableCut j A).models_BSigma_succ_of_models (sigmaElementary j A)

/-- A prenex `𝚷ᴬ_[j + 2]` formula which holds in `M` for all values of its variables holds in the
cut for all values of its variables. -/
lemma models_of_forall_models {n : ℕ} (π : ℬ[<, ℒₒᵣ].Prenex 𝚷 (j + 2) Empty n)
    (h : ∀ v : Fin n → M, M ⊧/v π.val) (v : Fin n → (definableCut j A).carrier) :
    (definableCut j A).carrier ⊧/v π.val := by
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺j := models_IBroadSigma_of_models_BSigma_succ
  have : (sigmaDefinableClosure (j + 1) A)↓[ℒₒᵣ] ⊧* 𝗜𝚺 j := sigmaDefinableClosure.models_ISigma j A
  have : (sigmaDefinableClosure (j + 1) A)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := j)
  let ψ := π.piInv.sigmaInv.rew (Rew.emb : Rew ℒₒᵣ Empty (n + 2) ℕ (n + 2))
  apply (π.models_piInv v).mpr
  intro x
  apply (π.piInv.models_sigmaInv _).mpr
  obtain ⟨⟨c, hc⟩, hvc⟩ := ClosedCut.exists_forall_lt_of_downwardClosure (x :> v)
  obtain ⟨t, ht, h₁⟩ := exists_bound_of_forall_exists (.mkPi ψ.val ψ.val_hierarchy)
    (f := fun _ ↦ 0) (fun _ ↦ (0 : sigmaDefinableClosure (j + 1) A).property) (by
      intro w
      obtain ⟨z, hz⟩ := (π.piInv.models_sigmaInv _).mp <|
        (π.models_piInv _).mp (h (Matrix.vecTail w)) (Matrix.vecHead w)
      use z
      simpa [ψ, eval_emb] using hz) hc
  obtain ⟨z, hzt, hz⟩ := h₁ (Subtype.val ∘ (x :> v)) hvc
  let z' : (definableCut j A).carrier := ⟨z, mem_iff.mpr ⟨t, ht, hzt.le⟩⟩
  use z'
  have h₂ := sigmaElementary j A ⟨j, le_rfl, 𝚷, ψ.val_prenexHierarchy⟩ (z' :> x :> v) fun _ ↦ 0
  rw [Matrix.comp_vecCons''] at h₂
  simpa [ψ, eval_emb] using h₂.mp hz

/-- In a model of `𝗕𝚺 (j + 1)` the cut satisfies the prenex `𝚷ᴬ_[j + 2]` sentences which are true in
the model.
- [HP98, Lemma IV.1.43] -/
theorem models_of_prenexHierarchy_pi {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (j + 2) σ) (h : M↓[ℒₒᵣ] ⊧ σ) :
    (definableCut j A).carrier↓[ℒₒᵣ] ⊧ σ := by
  obtain ⟨π, rfl⟩ := hσ
  apply models_iff.mpr
  apply models_of_forall_models
  intro v
  simpa [Matrix.empty_eq] using models_iff.mp h

/-- An implication from a `𝚺ᴬ₁` formula to a prenex `𝚷ᴬ₂` formula that holds in `M` for all
parameters holds in the cut below the definable elements. -/
lemma models_imply_of_models {n : ℕ} (σ : 𝚺ᴬ₁.Semisentence n) (π : ℬ[<, ℒₒᵣ].Prenex 𝚷 2 Empty n)
    (h : ∀ v : Fin n → M, M ⊧/v σ.val → M ⊧/v π.val) (v : Fin n → (definableCut j A).carrier)
    (hv : (definableCut j A).carrier ⊧/v σ.val) : (definableCut j A).carrier ⊧/v π.val := by
  have : (definableCut j A).carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺(j + 1) := models_BSigma j A
  obtain ⟨σ', hσ'⟩ := Bounding.Prenex.models_exists_prenex (Γ' := 𝚺)
    (σ.sigma_prop.mono (Nat.le_add_left 1 j))
  let ρ : ArithmeticSemisentence (n + 2) :=
    (σ'.sigmaInv.val ⇜ (#1 :> fun i ↦ #i.succ.succ)) 🡒 (π.piInv.val ⇜ (#0 :> fun i ↦ #i.succ.succ))
  have hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (j + 1) π.piInv.val :=
    π.piInv.val_hierarchy.mono (Nat.le_add_left 1 j)
  obtain ⟨ρ', hρ'⟩ := Bounding.Prenex.models_exists_prenex.{_, u} (Γ := 𝚺) (s := j + 1) (φ := ρ)
    (Γ' := 𝚺) (by simp [ρ, hπ, σ'.sigmaInv.val_hierarchy.accum, -Bounding.Prenex.val_sigmaInv])
  have hρ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(j + 1)] (d : V) (u : Fin n → V) :
      V ⊧/(d :> u) ρ'.pi.val ↔ (V ⊧/(d :> u) σ'.sigmaInv.val → V ⊧/u π.val) := by
    have h₁ (x : V) : Semiterm.val (x :> d :> u) Empty.elim ∘
        (#1 :> fun i ↦ #i.succ.succ : Fin (n + 1) → ArithmeticSemiterm Empty (n + 2)) = d :> u := by
      ext i
      cases i using Fin.cases <;> simp
    have h₂ (x : V) : Semiterm.val (x :> d :> u) Empty.elim ∘
        (#0 :> fun i ↦ #i.succ.succ : Fin (n + 1) → ArithmeticSemiterm Empty (n + 2)) = x :> u := by
      ext i
      cases i using Fin.cases <;> simp
    simp only [Bounding.Prenex.models_pi, ← hρ' V, ρ, LogicalConnective.HomClass.map_imply,
      eval_substs, h₁, h₂, Bounding.Prenex.models_piInv π]
    exact forall_comm
  obtain ⟨d, hd⟩ := (σ'.models_sigmaInv v).mp ((hσ' _ v Empty.elim).mp hv)
  apply (hρ _ d v).mp _ hd
  apply models_of_forall_models
  intro w
  rw [← Matrix.cons_head_tail w]
  apply (hρ M _ _).mpr
  intro hw
  exact h _ <| (hσ' M _ Empty.elim).mpr <| (σ'.models_sigmaInv _).mpr ⟨_, hw⟩

end

/-- The cut below the definable elements refutes `𝗜𝚺 (j + 1)` once one of them is nonstandard.
- [HP98, Lemma IV.1.44(3)] -/
theorem not_models_ISigma [M↓[ℒₒᵣ] ⊧* 𝗕𝚺(j + 1)] (a : NonstandardElement M)
    (ha : (a : M) ∈ sigmaDefinableElements (j + 1) M) :
    ¬(definableCut j (∅ : Set M)).carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺 (j + 1) := by
  intro hI
  let I := definableCut j (∅ : Set M)
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺j := models_IBroadSigma_of_models_BSigma_succ
  have : I.carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_InductionOnPrenexHierarchy_of_le (Nat.le_add_left 1 j)
  have : I.carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺(j + 1) := models_BSigma j ∅
  have hsub := sigmaDefinableClosure_subset j (∅ : Set M)
  have hK {x : M} (hx : x ∈ sigmaDefinableElements (j + 1) M) :
      ⟨x, hsub hx⟩ ∈ sigmaDefinableElements (j + 1) I.carrier := by
    obtain ⟨φ, hφx⟩ := mem_sigmaDefinableElements_iff.mp hx
    obtain ⟨φ', hφ'⟩ := Bounding.Prenex.models_exists_prenex.{_, u} (Γ' := 𝚺) φ.sigma_prop
    have transfer (w z : I.carrier) :
        M ⊧/![w.val, z.val] φ'.sigmaInv.val ↔ I.carrier ⊧/![w, z] φ'.sigmaInv.val := by
      simpa [Matrix.comp_vecCons'', eval_emb] using sigmaElementary j (∅ : Set M)
        ⟨j, le_rfl, 𝚷, (φ'.sigmaInv.rew Rew.emb).val_prenexHierarchy⟩ ![w, z] fun _ ↦ 0
    have h₁ (y : M) : (∃ w, M ⊧/![w, y] φ'.sigmaInv.val) ↔ y = x :=
      (φ'.models_sigmaInv ![y]).symm.trans <| (hφ' M ![y] Empty.elim).symm.trans (hφx y)
    apply mem_sigmaDefinableElements_iff.mpr
    use .mkSigma φ'.val φ'.val_hierarchy
    intro z
    apply (φ'.models_sigmaInv ![z]).trans
    constructor
    · rintro ⟨w, hw⟩
      exact Subtype.ext <| (h₁ z.val).mp ⟨w.val, (transfer w z).mpr hw⟩
    · rintro rfl
      obtain ⟨w, hw, hχ, -⟩ := exists_least_mem_sigmaDefinableClosure (A := ∅)
        (.mkPi (φ'.sigmaInv.rew Rew.emb).val Bounding.Prenex.val_hierarchy) (e := ![x])
        (f := fun _ ↦ 0) (Fin.forall_fin_one.mpr hx)
        (fun _ ↦ (0 : sigmaDefinableClosure (j + 1) (∅ : Set M)).property) <| by
          simpa [eval_emb] using (h₁ x).mpr rfl
      use ⟨w, hsub hw⟩
      exact (transfer _ _).mp <| by simpa [eval_emb] using hχ
  obtain ⟨b, hb⟩ := exists_bound_sigmaDefinableElements (V := I.carrier) (j := j)
    ⟨⟨a, hsub ha⟩, fun m ↦ by
      apply I.endExtension.emb_lt_emb.mp
      rw [I.endExtension.emb_natCast]
      exact a.natCast_lt m⟩
  obtain ⟨c, hc, hbc⟩ := mem_iff.mp b.property
  exact (hb ⟨c, hsub hc⟩ (hK hc)).not_ge hbc

end definableCut

/-! ### The closure under definability and initial segments -/

variable (j M) in
/-- The cuts obtained by iterating `definableCut j`: each is generated by the elements definable
over the previous one, and the first by those definable without parameters.
- [HP98, Definition IV.1.32] -/
def iteratedDefinableCut : ℕ → ClosedCut M
  | 0 => definableCut j ∅
  | n + 1 => definableCut j (iteratedDefinableCut n).carrier

lemma iteratedDefinableCut_monotone : Monotone fun n ↦ (iteratedDefinableCut j M n).carrier :=
  monotone_nat_of_le_succ fun _ ↦
    (subset_sigmaDefinableClosure _ (j + 1)).trans (definableCut.sigmaDefinableClosure_subset j _)

variable (j M) in
/-- The union of the cuts `iteratedDefinableCut j M n`.
- [HP98, Definition IV.1.32] -/
def iteratedDefinableCutUnion : ClosedCut M where
  carrier := ⋃ n, (iteratedDefinableCut j M n).carrier
  succ_mem := by
    simp only [Set.mem_iUnion]
    exact fun ⟨n, hn⟩ ↦ ⟨n, Cut.succ_mem _ hn⟩
  mem_of_lt h := by
    simp only [Set.mem_iUnion]
    exact fun ⟨n, hn⟩ ↦ ⟨n, Cut.mem_of_lt _ h hn⟩
  zero_mem := Set.mem_iUnion.mpr ⟨0, ClosedCut.zero_mem _⟩
  one_mem := Set.mem_iUnion.mpr ⟨0, ClosedCut.one_mem _⟩
  add_mem := by
    simp only [Set.mem_iUnion]
    exact fun ⟨n, hn⟩ ⟨m, hm⟩ ↦ ⟨max n m, ClosedCut.add_mem _
      (iteratedDefinableCut_monotone (le_max_left n m) hn)
      (iteratedDefinableCut_monotone (le_max_right n m) hm)⟩
  mul_mem := by
    simp only [Set.mem_iUnion]
    exact fun ⟨n, hn⟩ ⟨m, hm⟩ ↦ ⟨max n m, ClosedCut.mul_mem _
      (iteratedDefinableCut_monotone (le_max_left n m) hn)
      (iteratedDefinableCut_monotone (le_max_right n m) hm)⟩

namespace iteratedDefinableCutUnion

@[simp]
lemma mem_iff {a : M} : a ∈ (iteratedDefinableCutUnion j M).carrier ↔
    ∃ n, a ∈ (iteratedDefinableCut j M n).carrier := Set.mem_iUnion

variable (j M) in
/-- The elements `𝚺ᴬ_[j + 1]`-definable over the union are its own elements. -/
lemma sigmaDefinableClosure_carrier :
    sigmaDefinableClosure (j + 1) (iteratedDefinableCutUnion j M).carrier =
      (iteratedDefinableCutUnion j M).carrier := by
  apply subset_antisymm _ (subset_sigmaDefinableClosure _ _)
  calc
    _ = ⋃ n, sigmaDefinableClosure (j + 1) (iteratedDefinableCut j M n).carrier :=
      sigmaDefinableClosure_iUnion _ iteratedDefinableCut_monotone.directed_le
    _ ⊆ _ := Set.iUnion_subset fun n ↦ (definableCut.sigmaDefinableClosure_subset j _).trans <|
      Set.subset_iUnion (fun n ↦ (iteratedDefinableCut j M n).carrier) (n + 1)

variable (j M) in
/-- In a model of `𝗜𝚺 j` the union is a `𝚺ᴬ_[j + 1]`-elementary substructure.
- [HP98, Lemma IV.1.45(2)] -/
theorem sigmaElementary [M↓[ℒₒᵣ] ⊧* 𝗜𝚺j] : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE (j + 1))
    (iteratedDefinableCutUnion j M).endExtension.emb :=
  isElementary_of_range_eq_sigmaDefinableClosure (A := (iteratedDefinableCutUnion j M).carrier) <|
    (ClosedCut.range_endExtension_emb _).trans (sigmaDefinableClosure_carrier j M).symm

/-- In a model of `𝗜𝚺 j` the union satisfies the prenex `𝚷ᴬ_[j + 2]` sentences which are true in the
model.
- [HP98, Theorem IV.1.33(1)(iii)] -/
theorem models_of_prenexHierarchy_pi [M↓[ℒₒᵣ] ⊧* 𝗜𝚺j] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (j + 2) σ) (h : M↓[ℒₒᵣ] ⊧ σ) :
    (iteratedDefinableCutUnion j M).carrier↓[ℒₒᵣ] ⊧ σ :=
  IsElementary.models_of_prenexHierarchy_pi_succ (sigmaElementary j M) hσ h

/-- If the union is a proper cut of a model of `𝗜𝚺 (j + 1)`, it satisfies `𝗕𝚺 (j + 2)`.
- [HP98, Lemma IV.1.45(1), Remark IV.1.46(1)] -/
theorem models_BSigma_of_proper [M↓[ℒₒᵣ] ⊧* 𝗜𝚺(j + 1)]
    (h : ∃ c, c ∉ (iteratedDefinableCutUnion j M).carrier) :
    (iteratedDefinableCutUnion j M).carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺 (j + 2) :=
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 j := models_InductionOnPrenexHierarchy_of_le (Nat.le_succ j)
  ClosedCut.models_BSigma_succ _ h (sigmaElementary j M)

variable (j M) in
/-- In a model of `𝗕𝚺 (j + 2)` the union satisfies `𝗕𝚺 (j + 2)`.
- [HP98, Lemma IV.1.45(1)] -/
theorem models_BSigma [M↓[ℒₒᵣ] ⊧* 𝗕𝚺(j + 2)] :
    (iteratedDefinableCutUnion j M).carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺 (j + 2) :=
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(j + 1) := models_IBroadSigma_of_models_BSigma_succ
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 j := models_InductionOnPrenexHierarchy_of_le (Nat.le_succ j)
  ClosedCut.models_BSigma_succ_of_models _ (sigmaElementary j M)

end iteratedDefinableCutUnion

end

/-! ## End extensions of models of `𝗕𝚺₁` -/

/-- Does every countable model of `𝗕𝚺₁` have a proper end extension to a model of
`𝗜𝚺₀`?
- [Kay91, Chapter 16, p. 269]
- [WP89] -/
open_problem exists_proper_endExtension_ISigma0_of_BSigma1 :=
  ∀ (M : Type) [Countable M] [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗕𝚺₁],
    ∃ (N : Type) (_ : ORingStructure N) (_ : M ⊂ₑ N), N↓[ℒₒᵣ] ⊧* 𝗜𝚺₀

end FFL.FirstOrder.Arithmetic
