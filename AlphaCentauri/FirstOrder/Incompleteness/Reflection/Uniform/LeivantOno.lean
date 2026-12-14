module

public meta import AlphaCentauri.Zoo.Attribute
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform.Induction
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.ISigma
public import AlphaCentauri.FirstOrder.Arithmetic.Model.BSigma
/-!
# Leivant–Ono theorem

`𝗜𝚺 n` as `𝗘𝗔` with uniform reflection.

- [AB05, Theorem 154]
- [Bek05, Theorem 7]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

variable {n : ℕ}

/-- A model of `𝗘𝗔` and of uniform prenex `𝚷ᴬ_[n + 2]` reflection for `𝗘𝗔` satisfies induction
for prenex `𝚺ᴬ_[n]` formulas.
- [Bek05, Theorem 7] -/
lemma models_succInd_of_uniformReflection_ElementaryArithmetic {V : Type} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] [V↓[ℒₒᵣ] ⊧* 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 2)] 𝗘𝗔]
    (χ : ℬ[<, ℒₒᵣ].Prenex 𝚺 n ℕ 1) : V↓[ℒₒᵣ] ⊧ .univCl (succInd χ.val) := by
  set ψ := χ.rew (χ.val.paramSubst ![#0])
  obtain ⟨θ, hθψ⟩ := exists_inductionImplication.{0} ψ
  simp only [models_iff, Semiformula.eval_univCl, succInd]
  simp only [LogicalConnective.HomClass.map_imply, Semiformula.eval_substs, Semiformula.eval_all,
    LogicalConnective.Prop.arrow_eq]
  intro f
  have hψ (x : V) :
      Semiformula.Eval (x :> fun i ↦ f i) Empty.elim ψ.val ↔ χ.val.Eval ![x] f :=
    (χ.val_rew _).symm ▸ Semiformula.eval_toSemisentence_one χ.val x f
  have hrfn : V ⊧/![] (𝗘𝗔.uniformReflectionSchema θ.val) :=
    models_iff.mp <| Semantics.ModelsSet.models _
      (show _ ∈ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 2)] 𝗘𝗔 from
        ⟨_, _, θ.val_prenexHierarchy, rfl⟩)
  intro h₀ hs x
  have hprov :=
    EA.Bootstrapping.provable_substNumerals_of_provable_zero_of_provable_succ
      (T := 𝗘𝗔) θ.val (provable_inductionImplication_zero hθψ)
      (provable_inductionImplication_succ hθψ) x (fun i ↦ f i)
  have h := (hθψ V Empty.elim x _).mp
    ((EA.models_uniformReflectionSchema_iff 𝗘𝗔 θ.val).mp hrfn _ hprov)
  simp only [hψ] at h
  simpa using h (by simpa using h₀) (by simpa using hs)

/-- `𝗘𝗔` together with the uniform reflection principle of `𝗘𝗔` for prenex
`𝚷ᴬ_[n + 2]` formulas proves `𝗜𝚺 n`.
- [AB05, Theorem 154]
- [Bek05, Theorem 7] -/
theorem ISigma_weakerThan_ElementaryArithmetic_union_uniformReflectionOn_Pi (n : ℕ) :
    𝗜𝚺 n ⪯ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 2)] 𝗘𝗔 :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 2)] 𝗘𝗔 :=
    WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔) inferInstance
  weakerThan_of_models.{0} _ _ fun V _ hV ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 :=
      ModelsTheory.of_add_left V 𝗘𝗔 (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 2)] 𝗘𝗔)
    have : V↓[ℒₒᵣ] ⊧* 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 2)] 𝗘𝗔 :=
      ModelsTheory.of_add_right V 𝗘𝗔 (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 2)] 𝗘𝗔)
    apply Semantics.ModelsSet.union_iff.mpr
    and_intros
    · infer_instance
    · apply Semantics.ModelsSet.setOf_iff.mpr
      rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
      exact models_succInd_of_uniformReflection_ElementaryArithmetic φ

/-- For `1 ≤ n`, `𝗘𝗔` together with the uniform reflection principle of `𝗘𝗔` for
prenex `𝚷ᴬ_[n + 2]` formulas proves `𝗜𝚺₁`.
- [AB05, Theorem 154]
- [Bek05, Theorem 7] -/
theorem ISigma1_weakerThan_ElementaryArithmetic_union_uniformReflectionOn_Pi (hn : 1 ≤ n) :
    𝗜𝚺₁ ⪯ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 2)] 𝗘𝗔 :=
  ISigma_weakerThan_of_le_trans hn
    (ISigma_weakerThan_ElementaryArithmetic_union_uniformReflectionOn_Pi n)

lemma provable_union_uniformReflectionOn_Pi_ElementaryArithmetic {s : ℕ} (hn : 1 ≤ n)
    (hs : s ≤ n + 2) : 𝗜𝚺 n ⊢* 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] 𝗘𝗔 := by
  rintro φ (hφ | hφ)
  · exact (ISigma_weakerThan_of_le hn).pbl (WeakerThan.pbl (𝓢 := 𝗘𝗔) (by_axm hφ))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ISigma.provable_uniformReflectionOn_Pi_ElementaryArithmetic (by omega) hφ

/-- For `1 ≤ n`, `𝗜𝚺 n` proves `𝗘𝗔` together with the uniform reflection
principle of `𝗘𝗔` for prenex `𝚷ᴬ_[n + 1]` formulas.
- [Bek05, Theorem 7] -/
theorem ElementaryArithmetic_union_uniformReflectionOn_Pi_weakerThan_ISigma (hn : 1 ≤ n) :
    𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] 𝗘𝗔 ⪯ 𝗜𝚺 n :=
  WeakerThan.ofAxm! (provable_union_uniformReflectionOn_Pi_ElementaryArithmetic hn (by omega))

/-- For `1 ≤ n`, `𝗜𝚺 n` is equivalent to `𝗘𝗔` together with the uniform
reflection principle of `𝗘𝗔` for prenex `𝚷ᴬ_[n + 2]` formulas.
- [AB05, Theorem 154]
- [Bek05, Theorem 7] -/
theorem ISigma_equiv_uniformReflection_ElementaryArithmetic (hn : 1 ≤ n) :
    𝗜𝚺 n ≊ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 2)] 𝗘𝗔 := by
  apply Equiv.antisymm
  constructor
  · exact ISigma_weakerThan_ElementaryArithmetic_union_uniformReflectionOn_Pi n
  · exact WeakerThan.ofAxm! (provable_union_uniformReflectionOn_Pi_ElementaryArithmetic hn le_rfl)

@[zoo]
instance : 𝗜𝚺 1 ≊ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 3] 𝗘𝗔 :=
  ISigma_equiv_uniformReflection_ElementaryArithmetic (n := 1) (by decide)

@[zoo]
instance : 𝗜𝚺 2 ≊ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 4] 𝗘𝗔 :=
  ISigma_equiv_uniformReflection_ElementaryArithmetic (n := 2) (by decide)

@[zoo]
instance : 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗘𝗔 ⪯ 𝗜𝚺₁ :=
  WeakerThan.ofAxm!
    (provable_union_uniformReflectionOn_Pi_ElementaryArithmetic (n := 1) (s := 1) le_rfl (by omega))

/-- **Kreisel–Lévy theorem**: `𝗣𝗔` is equivalent to `𝗘𝗔` together with the full uniform
reflection principle of `𝗘𝗔`.
- [AB05, Theorem 152] -/
@[zoo]
theorem Peano_equiv_uniformReflection_ElementaryArithmetic : 𝗣𝗔 ≊ 𝗘𝗔 ∪ 𝗥𝗙𝗡 𝗘𝗔 := by
  apply Equiv.antisymm
  constructor
  · have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔 ∪ 𝗥𝗙𝗡 𝗘𝗔 := WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗘𝗔) inferInstance
    apply weakerThan_of_models.{0}
    intro V _ hV
    have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 := ModelsTheory.of_add_left V 𝗘𝗔 (𝗥𝗙𝗡 𝗘𝗔)
    have hR : V↓[ℒₒᵣ] ⊧* 𝗥𝗙𝗡 𝗘𝗔 := ModelsTheory.of_add_right V 𝗘𝗔 (𝗥𝗙𝗡 𝗘𝗔)
    apply Semantics.ModelsSet.union_iff.mpr
    and_intros
    · infer_instance
    · apply Semantics.ModelsSet.setOf_iff.mpr
      rintro _ ⟨φ, -, rfl⟩
      obtain ⟨s, hs⟩ := ℬ[<, ℒₒᵣ].exists_prenexHierarchy_eval_iff φ
      obtain ⟨ψ, hψ⟩ := hs 𝚺 s le_rfl
      have : V↓[ℒₒᵣ] ⊧* 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (s + 2)] 𝗘𝗔 :=
        Semantics.ModelsSet.of_subset hR (uniformReflectionOn_mono fun _ _ ↦ trivial)
      have h := models_succInd_of_uniformReflection_ElementaryArithmetic (V := V) ψ
      simp only [models_iff, Semiformula.eval_univCl, succInd] at h ⊢
      have hφψ (x : V) (f : ℕ → V) : φ.Eval ![x] f ↔ ψ.val.Eval ![x] f := hψ V ![x] f
      simpa [Semiformula.eval_substs, hφψ] using h
  · apply WeakerThan.ofAxm!
    rintro σ (hσ | hσ)
    · exact WeakerThan.pbl (𝓢 := 𝗜𝚺₁) (WeakerThan.pbl (𝓢 := 𝗘𝗔) (by_axm hσ))
    · exact Peano.provable_uniformReflection_ElementaryArithmetic hσ

/-- The cut below the `𝚺ᴬ_[j + 1]`-definable elements of a nonstandard model of `𝗣𝗔` satisfies the
uniform reflection principle of `𝗘𝗔` for prenex `𝚷ᴬ₂` formulas. -/
lemma definableCut.models_uniformReflectionOn_Pi2 {j : ℕ} {M : Type} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (a : NonstandardElement M) :
    (definableCut j M).carrier↓[ℒₒᵣ] ⊧* 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 := by
  have : M↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 :=
    haveI : 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 ⪯ 𝗣𝗔 :=
      WeakerThan.trans (ElementaryArithmetic_union_uniformReflectionOn_Pi_weakerThan_ISigma le_rfl)
        inferInstance
    models_of_subtheory (U := 𝗣𝗔) inferInstance
  apply Semantics.ModelsSet.setOf_iff.mpr
  rintro _ ⟨k, _, ⟨π, rfl⟩, rfl⟩
  have hM : M ⊧/![] (𝗘𝗔.uniformReflectionSchema π.val) :=
    models_iff.mp <| Semantics.ModelsSet.models _
      (show _ ∈ 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 from
        Or.inr ⟨_, _, π.val_prenexHierarchy, rfl⟩)
  let σ : 𝚺ᴬ₁.Semisentence (k + 1) := .mkSigma
    ((Rew.subst (#0 :> (↑(Encodable.encode π.val) : Semiterm ℒₒᵣ Empty (k + 1)) :>
      fun i : Fin k ↦ #i.succ) ▹ (Bootstrapping.Arithmetic.ssnums (k := k)).val) ⋏
    (Rew.subst ![#0] ▹ 𝗘𝗔.standardProvability.prov)) (by simp)
  have hschema (V : Type) [ORingStructure V] :
      V ⊧/![] (𝗘𝗔.uniformReflectionSchema π.val) ↔
        ∀ v : Fin (k + 1) → V, V ⊧/v σ.val → V ⊧/v (π.rew Rew.bShift).val := by
    simp only [Theory.uniformReflectionSchema, Semiformula.eval_allClosure, Semiformula.eval_all,
      LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq, σ,
      Bounding.HierarchySymbol.Semiformula.val_mkSigma, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, Bounding.Prenex.val_rew, Fin.forall_fin_succ_pi, and_imp]
    exact forall_comm
  apply models_iff.mpr
  apply (hschema _).mpr
  intro v hv
  apply definableCut.models_imply_of_models a σ (π.rew Rew.bShift) _ v hv
  exact (hschema M).mp hM

/-- `𝗘𝗔` together with the uniform reflection principle of `𝗘𝗔` for prenex `𝚷ᴬ₂` formulas is
strictly weaker than `𝗜𝚺₁`.
- [HP98, Theorem IV.1.33] -/
@[zoo]
theorem ElementaryArithmetic_union_uniformReflectionOn_Pi2_strictlyWeakerThan_ISigma1 :
    𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 ⪱ 𝗜𝚺₁ := by
  obtain ⟨M, _, _, a, ha⟩ := exists_model_nonstandard_sigmaDefinableElement
  constructor
  · exact ElementaryArithmetic_union_uniformReflectionOn_Pi_weakerThan_ISigma le_rfl
  · intro h
    have : (definableCut 0 M).carrier↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔 :=
      Semantics.ModelsSet.union_iff.mpr
        ⟨definableCut.models_ElementaryArithmetic, definableCut.models_uniformReflectionOn_Pi2 a⟩
    exact definableCut.not_models_ISigma a ha <|
      models_of_subtheory (T := 𝗜𝚺₁) (U := 𝗘𝗔 ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔) this

end FFL.FirstOrder.Arithmetic
