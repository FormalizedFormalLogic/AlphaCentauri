module

public import AlphaCentauri.Interpretability.RobinsonQ

/-! # Local interpretability of $\mathsf{I}\Delta_0$ in $\mathsf{PA}^-$ -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The universal closure of `φ` over its free variables, keeping its bound variable. -/
def closeParameters (φ : ArithmeticSemiformula ℕ 1) : ArithmeticSemisentence 1 :=
  ∀¹^[φ.fvSup] (Rew.bind (fun _ ↦ #⟨φ.fvSup, by omega⟩)
    (fun x ↦ if h : x < φ.fvSup then #⟨x, by omega⟩ else #⟨φ.fvSup, by omega⟩) ▹ φ)

section

variable {V : Type*} [ORingStructure V] {φ : ArithmeticSemiformula ℕ 1}

lemma eval_closeParameters {x : V} :
    V ⊧/![x] (closeParameters φ) ↔ ∀ p : ℕ → V, φ.Eval ![x] p := by
  have h₁ (e : Fin φ.fvSup → V) : Matrix.appendr e ![x] ⟨φ.fvSup, by omega⟩ = x := by
    simp [Matrix.appendr, Matrix.vecAppend_eq_ite]
  have h₂ (e : Fin φ.fvSup → V) (i : ℕ) (hi : i < φ.fvSup) :
      Matrix.appendr e ![x] ⟨i, by omega⟩ = e ⟨i, hi⟩ := by
    simp [Matrix.appendr, Matrix.vecAppend_eq_ite, hi]
  simp only [closeParameters, Semiformula.eval_allItr, Semiformula.eval_rew, Function.comp_def,
    Rew.bind_bvar, Rew.bind_fvar, Matrix.cons_val_fin_one, Semiterm.val_bvar, h₁,
    Matrix.constant_eq_singleton]
  constructor
  · intro h p
    apply (Semiformula.eval_iff_of_funEqOn φ _).mp (h fun i ↦ p i)
    intro i hi
    simp [Semiformula.lt_fvSup_of_fvar? hi, h₂]
  · intro h e
    apply (Semiformula.eval_iff_of_funEqOn φ _).mp
      (h fun i ↦ if hi : i < φ.fvSup then e ⟨i, hi⟩ else x)
    intro i hi
    simp [Semiformula.lt_fvSup_of_fvar? hi, h₂]

/-- `φ x` holds whenever `φ 0` does and `φ y → φ (y + 1)` for all `y < x`, for every assignment to
the free variables of `φ`. -/
def inductionCoreFormula (φ : ArithmeticSemiformula ℕ 1) : ArithmeticSemisentence 1 :=
  closeParameters “x. !φ 0 → (∀ y < x, !φ y → !φ (y + 1)) → !φ x”

/-- The set defined by `inductionCoreFormula φ`. -/
def inductionCore (φ : ArithmeticSemiformula ℕ 1) : Set V :=
  {x | ∀ p : ℕ → V, φ.Eval ![0] p → (∀ y < x, φ.Eval ![y] p → φ.Eval ![y + 1] p) → φ.Eval ![x] p}

@[simp]
lemma eval_inductionCoreFormula {x : V} :
    V ⊧/![x] (inductionCoreFormula φ) ↔ x ∈ inductionCore φ := by
  simp [inductionCoreFormula, eval_closeParameters, inductionCore, Semiformula.eval_substs]

lemma models_succInd_of_subset_inductionCore {I : ClosedCut V} (hφ : ℬ[<, ℒₒᵣ].Closure φ)
    (hI : I.carrier ⊆ inductionCore φ) : I.carrier↓[ℒₒᵣ] ⊧ (succInd φ).univCl := by
  have h₁ (v : ℕ → I.carrier) (x : I.carrier) :
      φ.Eval ![x] v ↔ φ.Eval ![(x : V)] (I.endExtension.emb ∘ v) := by
    simpa [Matrix.comp_vecCons'', Matrix.empty_eq] using
      Bounding.bounded_absolute I.endExtension.emb hφ ![x] v
  suffices ∀ v : ℕ → I.carrier, φ.Eval ![0] v → (∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) →
      ∀ x, φ.Eval ![x] v by
    simpa [models_iff, succInd, Semiformula.eval_substs] using this
  intro v h0 hs x
  apply (h₁ v x).mpr <| hI x.2 _ ((h₁ v 0).mp h0) _
  intro y hy hφy
  have hyI : y ∈ I.carrier := I.mem_of_lt hy x.2
  exact (h₁ v ⟨y + 1, I.succ_mem hyI⟩).mp <| hs ⟨y, hyI⟩ <| (h₁ v ⟨y, hyI⟩).mpr hφy

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

lemma isInductive_inductionCore : IsInductive (inductionCore φ : Set V) := by
  constructor
  · intro p h0 _
    exact h0
  · intro x hx p h0 hs
    apply hs x (lt_add_one x)
    exact hx p h0 fun y hy ↦ hs y (hy.trans (lt_add_one x))

lemma isInductive_biInter_inductionCore (Φ : Finset (ArithmeticSemiformula ℕ 1)) :
    IsInductive (⋂ φ ∈ Φ, inductionCore φ : Set V) := by
  constructor
  · simpa using fun φ _ ↦ isInductive_inductionCore.1
  · simpa using fun x hx φ hφ ↦ isInductive_inductionCore.2 x (hx φ hφ)

lemma exists_finset_of_subset_ISigma0 {F : ArithmeticTheory} (hF : F ⊆ 𝗜𝚺₀) (hfin : F.Finite) :
    ∃ Φ : Finset (ArithmeticSemiformula ℕ 1), (∀ φ ∈ Φ, ℬ[<, ℒₒᵣ].Closure φ) ∧
      ∀ σ ∈ F, σ ∈ 𝗣𝗔⁻ ∨ ∃ φ ∈ Φ, σ = (succInd φ).univCl := by
  classical
  let g (σ : ArithmeticSentence) : ArithmeticSemiformula ℕ 1 :=
    if h : ∃ φ, ℬ[<, ℒₒᵣ].Closure φ ∧ σ = (succInd φ).univCl then h.choose else ⊤
  use hfin.toFinset.image g
  and_intros
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    rintro _ ⟨σ, -, rfl⟩
    by_cases h : ∃ φ, ℬ[<, ℒₒᵣ].Closure φ ∧ σ = (succInd φ).univCl
    · simpa [g, h] using h.choose_spec.1
    · simp [g, h]
  · intro σ hσ
    rcases hF hσ with hσ' | ⟨φ, hφ, rfl⟩
    · exact Or.inl hσ'
    have h : ∃ ψ, ℬ[<, ℒₒᵣ].Closure ψ ∧ (succInd φ).univCl = (succInd ψ).univCl :=
      ⟨φ, Bounding.PrenexHierarchy.zero_iff_bounded.mp hφ, rfl⟩
    right
    use g (succInd φ).univCl
    and_intros
    · exact Finset.mem_image_of_mem g (hfin.mem_toFinset.mpr hσ)
    · simpa [g, h] using h.choose_spec.2

end

namespace ISigma0

/-- $\mathsf{PA}^-$ interprets $\mathsf{PA}^- + F$ for every finite set $F$ of axioms of
$\mathsf{I}\Delta_0$.
- [HP98, Lemma V.5.11] -/
noncomputable abbrev interpretationOfFinite {F : ArithmeticTheory} (hF : F ⊆ 𝗜𝚺₀)
    (hfin : F.Finite) : 𝗣𝗔⁻ ⊳ 𝗣𝗔⁻ ∪ F :=
  have h := exists_finset_of_subset_ISigma0 hF hfin
  restrictInterpretation (cutClosureFormula (h.choose.conj' inductionCoreFormula)) <| by
    obtain ⟨hΦ, hFΦ⟩ := h.choose_spec
    intro V _ _
    have h₁ : {y : V | V ⊧/![y] (h.choose.conj' inductionCoreFormula)} =
        ⋂ φ ∈ h.choose, inductionCore φ := by
      ext y
      simp
    let I := closedCutOfInductive _ (h₁ ▸ isInductive_biInter_inductionCore h.choose)
    use I.carrier, inferInstance, I.endExtension.emb
    and_intros
    · intro x
      rw [ClosedCut.range_endExtension_emb]
      exact Set.ext_iff.mp (setOf_cutClosureFormula (h.choose.conj' inductionCoreFormula)) x
    · have : I.carrier↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := I.endExtension.models_peanoMinus
      simp only [Semantics.ModelsSet.union_iff]
      and_intros
      · exact this
      · apply models_theory_iff.mpr
        intro σ hσ
        rcases hFΦ σ hσ with hσ | ⟨φ, hφ, rfl⟩
        · exact models_theory_iff.mp this σ hσ
        · apply models_succInd_of_subset_inductionCore (hΦ φ hφ)
          exact (closedCutOfInductive_subset _).trans <| h₁.subset.trans <|
            Set.biInter_subset_of_mem hφ

end ISigma0

end FFL.FirstOrder.Arithmetic
