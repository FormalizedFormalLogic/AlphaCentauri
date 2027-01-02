module

public import AlphaCentauri.FirstOrder.LK.Interpretation.Restriction
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
/-! # Local interpretability of `𝗜𝚫₀` in `𝗣𝗔⁻` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section

variable {V : Type*} [ORingStructure V]

/-- A set containing `0` and closed under the successor. -/
def IsInductive (I : Set V) : Prop := 0 ∈ I ∧ ∀ x ∈ I, x + 1 ∈ I

/-- A set closed downward under `<`. -/
def IsDownwardClosed (I : Set V) : Prop := ∀ x y, y < x → x ∈ I → y ∈ I

/-- The elements of `I` which keep `I` closed when added on the right. -/
def addCore (I : Set V) : Set V := {x | x ∈ I ∧ ∀ y ∈ I, y + x ∈ I}

/-- The elements of `I` which keep `I` closed when multiplied on the right. -/
def mulCore (I : Set V) : Set V := {x | x ∈ I ∧ ∀ y ∈ I, y * x ∈ I}

/-- The elements all of whose predecessors under `<` and itself lie in `I`. -/
def downCore (I : Set V) : Set V := {x | ∀ y, y = x ∨ y < x → y ∈ I}

/-- `mulCore (addCore (downCore I))`.
- [HP98, Lemma V.5.9, Lemma V.5.10] -/
def cutClosure (I : Set V) : Set V := mulCore <| addCore <| downCore I

/-- The formula defining `addCore` of the set defined by `φ`. -/
def addCoreFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. !φ x ∧ ∀ y, !φ y → !φ (y + x)”

/-- The formula defining `mulCore` of the set defined by `φ`. -/
def mulCoreFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. !φ x ∧ ∀ y, !φ y → !φ (y * x)”

/-- The formula defining `downCore` of the set defined by `φ`. -/
def downCoreFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. ∀ y, y = x ∨ y < x → !φ y”

/-- The formula defining `cutClosure` of the set defined by `φ`. -/
def cutClosureFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  mulCoreFormula <| addCoreFormula <| downCoreFormula φ

variable (φ : ArithmeticSemisentence 1)

@[simp]
lemma setOf_addCoreFormula : {x : V | V ⊧/![x] (addCoreFormula φ)} = addCore {x | V ⊧/![x] φ} := by
  ext; simp [addCoreFormula, addCore]

@[simp]
lemma setOf_mulCoreFormula : {x : V | V ⊧/![x] (mulCoreFormula φ)} = mulCore {x | V ⊧/![x] φ} := by
  ext; simp [mulCoreFormula, mulCore]

@[simp]
lemma setOf_downCoreFormula :
    {x : V | V ⊧/![x] (downCoreFormula φ)} = downCore {x | V ⊧/![x] φ} := by
  ext; simp [downCoreFormula, downCore]

@[simp]
lemma setOf_cutClosureFormula :
    {x : V | V ⊧/![x] (cutClosureFormula φ)} = cutClosure {x | V ⊧/![x] φ} := by
  simp [cutClosureFormula, cutClosure]

section image

open Tarski.Structure (HomClass EmbeddingClass)

variable {W : Type*} [ORingStructure W] (ι : V ↪ₛ[ℒₒᵣ] W) (I : Set V)

lemma addCore_image : addCore (ι '' I) = ι '' addCore I := by
  have h₁ (x y : V) : ι x = ι y ↔ x = y := (EmbeddingClass.map_inj ι).eq_iff
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    simp_all [addCore, ← HomClass.map_add]
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    simp_all [addCore, ← HomClass.map_add]

lemma mulCore_image : mulCore (ι '' I) = ι '' mulCore I := by
  have h₁ (x y : V) : ι x = ι y ↔ x = y := (EmbeddingClass.map_inj ι).eq_iff
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    simp_all [mulCore, ← HomClass.map_mul]
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    simp_all [mulCore, ← HomClass.map_mul]

variable {ι I}

lemma downCore_image (hI : ∀ x ∈ I, ∀ y < ι x, y ∈ Set.range ι) :
    downCore (ι '' I) = ι '' downCore I := by
  have h₁ (x y : V) : ι x = ι y ↔ x = y := (EmbeddingClass.map_inj ι).eq_iff
  ext y
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := h y (Or.inl rfl)
    apply Set.mem_image_of_mem ι
    rintro y (rfl | hy)
    · exact hx
    · simpa [h₁] using h (ι y) (Or.inr (by simpa using hy))
  · rintro ⟨x, h, rfl⟩ y (rfl | hy)
    · exact Set.mem_image_of_mem ι <| h x (Or.inl rfl)
    · obtain ⟨y, rfl⟩ := hI x (h x (Or.inl rfl)) y hy
      exact Set.mem_image_of_mem ι <| h y (Or.inr (by simpa using hy))

/-- An embedding commutes with `cutClosure` on a set whose image has only elements of the range of
the embedding below it. -/
lemma cutClosure_image (hI : ∀ x ∈ I, ∀ y < ι x, y ∈ Set.range ι) :
    cutClosure (ι '' I) = ι '' cutClosure I := by
  simp only [cutClosure, downCore_image hI, addCore_image, mulCore_image]

end image

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {I : Set V} {x y z : V}

lemma IsInductive.downCore (hI : IsInductive I) : IsInductive (downCore I) := by
  constructor
  · rintro y (rfl | hy)
    · exact hI.1
    · exact absurd hy not_lt_zero
  · intro x hx y hy
    rcases hy with rfl | hy
    · exact hI.2 x (hx x (Or.inl rfl))
    · exact hx y (le_def.mp (lt_succ_iff_le.mp hy))

lemma isDownwardClosed_downCore : IsDownwardClosed (downCore I) := by
  intro x z hz hx y hy
  exact hx y (Or.inr (hy.elim (· ▸ hz) (·.trans hz)))

lemma IsInductive.addCore (hI : IsInductive I) : IsInductive (addCore I) := by
  constructor
  · exact ⟨hI.1, fun y hy ↦ by simpa using hy⟩
  · rintro x ⟨hx, hxs⟩
    exact ⟨hI.2 x hx, fun y hy ↦ by simpa [← add_assoc] using hI.2 _ (hxs y hy)⟩

lemma add_mem_addCore (hx : x ∈ addCore I) (hy : y ∈ addCore I) : x + y ∈ addCore I :=
  ⟨hy.2 x hx.1, fun z hz ↦ by simpa [← add_assoc] using hy.2 _ (hx.2 z hz)⟩

lemma IsDownwardClosed.addCore (hI : IsDownwardClosed I) : IsDownwardClosed (addCore I) := by
  rintro x z hz ⟨hx, hxs⟩
  exact ⟨hI x z hz hx, fun y hy ↦ hI _ _ (add_lt_add_right hz y) (hxs y hy)⟩

lemma IsInductive.mulCore (hI : IsInductive I) (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) :
    IsInductive (mulCore I) := by
  constructor
  · exact ⟨hI.1, fun y _ ↦ by simpa using hI.1⟩
  · rintro x ⟨hx, hxs⟩
    exact ⟨hI.2 x hx, fun y hy ↦ by simpa [mul_add_one] using hadd _ (hxs y hy) _ hy⟩

lemma add_mem_mulCore (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) (hx : x ∈ mulCore I)
    (hy : y ∈ mulCore I) : x + y ∈ mulCore I :=
  ⟨hadd _ hx.1 _ hy.1, fun z hz ↦ by simpa [mul_add] using hadd _ (hx.2 z hz) _ (hy.2 z hz)⟩

lemma mul_mem_mulCore (hx : x ∈ mulCore I) (hy : y ∈ mulCore I) : x * y ∈ mulCore I :=
  ⟨hy.2 x hx.1, fun z hz ↦ by simpa [← mul_assoc] using hy.2 _ (hx.2 z hz)⟩

lemma IsDownwardClosed.mulCore (hI : IsDownwardClosed I) : IsDownwardClosed (mulCore I) := by
  rintro x z hz ⟨hx, hxs⟩
  refine ⟨hI x z hz hx, fun y hy ↦ ?_⟩
  have h : y * z ≤ y * x := mul_le_mul_of_nonneg_left hz.le zero_le
  rcases h.eq_or_lt with h | h
  · exact h ▸ hxs y hy
  · exact hI _ _ h (hxs y hy)

/-- The closed cut `cutClosure I` of an inductive set `I`.
- [HP98, Lemma V.5.9, Lemma V.5.10] -/
def closedCutOfInductive (I : Set V) (hI : IsInductive I) : ClosedCut V :=
  have h := hI.downCore.addCore.mulCore fun _ hx _ hy ↦ add_mem_addCore hx hy
  { carrier := cutClosure I
    succ_mem {x} hx := h.2 x hx
    mem_of_lt {x y} hxy hy := isDownwardClosed_downCore.addCore.mulCore y x hxy hy
    zero_mem := h.1
    one_mem := zero_add_one (M := V) ▸ h.2 0 h.1
    add_mem := add_mem_mulCore fun _ hx _ hy ↦ add_mem_addCore hx hy
    mul_mem := mul_mem_mulCore }

lemma closedCutOfInductive_subset (hI : IsInductive I) : (closedCutOfInductive I hI).carrier ⊆ I :=
  fun x hx ↦ hx.1.1 x (Or.inl rfl)

end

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
  apply (h₁ v x).mpr <| hI x.property _ ((h₁ v 0).mp h0) _
  intro y hy hφy
  have hyI : y ∈ I.carrier := I.mem_of_lt hy x.property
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
  · intro _ hφ
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hφ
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

section

open DirectTranslation

variable {T U W : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T]

/-- If in every model of `T` the formula `D₁` defines the image of an end extension of a model of
`U`, and in every model of `U` the formula `D₂` defines the image of an end extension of a model of
`W`, then in every model of `T` some formula defines the image of an end extension of a model of
`W`. -/
lemma exists_endExtension_definition_trans {D₁ D₂ : ArithmeticSemisentence 1}
    (h₁ : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* T], ∃ (S : Type) (_ : ORingStructure S)
      (e : S ⊆ₑ V), (∀ x, V ⊧/![x] D₁ ↔ x ∈ Set.range e) ∧ S↓[ℒₒᵣ] ⊧* U)
    (h₂ : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* U], ∃ (S : Type) (_ : ORingStructure S)
      (e : S ⊆ₑ V), (∀ x, V ⊧/![x] D₂ ↔ x ∈ Set.range e) ∧ S↓[ℒₒᵣ] ⊧* W) :
    ∃ D : ArithmeticSemisentence 1, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* T],
      ∃ (S : Type) (_ : ORingStructure S) (e : S ⊆ₑ V),
        (∀ x, V ⊧/![x] D ↔ x ∈ Set.range e) ∧ S↓[ℒₒᵣ] ⊧* W := by
  have h₁' (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* T] : ∃ (S : Type) (_ : ORingStructure S)
      (ι : S ↪ₛ[ℒₒᵣ] V), (∀ x, V ⊧/![x] D₁ ↔ x ∈ Set.range ι) ∧ S↓[ℒₒᵣ] ⊧* U := by
    obtain ⟨S, _, e, he, hU⟩ := h₁ V
    exact ⟨S, inferInstance, e.emb, he, hU⟩
  use D₁ ⋏ (restrict ⟨D₁⟩ (provable_restrict_nonempty D₁ h₁')
    (provable_restrict_closed D₁ h₁')).translate D₂
  intro V _ _
  obtain ⟨S₁, _, e₁, he₁, hU⟩ := h₁ V
  obtain ⟨S₂, _, e₂, he₂, hW⟩ := h₂ S₁
  use S₂, inferInstance, e₂.trans e₁
  constructor
  · intro x
    apply (evalb_and_restrict_translate_iff ⟨D₁⟩ _ _ e₁.emb he₁ D₂ x).trans
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, rfl⟩ := (he₂ s).mp hs
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨e₂ t, (he₂ _).mpr ⟨t, rfl⟩, rfl⟩
  · exact hW

end

namespace ISigma0

/-- In every model of `𝗣𝗔⁻`, some formula defines the image of an end extension of a model of
`𝗣𝗔⁻ ∪ F`, for every finite set `F` of axioms of `𝗜𝚫₀`.
- [HP98, Lemma V.5.11] -/
lemma exists_endExtension_definition_of_finite {F : ArithmeticTheory} (hF : F ⊆ 𝗜𝚺₀)
    (hfin : F.Finite) :
    ∃ D : ArithmeticSemisentence 1, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻],
      ∃ (S : Type) (_ : ORingStructure S) (e : S ⊆ₑ V),
        (∀ x, V ⊧/![x] D ↔ x ∈ Set.range e) ∧ S↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ ∪ F := by
  obtain ⟨Φ, hΦ, hFΦ⟩ := exists_finset_of_subset_ISigma0 hF hfin
  use cutClosureFormula (Φ.conj' inductionCoreFormula)
  intro V _ _
  have h₁ : {y : V | V ⊧/![y] (Φ.conj' inductionCoreFormula)} = ⋂ φ ∈ Φ, inductionCore φ := by
    ext y
    simp
  let I := closedCutOfInductive _ (h₁ ▸ isInductive_biInter_inductionCore Φ)
  use I.carrier, inferInstance, I.endExtension
  and_intros
  · intro x
    rw [ClosedCut.range_endExtension_emb]
    exact Set.ext_iff.mp (setOf_cutClosureFormula (Φ.conj' inductionCoreFormula)) x
  · have : I.carrier↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := I.endExtension.models_peanoMinus
    apply Semantics.ModelsSet.union_iff.mpr
    and_intros
    · exact this
    · apply models_theory_iff.mpr
      intro σ hσ
      rcases hFΦ σ hσ with hσ | ⟨φ, hφ, rfl⟩
      · exact models_theory_iff.mp this σ hσ
      · apply models_succInd_of_subset_inductionCore (hΦ φ hφ)
        exact (closedCutOfInductive_subset _).trans <| h₁.subset.trans <|
          Set.biInter_subset_of_mem hφ

/-- `𝗣𝗔⁻` interprets `𝗣𝗔⁻ ∪ F` for every finite set `F` of axioms of
`𝗜𝚫₀`.
- [HP98, Lemma V.5.11] -/
noncomputable abbrev interpretationOfFinite {F : ArithmeticTheory} (hF : F ⊆ 𝗜𝚺₀)
    (hfin : F.Finite) : 𝗣𝗔⁻ ⊳! 𝗣𝗔⁻ ∪ F :=
  have h := exists_endExtension_definition_of_finite hF hfin
  restrictInterpretation h.choose <| by
    intro V _ _
    obtain ⟨S, _, e, he, hS⟩ := h.choose_spec V
    exact ⟨S, inferInstance, e.emb, he, hS⟩

end ISigma0

end FFL.FirstOrder.Arithmetic
