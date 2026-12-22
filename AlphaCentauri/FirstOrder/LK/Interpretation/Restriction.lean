module

public import AlphaCentauri.FirstOrder.LK.Interpretation.Basic
public import Foundation.FirstOrder.Arithmetic.Basic.Model

/-! # Restricting the domain of a structure -/

@[expose] public section

namespace FFL.FirstOrder.DirectTranslation

open Semiformula Tarski.Structure

variable {L : Language} [L.Eq] {T : Theory L} [𝗘𝗤 _ ⪯ T] (D : Semiformula.Operator L 1)

omit [L.Eq] in
lemma models_closed_iff {M : Type*} [Nonempty M] [Tarski.Structure L M] {k} (f : L.Func k) :
    M↓[L] ⊧ ∀¹* “(⋀ i, %D #(i : Fin k)) → %D !!(Semiterm.func f (#·))” ↔
      ∀ e : Fin k → M, (∀ i, D.val ![e i]) → D.val ![Tarski.Structure.func f e] := by
  simp [models_iff, Function.comp_def, Matrix.constant_eq_singleton]

/-- A translation keeping the function symbols commutes with their values. -/
lemma Model.val_func_of_func_eq {π : DirectTranslation T L} {M : Type*} [Nonempty M]
    [Tarski.Structure L M] [Tarski.Structure.Eq L M] [M↓[L] ⊧* T]
    (h : ∀ {k} (f : L.Func k), π.func f = (DirectTranslation.id T).func f) {k} (f : L.Func k)
    (v : Fin k → π.Model M) :
    ((Tarski.Structure.func f v : π.Model M) : M) = Tarski.Structure.func f fun i ↦ (v i : M) := by
  simpa [h, id_func_def, Operator.val, Operator.Eq.sentence_eq, Function.comp_def] using
    Model.eval_func f v

/-- A translation keeping the function symbols commutes with the values of operators. -/
lemma Model.val_operator_of_func_eq {π : DirectTranslation T L} {M : Type*} [Nonempty M]
    [Tarski.Structure L M] [Tarski.Structure.Eq L M] [M↓[L] ⊧* T]
    (h : ∀ {k} (f : L.Func k), π.func f = (DirectTranslation.id T).func f) {k}
    (v : Fin k → π.Model M) (o : Semiterm.Operator L k) :
    (Semiterm.Operator.val (M := π.Model M) v o : M) = o.val fun i ↦ (v i : M) := by
  unfold Semiterm.Operator.val
  generalize o.term = t
  induction t with
  | bvar x => rfl
  | fvar x => exact x.elim
  | func f w ih => simp [Semiterm.val_func, Model.val_func_of_func_eq h, ih, Function.comp_def]

variable (nonempty : T ⊢ “∃ x, %D x”)
  (closed : ∀ {k} (f : L.Func k),
    T ⊢ ∀¹* “(⋀ i, %D #(i : Fin k)) → %D !!(Semiterm.func f (#·))”)

/-- The translation keeping every symbol and restricting the domain to `D`. -/
def restrict : DirectTranslation T L where
  domain := D
  rel := (DirectTranslation.id T).rel
  func := (DirectTranslation.id T).func
  domain_nonempty := nonempty
  func_defined f := by
    apply Theory.Proof.complete_on_eq_models.{_, 0}
    intro M _ _ _ hT
    rw [models_funcDefined_iff]
    intro e he
    have h := (models_closed_iff D f).mp (models_of_provable hT (closed f)) e he
    apply ExistsUnique.intro _ ⟨h, by
      simp [id_func_def, Operator.val, Operator.Eq.sentence_eq, Function.comp_def]⟩
    intro y hy
    simpa [id_func_def, Operator.val, Operator.Eq.sentence_eq, Function.comp_def] using hy.2
  preserve_eq := by
    apply Theory.Proof.complete_on_eq_models.{_, 0}
    intro M _ _ _ _
    simp [models_iff, id_rel_def, Operator.val, Operator.Eq.sentence_eq]

variable {M : Type*} [Tarski.Structure L M]

@[simp]
lemma restrict_dom_iff {x : M} : (restrict D nonempty closed).Dom x ↔ D.val ![x] := Iff.rfl

variable [Nonempty M] [Tarski.Structure.Eq L M] [M↓[L] ⊧* T]

@[simp]
lemma restrict_val_func {k} (f : L.Func k) (v : Fin k → (restrict D nonempty closed).Model M) :
    ((Tarski.Structure.func f v : (restrict D nonempty closed).Model M) : M) =
      Tarski.Structure.func f fun i ↦ (v i : M) :=
  Model.val_func_of_func_eq (π := restrict D nonempty closed) (fun _ ↦ rfl) f v

@[simp]
lemma restrict_rel_iff {k} (R : L.Rel k) (v : Fin k → (restrict D nonempty closed).Model M) :
    Tarski.Structure.rel R v ↔ Tarski.Structure.rel R fun i ↦ (v i : M) := by
  rw [Model.rel_iff]
  simp [restrict, id_rel_def, Operator.val, Function.comp_def]

/-- The model of a restriction embeds into the structure it was cut from. -/
def restrictEmbedding : (restrict D nonempty closed).Model M ↪ₛ[L] M where
  toFun := Model.val
  func' f v := by simp [Function.comp_def]
  rel' R v := by simp [Function.comp_def]
  rel_inv' R v := by simp [Function.comp_def]
  toFun_inj _ _ := Model.val_inj_iff.mp

/-- The bijection from the source of an embedding onto the model of the restriction to its
image. -/
noncomputable def restrictEquiv {S : Type*} [Tarski.Structure L S] (ι : S ↪ₛ[L] M)
    (hι : ∀ x, D.val ![x] ↔ x ∈ Set.range ι) : S ≃ (restrict D nonempty closed).Model M :=
  Equiv.ofBijective (fun s ↦ ⟨ι s, (hι _).mpr ⟨s, rfl⟩⟩) ⟨by
    intro s t h
    exact EmbeddingClass.map_inj ι (congrArg Model.val h), by
    intro x
    obtain ⟨s, hs⟩ := (hι x.val).mp x.dom
    use s
    ext
    exact hs⟩

section

variable {S : Type*} [Tarski.Structure L S] (ι : S ↪ₛ[L] M)
  (hι : ∀ x, D.val ![x] ↔ x ∈ Set.range ι)

private lemma restrictEquiv_rel {k} (R : L.Rel k) {v : Fin k → S}
    {w : Fin k → (restrict D nonempty closed).Model M}
    (hw : ∀ i, restrictEquiv D _ _ ι hι (v i) = w i) :
    Tarski.Structure.rel R v ↔ Tarski.Structure.rel R w := by
  obtain rfl : w = restrictEquiv D _ _ ι hι ∘ v := funext fun i ↦ (hw i).symm
  rw [restrict_rel_iff, ← EmbeddingClass.rel ι]
  rfl

private lemma restrictEquiv_func {k} (f : L.Func k) {v : Fin k → S}
    {w : Fin k → (restrict D nonempty closed).Model M}
    (hw : ∀ i, restrictEquiv D _ _ ι hι (v i) = w i) :
    restrictEquiv D _ _ ι hι (Tarski.Structure.func f v) = Tarski.Structure.func f w := by
  obtain rfl : w = restrictEquiv D _ _ ι hι ∘ v := funext fun i ↦ (hw i).symm
  ext
  rw [restrict_val_func]
  exact EmbeddingClass.func ι f v

include hι in
/-- The model of a restriction to the image of an embedding is elementarily equivalent to the
source of the embedding. -/
lemma restrict_elementaryEquiv [Nonempty S] :
    S ≡ₑ[L] (restrict D nonempty closed).Model M :=
  Tarski.Structure.ElementaryEquiv.of_equiv (restrictEquiv D _ _ ι hι)
    (restrictEquiv_rel D _ _ ι hι) (restrictEquiv_func D _ _ ι hι)

include hι in
/-- A formula translated by the restriction to the image of an embedding holds at the image of
`v` if and only if the formula holds at `v` in the source of the embedding. -/
lemma evalb_restrict_translate_iff {n : ℕ} (φ : Semisentence L n) (v : Fin n → S) :
    M ⊧/(ι ∘ v) ((restrict D nonempty closed).translate φ) ↔ S ⊧/v φ := by
  have := Model.evalb_translate_iff (π := restrict D nonempty closed) (M := M) (φ := φ)
    (e := restrictEquiv D _ _ ι hι ∘ v)
  refine this.trans ?_
  exact (Tarski.Structure.ElementaryEquiv.eval_iff_of_equiv (restrictEquiv D _ _ ι hι)
    (f₁ := Empty.elim) (f₂ := Empty.elim) (by simp) (by simp)
    (restrictEquiv_rel D _ _ ι hι) (restrictEquiv_func D _ _ ι hι) φ).symm

include hι in
/-- The conjunction of `D` and a formula `φ` translated by the restriction to the image of an
embedding defines the image of the set that `φ` defines in the source of the embedding. -/
lemma evalb_and_restrict_translate_iff (φ : Semisentence L 1) (x : M) :
    M ⊧/![x] (D.sentence ⋏ (restrict D nonempty closed).translate φ) ↔
      ∃ s, S ⊧/![s] φ ∧ ι s = x := by
  have hv (s : S) : ι ∘ ![s] = ![ι s] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact i.elim0
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
  constructor
  · rintro ⟨hx, hφ⟩
    obtain ⟨s, rfl⟩ := (hι x).mp hx
    use s
    rw [← evalb_restrict_translate_iff D nonempty closed ι hι, hv]
    exact ⟨hφ, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    use (hι _).mpr ⟨s, rfl⟩
    rw [← hv]
    exact (evalb_restrict_translate_iff D nonempty closed ι hι φ ![s]).mpr hs

end

end FFL.FirstOrder.DirectTranslation

namespace FFL.FirstOrder.Arithmetic

open DirectTranslation

variable {T U : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T] (D : ArithmeticSemisentence 1)
  (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* T], ∃ (S : Type) (_ : ORingStructure S)
    (ι : S ↪ₛ[ℒₒᵣ] V), (∀ x, V ⊧/![x] D ↔ x ∈ Set.range ι) ∧ S↓[ℒₒᵣ] ⊧* U)

include h

lemma provable_restrict_nonempty : T ⊢ “∃ x, %(⟨D⟩ : Semiformula.Operator ℒₒᵣ 1) x” := by
  apply Arithmetic.complete.{0}
  intro V _ _
  obtain ⟨S, _, ι, hι, _⟩ := h V
  rw [models_domainNonempty_iff]
  use ι 0
  exact (hι _).mpr ⟨0, rfl⟩

lemma provable_restrict_closed {k} (f : Language.Func ℒₒᵣ k) :
    T ⊢ ∀¹* “(⋀ i, %(⟨D⟩ : Semiformula.Operator ℒₒᵣ 1) #(i : Fin k)) →
      %(⟨D⟩ : Semiformula.Operator ℒₒᵣ 1) !!(Semiterm.func f (#·))” := by
  apply Arithmetic.complete.{0}
  intro V _ _
  obtain ⟨S, _, ι, hι, _⟩ := h V
  rw [models_closed_iff]
  intro e he
  choose s hs using fun i ↦ (hι (e i)).mp (he i)
  apply (hι _).mpr
  use Tarski.Structure.func f s
  rw [Tarski.Structure.EmbeddingClass.func ι]
  congr 1
  exact funext hs

/-- An interpretation of `U` in `T` which keeps every symbol and restricts the domain to `D`,
given that in every model of `T` the formula `D` defines the image of an embedding of a model of
`U`. -/
noncomputable abbrev restrictInterpretation : T ⊳! U where
  trln := restrict ⟨D⟩ (provable_restrict_nonempty D h) (provable_restrict_closed D h)
  interpret_theory σ hσ := by
    apply Arithmetic.complete.{0}
    intro V _ _
    obtain ⟨S, _, ι, hι, hU⟩ := h V
    apply Model.translate_iff.mpr
    exact (restrict_elementaryEquiv _ _ _ ι hι).models.mp (models_theory_iff.mp hU σ hσ)

end FFL.FirstOrder.Arithmetic
