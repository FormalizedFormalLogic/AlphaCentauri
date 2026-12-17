module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma1.PrimrecCode
public import AlphaCentauri.FirstOrder.Arithmetic.PRA.Basic
public import AlphaCentauri.FirstOrder.LK.Interpretation.Basic
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv
public import Foundation.FirstOrder.LK.Interpretation

/-!
# Interpretations of `𝗜𝚺(PR) n` in `𝗜𝚺 n` and of `𝗣𝗔(PR)` in `𝗣𝗔`

Reading each function symbol of `ℒₚᵣ` as its `𝚺ᴬ₁` graph turns a model of `𝗜𝚺₁` and `𝗜𝚺 n` into
a model of `𝗜𝚺(PR) n`, and a model of `𝗣𝗔` into a model of `𝗣𝗔(PR)`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Language Semiterm Semiformula

/-- The direct translation of `ℒₚᵣ` sending each function symbol to the graph of its code. -/
def primrecTranslation (T : ArithmeticTheory) [𝗘𝗤 ℒₒᵣ ⪯ T] [𝗜𝚺₁ ⪯ T] :
    DirectTranslation T ℒₚᵣ where
  domain := ⟨⊤⟩
  rel | .equal => Semiformula.Operator.Eq.eq
  func e := ⟨(PrimrecCode.graph e).val⟩
  domain_nonempty := by
    apply complete T
    intro (V : Type) _ _
    apply (DirectTranslation.models_domainNonempty_iff _).mpr
    use 0
    simp [Semiformula.Operator.val]
  func_defined e := by
    apply complete T
    intro (V : Type) _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ T inferInstance
    apply (DirectTranslation.models_funcDefined_iff _ _).mpr
    intro v _
    apply ExistsUnique.intro (PrimrecCode.value V e v)
    · simp [Semiformula.Operator.val, (PrimrecCode.value_defined e).iff]
    · rintro y ⟨-, hy⟩
      simpa [Semiformula.Operator.val, (PrimrecCode.value_defined e).iff] using hy
  preserve_eq := by
    apply complete T
    intro (V : Type) _ _
    apply (DirectTranslation.models_preserveEq_iff _ _).mpr
    intro x y _ _
    simp [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]

namespace primrecTranslation

open Bounding Bounding.HierarchySymbol DirectTranslation

variable {T : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T] [𝗜𝚺₁ ⪯ T]
  {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* T] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k n : ℕ}

omit [V↓[ℒₒᵣ] ⊧* T] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
@[simp]
lemma dom (x : V) : (primrecTranslation T).Dom x := by
  simp [dom_iff, primrecTranslation, Semiformula.Operator.val]

@[simp]
lemma val_func (e : PrimrecCode k) (v : Fin k → (primrecTranslation T).Model V) :
    ((Tarski.Structure.func (L := ℒₚᵣ) e v : (primrecTranslation T).Model V) : V) =
      PrimrecCode.value V e fun i ↦ v i := by
  symm
  apply Model.func_iff'.mpr
  constructor
  · simp
  · simp [primrecTranslation, Semiformula.Operator.val, (PrimrecCode.value_defined e).iff]

@[simp]
lemma func_zero (v : Fin 0 → (primrecTranslation T).Model V) :
    Tarski.Structure.func (L := ℒₚᵣ) PrimrecCode.zero v = ⟨0, dom 0⟩ := by
  ext
  simp

@[simp]
lemma func_succ (v : Fin 1 → (primrecTranslation T).Model V) :
    Tarski.Structure.func (L := ℒₚᵣ) PrimrecCode.succ v = ⟨v 0 + 1, dom _⟩ := by
  ext
  simp

lemma definableFunction_val (t : Semiterm ℒₚᵣ ℕ n) (ε : ℕ → (primrecTranslation T).Model V) :
    𝚺ᴬ₁.DefinableFunction fun w : Fin n → V ↦
      ((t.val (fun i ↦ ⟨w i, dom _⟩) ε : (primrecTranslation T).Model V) : V) := by
  induction t with
  | bvar i => simp
  | fvar x => simp
  | func e v ih =>
    apply DefinableFunction.of_eq _ fun w ↦ (val_func e _).symm
    exact DefinableFunction.substitution (PrimrecCode.value_defined e).to_definable ih

lemma definable_eval_of_closure {φ : Semiformula ℒₚᵣ ℕ n} (hφ : ℬ[ℒₚᵣ].Closure φ)
    (ε : ℕ → (primrecTranslation T).Model V) (Γ : Polarity) :
    Γ-[ℬ[<, ℒₒᵣ], 1].Definable fun w : Fin n → V ↦ φ.Eval (fun i ↦ ⟨w i, dom _⟩) ε := by
  induction hφ generalizing Γ with
  | verum =>
    apply (definable_of_hierarchy (Hierarchy.verum Γ 1 _ :
      ℬ[<, ℒₒᵣ].Hierarchy Γ 1 (⊤ : Semiformula ℒₒᵣ Empty _)) Empty.elim).of_iff
    simp
  | falsum =>
    apply (definable_of_hierarchy (Hierarchy.falsum Γ 1 _ :
      ℬ[<, ℒₒᵣ].Hierarchy Γ 1 (⊥ : Semiformula ℒₒᵣ Empty _)) Empty.elim).of_iff
    simp
  | rel r v =>
    cases r
    apply (Definable.substitution (Definable.equal' 0 1)
      fun i ↦ definableFunction_val (v i) ε).of_iff
    intro w
    rw [eval_rel]
    exact (Model.eq_iff _).trans Model.val_inj_iff.symm
  | nrel r v =>
    cases r
    apply (Definable.substitution (Definable.equal' 0 1)
      fun i ↦ definableFunction_val (v i) ε).not.of_iff
    intro w
    rw [eval_nrel]
    exact not_congr <| (Model.eq_iff _).trans Model.val_inj_iff.symm
  | and _ _ ih₁ ih₂ => exact (ih₁ Γ).and (ih₂ Γ)
  | or _ _ ih₁ ih₂ => exact (ih₁ Γ).or (ih₂ Γ)
  | ball hR => exact absurd hR (Set.notMem_empty _)
  | bexs hR => exact absurd hR (Set.notMem_empty _)

lemma definable_eval_of_prenexHierarchy {n s : ℕ} {Γ : Polarity} {φ : Semiformula ℒₚᵣ ℕ n}
    (hφ : ℬ[ℒₚᵣ].PrenexHierarchy Γ (s + 1) φ) (ε : ℕ → (primrecTranslation T).Model V) :
    Γ-[ℬ[<, ℒₒᵣ], s + 1].Definable fun w : Fin n → V ↦ φ.Eval (fun i ↦ ⟨w i, dom _⟩) ε := by
  have matrix {ψ : Semiformula ℒₚᵣ ℕ (n + 1)} (hψ : ℬ[ℒₚᵣ].PrenexHierarchy Γ.alt s ψ) :
      Γ-[ℬ[<, ℒₒᵣ], s + 1].Definable fun w : Fin (n + 1) → V ↦
        ψ.Eval (fun i ↦ ⟨w i, dom _⟩) ε := by
    cases s with
    | zero => exact definable_eval_of_closure (PrenexHierarchy.zero_iff_bounded.mp hψ) ε Γ
    | succ s => exact (definable_eval_of_prenexHierarchy hψ ε).of_lt (by simp)
  have eval_cons (x : V) (w : Fin n → V) :
      (fun i : Fin (n + 1) ↦ (⟨(x :> w) i, dom _⟩ : (primrecTranslation T).Model V)) =
        (⟨x, dom x⟩ :> fun i ↦ ⟨w i, dom _⟩) := by
    funext i
    cases i using Fin.cases <;> rfl
  rcases Γ with _ | _
  · obtain ⟨ψ, hψ, rfl⟩ := PrenexHierarchy.sigma_succ_iff.mp hφ
    apply (Definable.exsCons <| matrix hψ).of_iff
    intro w
    rw [eval_ex, Model.exists_iff]
    apply exists_congr
    intro x
    rw [eval_cons]
    exact exists_prop_of_true (dom x)
  · obtain ⟨ψ, hψ, rfl⟩ := PrenexHierarchy.pi_succ_iff.mp hφ
    apply (Definable.all (P := fun w x ↦ ψ.Eval (fun i ↦ ⟨(x :> w) i, dom _⟩) ε) <|
      (matrix hψ).of_iff fun w ↦ by simp).of_iff
    intro w
    rw [eval_all, Model.forall_iff]
    apply forall_congr'
    intro x
    rw [eval_cons]
    exact forall_prop_of_true (dom x)

lemma models_primrecSuccInd {φ : Semiformula ℒₚᵣ ℕ 1}
    (H : ∀ ε : ℕ → (primrecTranslation T).Model V, ∀ P : V → Prop,
      (∀ x, P x ↔ φ.Eval ![⟨x, dom x⟩] ε) → P 0 → (∀ x, P x → P (x + 1)) → ∀ x, P x) :
    ((primrecTranslation T).Model V)↓[ℒₚᵣ] ⊧ .univCl (primrecSuccInd φ) := by
  suffices ∀ ε : ℕ → (primrecTranslation T).Model V, φ.Eval ![⟨0, dom 0⟩] ε →
      (∀ x : (primrecTranslation T).Model V, φ.Eval ![x] ε → φ.Eval ![⟨x + 1, dom _⟩] ε) →
        ∀ x, φ.Eval ![x] ε by
    simpa [models_iff, primrecSuccInd, eval_substs] using this
  intro ε h0 hs ⟨x, hx⟩
  exact H ε (fun y ↦ φ.Eval ![⟨y, dom y⟩] ε) (fun _ ↦ Iff.rfl) h0 (fun y hy ↦ hs _ hy) x

lemma models_primrecSuccInd_of_definable {s : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺s]
    {φ : Semiformula ℒₚᵣ ℕ 1}
    (hφ : ∀ ε : ℕ → (primrecTranslation T).Model V,
      𝚺ᴬ_[s].Definable fun w : Fin 1 → V ↦ φ.Eval (fun i ↦ ⟨w i, dom _⟩) ε) :
    ((primrecTranslation T).Model V)↓[ℒₚᵣ] ⊧ .univCl (primrecSuccInd φ) := by
  apply models_primrecSuccInd
  intro ε P hP h0 hs
  apply InductionOnHierarchy.succ_induction 𝚺 s (P := P) ?_ h0 hs
  apply (hφ ε).of_iff
  intro w
  rw [hP]
  apply Iff.of_eq
  congr
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

instance models_PrimitiveRecursiveArithmetic :
    ((primrecTranslation T).Model V)↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔 := by
  apply Semantics.modelsSet_iff.mpr
  rintro σ (((h | h) | h) | ⟨φ, hφ, rfl⟩)
  · exact Semantics.modelsSet_iff.mp inferInstance h
  · rcases h with (((⟨k, i, rfl⟩ | ⟨m, k, g, h, rfl⟩) | ⟨k, g, h, rfl⟩) | ⟨k, g, h, rfl⟩)
    · suffices ∀ v : Fin k → (primrecTranslation T).Model V,
          Tarski.Structure.func (L := ℒₚᵣ) (PrimrecCode.proj i) v = v i by
        simpa [models_iff, Function.comp_def] using this
      intro v
      ext
      simp
    · suffices ∀ v : Fin k → (primrecTranslation T).Model V,
          Tarski.Structure.func (L := ℒₚᵣ) (PrimrecCode.comp g h) v =
            Tarski.Structure.func (L := ℒₚᵣ) g fun j ↦ Tarski.Structure.func (L := ℒₚᵣ) (h j) v by
        simpa [models_iff, Function.comp_def] using this
      intro v
      ext
      simp
    · suffices ∀ v : Fin k → (primrecTranslation T).Model V,
          Tarski.Structure.func (L := ℒₚᵣ) (PrimrecCode.prec g h) (⟨0, dom 0⟩ :> v) =
            Tarski.Structure.func (L := ℒₚᵣ) g v by
        simpa [models_iff, Function.comp_def, Matrix.comp_vecCons'] using this
      intro v
      ext
      simp [Matrix.comp_vecCons']
    · suffices ∀ v : Fin (k + 1) → (primrecTranslation T).Model V,
          Tarski.Structure.func (L := ℒₚᵣ) (PrimrecCode.prec g h) (⟨v 0 + 1, dom _⟩ :> (v ·.succ)) =
            Tarski.Structure.func (L := ℒₚᵣ) h
              (v 0 :> Tarski.Structure.func (L := ℒₚᵣ) (PrimrecCode.prec g h) v :> (v ·.succ)) by
        simpa [models_iff, Function.comp_def, Matrix.comp_vecCons'] using this
      intro v
      ext
      rw [← Matrix.cons_head_tail v]
      simp [Matrix.comp_vecCons', Matrix.vecHead, Matrix.vecTail]
  · rcases h with rfl | rfl <;> simp [models_iff]
  · exact models_primrecSuccInd_of_definable (s := 1) fun ε ↦
      definable_eval_of_closure (strict_closure_iff_open.mpr hφ) ε 𝚺

instance models_ISigmaPrimrec (s : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝚺s] :
    ((primrecTranslation T).Model V)↓[ℒₚᵣ] ⊧* 𝗜𝚺(PR) s := by
  apply Semantics.ModelsSet.union_iff.mpr
  use inferInstance
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, hφ, rfl⟩
  cases s with
  | zero =>
    have : primrecInductionOn Semiformula.Open ⊆ 𝗣𝗥𝗔 := Set.subset_union_right
    apply Semantics.modelsSet_iff.mp (inferInstance : ((primrecTranslation T).Model V)↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔)
    exact this ⟨φ, strict_closure_iff_open.mp (PrenexHierarchy.zero_iff_bounded.mp hφ), rfl⟩
  | succ s =>
    exact models_primrecSuccInd_of_definable fun ε ↦ definable_eval_of_prenexHierarchy hφ ε

instance models_PeanoPrimrec [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    ((primrecTranslation T).Model V)↓[ℒₚᵣ] ⊧* 𝗣𝗔(PR) := by
  apply Semantics.ModelsSet.union_iff.mpr
  use inferInstance
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, -, rfl⟩
  apply models_primrecSuccInd
  intro ε P hP h0 hs x
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ fun _ ↦ True := models_of_subtheory (U := 𝗣𝗔) inferInstance
  have hP' (x : V) : P x ↔ ((primrecTranslation T).translate φ).Eval ![x] fun i ↦ ε i := by
    rw [hP, ← Model.eval_translate_iff]
    apply Iff.of_eq
    congr
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  exact InductionScheme.succ_induction (C := fun _ ↦ True) ⟨_, _, trivial, hP'⟩ h0 hs x

end primrecTranslation

/-- - [HP98, Theorem I.1.54] -/
instance {T : ArithmeticTheory} {n : ℕ} [𝗘𝗤 ℒₒᵣ ⪯ T] [𝗜𝚺₁ ⪯ T] [𝗜𝚺n ⪯ T] : T ⊳ 𝗜𝚺(PR) n where
  trln := primrecTranslation T
  interpret_theory σ hσ := by
    apply complete T
    intro (V : Type) _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ T inferInstance
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 n := ModelsTheory.of_provably_subtheory V (𝗜𝚺 n) T inferInstance
    exact DirectTranslation.models_translate_of_mem hσ

instance {n : ℕ} : 𝗜𝚺(n + 1) ⊳ 𝗜𝚺(PR) (n + 1) :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺(n + 1) := eq_weakerThan_of_ISigma (s := n + 1)
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺(n + 1) := ISigma_weakerThan_of_le (by omega)
  inferInstance

instance : 𝗣𝗔 ⊳ 𝗣𝗔(PR) where
  trln := primrecTranslation 𝗣𝗔
  interpret_theory σ hσ := by
    apply complete 𝗣𝗔
    intro (V : Type) _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
    exact DirectTranslation.models_translate_of_mem hσ

end FFL.FirstOrder.Arithmetic
