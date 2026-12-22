module

public import AlphaCentauri.FirstOrder.Arithmetic.PRA.Arithmetic
public import AlphaCentauri.FirstOrder.Arithmetic.PRA.Interpretation

/-!
# Definitional equivalence of `𝗜𝚺 (n + 1)` and `𝗜𝚺[n + 1](PR)`, and of `𝗣𝗔` and `𝗣𝗔(PR)`
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Language Semiterm Semiformula

local notation:max "𝒻[" e "]" => Tarski.Structure.func (L := ℒₚᵣ) e

universe u

namespace PrimrecORing

variable {V : Type u} [Nonempty V] [Tarski.Structure ℒₚᵣ V] [Tarski.Structure.Eq ℒₚᵣ V]

section

variable [V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔]

lemma succ_induction_of_models {ψ : Semiformula ℒₚᵣ ℕ 1}
    (hψ : V↓[ℒₚᵣ] ⊧ .univCl (primrecSuccInd ψ)) (ε : ℕ → PrimrecORing V)
    (zero : ψ.Eval (M := V) ![(0 : PrimrecORing V)] ε)
    (succ : ∀ x : PrimrecORing V, ψ.Eval (M := V) ![x] ε → ψ.Eval (M := V) ![x + 1] ε)
    (x : PrimrecORing V) : ψ.Eval (M := V) ![x] ε := by
  have H : ∀ ε : ℕ → V, ψ.Eval ![𝒻[PrimrecCode.zero] ![]] ε →
      (∀ x, ψ.Eval ![x] ε → ψ.Eval ![𝒻[PrimrecCode.succ] ![x]] ε) → ∀ x, ψ.Eval ![x] ε := by
    simpa [models_iff, primrecSuccInd, eval_univCl, eval_substs] using hψ
  apply H ε zero _ x
  intro x hx
  have e : Tarski.Structure.func (L := ℒₚᵣ) (M := V) PrimrecCode.succ ![x] =
      HAdd.hAdd (α := PrimrecORing V) (β := PrimrecORing V) x 1 := succ_eq_add_one (V := V) x
  rw [e]
  exact succ x hx

lemma models_succInd_of_iff {φ : Semiformula ℒₒᵣ ℕ 1} {ψ : Semiformula ℒₚᵣ ℕ 1}
    (hψ : V↓[ℒₚᵣ] ⊧ .univCl (primrecSuccInd ψ))
    (h : ∀ (v : Fin 1 → V) (ε : ℕ → V), φᴾᴿ.Eval v ε ↔ ψ.Eval v ε) :
    (PrimrecORing V)↓[ℒₒᵣ] ⊧ .univCl (succInd φ) := by
  have hP (x : PrimrecORing V) (ε : ℕ → PrimrecORing V) :
      φ.Eval ![x] ε ↔ ψ.Eval (M := V) ![x] ε :=
    (eval_toPrimrec (V := V) φ ![x] ε).symm.trans (h ![x] ε)
  suffices ∀ ε : ℕ → PrimrecORing V, φ.Eval ![0] ε →
      (∀ x, φ.Eval ![x] ε → φ.Eval ![x + 1] ε) → ∀ x, φ.Eval ![x] ε by
    simpa [models_iff, Semiformula.eval_univCl, succInd]
  intro ε zero succ x
  exact (hP x ε).mpr <| succ_induction_of_models hψ ε ((hP 0 ε).mp zero)
    (fun y hy ↦ (hP _ ε).mp (succ y ((hP y ε).mpr hy))) x

end

instance models_ISigma (n : ℕ) [h : V↓[ℒₚᵣ] ⊧* 𝗜𝚺[n](PR)] :
    (PrimrecORing V)↓[ℒₒᵣ] ⊧* 𝗜𝚺 n := by
  have : V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔 := models_of_ss h Set.subset_union_left
  apply Semantics.ModelsSet.union_iff.mpr
  use inferInstance
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, H⟩ := PrimitiveRecursiveArithmetic.exists_prenexHierarchy_iff_toPrimrec hφ
  exact models_succInd_of_iff (Theory.models V 𝗜𝚺[n](PR) (.inr ⟨ψ, hψ, rfl⟩)) (H V)

instance models_Peano [h : V↓[ℒₚᵣ] ⊧* 𝗣𝗔(PR)] : (PrimrecORing V)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  have : V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔 := models_of_ss h Set.subset_union_left
  apply Semantics.ModelsSet.union_iff.mpr
  use inferInstance
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, -, rfl⟩
  exact models_succInd_of_iff (Theory.models V 𝗣𝗔(PR) (.inr ⟨φᴾᴿ, trivial, rfl⟩))
    fun _ _ ↦ Iff.rfl

/-- In a model of `𝗜𝚺₁(PR)`, each function symbol is the function its `𝚺ᴬ₁` graph defines in
`PrimrecORing V`. -/
lemma value_eq_func [h : V↓[ℒₚᵣ] ⊧* 𝗜𝚺₁(PR)] {k} (e : PrimrecCode k) (v : Fin k → PrimrecORing V) :
    PrimrecCode.value (PrimrecORing V) e v = 𝒻[e] v := by
  have : V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔 := models_of_ss h Set.subset_union_left
  induction e with
  | zero =>
    rw [Matrix.empty_eq v]
    simp
  | succ =>
    rw [Matrix.fun_eq_vec_one v]
    simp
  | proj i => simp
  | comp g h ihg ihh => simp [PrimitiveRecursiveArithmetic.func_comp, ihg, ihh]
  | @prec k g h ihg ihh =>
    obtain ⟨θ, hθ⟩ := Bounding.Prenex.models_exists_prenex.{_, u} (Γ' := 𝚺)
      (PrimrecCode.prec g h).graph.sigma_prop
    obtain ⟨ψ, hψ, H⟩ := PrimitiveRecursiveArithmetic.exists_prenexHierarchy_iff_toPrimrec.{_, u}
      θ.val_prenexHierarchy
    obtain ⟨c, w, rfl⟩ : ∃ (c : V) (w : Fin k → V), v = c :> w :=
      ⟨v 0, fun i ↦ v i.succ, (Matrix.cons_head_tail v).symm⟩
    let ε : ℕ → V := fun x ↦ if hx : x < k then w ⟨x, hx⟩ else (0 : PrimrecORing V)
    let χ : Semiformula ℒₚᵣ ℕ 1 :=
      Rew.bind (func (L := ℒₚᵣ) (PrimrecCode.prec g h) (#0 :> fun i ↦ &(i : ℕ)) :> #0 :>
        fun i ↦ &(i : ℕ)) Empty.elim ▹ ψ
    have hχ (x : V) : χ.Eval ![x] ε ↔
        𝒻[.prec g h] (x :> w) = PrimrecCode.value (PrimrecORing V) (.prec g h) (x :> w) := by
      refine (eval_rew _ ψ).trans <| (H V _ _).symm.trans <|
        (eval_toPrimrec (V := V) _ _ _).trans <| (hθ (PrimrecORing V) _ _).symm.trans ?_
      simp only [Empty.eq_elim]
      apply (PrimrecCode.value_defined (V := PrimrecORing V) (.prec g h)).iff.trans
      simp only [Function.comp_def, Matrix.comp_vecCons', ε, Rew.bind_bvar, Matrix.cons_val_zero,
        val_func, val_bvar, Matrix.cons_val_fin_one, val_fvar, Fin.is_lt, ↓reduceDIte, Fin.eta,
        Matrix.cons_val_succ]
      exact Iff.rfl
    symm
    apply (hχ c).mp
    apply succ_induction_of_models (Theory.models V 𝗜𝚺₁(PR) (.inr ⟨χ, hψ.rew _, rfl⟩)) ε
    · apply (hχ (0 : PrimrecORing V)).mpr
      exact (func_prec_zero' g h w).trans <|
        (ihg w).symm.trans (PrimrecCode.value_prec_zero (V := PrimrecORing V) g h w).symm
    · intro x hx
      apply (hχ _).mpr
      exact (func_prec_add_one g h x w).trans <| (ihh _).symm.trans <|
        (congrArg (fun y ↦ PrimrecCode.value (PrimrecORing V) h (x :> y :> w)) ((hχ x).mp hx)).trans
          (PrimrecCode.value_prec_succ (V := PrimrecORing V) g h w x).symm

end PrimrecORing

/-- The direct translation of `ℒₒᵣ` sending each relation symbol `r` to `(r(x⃗))ᴾᴿ` and each
function symbol `f` to `(z = f(x⃗))ᴾᴿ`. -/
def toPrimrecTranslation (T : Theory ℒₚᵣ) [𝗘𝗤 ℒₚᵣ ⪯ T] : DirectTranslation T ℒₒᵣ where
  domain := ⟨⊤⟩
  rel r := ⟨(Semiformula.rel r (#·))ᴾᴿ⟩
  func f := ⟨(Semiformula.rel ORing.Rel.eq ![#0, Semiterm.func f (#·.succ)])ᴾᴿ⟩
  domain_nonempty := by
    apply Theory.Proof.complete_on_eq_models.{_, 0}
    intro V _ _ _ _
    simp [models_iff, Semiformula.Operator.val]
  func_defined f := by
    apply Theory.Proof.complete_on_eq_models.{_, 0}
    intro V _ _ _ _
    cases f <;> simp [models_iff, Semiformula.Operator.val, Matrix.comp_vecCons',
      Matrix.constant_eq_singleton, Function.comp_def, Semiterm.toPrimrec, Matrix.empty_eq]
  preserve_eq := by
    apply Theory.Proof.complete_on_eq_models.{_, 0}
    intro V _ _ _ _
    suffices ∀ x y : V, Semiformula.Eval ![x, y] Empty.elim
        (Semiformula.rel (Language.Eq.eq : Language.Rel ℒₒᵣ 2) (#·))ᴾᴿ ↔ x = y by
      simpa [models_iff, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]
    intro x y
    change Semiformula.Eval ![x, y] Empty.elim (Semiformula.rel ORing.Rel.eq (#·))ᴾᴿ ↔ x = y
    simp [Semiterm.toPrimrec]

namespace toPrimrecTranslation

open DirectTranslation

variable {T : Theory ℒₚᵣ} [𝗘𝗤 ℒₚᵣ ⪯ T] {V : Type*} [Nonempty V] [Tarski.Structure ℒₚᵣ V]
  [Tarski.Structure.Eq ℒₚᵣ V] [V↓[ℒₚᵣ] ⊧* T]

omit [Nonempty V] [Tarski.Structure.Eq ℒₚᵣ V] [V↓[ℒₚᵣ] ⊧* T] in
@[simp]
lemma dom (x : V) : (toPrimrecTranslation T).Dom x := by
  simp [dom_iff, toPrimrecTranslation, Semiformula.Operator.val]

instance : (toPrimrecTranslation T).Model V ≡ₑ[ℒₒᵣ] PrimrecORing V := by
  let I : (toPrimrecTranslation T).Model V ≃ PrimrecORing V :=
    ⟨Model.val, fun x ↦ ⟨x, dom x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  apply Tarski.Structure.ElementaryEquiv.of_equiv I
  · intro k r v₁ v₂ hv
    obtain rfl : v₂ = fun i ↦ (v₁ i).val := funext fun i ↦ (hv i).symm
    exact (Model.rel_iff r v₁).trans <|
      (PrimrecORing.eval_toPrimrec (V := V) _ _ _).trans Iff.rfl
  · intro k f v₁ v₂ hv
    obtain rfl : v₂ = fun i ↦ (v₁ i).val := funext fun i ↦ (hv i).symm
    refine (Model.func_iff' (M := V)).mpr ⟨dom _, ?_⟩ |>.symm
    exact (PrimrecORing.eval_toPrimrec (V := V) _ _ _).mpr rfl

lemma provable_translate_of_models {U : ArithmeticTheory}
    (h : ∀ (V : Type) [Nonempty V] [Tarski.Structure ℒₚᵣ V] [Tarski.Structure.Eq ℒₚᵣ V],
      V↓[ℒₚᵣ] ⊧* T → (PrimrecORing V)↓[ℒₒᵣ] ⊧* U) {σ : ArithmeticSentence} (hσ : σ ∈ U) :
    T ⊢ (toPrimrecTranslation T).translate σ := by
  apply Theory.Proof.complete_on_eq_models.{_, 0}
  intro V _ _ _ hT
  apply Model.translate_iff.mpr
  exact Tarski.Structure.ElementaryEquiv.models.mpr (models_theory_iff.mp (h V hT) σ hσ)

end toPrimrecTranslation

def toPrimrecInterpretation (T : Theory ℒₚᵣ) [𝗘𝗤 ℒₚᵣ ⪯ T] (n : ℕ) [𝗜𝚺[n](PR) ⪯ T] : T ⊳! 𝗜𝚺 n where
  trln := toPrimrecTranslation T
  interpret_theory _ := toPrimrecTranslation.provable_translate_of_models fun V _ _ _ hT ↦
    have : V↓[ℒₚᵣ] ⊧* 𝗜𝚺[n](PR) := ModelsTheory.of_provably_subtheory V _ T hT
    inferInstance

def toPrimrecInterpretationPeano (T : Theory ℒₚᵣ) [𝗘𝗤 ℒₚᵣ ⪯ T] [𝗣𝗔(PR) ⪯ T] : T ⊳! 𝗣𝗔 where
  trln := toPrimrecTranslation T
  interpret_theory _ := toPrimrecTranslation.provable_translate_of_models fun V _ _ _ hT ↦
    have : V↓[ℒₚᵣ] ⊧* 𝗣𝗔(PR) := ModelsTheory.of_provably_subtheory V _ T hT
    inferInstance

instance {T : Theory ℒₚᵣ} [𝗘𝗤 ℒₚᵣ ⪯ T] {n : ℕ} [𝗜𝚺[n](PR) ⪯ T] : T ⊳ 𝗜𝚺 n :=
  ⟨toPrimrecInterpretation T n⟩

instance {T : Theory ℒₚᵣ} [𝗘𝗤 ℒₚᵣ ⪯ T] [𝗣𝗔(PR) ⪯ T] : T ⊳ 𝗣𝗔 := ⟨toPrimrecInterpretationPeano T⟩

instance (n : ℕ) : 𝗜𝚺(n + 1) ⋈ 𝗜𝚺[n + 1](PR) :=
  ⟨⟨primrecInterpretation _ n, toPrimrecInterpretation _ (n + 1)⟩⟩

instance : 𝗜𝚺₁ ⋈ 𝗜𝚺₁(PR) := inferInstance

instance : 𝗣𝗔 ⋈ 𝗣𝗔(PR) := ⟨⟨primrecInterpretationPeano, toPrimrecInterpretationPeano _⟩⟩

namespace primrecTranslation

open DirectTranslation

variable {T : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T] [𝗜𝚺₁ ⪯ T]
  {V : Type*} [ORingStructure V] [Nonempty V] [V↓[ℒₒᵣ] ⊧* T] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance : PrimrecORing ((primrecTranslation T).Model V) ≡ₑ[ℒₒᵣ] V := by
  let I : PrimrecORing ((primrecTranslation T).Model V) ≃ V :=
    ⟨Model.val, fun x ↦ ⟨x, dom x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  apply Tarski.Structure.ElementaryEquiv.of_equiv I
  · intro k r v₁ v₂ hv
    obtain rfl : v₂ = fun i ↦ Model.val (v₁ i) := funext fun i ↦ (hv i).symm
    cases r
    · exact (Model.val_inj_iff (x := v₁ 0) (y := v₁ 1)).symm
    · change v₁ 0 < v₁ 1 ↔ Model.val (v₁ 0) < Model.val (v₁ 1)
      refine (Model.val_inj_iff (x := 𝒻[PrimrecCode.tsub] ![𝒻[PrimrecCode.succ] ![v₁ 0], v₁ 1])
        (y := 𝒻[PrimrecCode.zero] ![])).symm.trans ?_
      simpa using lt_iff_succ_le.symm
  · intro k f v₁ v₂ hv
    obtain rfl : v₂ = fun i ↦ Model.val (v₁ i) := funext fun i ↦ (hv i).symm
    cases f
    · exact (val_func PrimrecCode.zero ![]).trans (by simp; rfl)
    · exact (val_func PrimrecCode.succ ![𝒻[PrimrecCode.zero] ![]]).trans (by simp; rfl)
    · exact (val_func PrimrecCode.add ![v₁ 0, v₁ 1]).trans (by simp; rfl)
    · exact (val_func PrimrecCode.mul ![v₁ 0, v₁ 1]).trans (by simp; rfl)

end primrecTranslation

lemma provable_iff_toPrimrec_of_models {T : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T] [𝗜𝚺₁ ⪯ T]
    {U : Theory ℒₚᵣ} [𝗘𝗤 ℒₚᵣ ⪯ U]
    (hU : ∀ (V : Type) [Nonempty V] [Tarski.Structure ℒₚᵣ V] [Tarski.Structure.Eq ℒₚᵣ V]
      [V↓[ℒₚᵣ] ⊧* U], (PrimrecORing V)↓[ℒₒᵣ] ⊧* T)
    (hT : ∀ (V : Type) [ORingStructure V] [Nonempty V] [V↓[ℒₒᵣ] ⊧* T],
      ((primrecTranslation T).Model V)↓[ℒₚᵣ] ⊧* U)
    (σ : ArithmeticSentence) : T ⊢ σ ↔ U ⊢ σᴾᴿ := by
  constructor
  · intro h
    apply Theory.Proof.complete_on_eq_models.{_, 0}
    intro V _ _ _ hV
    exact (PrimrecORing.eval_toPrimrec (V := V) σ ![] Empty.elim).mpr
      (models_of_provable (hU V) h)
  · intro h
    apply complete
    intro (V : Type) _ hV
    have : Nonempty V := ⟨0⟩
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ T hV
    apply Tarski.Structure.ElementaryEquiv.models
      (M₁ := PrimrecORing ((primrecTranslation T).Model V)).mp
    exact (PrimrecORing.eval_toPrimrec (V := (primrecTranslation T).Model V) σ ![]
      Empty.elim).mp (models_of_provable (hT V) h)

/-- - [Bus98A, Theorem 1.2.7.3(a)] -/
theorem ISigma.provable_iff_toPrimrec (n : ℕ) (σ : ArithmeticSentence) :
    𝗜𝚺(n + 1) ⊢ σ ↔ 𝗜𝚺[n + 1](PR) ⊢ σᴾᴿ :=
  have : 𝗜𝚺₁ ⪯ 𝗜𝚺(n + 1) :=
    (InductionOnPrenexHierarchy_weakerThan_of_le (by omega : 1 ≤ n + 1)).trans inferInstance
  provable_iff_toPrimrec_of_models (fun _ _ _ _ _ ↦ inferInstance)
    (fun V _ _ _ ↦
      have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
        ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ (𝗜𝚺(n + 1)) inferInstance
      inferInstance) σ

/-- - [Bus98A, Theorem 1.2.7.3(a)] -/
theorem Peano.provable_iff_toPrimrec (σ : ArithmeticSentence) : 𝗣𝗔 ⊢ σ ↔ 𝗣𝗔(PR) ⊢ σᴾᴿ :=
  provable_iff_toPrimrec_of_models (fun _ _ _ _ _ ↦ inferInstance)
    (fun V _ _ _ ↦
      have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
      inferInstance) σ

end FFL.FirstOrder.Arithmetic
