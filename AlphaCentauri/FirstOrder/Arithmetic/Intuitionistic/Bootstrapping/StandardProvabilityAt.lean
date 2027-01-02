module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.iPeanoMinus.Kripke
public import AlphaCentauri.FirstOrder.LJ.Theory
public meta import Lean.Elab.App
public meta import Lean.PrettyPrinter.Delaborator.Builtins

/-!
# Provability of formulas with free variables

The provability predicate for formulas with free variables, which speaks of the instances at the
numerals of the values of the variables, its derivability conditions, formalized `𝚺ᴬ₁`-completeness
and the substitution lemma.

- [Vis82]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

/-- `𝔅[T] φ` is `T.standardProvability φ` for a sentence `φ`, and `T.standardProvabilityAt φ` for a
formula `φ` with free variables. -/
scoped syntax:lead (name := standardProvabilityNotation) "𝔅[" term "]" ws term:max : term

end FFL.FirstOrder.Arithmetic

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment HeytingArithmetic Bootstrapping.Arithmetic Theoryᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m n : ℕ}
variable {τ : ArithmeticSemisentence 1}

/-- The formula saying that `φ` is provable at the numerals of the values of its variables. -/
noncomputable def fefermanProvableAtᵢ (τ : ArithmeticSemisentence 1) (φ : Semisentenceᵢ ℒₒᵣ n) :
    ArithmeticSemisentence n :=
  ∃¹ (ssnumsᵢ.val ⇜ (#0 :> ⌜φ⌝ :> fun i ↦ #i.succ) ⋏ fefermanProvableᵢ τ ⇜ ![#0])

@[simp, grind =]
lemma models_fefermanProvableAtᵢ_iff {φ : Semisentenceᵢ ℒₒᵣ n} {v : Fin n → V} :
    V ⊧/v (fefermanProvableAtᵢ τ φ) ↔ FefermanProvableAtᵢ τ φ v := by
  simp [fefermanProvableAtᵢ, FefermanProvableAtᵢ, ProvableAtᵢ, Semiformula.eval_substs,
    Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton]

@[simp, grind .]
lemma hierarchy_fefermanProvableAtᵢ (hτ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 τ)
    (φ : Semisentenceᵢ ℒₒᵣ n) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (fefermanProvableAtᵢ τ φ) := by
  simp [fefermanProvableAtᵢ, hierarchy_fefermanProvableᵢ hτ]

/-- The formula with the free variables of `φ`, saying that `φ` is provable in `T` at the
numerals of the values of the variables.

- [Vis82] -/
noncomputable def _root_.FFL.FirstOrder.Theoryᵢ.standardProvabilityAt (T : ArithmeticTheoryᵢ)
    [T.Presentation 𝚺 1] (φ : Semisentenceᵢ ℒₒᵣ n) : Semisentenceᵢ ℒₒᵣ n :=
  (fefermanProvableAtᵢ (Presentation.formula T).val φ)ⁱ

open Lean Meta Elab Term in
@[term_elab standardProvabilityNotation]
meta def elabStandardProvabilityNotation : TermElab := fun stx expectedType? ↦ do
  let `(𝔅[$T] $φ) := stx | throwUnsupportedSyntax
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let type ← elabType (← `(Semisentenceᵢ ℒₒᵣ $(← exprToSyntax n)))
  if let some expectedType := expectedType? then
    discard <| isDefEq expectedType type
  let φ ← exprToSyntax (← elabTermEnsuringType φ type)
  synthesizeSyntheticMVars
  if (← instantiateMVars n).getAppFn.isMVar then
    tryPostpone
  if ← isDefEq n (mkNatLit 0) then
    elabTerm (← `(Theoryᵢ.standardProvability $T $φ)) expectedType?
  else
    elabTerm (← `(Theoryᵢ.standardProvabilityAt $T $φ)) expectedType?

open Lean Meta PrettyPrinter.Delaborator SubExpr in
/-- For a sentence `T.standardProvabilityAt` is not abbreviated, since `𝔅[T]` is
`T.standardProvability` there. -/
@[app_delab Theoryᵢ.standardProvabilityAt]
meta def delabStandardProvabilityAt : Delab := whenPPOption getPPNotation do
  let #[n, _, _, _] := (← getExpr).getAppArgs | failure
  guard !(← isDefEq n (mkNatLit 0))
  `(𝔅[$(← withNaryArg 1 delab)] $(← withNaryArg 3 delab))

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] {σ : Sentenceᵢ ℒₒᵣ}
  {φ ψ : Semisentenceᵢ ℒₒᵣ n}

/-- Derivability condition D1 with free variables. -/
theorem _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt (h : T ⊢ ∀¹* φ) :
    𝗛𝗔 ⊢ ∀¹* 𝔅[T] φ :=
  provable_of_models (hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop φ)
    fun M _ _ v ↦ by simpa using FefermanProvableAtᵢ.of_allClosure (.of_presentation h) v

theorem _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_zero
    (σ : Sentenceᵢ ℒₒᵣ) : 𝗛𝗔 ⊢ T.standardProvabilityAt σ 🡘 𝔅[T] σ := by
  rw [fefermanProvability_apply]
  apply Entailment.K_intro
  · exact provable_imp_of_models (k := 0) (hierarchy_fefermanProvabilityPredᵢ T σ)
      fun M _ _ v ↦ by simp [Matrix.empty_eq v]
  · exact provable_imp_of_models (k := 0)
      (hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop σ)
      fun M _ _ v ↦ by simp [Matrix.empty_eq v]

/-- Derivability condition D2 with free variables. -/
theorem _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_imp
    (φ ψ : Semisentenceᵢ ℒₒᵣ n) : 𝗛𝗔 ⊢ ∀¹* (𝔅[T] (φ 🡒 ψ) 🡒 𝔅[T] φ 🡒 𝔅[T] ψ) := by
  apply provable_allClosure_imp_imp_iff.mp
  have h := provable_imp_of_models
    (φ := fefermanProvableAtᵢ (Presentation.formula T).val (φ 🡒 ψ) ⋏
      fefermanProvableAtᵢ (Presentation.formula T).val φ)
    (hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop ψ)
    fun M _ _ v h ↦ by
      obtain ⟨h₁, h₂⟩ : FefermanProvableAtᵢ (Presentation.formula T).val (φ 🡒 ψ) v ∧
          FefermanProvableAtᵢ (Presentation.formula T).val φ v := by simpa using h
      simpa using h₁.mp h₂
  rw [Semiformula.toIntuitionistic_and] at h
  exact h

lemma _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_and_imp
    {χ : Semisentenceᵢ ℒₒᵣ n} (h : T ⊢ ∀¹* (φ ⋏ ψ 🡒 χ)) : 𝗛𝗔 ⊢ ∀¹* (𝔅[T] φ ⋏ 𝔅[T] ψ 🡒 𝔅[T] χ) := by
  apply provable_allClosure_imp_imp_iff.mpr
  have h₁ := T.provable_standardProvabilityAt (provable_allClosure_imp_imp_iff.mp h)
  have h₂ := T.provable_standardProvabilityAt_imp φ (ψ 🡒 χ)
  have h₃ := T.provable_standardProvabilityAt_imp ψ χ
  simp only [provable_allClosure_iff, Rewriting.subst, LogicalConnective.HomClass.map_imply]
    at h₁ h₂ h₃ ⊢
  apply Derivable.imply_intro
  exact (h₃.of_empty _).mp <| ((h₂.mp h₁).of_empty _).mp <| .assumption _ _

theorem _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_all
    (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) : 𝗛𝗔 ⊢ ∀¹* (𝔅[T] (∀¹ φ) 🡒 ∀¹ 𝔅[T] φ) := by
  apply provable_allClosure_imp_all_iff.mp
  have h := provable_imp_of_models
    (φ := fefermanProvableAtᵢ (Presentation.formula T).val (∀¹ φ) ⇜ fun i ↦ #i.succ)
    (hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop φ)
    fun M _ _ v h ↦ by
      replace h : FefermanProvableAtᵢ (Presentation.formula T).val (∀¹ φ) (v ·.succ) := by
        simpa [Semiformula.eval_substs, Function.comp_def] using h
      have e : (v 0 :> fun i : Fin n ↦ v i.succ) = v := Matrix.cons_head_tail v
      simpa [e] using h.of_all (v 0)
  rw [Semiformula.toIntuitionistic_rew] at h
  exact h

theorem _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_exs
    (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    𝗛𝗔 ⊢ ∀¹* (∃¹ 𝔅[T] φ 🡒 𝔅[T] (∃¹ φ)) := by
  have h := provable_imp_of_models
    (φ := ∃¹ fefermanProvableAtᵢ (Presentation.formula T).val φ)
    (hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop (∃¹ φ))
    fun M _ _ v h ↦ by
      obtain ⟨a, ha⟩ : ∃ a, FefermanProvableAtᵢ (Presentation.formula T).val φ (a :> v) := by
        simpa using h
      simpa using ha.exs a
  rw [Semiformula.toIntuitionistic_exs] at h
  exact h

@[grind .]
lemma _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_mono (h : T ⊢ ∀¹* (φ 🡒 ψ)) :
    𝗛𝗔 ⊢ ∀¹* (𝔅[T] φ 🡒 𝔅[T] ψ) := by
  apply provable_allClosure_imp_iff_kripke.mpr
  intro K hK x bv hbv
  exact provable_allClosure_imp_iff_kripke.mp (T.provable_standardProvabilityAt_imp φ ψ) K hK x bv
    hbv (provable_allClosure_iff_kripke.mp (T.provable_standardProvabilityAt h) K hK x bv hbv)
    x (K.rel_refl x)

@[grind .]
lemma _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_congr (h : T ⊢ ∀¹* (φ 🡘 ψ)) :
    𝗛𝗔 ⊢ ∀¹* (𝔅[T] φ 🡘 𝔅[T] ψ) :=
  have h := provable_allClosure_and_iff.mp h
  provable_allClosure_and_iff.mpr
    ⟨T.provable_standardProvabilityAt_mono h.1, T.provable_standardProvabilityAt_mono h.2⟩

@[simp, grind .]
lemma _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_and_iff
    (φ ψ : Semisentenceᵢ ℒₒᵣ n) : 𝗛𝗔 ⊢ ∀¹* (𝔅[T] (φ ⋏ ψ) 🡘 𝔅[T] φ ⋏ 𝔅[T] ψ) := by
  have h₁ : 𝗛𝗔 ⊢ ∀¹* (𝔅[T] (φ ⋏ ψ) 🡒 𝔅[T] φ) :=
    T.provable_standardProvabilityAt_mono <|
      provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ h ↦ h.1
  have h₂ : 𝗛𝗔 ⊢ ∀¹* (𝔅[T] (φ ⋏ ψ) 🡒 𝔅[T] ψ) :=
    T.provable_standardProvabilityAt_mono <|
      provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ h ↦ h.2
  have h₃ : 𝗛𝗔 ⊢ ∀¹* (𝔅[T] φ 🡒 𝔅[T] (ψ 🡒 φ ⋏ ψ)) := by
    apply T.provable_standardProvabilityAt_mono
    apply provable_allClosure_imp_iff_kripke.mpr
    intro K _ x bv hbv h y hy h'
    exact ⟨h.monotone hbv (by simp) hy, h'⟩
  have h₄ := T.provable_standardProvabilityAt_imp ψ (φ ⋏ ψ)
  rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ h₃ h₄
  apply provable_allClosure_iff_iff_kripke.mpr
  intro K hK x bv hbv
  exact ⟨fun h ↦ ⟨h₁ K hK x bv hbv h, h₂ K hK x bv hbv h⟩,
    fun h ↦ h₄ K hK x bv hbv (h₃ K hK x bv hbv h.1) x (K.rel_refl x) h.2⟩

@[simp, grind .]
lemma _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_or (φ ψ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (𝔅[T] φ ⋎ 𝔅[T] ψ 🡒 𝔅[T] (φ ⋎ ψ)) := by
  have h₁ : 𝗛𝗔 ⊢ ∀¹* (𝔅[T] φ 🡒 𝔅[T] (φ ⋎ ψ)) :=
    T.provable_standardProvabilityAt_mono <|
      provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ ↦ .inl
  have h₂ : 𝗛𝗔 ⊢ ∀¹* (𝔅[T] ψ 🡒 𝔅[T] (φ ⋎ ψ)) :=
    T.provable_standardProvabilityAt_mono <|
      provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ ↦ .inr
  rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ ⊢
  grind

variable [𝗛𝗔 ⪯ T]

lemma fefermanProvableᵢ_of_provable_heyting (ρ : Sentenceᵢ ℒₒᵣ) (h : 𝗛𝗔 ⊢ ρ) :
    FefermanProvableᵢ (Presentation.formula T).val (⌜ρ⌝ : V) :=
  .of_presentation (WeakerThan.pbl h)

/-- Formalized `𝚺ᴬ₁`-completeness with free variables. The class is that of `Hierarchy`, which
contains the formulas with bounded quantifiers.

- [Vis82] -/
theorem _root_.FFL.FirstOrder.Theoryᵢ.provable_imp_standardProvabilityAt
    {φ : ArithmeticSemisentence n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    𝗛𝗔 ⊢ ∀¹* (φⁱ 🡒 𝔅[T] φⁱ) :=
  provable_imp_of_models (hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop φⁱ)
    fun M _ _ v h ↦ by
      have H := fefermanProvableᵢ_of_provable_heyting (T := T) (V := M)
      simpa using FefermanProvableAtᵢ.of_models_sigma1 H hφ v h

@[grind .]
lemma _root_.FFL.FirstOrder.Theoryᵢ.provable_imp_standardProvabilityAt_of_open (hφ : φ.Open) :
    𝗛𝗔 ⊢ ∀¹* (φ 🡒 𝔅[T] φ) := by
  have h₁ : 𝗛𝗔 ⊢ ∀¹* (φ 🡘 φᶜⁱ) :=
    WeakerThan.pbl <| IntuitionisticPeanoMinus.provable_iff_toIntuitionistic_toClassical_of_open hφ
  have h₂ := T.provable_imp_standardProvabilityAt (φ := φᶜ) <| .of_open (by simpa using hφ)
  have h₃ := T.provable_standardProvabilityAt_congr (WeakerThan.pbl h₁)
  rw [provable_allClosure_imp_iff_kripke] at h₂ ⊢
  rw [provable_allClosure_iff_iff_kripke] at h₁ h₃
  grind

/-- Derivability condition D3 with free variables. -/
theorem _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_standardProvabilityAt
    (φ : Semisentenceᵢ ℒₒᵣ n) : 𝗛𝗔 ⊢ ∀¹* (𝔅[T] φ 🡒 𝔅[T] (𝔅[T] φ)) :=
  T.provable_imp_standardProvabilityAt
    (hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop φ)

/-- Substitution lemma: substituting terms into `𝔅[T] φ` agrees with substituting them into `φ`.

- [Vis82] -/
theorem _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_subst
    (φ : Semisentenceᵢ ℒₒᵣ n) (s : Fin n → ClosedSemiterm ℒₒᵣ m) :
    𝗛𝗔 ⊢ ∀¹* (𝔅[T] (φ ⇜ s) 🡘 𝔅[T] φ ⇜ s) := by
  have e (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin m → M) :
      M ⊧/v (fefermanProvableAtᵢ (Presentation.formula T).val φ ⇜ s) ↔
        FefermanProvableAtᵢ (Presentation.formula T).val (φ ⇜ s) v := by
    have H := fefermanProvableᵢ_of_provable_heyting (T := T) (V := M)
    have h := FefermanProvableAtᵢ.subst_iff H φ s v
    exact Iff.trans (by simp [Semiformula.eval_substs, Function.comp_def]) h.symm
  apply provable_allClosure_and_iff.mpr
  constructor
  · have h := provable_imp_of_models
      (φ := fefermanProvableAtᵢ (Presentation.formula T).val (φ ⇜ s))
      (ψ := fefermanProvableAtᵢ (Presentation.formula T).val φ ⇜ s)
      ((hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop φ).rew _)
      fun M _ _ v h ↦ (e M v).mpr (by simpa using h)
    rw [Rewriting.subst, Semiformula.toIntuitionistic_rew] at h
    exact h
  · have h := provable_imp_of_models
      (φ := fefermanProvableAtᵢ (Presentation.formula T).val φ ⇜ s)
      (ψ := fefermanProvableAtᵢ (Presentation.formula T).val (φ ⇜ s))
      (hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop (φ ⇜ s))
      fun M _ _ v h ↦ by simpa using (e M v).mp h
    rw [Rewriting.subst, Semiformula.toIntuitionistic_rew] at h
    exact h

@[simp, grind .]
lemma _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_subst_closed
    (φ : Semisentenceᵢ ℒₒᵣ n) (w : Fin n → ClosedSemiterm ℒₒᵣ 0) : 𝗛𝗔 ⊢ 𝔅[T] φ ⇜ w 🡘 𝔅[T] (φ ⇜ w) :=
  E_trans (E_symm (T.provable_standardProvabilityAt_subst φ w))
    (T.provable_standardProvabilityAt_zero _)

/-- If `T` proves `∀ x, φⁱ x 🡒 ψ x` for a `𝚺ᴬ₁` formula `φ`, then `𝗛𝗔` proves that `ψ` is provable
in `T` wherever `φⁱ` holds. -/
@[grind →]
theorem _root_.FFL.FirstOrder.Theoryᵢ.provable_sigma1_imp_standardProvabilityAt
    {φ : ArithmeticSemisentence n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {ψ : Semisentenceᵢ ℒₒᵣ n}
    (h : T ⊢ ∀¹* (φⁱ 🡒 ψ)) :
    𝗛𝗔 ⊢ ∀¹* (φⁱ 🡒 𝔅[T] ψ) :=
  provable_allClosure_imp_trans (T.provable_imp_standardProvabilityAt hφ) <|
    T.provable_standardProvabilityAt_mono h

lemma _root_.FFL.FirstOrder.Theoryᵢ.provable_sigma1_and_standardProvabilityAt_imp
    {φ : ArithmeticSemisentence n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {ψ χ : Semisentenceᵢ ℒₒᵣ n}
    (h : T ⊢ ∀¹* (φⁱ ⋏ ψ 🡒 χ)) :
    𝗛𝗔 ⊢ ∀¹* (φⁱ ⋏ 𝔅[T] ψ 🡒 𝔅[T] χ) :=
  provable_allClosure_imp_imp_iff.mpr <| provable_allClosure_imp_trans
    (T.provable_sigma1_imp_standardProvabilityAt hφ <| provable_allClosure_imp_imp_iff.mp h)
    (T.provable_standardProvabilityAt_imp ψ χ)

lemma _root_.FFL.FirstOrder.Theoryᵢ.provable_sigma1_and_standardProvabilityAt_subst_imp
    {m₁ m₂ : ℕ} {φ : ArithmeticSemisentence n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
    {ψ : Semisentenceᵢ ℒₒᵣ m₁} {χ : Semisentenceᵢ ℒₒᵣ m₂} {s : Fin m₁ → ClosedSemiterm ℒₒᵣ n}
    {t : Fin m₂ → ClosedSemiterm ℒₒᵣ n} (h : T ⊢ ∀¹* (φⁱ ⋏ ψ ⇜ s 🡒 χ ⇜ t)) :
    𝗛𝗔 ⊢ ∀¹* (φⁱ ⋏ 𝔅[T] ψ ⇜ s 🡒 𝔅[T] χ ⇜ t) := by
  replace h := provable_allClosure_imp_imp_iff.mp <|
    T.provable_sigma1_and_standardProvabilityAt_imp hφ h
  have hs := (provable_allClosure_and_iff.mp <| T.provable_standardProvabilityAt_subst ψ s).2
  have ht := (provable_allClosure_and_iff.mp <| T.provable_standardProvabilityAt_subst χ t).1
  simp only [provable_allClosure_iff, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and, Rewriting.subst] at h hs ht ⊢
  have h' := Derivable.assumption (T := 𝗛𝗔) 0
  exact .imply_intro <| (ht.of_empty _).mp <| ((h.of_empty _).mp (h' _).and_left).mp <|
    (hs.of_empty _).mp (h' _).and_right

lemma _root_.FFL.FirstOrder.Theoryᵢ.provable_standardProvabilityAt_bShift (σ : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ ∀¹ (𝔅[T] (Rew.bShift ▹ σ) 🡘 Rew.bShift ▹ 𝔅[T] σ) := by
  have e (π : Sentenceᵢ ℒₒᵣ) : Rew.bShift ▹ π = π ⇜ (![] : Fin 0 → ClosedSemiterm ℒₒᵣ 1) :=
    congrArg (· ▹ π) <| Rew.ext _ _ (fun x ↦ x.elim0) fun x ↦ x.elim
  have h₁ := T.provable_standardProvabilityAt_subst σ (![] : Fin 0 → ClosedSemiterm ℒₒᵣ 1)
  have h₂ := provable_allClosure_subst (n := 0) (T.provable_standardProvabilityAt_zero σ)
    (![] : Fin 0 → ClosedSemiterm ℒₒᵣ 1)
  simp only [Rewriting.subst, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_imply] at h₂
  obtain ⟨h₁, h₁'⟩ := provable_allClosure_and_iff.mp h₁
  obtain ⟨h₂, h₂'⟩ := provable_allClosure_and_iff.mp h₂
  rw [e, e]
  exact provable_allClosure_and_iff (n := 1).mpr
    ⟨provable_allClosure_imp_trans h₁ h₂, provable_allClosure_imp_trans h₂' h₁'⟩

@[simp, grind =]
lemma _root_.FFL.FirstOrder.Theoryᵢ.eval_toClassical_standardProvabilityAt {v : Fin n → ℕ} :
    ℕ ⊧/v (𝔅[T] φ)ᶜ ↔ T ⊢ φ ⇜ fun i ↦ (v i : ClosedSemiterm ℒₒᵣ 0) := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := T) (V := ℕ)
  have h := FefermanProvableAtᵢ.subst_iff H φ (fun i ↦ (v i : ClosedSemiterm ℒₒᵣ 0)) ![]
  exact Iff.trans (by simp [Theoryᵢ.standardProvabilityAt]) <| h.symm.trans <|
    FefermanProvableAtᵢ.zero_iff.trans fefermanProvableᵢ_formula_iff

end FFL.FirstOrder.Arithmetic.Bootstrapping
