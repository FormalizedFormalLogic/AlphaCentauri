module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D2

/-!
# Formalized `𝚺ᴬ₁`-completeness and the derivability condition D3 of Feferman provability

A model of `𝗜𝚺₁` in which every theorem of `𝗛𝗔` is provable from the sentences satisfying a
`𝚺ᴬ₁`-formula proves each of its true `𝚺ᴬ₁`-sentences. This goes through provability at numerals,
which is also closed under substitution of terms.

- [Vis82]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment HeytingArithmetic Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k m n : ℕ}

/-! ## Vectors of numerals -/

private noncomputable def numVec (v : Fin k → V) : V := matrixToVec fun i ↦ numeral (v i)

private lemma numVec_cons (a : V) (v : Fin k → V) : numVec (a :> v) = numeral a ∷ numVec v := rfl

private lemma isSemitermVec_numVec (v : Fin k → V) (m : V) :
    IsSemitermVec ℒₒᵣ (k : V) m (numVec v) := by
  induction k with
  | zero => simp [numVec]
  | succ k ih =>
    rw [← Matrix.cons_head_tail v, numVec_cons, Nat.cast_add, Nat.cast_one]
    exact (ih _).adjoin (numeral_semiterm m _)

private lemma termSubstVec_numVec {l m w : V} (hw : IsSemitermVec ℒₒᵣ l m w) (v : Fin k → V) :
    termSubstVec ℒₒᵣ (k : V) w (numVec v) = numVec v := by
  rw [numVec, termSubstVec_matrixToVec _ fun i ↦ numeral_uterm _]
  simp [numeral_substs hw]

private lemma qVec_numVec (v : Fin k → V) : qVec ℒₒᵣ (numVec v) = ^#0 ∷ numVec v := by
  have h : ∀ {k : ℕ} (v : Fin k → V), termBShiftVec ℒₒᵣ (k : V) (numVec v) = numVec v := by
    intro k v
    induction k with
    | zero => simp [numVec]
    | succ k ih =>
      rw [← Matrix.cons_head_tail v, numVec_cons, Nat.cast_add, Nat.cast_one,
        termBShiftVec_cons (numeral_uterm _) (isSemitermVec_numVec _ 0).isUTerm, ih,
        numeral_bShift]
  have hlen : len (numVec v) = k := (isSemitermVec_numVec v 0).lh
  rw [qVec, hlen, h]

private lemma termSubst_quote_natCast (w : Fin m → V) (i : ℕ) :
    termSubst ℒₒᵣ (numVec w) (⌜(↑i : ClosedSemiterm ℒₒᵣ m)⌝ : V) = numeral (i : V) := by
  have h : (⌜(↑i : ClosedSemiterm ℒₒᵣ m)⌝ : V) = numeral (i : V) := by
    rw [FirstOrder.Semiterm.empty_quote_eq]
    simp
  rw [h, numeral_substs (isSemitermVec_numVec w 0)]

private lemma termSubst_numVec_quote (w : Fin m → V) (t : ClosedSemiterm ℒₒᵣ m) :
    termSubst ℒₒᵣ (numVec w) (⌜t⌝ : V) =
      ((⌜t⌝ : Bootstrapping.Semiterm V ℒₒᵣ m).subst fun i ↦ typedNumeral (n := 0) (w i)).val :=
  rfl

/-! ## Provability at numerals -/

variable {τ : 𝚺ᴬ₁.Semisentence 1}

/-- The instance of the formula `ψ` at the numerals of `v` satisfies `P`. -/
def ProvableAtᵢ (P : V → Prop) (ψ : Semisentenceᵢ ℒₒᵣ k) (v : Fin k → V) : Prop :=
  P (substNumeralsᵢ ⌜ψ⌝ v)

/-- The formula `ψ` is provable at the numerals of `v`. -/
def FefermanProvableAtᵢ (τ : ArithmeticSemisentence 1) (ψ : Semisentenceᵢ ℒₒᵣ k)
    (v : Fin k → V) : Prop :=
  ProvableAtᵢ (FefermanProvableᵢ τ) ψ v

/-- The instance of the formula `ψ` at the coded terms `t` satisfies `P`. -/
abbrev ProvableAtTermsᵢ (P : V → Prop) (ψ : Semisentenceᵢ ℒₒᵣ k) (t : Fin k → V) : Prop :=
  P (substᵢ ℒₒᵣ (matrixToVec t) ⌜ψ⌝)

/-- `P` is a `𝚺ᴬ₁`-definable set of codes of formulas that contains the theorems of `𝗛𝗔` and is
closed under modus ponens and instantiation. -/
structure IsHeytingTheoryᵢ (P : V → Prop) : Prop where
  definable : 𝚺ᴬ₁-Predicate P
  isFormulaᵢ {p : V} : P p → IsFormulaᵢ ℒₒᵣ p
  mp {p q : V} : P (p ^🡒 q) → P p → P q
  specialize {p t : V} : P (^∀ p) → IsTerm ℒₒᵣ t → P (substs1ᵢ ℒₒᵣ t p)
  of_provable {σ : Sentenceᵢ ℒₒᵣ} : 𝗛𝗔 ⊢ σ → P ⌜σ⌝

private instance fefermanProvableᵢ_definable :
    𝚺ᴬ₁-Predicate (FefermanProvableᵢ τ.val : V → Prop) := by
  have h : 𝚺ᴬ₁-Predicate fun p : V ↦ V ⊧/![p] (fefermanProvableᵢ τ.val) :=
    Bounding.HierarchySymbol.Defined.to_definable
      (φ := (Bounding.HierarchySymbol.Semiformula.mkSigma _
        (hierarchy_fefermanProvableᵢ τ.sigma_prop) : 𝚺ᴬ₁.Semisentence 1)) <|
      .mk fun v ↦ by simp [← Matrix.fun_eq_vec_one]
  exact h.of_iff (by simp)

private lemma substNumeralsᵢ_quote_subst (ψ : Semisentenceᵢ ℒₒᵣ k)
    (s : Fin k → ClosedSemiterm ℒₒᵣ m) (w : Fin m → V) : substNumeralsᵢ ⌜ψ ⇜ s⌝ w =
      substᵢ ℒₒᵣ (matrixToVec fun i ↦ termSubst ℒₒᵣ (numVec w) ⌜s i⌝) ⌜ψ⌝ :=
  substᵢ_matrixToVec_quote_subst ψ s fun i ↦ numeral_semiterm 0 (w i)

private lemma provableAtᵢ_subst_of_numeral {P : V → Prop} (ψ : Semisentenceᵢ ℒₒᵣ k)
    (s : Fin k → ClosedSemiterm ℒₒᵣ m) {w : Fin m → V} {v : Fin k → V}
    (h : ∀ i, termSubst ℒₒᵣ (numVec w) ⌜s i⌝ = numeral (v i)) :
    ProvableAtᵢ P (ψ ⇜ s) w ↔ ProvableAtᵢ P ψ v := by
  have e : substᵢ ℒₒᵣ (numVec w) ⌜ψ ⇜ s⌝ = substᵢ ℒₒᵣ (numVec v) ⌜ψ⌝ := by
    rw [numVec, substᵢ_matrixToVec_quote_subst ψ s fun i ↦ numeral_semiterm 0 (w i)]
    exact congrArg (substᵢ ℒₒᵣ · ⌜ψ⌝) <| congrArg matrixToVec <| funext h
  exact iff_of_eq <| congrArg P e

private lemma substs1ᵢ_numeral_substᵢ_qVec (ψ : Semisentenceᵢ ℒₒᵣ (k + 1)) (a : V)
    (v : Fin k → V) :
    substs1ᵢ ℒₒᵣ (numeral a) (substᵢ ℒₒᵣ (qVec ℒₒᵣ (numVec v)) ⌜ψ⌝) =
      substᵢ ℒₒᵣ (numVec (a :> v)) ⌜ψ⌝ :=
  substs1ᵢ_substᵢ_qVec (m := 0) (by simpa using Sentenceᵢ.quote_isSemiformulaᵢ (V := V) ψ)
    (isSemitermVec_numVec v 0) (by simp)

namespace ProvableAtᵢ

variable {P : V → Prop} {ψ χ : Semisentenceᵢ ℒₒᵣ k} {v : Fin k → V}

lemma mp (hP : ∀ {p q : V}, P (p ^🡒 q) → P p → P q) (h₁ : ProvableAtᵢ P (ψ 🡒 χ) v)
    (h₂ : ProvableAtᵢ P ψ v) : ProvableAtᵢ P χ v := by
  rw [ProvableAtᵢ, substNumeralsᵢ, Sentenceᵢ.quote_imp,
    substᵢ_imp (Sentenceᵢ.quote_isUFormulaᵢ ψ) (Sentenceᵢ.quote_isUFormulaᵢ χ)] at h₁
  exact hP h₁ h₂

@[simp, grind =]
lemma zero_iff {σ : Sentenceᵢ ℒₒᵣ} {v : Fin 0 → V} : ProvableAtᵢ P σ v ↔ P ⌜σ⌝ := by
  have e : substᵢ ℒₒᵣ (numVec v) (⌜σ⌝ : V) = ⌜σ⌝ :=
    substᵢ_eq_self (n := 0) (by simp) (by simpa using isSemitermVec_numVec v 0) (by simp)
  change P (substᵢ ℒₒᵣ (numVec v) ⌜σ⌝) ↔ _
  rw [e]

lemma of_all (hP : ∀ {p t : V}, P (^∀ p) → IsTerm ℒₒᵣ t → P (substs1ᵢ ℒₒᵣ t p))
    {ψ : Semisentenceᵢ ℒₒᵣ (k + 1)} (h : ProvableAtᵢ P (∀¹ ψ) v) (a : V) :
    ProvableAtᵢ P ψ (a :> v) := by
  rw [ProvableAtᵢ, substNumeralsᵢ, Sentenceᵢ.quote_all,
    substᵢ_all (Sentenceᵢ.quote_isUFormulaᵢ ψ)] at h
  change P (substᵢ ℒₒᵣ (numVec (a :> v)) ⌜ψ⌝)
  rw [← substs1ᵢ_numeral_substᵢ_qVec]
  exact hP h (by simp)

lemma of_allClosure (hP : ∀ {p t : V}, P (^∀ p) → IsTerm ℒₒᵣ t → P (substs1ᵢ ℒₒᵣ t p))
    (h : P ⌜∀¹* ψ⌝) (v : Fin k → V) : ProvableAtᵢ P ψ v := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← Matrix.cons_head_tail v]
    apply of_all hP
    exact ih (by simpa [allClosure_succ] using h) _

end ProvableAtᵢ

/-- If `P` contains the universal closure of `ψ`, then it contains the instances of `ψ` at coded
closed terms. -/
lemma ProvableAtTermsᵢ.of_allClosure {P : V → Prop} {ψ : Semisentenceᵢ ℒₒᵣ k}
    (hP : ∀ {p t : V}, P (^∀ p) → IsTerm ℒₒᵣ t → P (substs1ᵢ ℒₒᵣ t p)) {t : Fin k → V}
    (ht : IsSemitermVec ℒₒᵣ (k : V) 0 (matrixToVec t)) (h : P ⌜∀¹* ψ⌝) :
    ProvableAtTermsᵢ P ψ t := by
  induction k with
  | zero => rwa [ProvableAtTermsᵢ, substᵢ_eq_self (n := 0) (by simp) (by simp) (by simp)]
  | succ k ih =>
    have e : matrixToVec t = t 0 ∷ matrixToVec (Matrix.vecTail t) := by
      rw [← Matrix.cons_head_tail t]
      rfl
    have ht : IsTerm ℒₒᵣ (t 0) ∧
        IsSemitermVec ℒₒᵣ (k : V) 0 (matrixToVec (Matrix.vecTail t)) := by
      simpa [e, Matrix.vecHead] using ht
    have h := ih (ψ := ∀¹ ψ) ht.2 (by simpa [allClosure_succ] using h)
    rw [ProvableAtTermsᵢ, Sentenceᵢ.quote_all, substᵢ_all (Sentenceᵢ.quote_isUFormulaᵢ ψ)] at h
    rw [ProvableAtTermsᵢ, e, ← substs1ᵢ_substᵢ_qVec
      (by simpa using Sentenceᵢ.quote_isSemiformulaᵢ (V := V) ψ) ht.2 ht.1]
    exact hP h ht.1

/-- If `P` contains the universal closure of `ψ`, then it contains the instances at numerals of
every substitution instance of `ψ`. -/
lemma ProvableAtᵢ.subst_of_allClosure {P : V → Prop} {ψ : Semisentenceᵢ ℒₒᵣ k}
    (hP : ∀ {p t : V}, P (^∀ p) → IsTerm ℒₒᵣ t → P (substs1ᵢ ℒₒᵣ t p))
    (h : P ⌜∀¹* ψ⌝) (s : Fin k → ClosedSemiterm ℒₒᵣ m) (w : Fin m → V) :
    ProvableAtᵢ P (ψ ⇜ s) w := by
  rw [ProvableAtᵢ, substNumeralsᵢ_quote_subst]
  exact ProvableAtTermsᵢ.of_allClosure hP (SemitermVec.isSemitermVec fun i ↦
    (⌜s i⌝ : Bootstrapping.Semiterm V ℒₒᵣ m).subst fun i ↦ typedNumeral (n := 0) (w i)) h

namespace FefermanProvableAtᵢ

variable {τ : ArithmeticSemisentence 1} {ψ χ : Semisentenceᵢ ℒₒᵣ k} {v : Fin k → V}

@[grind →]
lemma mp (h₁ : FefermanProvableAtᵢ τ (ψ 🡒 χ) v) (h₂ : FefermanProvableAtᵢ τ ψ v) :
    FefermanProvableAtᵢ τ χ v := ProvableAtᵢ.mp .mp h₁ h₂

lemma and (h₁ : FefermanProvableAtᵢ τ ψ v) (h₂ : FefermanProvableAtᵢ τ χ v) :
    FefermanProvableAtᵢ τ (ψ ⋏ χ) v := by
  rw [FefermanProvableAtᵢ, ProvableAtᵢ, substNumeralsᵢ, Sentenceᵢ.quote_and,
    substᵢ_and (Sentenceᵢ.quote_isUFormulaᵢ _) (Sentenceᵢ.quote_isUFormulaᵢ _)]
  exact FefermanProvableᵢ.and h₁ h₂

@[grind →]
lemma of_and_left (h : FefermanProvableAtᵢ τ (ψ ⋏ χ) v) : FefermanProvableAtᵢ τ ψ v := by
  rw [FefermanProvableAtᵢ, ProvableAtᵢ, substNumeralsᵢ, Sentenceᵢ.quote_and,
    substᵢ_and (Sentenceᵢ.quote_isUFormulaᵢ _) (Sentenceᵢ.quote_isUFormulaᵢ _)] at h
  exact h.of_and_left

@[grind →]
lemma of_and_right (h : FefermanProvableAtᵢ τ (ψ ⋏ χ) v) : FefermanProvableAtᵢ τ χ v := by
  rw [FefermanProvableAtᵢ, ProvableAtᵢ, substNumeralsᵢ, Sentenceᵢ.quote_and,
    substᵢ_and (Sentenceᵢ.quote_isUFormulaᵢ _) (Sentenceᵢ.quote_isUFormulaᵢ _)] at h
  exact h.of_and_right

@[simp, grind =]
lemma zero_iff {σ : Sentenceᵢ ℒₒᵣ} {v : Fin 0 → V} :
    FefermanProvableAtᵢ τ σ v ↔ FefermanProvableᵢ τ (⌜σ⌝ : V) := ProvableAtᵢ.zero_iff

lemma of_all {ψ : Semisentenceᵢ ℒₒᵣ (k + 1)} (h : FefermanProvableAtᵢ τ (∀¹ ψ) v) (a : V) :
    FefermanProvableAtᵢ τ ψ (a :> v) := ProvableAtᵢ.of_all .specialize h a

lemma exs {ψ : Semisentenceᵢ ℒₒᵣ (k + 1)} (a : V) (h : FefermanProvableAtᵢ τ ψ (a :> v)) :
    FefermanProvableAtᵢ τ (∃¹ ψ) v := by
  change FefermanProvableᵢ τ (substᵢ ℒₒᵣ (numVec (a :> v)) ⌜ψ⌝) at h
  rw [← substs1ᵢ_numeral_substᵢ_qVec] at h
  rw [FefermanProvableAtᵢ, ProvableAtᵢ, substNumeralsᵢ, Sentenceᵢ.quote_exs,
    substᵢ_exs (Sentenceᵢ.quote_isUFormulaᵢ ψ)]
  have hψ : IsSemiformulaᵢ ℒₒᵣ 1 (substᵢ ℒₒᵣ (qVec ℒₒᵣ (numVec v)) (⌜ψ⌝ : V)) := by
    apply IsSemiformulaᵢ.subst (n := ((k + 1 : ℕ) : V)) (Sentenceᵢ.quote_isSemiformulaᵢ ψ)
    simpa using (isSemitermVec_numVec v 0).qVec
  exact .exs hψ (by simp) h

lemma of_allClosure (h : FefermanProvableᵢ τ (⌜∀¹* ψ⌝ : V)) (v : Fin k → V) :
    FefermanProvableAtᵢ τ ψ v := ProvableAtᵢ.of_allClosure .specialize h v

end FefermanProvableAtᵢ

lemma provableAtᵢ_rename_iff {P : V → Prop} (ψ : Semisentenceᵢ ℒₒᵣ k)
    (f : Fin k → Fin m) {w : Fin m → V} {v : Fin k → V} (h : ∀ i, w (f i) = v i) :
    ProvableAtᵢ P (ψ ⇜ fun i ↦ #(f i)) w ↔ ProvableAtᵢ P ψ v := by
  apply provableAtᵢ_subst_of_numeral
  intro i
  have e : (⌜(#(f i) : ClosedSemiterm ℒₒᵣ m)⌝ : V) = ^#((f i : ℕ) : V) := rfl
  rw [e, termSubst_bvar, numVec, matrixToVec_nth, h]

@[simp, grind =]
lemma FefermanProvableAtᵢ.bShift_iff {τ : ArithmeticSemisentence 1} {σ : Sentenceᵢ ℒₒᵣ}
    {v : Fin 1 → V} :
    FefermanProvableAtᵢ τ (Rew.bShift ▹ σ) v ↔ FefermanProvableᵢ τ (⌜σ⌝ : V) := by
  have e : (Rew.bShift : Rew ℒₒᵣ Empty 0 Empty 1) = Rew.subst fun i ↦ #(Fin.elim0 i) :=
    Rew.ext _ _ (fun i ↦ i.elim0) fun i ↦ i.elim
  rw [e]
  exact (provableAtᵢ_rename_iff σ _ fun i ↦ i.elim0).trans <| zero_iff (v := ![])

/-! ## Values of terms -/

section

variable {M : Type*} [ORingStructure M] (e : Fin n → M)

private lemma valb_zero (ts : Fin 0 → ClosedSemiterm ℒₒᵣ n) :
    (FirstOrder.Semiterm.func Language.ORing.Func.zero ts).valb e = 0 := by
  simp only [FirstOrder.Semiterm.val_func]
  exact Tarski.Structure.zero_eq_of_lang (L := ℒₒᵣ) _

private lemma valb_one (ts : Fin 0 → ClosedSemiterm ℒₒᵣ n) :
    (FirstOrder.Semiterm.func Language.ORing.Func.one ts).valb e = 1 := by
  simp only [FirstOrder.Semiterm.val_func]
  exact Tarski.Structure.one_eq_of_lang (L := ℒₒᵣ) _

private lemma valb_add (ts : Fin 2 → ClosedSemiterm ℒₒᵣ n) :
    (FirstOrder.Semiterm.func Language.ORing.Func.add ts).valb e =
      (ts 0).valb e + (ts 1).valb e := by
  simp only [FirstOrder.Semiterm.val_func]
  exact Tarski.Structure.add_eq_of_lang (L := ℒₒᵣ)

private lemma valb_mul (ts : Fin 2 → ClosedSemiterm ℒₒᵣ n) :
    (FirstOrder.Semiterm.func Language.ORing.Func.mul ts).valb e =
      (ts 0).valb e * (ts 1).valb e := by
  simp only [FirstOrder.Semiterm.val_func]
  exact Tarski.Structure.mul_eq_of_lang (L := ℒₒᵣ)

end

/-! ## Semantics of the auxiliary formulas -/

private abbrev termGraph (t : ClosedSemiterm ℒₒᵣ n) : ArithmeticSemisentence (n + 1) :=
  “#0 = !!(Rew.bShift t)”

abbrev ballGraph (φ : ArithmeticSemisentence (n + 1)) : ArithmeticSemisentence (n + 1) :=
  ∀¹ (“#0 < #1” 🡒 φ ⇜ (#0 :> fun j ↦ #j.succ.succ))

lemma hierarchy_ballGraph {φ : ArithmeticSemisentence (n + 1)}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (ballGraph φ) :=
  .ball (R := Semiformula.Operator.LT.lt) (t := #1) (Set.mem_singleton _)
    (Rew.positive_iff.mpr ⟨#0, rfl⟩) (hφ.rew _)

private lemma eval_rename {M : Type*} [ORingStructure M] (ψ : ArithmeticSemisentence k)
    (f : Fin k → Fin m) (e : Fin m → M) : M ⊧/e (ψ ⇜ fun i ↦ #(f i)) ↔ M ⊧/(e ∘ f) ψ := by
  simp [Semiformula.eval_substs, Function.comp_def]

private lemma eval_termGraph {M : Type*} [ORingStructure M] (t : ClosedSemiterm ℒₒᵣ n)
    (e : Fin (n + 1) → M) : M ⊧/e (termGraph t) ↔ e 0 = t.valb fun j ↦ e j.succ := by
  simp [FirstOrder.Semiterm.val_bShift']

private lemma eval_ball {M : Type*} [ORingStructure M] (t : ClosedSemiterm ℒₒᵣ n)
    (φ : ArithmeticSemisentence (n + 1)) (e : Fin n → M) :
    M ⊧/e (∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ)) ↔ ∀ x < t.valb e, M ⊧/(x :> e) φ := by
  simp [FirstOrder.Semiterm.val_bShift']

lemma eval_ballGraph {M : Type*} [ORingStructure M] (φ : ArithmeticSemisentence (n + 1))
    (e : Fin (n + 1) → M) :
    M ⊧/e (ballGraph φ) ↔ ∀ x < e 0, M ⊧/(x :> fun j ↦ e j.succ) φ := by
  simp [Semiformula.eval_substs, Function.comp_def, Matrix.comp_vecCons']

private lemma rel_subst (r : (ℒₒᵣ).Rel 2) (t : Fin 2 → ClosedSemiterm ℒₒᵣ n) :
    (FirstOrder.Semiformula.rel r ![#0, #1] : ArithmeticSemisentence 2) ⇜ t = .rel r t :=
  (Semiformula.rew_rel _ _ _).trans <| congrArg _ <| funext fun i ↦ by
    cases i using Fin.cases <;> simp

private lemma nrel_subst (r : (ℒₒᵣ).Rel 2) (t : Fin 2 → ClosedSemiterm ℒₒᵣ n) :
    (FirstOrder.Semiformula.nrel r ![#0, #1] : ArithmeticSemisentence 2) ⇜ t = .nrel r t :=
  (Semiformula.rew_nrel _ _ _).trans <| congrArg _ <| funext fun i ↦ by
    cases i using Fin.cases <;> simp

/-! ## Theorems of `𝗛𝗔` and `𝗣𝗔` -/

section

variable {P : V → Prop} (H : IsHeytingTheoryᵢ P)

include H

namespace IsHeytingTheoryᵢ

variable {φ ψ : Semisentenceᵢ ℒₒᵣ k} {v : Fin k → V}

private lemma of_derivable
    (h : ⦃(Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ k) ⇜ fun i ↦ &(i : ℕ)⦄ ⊢ᴵ[𝗛𝗔]
      some ((Rewriting.emb ψ : Semipropositionᵢ ℒₒᵣ k) ⇜ fun i ↦ &(i : ℕ)))
    (hφ : ProvableAtᵢ P φ v) : ProvableAtᵢ P ψ v := by
  have hHA : 𝗛𝗔 ⊢ ∀¹* (φ 🡒 ψ) := by
    apply Theoryᵢ.provable_allClosure_iff.mpr
    simpa [Rewriting.subst] using Theoryᵢ.Derivable.imply_intro (Γ := 0) (by simpa using h)
  exact .mp H.mp (.of_allClosure H.specialize (H.of_provable hHA) v) hφ

private lemma and (h₁ : ProvableAtᵢ P φ v) (h₂ : ProvableAtᵢ P ψ v) :
    ProvableAtᵢ P (φ ⋏ ψ) v := by
  apply ProvableAtᵢ.mp H.mp (H.of_derivable _ h₁) h₂
  simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and]
  exact .imply_intro <| .and_intro (.of_mem (by simp)) (.of_mem (by simp))

private lemma of_and_left (h : ProvableAtᵢ P (φ ⋏ ψ) v) : ProvableAtᵢ P φ v := by
  apply H.of_derivable _ h
  simpa [Rewriting.subst] using (Theoryᵢ.Derivable.assumption 0 _).and_left

private lemma of_and_right (h : ProvableAtᵢ P (φ ⋏ ψ) v) : ProvableAtᵢ P ψ v := by
  apply H.of_derivable _ h
  simpa [Rewriting.subst] using (Theoryᵢ.Derivable.assumption 0 _).and_right

end IsHeytingTheoryᵢ

private lemma provableAtᵢ_and {φ ψ : ArithmeticSemisentence k} {v : Fin k → V}
    (h₁ : ProvableAtᵢ P φⁱ v) (h₂ : ProvableAtᵢ P ψⁱ v) : ProvableAtᵢ P (φ ⋏ ψ)ⁱ v := by
  rw [Semiformula.toIntuitionistic_and]
  exact H.and h₁ h₂

private lemma provableAtᵢ_of_peano {ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : Fin k → M), M ⊧/e ψ)
    (v : Fin k → V) : ProvableAtᵢ P ψⁱ v := by
  apply ProvableAtᵢ.of_allClosure H.specialize (H.of_provable _)
  apply provable_of_peano_pi2 hψ
  exact complete 𝗣𝗔 _ fun (M : Type) _ _ ↦ by simpa using h M

private lemma provableAtᵢ_of_peano_imp {φ ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : Fin k → M), M ⊧/e φ → M ⊧/e ψ)
    {v : Fin k → V} (hφ : ProvableAtᵢ P φⁱ v) : ProvableAtᵢ P ψⁱ v := by
  have hHA : 𝗛𝗔 ⊢ ∀¹* (φⁱ 🡒 ψⁱ) :=
    provable_imp_of_peano hψ <|
      complete 𝗣𝗔 _ fun (M : Type) _ _ ↦ by simpa using h M
  exact .mp H.mp (.of_allClosure H.specialize (H.of_provable hHA) v) hφ

omit H in
private lemma provableAtᵢ_bvar_iff (ψ : ArithmeticSemisentence k) (f : Fin k → Fin m)
    {w : Fin m → V} {v : Fin k → V} (h : ∀ i, w (f i) = v i) :
    ProvableAtᵢ P (ψ ⇜ fun i ↦ #(f i))ⁱ w ↔ ProvableAtᵢ P ψⁱ v := by
  rw [Semiformula.toIntuitionistic_rew]
  exact provableAtᵢ_rename_iff _ f h

/-! ## Graphs of the operations at numerals -/

private abbrev addGraph : ArithmeticSemisentence 3 := “z x y. z = x + y”

private abbrev mulGraph : ArithmeticSemisentence 3 := “z x y. z = x * y”

private abbrev succGraph : ArithmeticSemisentence 2 := “y x. y = x + 1”

private abbrev eqGraph : ArithmeticSemisentence 2 := .rel Language.ORing.Rel.eq ![#0, #1]

private abbrev ltGraph : ArithmeticSemisentence 2 := .rel Language.ORing.Rel.lt ![#0, #1]

private abbrev neGraph : ArithmeticSemisentence 2 := .nrel Language.ORing.Rel.eq ![#0, #1]

private abbrev nltGraph : ArithmeticSemisentence 2 := .nrel Language.ORing.Rel.lt ![#0, #1]

private lemma provableAtᵢ_eq (a : V) : ProvableAtᵢ P eqGraphⁱ ![a, a] := by
  have h : ProvableAtᵢ P (eqGraph ⇜ fun i ↦ #(![0, 0] i))ⁱ ![a] :=
    provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
  exact (provableAtᵢ_bvar_iff _ _ (by simp [Fin.forall_fin_succ])).mp h

private lemma provableAtᵢ_eq_zero :
    ProvableAtᵢ P (“x. x = 0” : ArithmeticSemisentence 1)ⁱ ![(0 : V)] := by
  have h : ProvableAtᵢ P
      ((“x. x = 0” : ArithmeticSemisentence 1) ⇜ ![‘0’])ⁱ (![] : Fin 0 → V) :=
    provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
  rw [Semiformula.toIntuitionistic_rew] at h
  apply (provableAtᵢ_subst_of_numeral _ _ _).mp h
  intro i
  obtain rfl := Fin.fin_one_eq_zero i
  exact (termSubst_quote_natCast _ _).trans (by simp)

private lemma provableAtᵢ_eq_one :
    ProvableAtᵢ P (“x. x = 1” : ArithmeticSemisentence 1)ⁱ ![(1 : V)] := by
  have h : ProvableAtᵢ P
      ((“x. x = 1” : ArithmeticSemisentence 1) ⇜ ![‘1’])ⁱ (![] : Fin 0 → V) :=
    provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
  rw [Semiformula.toIntuitionistic_rew] at h
  apply (provableAtᵢ_subst_of_numeral _ _ _).mp h
  intro i
  obtain rfl := Fin.fin_one_eq_zero i
  exact (termSubst_quote_natCast _ _).trans (by simp)

private lemma provableAtᵢ_succ (a : V) : ProvableAtᵢ P succGraphⁱ ![a + 1, a] := by
  rcases eq_zero_or_pos a with (rfl | ha)
  · have h : ProvableAtᵢ P (succGraph ⇜ ![‘1’, ‘0’])ⁱ (![] : Fin 0 → V) :=
      provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
    rw [Semiformula.toIntuitionistic_rew] at h
    apply (provableAtᵢ_subst_of_numeral _ _ _).mp h
    intro i
    cases i using Fin.cases with
    | zero => exact (termSubst_quote_natCast _ 1).trans (by simp)
    | succ i =>
      obtain rfl := Fin.fin_one_eq_zero i
      exact (termSubst_quote_natCast _ 0).trans (by simp)
  · have h : ProvableAtᵢ P (succGraph ⇜ ![‘#0 + 1’, #0])ⁱ ![a] :=
      provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
    rw [Semiformula.toIntuitionistic_rew] at h
    apply (provableAtᵢ_subst_of_numeral _ _ _).mp h
    intro i
    cases i using Fin.cases
    · rw [termSubst_numVec_quote]
      simp [numeral_succ_pos ha]
    · rw [termSubst_numVec_quote]
      simp

omit H in
private lemma definable_numeral_cons {g h : V → V} (hg : 𝚺ᴬ₁-Function₁ g)
    (hh : 𝚺ᴬ₁-Function₁ h) : 𝚺ᴬ₁-Function₁ fun b ↦ numeral (g b) ∷ h b :=
  Bounding.HierarchySymbol.DefinableFunction₂.comp (F := adjoin)
    (Bounding.HierarchySymbol.DefinableFunction₁.comp (F := numeral) hg) hh

private lemma definable_provableAtᵢ (ψ : Semisentenceᵢ ℒₒᵣ k) {u : V → Fin k → V}
    (hu : 𝚺ᴬ₁-Function₁ fun b ↦ numVec (u b)) :
    𝚺ᴬ₁-Predicate fun b : V ↦ ProvableAtᵢ P ψ (u b) := by
  change 𝚺ᴬ₁-Predicate fun b : V ↦ P (substᵢ ℒₒᵣ (numVec (u b)) ⌜ψ⌝)
  generalize (⌜ψ⌝ : V) = c
  have h₀ : 𝚺ᴬ_[0 + 1]-Predicate P := H.definable
  have h : 𝚺ᴬ₁-Function₁ fun b : V ↦ substᵢ ℒₒᵣ (numVec (u b)) c :=
    Bounding.HierarchySymbol.DefinableFunction₂.comp (F := substᵢ ℒₒᵣ) hu
      (Bounding.HierarchySymbol.DefinableFunction.const _)
  exact Bounding.HierarchySymbol.Definable.comp₁ h

private lemma definable_provableAtᵢ_graph (ψ : ArithmeticSemisentence 3) {f : V → V}
    (hf : 𝚺ᴬ₁-Function₁ f) (a : V) :
    𝚺ᴬ₁-Predicate fun b : V ↦ ProvableAtᵢ P ψⁱ ![f b, a, b] := by
  apply definable_provableAtᵢ H
  exact definable_numeral_cons hf <|
    definable_numeral_cons (Bounding.HierarchySymbol.DefinableFunction.const _) <|
    definable_numeral_cons (Bounding.HierarchySymbol.DefinableFunction.var _)
      (Bounding.HierarchySymbol.DefinableFunction.const _)

private lemma provableAtᵢ_add (a b : V) : ProvableAtᵢ P addGraphⁱ ![a + b, a, b] := by
  induction b using ISigma1.sigma1_succ_induction
  · exact definable_provableAtᵢ_graph H _ (by definability : 𝚺ᴬ₁-Function₁ fun b : V ↦ a + b) _
  case zero =>
    have h : ProvableAtᵢ P (addGraph ⇜ ![#0, #0, ‘0’])ⁱ ![a] :=
      provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
    rw [Semiformula.toIntuitionistic_rew] at h
    rw [add_zero]
    apply (provableAtᵢ_subst_of_numeral _ _ _).mp h
    intro i
    match i with
    | 0 | 1 => simp [numVec]
    | 2 => exact (termSubst_quote_natCast _ 0).trans (by simp)
  case succ b ih =>
    let w : Fin 5 → V := ![a + b + 1, a + b, a, b + 1, b]
    have h₁ : ProvableAtᵢ P (addGraph ⇜ fun i ↦ #(![1, 2, 4] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr ih
    have h₂ : ProvableAtᵢ P (succGraph ⇜ fun i ↦ #(![3, 4] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr (provableAtᵢ_succ H b)
    have h₃ : ProvableAtᵢ P (succGraph ⇜ fun i ↦ #(![0, 1] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr
        (provableAtᵢ_succ H (a + b))
    have h₄ : ProvableAtᵢ P (addGraph ⇜ fun i ↦ #(![0, 2, 3] i))ⁱ w := by
      apply provableAtᵢ_of_peano_imp H (by simp) _
        (provableAtᵢ_and H (provableAtᵢ_and H h₁ h₂) h₃)
      intro M _ _ e
      simp
      grind
    rw [← add_assoc]
    exact (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mp h₄

private lemma provableAtᵢ_mul (a b : V) : ProvableAtᵢ P mulGraphⁱ ![a * b, a, b] := by
  induction b using ISigma1.sigma1_succ_induction
  · exact definable_provableAtᵢ_graph H _ (by definability : 𝚺ᴬ₁-Function₁ fun b : V ↦ a * b) _
  case zero =>
    have h : ProvableAtᵢ P (mulGraph ⇜ ![‘0’, #0, ‘0’])ⁱ ![a] :=
      provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
    rw [Semiformula.toIntuitionistic_rew] at h
    rw [mul_zero]
    apply (provableAtᵢ_subst_of_numeral _ _ _).mp h
    intro i
    match i with
    | 0 | 2 => exact (termSubst_quote_natCast _ 0).trans (by simp)
    | 1 => simp [numVec]
  case succ b ih =>
    let w : Fin 5 → V := ![a * b + a, a * b, a, b + 1, b]
    have h₁ : ProvableAtᵢ P (mulGraph ⇜ fun i ↦ #(![1, 2, 4] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr ih
    have h₂ : ProvableAtᵢ P (succGraph ⇜ fun i ↦ #(![3, 4] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr (provableAtᵢ_succ H b)
    have h₃ : ProvableAtᵢ P (addGraph ⇜ fun i ↦ #(![0, 1, 2] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr
        (provableAtᵢ_add H (a * b) a)
    have h₄ : ProvableAtᵢ P (mulGraph ⇜ fun i ↦ #(![0, 2, 3] i))ⁱ w := by
      apply provableAtᵢ_of_peano_imp H (by simp) _
        (provableAtᵢ_and H (provableAtᵢ_and H h₁ h₂) h₃)
      intro M _ _ e
      simp
      grind
    rw [mul_add, mul_one]
    exact (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mp h₄

/-! ## Terms and atoms -/

private lemma provableAtᵢ_comp₂ {χ : ArithmeticSemisentence 3} {ψ : ArithmeticSemisentence (n + 1)}
    (t : Fin 2 → ClosedSemiterm ℒₒᵣ n) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (a : V) (c : Fin 2 → V)
    (v : Fin n → V) (ht : ∀ i, ProvableAtᵢ P (termGraph (t i))ⁱ (c i :> v))
    (hχ : ProvableAtᵢ P χⁱ ![a, c 0, c 1])
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y z : M) (e : Fin n → M),
      y = (t 0).valb e → z = (t 1).valb e → M ⊧/![x, y, z] χ → M ⊧/(x :> e) ψ) :
    ProvableAtᵢ P ψⁱ (a :> v) := by
  let w : Fin (n + 3) → V := a :> c 0 :> c 1 :> v
  have h₁ : ∀ i : Fin 2, ProvableAtᵢ P
      (termGraph (t i) ⇜ fun j ↦ #((i.succ.castLE (by omega) :> fun j ↦ j.succ.succ.succ) j))ⁱ
      w := by
    intro i
    apply (provableAtᵢ_bvar_iff _ _ _).mpr (ht i)
    intro j
    cases j using Fin.cases
    · exact Fin.forall_fin_two (p := fun i : Fin 2 ↦ w (i.succ.castLE (by omega)) = c i) |>.mpr
        ⟨rfl, rfl⟩ i
    · rfl
  have h₂ : ProvableAtᵢ P (χ ⇜ fun i ↦ #(![0, 1, 2] i))ⁱ w :=
    (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr hχ
  have h₃ : ProvableAtᵢ P (ψ ⇜ fun j ↦ #((0 :> fun j ↦ j.succ.succ.succ) j))ⁱ w := by
    apply provableAtᵢ_of_peano_imp H (hψ.rew _) _
      (provableAtᵢ_and H (provableAtᵢ_and H (h₁ 0) (h₁ 1)) h₂)
    intro M _ _ e he
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq] at he
    obtain ⟨⟨h₀, h₁⟩, h₂⟩ := he
    replace h₀ := (eval_termGraph _ _).mp <| (eval_rename _ _ _).mp h₀
    replace h₁ := (eval_termGraph _ _).mp <| (eval_rename _ _ _).mp h₁
    replace h₂ := (eval_rename _ _ _).mp h₂
    have e₁ : e ∘ ![0, 1, 2] = ![e 0, e 1, e 2] := by
      simp
    rw [e₁] at h₂
    apply (eval_rename _ _ _).mpr
    rw [Matrix.comp_vecCons'']
    exact h M _ _ _ (fun j ↦ e j.succ.succ.succ) h₀ h₁ h₂
  apply (provableAtᵢ_bvar_iff _ _ _).mp h₃
  intro j
  cases j using Fin.cases <;> rfl

private lemma provableAtᵢ_termGraph (t : ClosedSemiterm ℒₒᵣ n) (v : Fin n → V) :
    ProvableAtᵢ P (termGraph t)ⁱ (t.valb v :> v) := by
  induction t with
  | bvar i =>
    have h : ProvableAtᵢ P (eqGraph ⇜ fun j ↦ #(![0, i.succ] j))ⁱ (v i :> v) :=
      (provableAtᵢ_bvar_iff _ _ (by simp [Fin.forall_fin_succ])).mpr (provableAtᵢ_eq H (v i))
    have e : termGraph (#i : ClosedSemiterm ℒₒᵣ n) = eqGraph ⇜ fun j ↦ #(![0, i.succ] j) := by
      rw [rel_subst]
      exact (Semiformula.Operator.eq_def _ _).trans <| congrArg _ <| funext fun j ↦ by
        cases j using Fin.cases <;> simp
    rw [e]
    exact h
  | fvar x => exact x.elim
  | func f ts ih =>
    cases f
    case zero =>
      have h : ProvableAtᵢ P
          ((“x. x = 0” : ArithmeticSemisentence 1) ⇜ fun j ↦ #(![0] j))ⁱ
          ((0 : V) :> v) :=
        (provableAtᵢ_bvar_iff _ _ (by simp)).mpr (provableAtᵢ_eq_zero H)
      rw [valb_zero]
      apply provableAtᵢ_of_peano_imp H (by simp) _ h
      intro M _ _ e he
      apply (eval_termGraph _ _).mpr
      rw [valb_zero]
      simpa using (eval_rename _ _ _).mp he
    case one =>
      have h : ProvableAtᵢ P
          ((“x. x = 1” : ArithmeticSemisentence 1) ⇜ fun j ↦ #(![0] j))ⁱ
          ((1 : V) :> v) :=
        (provableAtᵢ_bvar_iff _ _ (by simp)).mpr (provableAtᵢ_eq_one H)
      rw [valb_one]
      apply provableAtᵢ_of_peano_imp H (by simp) _ h
      intro M _ _ e he
      apply (eval_termGraph _ _).mpr
      rw [valb_one]
      simpa using (eval_rename _ _ _).mp he
    case add =>
      rw [valb_add]
      apply provableAtᵢ_comp₂ H ts (by simp) _ (fun i ↦ (ts i).valb v) v ih
        (provableAtᵢ_add H _ _)
      intro M _ _ x y z e hy hz h
      suffices x = (FirstOrder.Semiterm.func Language.ORing.Func.add ts).valb e by
        simpa [Function.comp_def, FirstOrder.Semiterm.val_bShift] using this
      rw [valb_add, ← hy, ← hz]
      simpa using h
    case mul =>
      rw [valb_mul]
      apply provableAtᵢ_comp₂ H ts (by simp) _ (fun i ↦ (ts i).valb v) v ih
        (provableAtᵢ_mul H _ _)
      intro M _ _ x y z e hy hz h
      suffices x = (FirstOrder.Semiterm.func Language.ORing.Func.mul ts).valb e by
        simpa [Function.comp_def, FirstOrder.Semiterm.val_bShift] using this
      rw [valb_mul, ← hy, ← hz]
      simpa using h

private lemma provableAtᵢ_atom {χ : ArithmeticSemisentence 2} (hχ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 χ)
    (t : Fin 2 → ClosedSemiterm ℒₒᵣ n) (v : Fin n → V)
    (h : ProvableAtᵢ P χⁱ ![(t 0).valb v, (t 1).valb v]) :
    ProvableAtᵢ P (χ ⇜ t)ⁱ v := by
  have h₁ : ProvableAtᵢ P (χ ⇜ fun i ↦ #(![1, 2] i))ⁱ
      ![0, (t 0).valb v, (t 1).valb v] :=
    (provableAtᵢ_bvar_iff _ _ (by simp [Fin.forall_fin_succ])).mpr h
  have h₂ : ProvableAtᵢ P ((χ ⇜ t) ⇜ fun j ↦ #j.succ)ⁱ (0 :> v) := by
    apply provableAtᵢ_comp₂ H (χ := χ ⇜ fun i ↦ #(![1, 2] i))
      (ψ := (χ ⇜ t) ⇜ fun j ↦ #j.succ) t ((hχ.rew _).rew _) 0
      (fun i ↦ (t i).valb v) v (fun i ↦ provableAtᵢ_termGraph H (t i) v) h₁
    intro M _ _ x y z e hy hz h
    rw [eval_rename] at h ⊢
    have e₁ : ![x, y, z] ∘ ![1, 2] = ![y, z] := by
      simp
    have e₂ : (fun i ↦ (t i).valb e) = ![y, z] := by
      ext i
      cases i using Fin.cases <;> simp [hy, hz]
    rw [e₁] at h
    simpa [Semiformula.eval_substs, Function.comp_def, e₂] using h
  exact (provableAtᵢ_bvar_iff (χ ⇜ t) Fin.succ (w := (0 : V) :> v) (v := v) fun _ ↦ rfl).mp h₂

private lemma provableAtᵢ_lt {a b : V} (h : a < b) :
    ProvableAtᵢ P ltGraphⁱ ![a, b] := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + (c + 1) := by
    obtain ⟨c, hc⟩ := exists_add_of_le (lt_iff_succ_le.mp h)
    exact ⟨c, by rw [hc, add_assoc, add_comm 1]⟩
  let w : Fin 4 → V := ![a + (c + 1), a, c + 1, c]
  have h₁ : ProvableAtᵢ P (addGraph ⇜ fun i ↦ #(![0, 1, 2] i))ⁱ w :=
    (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr (provableAtᵢ_add H a (c + 1))
  have h₂ : ProvableAtᵢ P (succGraph ⇜ fun i ↦ #(![2, 3] i))ⁱ w :=
    (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr (provableAtᵢ_succ H c)
  have h₃ : ProvableAtᵢ P (ltGraph ⇜ fun i ↦ #(![1, 0] i))ⁱ w := by
    apply provableAtᵢ_of_peano_imp H (by simp) _ (provableAtᵢ_and H h₁ h₂)
    intro M _ _ e
    suffices e 0 = e 1 + e 2 → e 2 = e 3 + 1 → e 1 < e 0 by simpa
    intro h₁ h₂
    rw [h₁, h₂]
    exact lt_add_of_pos_right _ (by simp)
  exact (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mp h₃

private lemma provableAtᵢ_ne {a b : V} (h : a ≠ b) :
    ProvableAtᵢ P neGraphⁱ ![a, b] := by
  rcases lt_or_gt_of_ne h with (h | h)
  · apply provableAtᵢ_of_peano_imp H (by simp) _ (provableAtᵢ_lt H h)
    intro M _ _ e
    suffices e 0 < e 1 → e 0 ≠ e 1 by simpa
    exact ne_of_lt
  · have h' : ProvableAtᵢ P (ltGraph ⇜ fun i ↦ #(![1, 0] i))ⁱ ![a, b] :=
      (provableAtᵢ_bvar_iff _ _ (by simp [Fin.forall_fin_succ])).mpr (provableAtᵢ_lt H h)
    apply provableAtᵢ_of_peano_imp H (by simp) _ h'
    intro M _ _ e
    suffices e 1 < e 0 → e 0 ≠ e 1 by simpa
    exact ne_of_gt

private lemma provableAtᵢ_nlt {a b : V} (h : ¬a < b)
    : ProvableAtᵢ P nltGraphⁱ ![a, b] := by
  rcases eq_or_lt_of_le (not_lt.mp h) with (rfl | h)
  · apply provableAtᵢ_of_peano_imp H (by simp) _ (provableAtᵢ_eq H b)
    intro M _ _ e
    suffices e 0 = e 1 → e 1 ≤ e 0 by simpa
    exact ge_of_eq
  · have h' : ProvableAtᵢ P (ltGraph ⇜ fun i ↦ #(![1, 0] i))ⁱ ![a, b] :=
      (provableAtᵢ_bvar_iff _ _ (by simp [Fin.forall_fin_succ])).mpr (provableAtᵢ_lt H h)
    apply provableAtᵢ_of_peano_imp H (by simp) _ h'
    intro M _ _ e
    suffices e 1 < e 0 → e 1 ≤ e 0 by simpa
    exact le_of_lt

/-! ## `𝚺ᴬ₁`-completeness -/

private lemma provableAtᵢ_ballGraph_succ {φ : ArithmeticSemisentence (n + 1)}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {c : V} {v : Fin n → V}
    (h₀ : ProvableAtᵢ P (ballGraph φ)ⁱ (c :> v))
    (hc : ProvableAtᵢ P φⁱ (c :> v)) :
    ProvableAtᵢ P (ballGraph φ)ⁱ ((c + 1) :> v) := by
  let w : Fin (n + 2) → V := (c + 1) :> c :> v
  have h₁ : ProvableAtᵢ P
      (ballGraph φ ⇜ fun j ↦ #((1 :> fun j ↦ j.succ.succ) j))ⁱ w := by
    apply (provableAtᵢ_bvar_iff _ _ _).mpr h₀
    intro j
    cases j using Fin.cases <;> rfl
  have h₂ : ProvableAtᵢ P (φ ⇜ fun j ↦ #((1 :> fun j ↦ j.succ.succ) j))ⁱ w := by
    apply (provableAtᵢ_bvar_iff _ _ _).mpr hc
    intro j
    cases j using Fin.cases <;> rfl
  have h₃ : ProvableAtᵢ P (succGraph ⇜ fun i ↦ #(![0, 1] i))ⁱ w :=
    (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr (provableAtᵢ_succ H c)
  have h₄ : ProvableAtᵢ P
      (ballGraph φ ⇜ fun j ↦ #((0 :> fun j ↦ j.succ.succ) j))ⁱ w := by
    apply provableAtᵢ_of_peano_imp H ((hierarchy_ballGraph hφ).rew _) _
      (provableAtᵢ_and H (provableAtᵢ_and H h₁ h₂) h₃)
    intro M _ _ e he
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq] at he
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := he
    replace h₁ := (eval_ballGraph _ _).mp <| (eval_rename _ _ _).mp h₁
    replace h₂ := (eval_rename _ _ _).mp h₂
    replace h₃ : e 0 = e 1 + 1 := by simpa using (eval_rename _ _ _).mp h₃
    apply (eval_rename _ _ _).mpr
    apply (eval_ballGraph _ _).mpr
    intro x hx
    have hx' : x < e 0 := hx
    rw [h₃] at hx'
    rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hx') with (hx | rfl)
    · exact h₁ x hx
    · rw [Matrix.comp_vecCons''] at h₂
      exact h₂
  apply (provableAtᵢ_bvar_iff _ _ _).mp h₄
  intro j
  cases j using Fin.cases <;> rfl

private lemma provableAtᵢ_ballGraph {φ : ArithmeticSemisentence (n + 1)}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {C : V} {v : Fin n → V}
    (h : ∀ c < C, ProvableAtᵢ P φⁱ (c :> v)) :
    ProvableAtᵢ P (ballGraph φ)ⁱ (C :> v) := by
  suffices ∀ c, c ≤ C → ProvableAtᵢ P (ballGraph φ)ⁱ (c :> v) from this C le_rfl
  intro c
  induction c using ISigma1.sigma1_succ_induction
  · have hB : 𝚺ᴬ₁-Predicate fun c : V ↦ ProvableAtᵢ P (ballGraph φ)ⁱ (c :> v) :=
      definable_provableAtᵢ H (u := fun c ↦ c :> v) _ <| definable_numeral_cons
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.const (numVec v))
    apply Bounding.HierarchySymbol.Definable.imp
    · definability
    · exact hB
  case zero =>
    intro _
    have h₁ : ProvableAtᵢ P
        ((“x. x = 0” : ArithmeticSemisentence 1) ⇜ fun j ↦ #(![0] j))ⁱ
        ((0 : V) :> v) :=
      (provableAtᵢ_bvar_iff _ _ (by simp)).mpr (provableAtᵢ_eq_zero H)
    apply provableAtᵢ_of_peano_imp H (hierarchy_ballGraph hφ) _ h₁
    intro M _ _ e he
    have h₀ : e 0 = 0 := by simpa using (eval_rename _ _ _).mp he
    apply (eval_ballGraph _ _).mpr
    intro x hx
    simp [h₀] at hx
  case succ c ih =>
    intro hc
    have hlt : c < C := lt_of_lt_of_le (by simp) hc
    exact provableAtᵢ_ballGraph_succ H hφ (ih hlt.le) (h c hlt)

private lemma provableAtᵢ_ball {φ : ArithmeticSemisentence (n + 1)}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (t : ClosedSemiterm ℒₒᵣ n) {v : Fin n → V}
    (h : ∀ c < t.valb v, ProvableAtᵢ P φⁱ (c :> v)) :
    ProvableAtᵢ P (∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ))ⁱ v := by
  have hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ)) :=
    .ball (R := Semiformula.Operator.LT.lt) (Set.mem_singleton _)
      (Rew.positive_iff.mpr ⟨t, rfl⟩) hφ
  have h₁ : ProvableAtᵢ P ((∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ)) ⇜ fun j ↦ #j.succ)ⁱ
      (t.valb v :> v) := by
    apply provableAtᵢ_of_peano_imp H (ψ := (∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ)) ⇜ fun j ↦ #j.succ)
      (hψ.rew _) _
      (provableAtᵢ_and H (provableAtᵢ_termGraph H t v) (provableAtᵢ_ballGraph H hφ h))
    intro M _ _ e he
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq] at he
    obtain ⟨h₀, h₁⟩ := he
    replace h₀ := (eval_termGraph _ _).mp h₀
    replace h₁ := (eval_ballGraph _ _).mp h₁
    rw [h₀] at h₁
    apply (eval_rename _ _ _).mpr
    exact (eval_ball _ _ _).mpr h₁
  exact (provableAtᵢ_bvar_iff (∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ)) Fin.succ
    (w := t.valb v :> v) (v := v) fun _ ↦ rfl).mp h₁

private lemma provableAtᵢ_rel {a : ℕ} (r : (ℒₒᵣ).Rel a) (t : Fin a → ClosedSemiterm ℒₒᵣ n)
    (v : Fin n → V) (h : V ⊧/v (.rel r t)) :
    ProvableAtᵢ P (FirstOrder.Semiformula.rel r t)ⁱ v := by
  cases r
  case eq =>
    rw [← rel_subst]
    apply provableAtᵢ_atom H (by simp)
    have e : (t 0).valb v = (t 1).valb v := by simpa using h
    rw [e]
    exact provableAtᵢ_eq H _
  case lt =>
    rw [← rel_subst]
    apply provableAtᵢ_atom H (by simp)
    exact provableAtᵢ_lt H (by simpa using h)

private lemma provableAtᵢ_nrel {a : ℕ} (r : (ℒₒᵣ).Rel a) (t : Fin a → ClosedSemiterm ℒₒᵣ n)
    (v : Fin n → V) (h : V ⊧/v (.nrel r t)) :
    ProvableAtᵢ P (FirstOrder.Semiformula.nrel r t)ⁱ v := by
  cases r
  case eq =>
    rw [← nrel_subst]
    apply provableAtᵢ_atom H (by simp)
    exact provableAtᵢ_ne H (by simpa using h)
  case lt =>
    rw [← nrel_subst]
    apply provableAtᵢ_atom H (by simp)
    exact provableAtᵢ_nlt H (by simpa using h)

lemma ProvableAtᵢ.of_models_sigma1 {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (v : Fin n → V) (h : V ⊧/v φ)
    : ProvableAtᵢ P φⁱ v := by
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum => exact provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
  | falsum => simp at h
  | rel _ _ r t => exact provableAtᵢ_rel H r t v h
  | nrel _ _ r t => exact provableAtᵢ_nrel H r t v h
  | and _ φ ψ _ _ ihφ ihψ =>
    obtain ⟨h₁, h₂⟩ : V ⊧/v φ ∧ V ⊧/v ψ := by simpa using h
    exact provableAtᵢ_and H (ihφ v h₁) (ihψ v h₂)
  | or _ φ ψ hφ hψ ihφ ihψ =>
    rcases (by simpa using h : V ⊧/v φ ∨ V ⊧/v ψ) with h | h
    · apply provableAtᵢ_of_peano_imp H (hφ.or hψ) _ (ihφ v h)
      intro M _ _ e he
      exact Or.inl he
    · apply provableAtᵢ_of_peano_imp H (hφ.or hψ) _ (ihψ v h)
      intro M _ _ e he
      exact Or.inr he
  | ball R hR _ t φ hφ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    have e : (∀¹[Semiformula.Operator.LT.lt.operator ![#0, Rew.bShift t]] φ) =
        ∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ) := rfl
    rw [e] at h ⊢
    apply provableAtᵢ_ball H hφ
    intro c hc
    apply ih
    have h' : ∀ x < t.valb v, V ⊧/(x :> v) φ := (eval_ball t φ v).mp h
    exact h' c hc
  | exs _ φ hφ ih =>
    obtain ⟨a, ha⟩ : ∃ a, V ⊧/(a :> v) φ := by simpa using h
    apply (provableAtᵢ_bvar_iff (∃¹ φ) Fin.succ (w := a :> v) fun _ ↦ rfl).mp
    apply provableAtᵢ_of_peano_imp H (by simpa using hφ) _ (ih _ ha)
    intro M _ _ e he
    apply (eval_rename _ _ _).mpr
    have h : ∃ a, M ⊧/(a :> e ∘ Fin.succ) φ :=
      ⟨e 0, by rwa [show (e 0 :> e ∘ Fin.succ) = e from Matrix.cons_head_tail e]⟩
    simpa using h
  | operator R hR _ t =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    rw [Semiformula.Operator.lt_def] at h ⊢
    exact provableAtᵢ_rel H _ _ v h

/-! ## Substitution of terms -/

private lemma provableAtᵢ_conj {j : ℕ} {χ : Fin j → Semisentenceᵢ ℒₒᵣ m} {w : Fin m → V}
    (h : ∀ i, ProvableAtᵢ P (χ i) w) :
    ProvableAtᵢ P (Matrix.conj χ) w := by
  induction j with
  | zero =>
    simpa using ProvableAtᵢ.of_models_sigma1 H (φ := ⊤) (by simp) w (by simp)
  | succ j ih => exact H.and (h 0) (ih (χ := Matrix.vecTail χ) fun i ↦ h i.succ)

lemma ProvableAtᵢ.subst_iff (ψ : Semisentenceᵢ ℒₒᵣ n)
    (s : Fin n → ClosedSemiterm ℒₒᵣ m) (w : Fin m → V) :
    ProvableAtᵢ P (ψ ⇜ s) w ↔ ProvableAtᵢ P ψ fun i ↦ (s i).valb w := by
  let x : Fin n → V := fun i ↦ (s i).valb w
  let u : Fin (n + m) → V := Fin.addCases x w
  let f (i : Fin n) : Fin (m + 1) → Fin (n + m) := Fin.castAdd m i :> Fin.natAdd n
  let t (i : Fin n) : ClosedSemiterm ℒₒᵣ (n + m) := Rew.subst (fun j ↦ #(Fin.natAdd n j)) (s i)
  have hE (i : Fin n) : (termGraph (s i) ⇜ fun j ↦ #(f i j))ⁱ =
      ᵢ“#(Fin.castAdd m i) = !!(t i)” := by
    have e : (Rew.subst fun j ↦ (#(f i j) : ClosedSemiterm ℒₒᵣ (n + m))).comp Rew.bShift =
        Rew.subst fun j ↦ #(Fin.natAdd n j) := by
      ext z
      · simp [Rew.comp_app, f]
      · exact z.elim
    simp [termGraph, t, f, ← Rew.comp_app, e, Semiformula.Operator.eq_def,
      Matrix.fun_eq_vec_two]
  have hC : ProvableAtᵢ P
      (Matrix.conj fun i ↦ (ᵢ“#(Fin.castAdd m i) = !!(t i)” : Semisentenceᵢ ℒₒᵣ (n + m))) u := by
    apply provableAtᵢ_conj H
    intro i
    rw [← hE]
    apply (provableAtᵢ_bvar_iff (P := P) (termGraph (s i)) (f i) ?_).mpr
      (provableAtᵢ_termGraph H (s i) w)
    intro j
    cases j using Fin.cases <;> simp [f, u, x]
  have hEQ : 𝗘𝗤ᵢ ℒₒᵣ ⊆ 𝗛𝗔 := fun σ h ↦ .inl (.equal σ h)
  have hR : 𝗛𝗔 ⊢ ∀¹* ((Matrix.conj fun i ↦
        (ᵢ“#(Fin.castAdd m i) = !!(t i)” : Semisentenceᵢ ℒₒᵣ (n + m))) 🡒
      (ψ ⇜ (fun i ↦ #(Fin.castAdd m i)) 🡘 ψ ⇜ t)) :=
    Theoryᵢ.provable_allClosure_eq_imp_subst_iff hEQ ψ _ t
  have h := ProvableAtᵢ.mp H.mp (.of_allClosure H.specialize (H.of_provable hR) u) hC
  have e₁ : ProvableAtᵢ P (ψ ⇜ fun i ↦ #(Fin.castAdd m i)) u ↔
      ProvableAtᵢ P ψ x :=
    provableAtᵢ_rename_iff ψ _ (by simp [u])
  have e₂ : ProvableAtᵢ P (ψ ⇜ t) u ↔ ProvableAtᵢ P (ψ ⇜ s) w := by
    have e : ψ ⇜ t = (ψ ⇜ s) ⇜ fun j ↦ #(Fin.natAdd n j) := by
      simp only [Rewriting.subst, ← TransitiveRewriting.comp_app]
      congr 2
      ext z
      · simp [Rew.comp_app, t]
      · exact z.elim
    rw [e]
    exact provableAtᵢ_rename_iff _ _ (by simp [u])
  exact ⟨fun hs ↦ e₁.mp <| (H.of_and_right h).mp H.mp <| e₂.mpr hs,
    fun hψ ↦ e₂.mp <| (H.of_and_left h).mp H.mp <| e₁.mpr hψ⟩

end

/-! ## Feferman provability -/

section

variable (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))

include H

lemma FefermanProvableᵢ.isHeytingTheoryᵢ : IsHeytingTheoryᵢ (V := V) (FefermanProvableᵢ τ.val) :=
  ⟨fefermanProvableᵢ_definable, fun h ↦ h.isFormulaᵢ, .mp, .specialize, H _⟩

lemma FefermanProvableAtᵢ.of_models_sigma1 {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (v : Fin n → V) (h : V ⊧/v φ) :
    FefermanProvableAtᵢ τ.val φⁱ v :=
  ProvableAtᵢ.of_models_sigma1 (FefermanProvableᵢ.isHeytingTheoryᵢ H) hφ v h

/-- Substitution lemma: provability of `ψ ⇜ s` at numerals is provability of `ψ` at the numerals
of the values of `s`. -/
lemma FefermanProvableAtᵢ.subst_iff (ψ : Semisentenceᵢ ℒₒᵣ n)
    (s : Fin n → ClosedSemiterm ℒₒᵣ m) (w : Fin m → V) :
    FefermanProvableAtᵢ τ.val (ψ ⇜ s) w ↔ FefermanProvableAtᵢ τ.val ψ fun i ↦ (s i).valb w :=
  ProvableAtᵢ.subst_iff (FefermanProvableᵢ.isHeytingTheoryᵢ H) ψ s w

lemma FefermanProvableᵢ.of_models_sigma1 {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) (h : V↓[ℒₒᵣ] ⊧ σ) :
    FefermanProvableᵢ τ.val (⌜σⁱ⌝ : V) := by
  exact FefermanProvableAtᵢ.zero_iff.mp <|
    FefermanProvableAtᵢ.of_models_sigma1 H hσ (![] : Fin 0 → V) (by simpa using h)

end

/-! ## Theories with a `𝚺ᴬ₁`-presentation -/

open Theoryᵢ

variable {T : ArithmeticTheoryᵢ} [𝗛𝗔 ⪯ T] {σ : ArithmeticSentence}

lemma provable_imp_fefermanProvabilityPredᵢ [T.Presentation 𝚺 1]
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗜𝚺₁ ⊢ σ 🡒 fefermanProvabilityPredᵢ (Presentation.formula T).val σⁱ :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    have H : ∀ ρ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ ρ →
        FefermanProvableᵢ (Presentation.formula T).val (⌜ρ⌝ : V) :=
      fun _ h ↦ .of_presentation (WeakerThan.pbl h)
    simpa using FefermanProvableᵢ.of_models_sigma1 H hσ

/-- Formalized `𝚺ᴬ₁`-completeness in `𝗛𝗔`. The class is that of `Hierarchy`, which contains the
formulas with bounded quantifiers. -/
theorem provable_imp_fefermanProvability (τ : T.Presentation 𝚺 1)
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) : 𝗛𝗔 ⊢ σⁱ 🡒 fefermanProvability τ σⁱ := by
  have h : 𝗣𝗔 ⊢ σ 🡒 fefermanProvabilityPredᵢ (Presentation.formula T).val σⁱ :=
    WeakerThan.pbl (𝓢 := 𝗜𝚺₁) <| provable_imp_fefermanProvabilityPredᵢ hσ
  rw [fefermanProvability_apply]
  exact provable_imp_of_peano (k := 0) (hierarchy_fefermanProvabilityPredᵢ T σⁱ) h

instance (τ : T.Presentation 𝚺 1) : (fefermanProvability τ).HBL3 where
  D3 {σ} := by
    have h := provable_imp_fefermanProvability τ (hierarchy_fefermanProvabilityPredᵢ T σ)
    rwa [← fefermanProvability_apply τ] at h

instance (τ : T.Presentation 𝚺 1) : (fefermanProvability τ).HBL where

end FFL.FirstOrder.Arithmetic.Bootstrapping
