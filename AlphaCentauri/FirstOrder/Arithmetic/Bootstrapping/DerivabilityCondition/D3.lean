module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D2

/-!
# Formalized `𝚺ᴬ₁`-completeness and the derivability condition D3 of Feferman provability

A model of `𝗜𝚺₁` in which every theorem of `𝗛𝗔` is provable from the sentences satisfying a
`𝚺ᴬ₁`-formula proves each of its true `𝚺ᴬ₁`-sentences.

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

private lemma termSubstVec_matrixToVec (w : V) (u : Fin k → V) (hu : ∀ i, IsUTerm ℒₒᵣ (u i)) :
    termSubstVec ℒₒᵣ (k : V) w (matrixToVec u) = matrixToVec fun i ↦ termSubst ℒₒᵣ w (u i) := by
  have hvec : ∀ {k : ℕ} (u : Fin k → V), (∀ i, IsUTerm ℒₒᵣ (u i)) →
      IsUTermVec ℒₒᵣ (k : V) (matrixToVec u) := by
    intro k u hu
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Matrix.cons_head_tail u, Nat.cast_add, Nat.cast_one]
      exact (ih _ fun i ↦ hu i.succ).adjoin (hu 0)
  induction k with
  | zero => simp
  | succ k ih =>
    have h := termSubstVec_cons (w := w) (hu 0) (hvec _ fun i ↦ hu i.succ)
    simpa [Matrix.vecHead, Matrix.vecTail, Function.comp_def, ih _ fun i ↦ hu i.succ] using h

private lemma termSubstVec_numVec {l m w : V} (hw : IsSemitermVec ℒₒᵣ l m w) (v : Fin k → V) :
    termSubstVec ℒₒᵣ (k : V) w (numVec v) = numVec v := by
  rw [numVec, termSubstVec_matrixToVec _ _ fun i ↦ numeral_uterm _]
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

private def ProvableAtᵢ (τ : 𝚺ᴬ₁.Semisentence 1) (ψ : Semisentenceᵢ ℒₒᵣ k) (v : Fin k → V) :
    Prop :=
  FefermanProvableᵢ τ.val (substᵢ ℒₒᵣ (numVec v) ⌜ψ⌝)

private instance fefermanProvableᵢ_definable :
    𝚺ᴬ₁-Predicate (FefermanProvableᵢ τ.val : V → Prop) := by
  have h : 𝚺ᴬ₁-Predicate fun p : V ↦ V ⊧/![p] (fefermanProvableᵢ τ.val) :=
    Bounding.HierarchySymbol.Defined.to_definable
      (φ := (Bounding.HierarchySymbol.Semiformula.mkSigma _
        (hierarchy_fefermanProvableᵢ τ.sigma_prop) : 𝚺ᴬ₁.Semisentence 1)) <|
      .mk fun v ↦ by simp [← Matrix.fun_eq_vec_one]
  exact h.of_iff (by simp)

private lemma provableAtᵢ_subst (ψ : Semisentenceᵢ ℒₒᵣ k) (s : Fin k → ClosedSemiterm ℒₒᵣ m)
    {w : Fin m → V} {v : Fin k → V}
    (h : ∀ i, termSubst ℒₒᵣ (numVec w) ⌜s i⌝ = numeral (v i)) :
    ProvableAtᵢ τ (ψ ⇜ s) w ↔ ProvableAtᵢ τ ψ v := by
  have h₁ : (⌜ψ ⇜ s⌝ : V) = substᵢ ℒₒᵣ (matrixToVec fun i ↦ (⌜s i⌝ : V)) ⌜ψ⌝ := by
    have e : (Rewriting.emb (ψ ⇜ s) : Semipropositionᵢ ℒₒᵣ m) =
        (Rewriting.emb ψ : Semipropositionᵢ ℒₒᵣ k) ⇜ fun i ↦ Rew.emb (s i) := by
      simp only [← TransitiveRewriting.comp_app]
      congr 2
      ext x
      · simp [Rew.comp_app]
      · exact x.elim
    rw [Sentenceᵢ.quote_def, Sentenceᵢ.quote_def, e, Semiformulaᵢ.quote_subst]
    rfl
  have h₂ : IsSemitermVec ℒₒᵣ (k : V) (m : V) (matrixToVec fun i ↦ (⌜s i⌝ : V)) :=
    SemitermVec.isSemitermVec fun i ↦ (⌜s i⌝ : Bootstrapping.Semiterm V ℒₒᵣ m)
  have h₃ : termSubstVec ℒₒᵣ (k : V) (numVec w) (matrixToVec fun i ↦ (⌜s i⌝ : V)) = numVec v := by
    rw [termSubstVec_matrixToVec _ _ fun i ↦ FirstOrder.Semiterm.empty_quote_isUTerm _]
    simp only [h]
    rfl
  rw [ProvableAtᵢ, ProvableAtᵢ, h₁,
    substᵢ_substᵢ (Sentenceᵢ.quote_isSemiformulaᵢ ψ) (isSemitermVec_numVec w 0) h₂, h₃]

private lemma provableAtᵢ_imp {ψ χ : Semisentenceᵢ ℒₒᵣ k} {v : Fin k → V}
    (h₁ : ProvableAtᵢ τ (ψ 🡒 χ) v) (h₂ : ProvableAtᵢ τ ψ v) : ProvableAtᵢ τ χ v := by
  rw [ProvableAtᵢ, Sentenceᵢ.quote_imp,
    substᵢ_imp (Sentenceᵢ.quote_isUFormulaᵢ ψ) (Sentenceᵢ.quote_isUFormulaᵢ χ)] at h₁
  exact h₁.mp h₂

private lemma provableAtᵢ_and {φ ψ : ArithmeticSemisentence k} {v : Fin k → V}
    (h₁ : ProvableAtᵢ τ φⁱ v) (h₂ : ProvableAtᵢ τ ψⁱ v) : ProvableAtᵢ τ (φ ⋏ ψ)ⁱ v := by
  rw [ProvableAtᵢ, Semiformula.toIntuitionistic_and, Sentenceᵢ.quote_and,
    substᵢ_and (Sentenceᵢ.quote_isUFormulaᵢ _) (Sentenceᵢ.quote_isUFormulaᵢ _)]
  exact h₁.and h₂

private lemma substs1ᵢ_numeral_substᵢ_qVec (ψ : Semisentenceᵢ ℒₒᵣ (k + 1)) (a : V)
    (v : Fin k → V) :
    substs1ᵢ ℒₒᵣ (numeral a) (substᵢ ℒₒᵣ (qVec ℒₒᵣ (numVec v)) ⌜ψ⌝) =
      substᵢ ℒₒᵣ (numVec (a :> v)) ⌜ψ⌝ := by
  have hq : IsSemitermVec ℒₒᵣ ((k + 1 : ℕ) : V) 1 (qVec ℒₒᵣ (numVec v)) := by
    simpa using (isSemitermVec_numVec v 0).qVec
  have ha : IsSemitermVec ℒₒᵣ (1 : V) 0 ?[numeral a] := by simp
  have h : termSubstVec ℒₒᵣ ((k + 1 : ℕ) : V) ?[numeral a] (qVec ℒₒᵣ (numVec v)) =
      numVec (a :> v) := by
    rw [qVec_numVec, Nat.cast_add, Nat.cast_one,
      termSubstVec_cons (by simp) (isSemitermVec_numVec v 0).isUTerm,
      termSubstVec_numVec ha, numVec_cons]
    simp
  rw [substs1ᵢ, substᵢ_substᵢ (Sentenceᵢ.quote_isSemiformulaᵢ ψ) ha hq, h]

private lemma provableAtᵢ_of_all {ψ : Semisentenceᵢ ℒₒᵣ (k + 1)} {v : Fin k → V}
    (h : ProvableAtᵢ τ (∀¹ ψ) v) (a : V) : ProvableAtᵢ τ ψ (a :> v) := by
  rw [ProvableAtᵢ, Sentenceᵢ.quote_all, substᵢ_all (Sentenceᵢ.quote_isUFormulaᵢ ψ)] at h
  rw [ProvableAtᵢ, ← substs1ᵢ_numeral_substᵢ_qVec]
  exact h.specialize (by simp)

private lemma provableAtᵢ_exs {ψ : Semisentenceᵢ ℒₒᵣ (k + 1)} {v : Fin k → V} (a : V)
    (h : ProvableAtᵢ τ ψ (a :> v)) : ProvableAtᵢ τ (∃¹ ψ) v := by
  rw [ProvableAtᵢ, ← substs1ᵢ_numeral_substᵢ_qVec] at h
  rw [ProvableAtᵢ, Sentenceᵢ.quote_exs, substᵢ_exs (Sentenceᵢ.quote_isUFormulaᵢ ψ)]
  have hψ : IsSemiformulaᵢ ℒₒᵣ 1 (substᵢ ℒₒᵣ (qVec ℒₒᵣ (numVec v)) (⌜ψ⌝ : V)) := by
    apply IsSemiformulaᵢ.subst (n := ((k + 1 : ℕ) : V)) (Sentenceᵢ.quote_isSemiformulaᵢ ψ)
    simpa using (isSemitermVec_numVec v 0).qVec
  exact .exs hψ (by simp) h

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

private abbrev ballGraph (φ : ArithmeticSemisentence (n + 1)) : ArithmeticSemisentence (n + 1) :=
  ∀¹ (“#0 < #1” 🡒 φ ⇜ (#0 :> fun j ↦ #j.succ.succ))

private lemma hierarchy_ballGraph {φ : ArithmeticSemisentence (n + 1)}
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

private lemma eval_ballGraph {M : Type*} [ORingStructure M] (φ : ArithmeticSemisentence (n + 1))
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

variable (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))

include H

private lemma provableAtᵢ_of_provable_allClosure {ψ : Semisentenceᵢ ℒₒᵣ k} (h : 𝗛𝗔 ⊢ ∀¹* ψ)
    (v : Fin k → V) : ProvableAtᵢ τ ψ v := by
  induction k with
  | zero =>
    have e : substᵢ ℒₒᵣ (numVec v) (⌜ψ⌝ : V) = ⌜ψ⌝ :=
      substᵢ_eq_self (n := 0) (by simp)
        (by simpa using isSemitermVec_numVec v 0) (by simp)
    rw [ProvableAtᵢ, e]
    exact H _ (by simpa using h)
  | succ k ih =>
    rw [← Matrix.cons_head_tail v]
    apply provableAtᵢ_of_all
    exact ih (by simpa [allClosure_succ] using h) _

private lemma provableAtᵢ_of_peano {ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : Fin k → M), M ⊧/e ψ)
    (v : Fin k → V) : ProvableAtᵢ τ ψⁱ v := by
  apply provableAtᵢ_of_provable_allClosure H
  apply provable_of_peano_pi2 hψ
  exact complete 𝗣𝗔 _ fun (M : Type) _ _ ↦ by simpa [models_iff] using h M

private lemma provableAtᵢ_of_peano_imp {φ ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : Fin k → M), M ⊧/e φ → M ⊧/e ψ)
    {v : Fin k → V} (hφ : ProvableAtᵢ τ φⁱ v) : ProvableAtᵢ τ ψⁱ v := by
  have hHA : 𝗛𝗔 ⊢ ∀¹* (φⁱ 🡒 ψⁱ) :=
    provable_imp_of_peano hψ <|
      complete 𝗣𝗔 _ fun (M : Type) _ _ ↦ by simpa [models_iff] using h M
  exact provableAtᵢ_imp (provableAtᵢ_of_provable_allClosure H hHA v) hφ

omit H in
private lemma provableAtᵢ_bvar_iff (ψ : ArithmeticSemisentence k) (f : Fin k → Fin m)
    {w : Fin m → V} {v : Fin k → V} (h : ∀ i, w (f i) = v i) :
    ProvableAtᵢ τ (ψ ⇜ fun i ↦ #(f i))ⁱ w ↔ ProvableAtᵢ τ ψⁱ v := by
  rw [Semiformula.toIntuitionistic_rew]
  apply provableAtᵢ_subst
  intro i
  have e : (⌜(#(f i) : ClosedSemiterm ℒₒᵣ m)⌝ : V) = ^#((f i : ℕ) : V) := rfl
  rw [e, termSubst_bvar, numVec, matrixToVec_nth, h]

/-! ## Graphs of the operations at numerals -/

private abbrev addGraph : ArithmeticSemisentence 3 := “z x y. z = x + y”

private abbrev mulGraph : ArithmeticSemisentence 3 := “z x y. z = x * y”

private abbrev succGraph : ArithmeticSemisentence 2 := “y x. y = x + 1”

private abbrev eqGraph : ArithmeticSemisentence 2 := .rel Language.ORing.Rel.eq ![#0, #1]

private abbrev ltGraph : ArithmeticSemisentence 2 := .rel Language.ORing.Rel.lt ![#0, #1]

private abbrev neGraph : ArithmeticSemisentence 2 := .nrel Language.ORing.Rel.eq ![#0, #1]

private abbrev nltGraph : ArithmeticSemisentence 2 := .nrel Language.ORing.Rel.lt ![#0, #1]

private lemma provableAtᵢ_eq (a : V) : ProvableAtᵢ τ eqGraphⁱ ![a, a] := by
  have h : ProvableAtᵢ τ (eqGraph ⇜ fun i ↦ #(![0, 0] i))ⁱ ![a] :=
    provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
  exact (provableAtᵢ_bvar_iff _ _ (by simp [Fin.forall_fin_succ])).mp h

private lemma provableAtᵢ_eq_zero : ProvableAtᵢ τ (“x. x = 0” : ArithmeticSemisentence 1)ⁱ
    ![(0 : V)] := by
  have h : ProvableAtᵢ τ ((“x. x = 0” : ArithmeticSemisentence 1) ⇜ ![‘0’])ⁱ (![] : Fin 0 → V) :=
    provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
  rw [Semiformula.toIntuitionistic_rew] at h
  apply (provableAtᵢ_subst _ _ _).mp h
  intro i
  obtain rfl := Fin.fin_one_eq_zero i
  exact (termSubst_quote_natCast _ _).trans (by simp)

private lemma provableAtᵢ_eq_one : ProvableAtᵢ τ (“x. x = 1” : ArithmeticSemisentence 1)ⁱ
    ![(1 : V)] := by
  have h : ProvableAtᵢ τ ((“x. x = 1” : ArithmeticSemisentence 1) ⇜ ![‘1’])ⁱ (![] : Fin 0 → V) :=
    provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
  rw [Semiformula.toIntuitionistic_rew] at h
  apply (provableAtᵢ_subst _ _ _).mp h
  intro i
  obtain rfl := Fin.fin_one_eq_zero i
  exact (termSubst_quote_natCast _ _).trans (by simp)

private lemma provableAtᵢ_succ (a : V) : ProvableAtᵢ τ succGraphⁱ ![a + 1, a] := by
  rcases eq_zero_or_pos a with (rfl | ha)
  · have h : ProvableAtᵢ τ (succGraph ⇜ ![‘1’, ‘0’])ⁱ (![] : Fin 0 → V) :=
      provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
    rw [Semiformula.toIntuitionistic_rew] at h
    apply (provableAtᵢ_subst _ _ _).mp h
    intro i
    cases i using Fin.cases with
    | zero => exact (termSubst_quote_natCast _ 1).trans (by simp)
    | succ i =>
      obtain rfl := Fin.fin_one_eq_zero i
      exact (termSubst_quote_natCast _ 0).trans (by simp)
  · have h : ProvableAtᵢ τ (succGraph ⇜ ![‘#0 + 1’, #0])ⁱ ![a] :=
      provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
    rw [Semiformula.toIntuitionistic_rew] at h
    apply (provableAtᵢ_subst _ _ _).mp h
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

omit H in
private lemma definable_provableAtᵢ (ψ : Semisentenceᵢ ℒₒᵣ k) {u : V → Fin k → V}
    (hu : 𝚺ᴬ₁-Function₁ fun b ↦ numVec (u b)) :
    𝚺ᴬ₁-Predicate fun b : V ↦ ProvableAtᵢ τ ψ (u b) := by
  unfold ProvableAtᵢ
  generalize (⌜ψ⌝ : V) = c
  have h : 𝚺ᴬ₁-Function₁ fun b : V ↦ substᵢ ℒₒᵣ (numVec (u b)) c :=
    Bounding.HierarchySymbol.DefinableFunction₂.comp (F := substᵢ ℒₒᵣ) hu
      (Bounding.HierarchySymbol.DefinableFunction.const _)
  exact Bounding.HierarchySymbol.Definable.comp₁ h

omit H in
private lemma definable_provableAtᵢ_graph (ψ : ArithmeticSemisentence 3) {f : V → V}
    (hf : 𝚺ᴬ₁-Function₁ f) (a : V) :
    𝚺ᴬ₁-Predicate fun b : V ↦ ProvableAtᵢ τ ψⁱ ![f b, a, b] := by
  apply definable_provableAtᵢ
  exact definable_numeral_cons hf <|
    definable_numeral_cons (Bounding.HierarchySymbol.DefinableFunction.const _) <|
    definable_numeral_cons (Bounding.HierarchySymbol.DefinableFunction.var _)
      (Bounding.HierarchySymbol.DefinableFunction.const _)

private lemma provableAtᵢ_add (a b : V) : ProvableAtᵢ τ addGraphⁱ ![a + b, a, b] := by
  induction b using ISigma1.sigma1_succ_induction
  · exact definable_provableAtᵢ_graph _ (by definability : 𝚺ᴬ₁-Function₁ fun b : V ↦ a + b) _
  case zero =>
    have h : ProvableAtᵢ τ (addGraph ⇜ ![#0, #0, ‘0’])ⁱ ![a] :=
      provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
    rw [Semiformula.toIntuitionistic_rew] at h
    rw [add_zero]
    apply (provableAtᵢ_subst _ _ _).mp h
    intro i
    match i with
    | 0 | 1 => simp [numVec]
    | 2 => exact (termSubst_quote_natCast _ 0).trans (by simp)
  case succ b ih =>
    let w : Fin 5 → V := ![a + b + 1, a + b, a, b + 1, b]
    have h₁ : ProvableAtᵢ τ (addGraph ⇜ fun i ↦ #(![1, 2, 4] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr ih
    have h₂ : ProvableAtᵢ τ (succGraph ⇜ fun i ↦ #(![3, 4] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr (provableAtᵢ_succ H b)
    have h₃ : ProvableAtᵢ τ (succGraph ⇜ fun i ↦ #(![0, 1] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr
        (provableAtᵢ_succ H (a + b))
    have h₄ : ProvableAtᵢ τ (addGraph ⇜ fun i ↦ #(![0, 2, 3] i))ⁱ w := by
      apply provableAtᵢ_of_peano_imp H (by simp) _
        (provableAtᵢ_and (provableAtᵢ_and h₁ h₂) h₃)
      intro M _ _ e
      simp
      grind
    rw [← add_assoc]
    exact (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mp h₄

private lemma provableAtᵢ_mul (a b : V) : ProvableAtᵢ τ mulGraphⁱ ![a * b, a, b] := by
  induction b using ISigma1.sigma1_succ_induction
  · exact definable_provableAtᵢ_graph _ (by definability : 𝚺ᴬ₁-Function₁ fun b : V ↦ a * b) _
  case zero =>
    have h : ProvableAtᵢ τ (mulGraph ⇜ ![‘0’, #0, ‘0’])ⁱ ![a] :=
      provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
    rw [Semiformula.toIntuitionistic_rew] at h
    rw [mul_zero]
    apply (provableAtᵢ_subst _ _ _).mp h
    intro i
    match i with
    | 0 | 2 => exact (termSubst_quote_natCast _ 0).trans (by simp)
    | 1 => simp [numVec]
  case succ b ih =>
    let w : Fin 5 → V := ![a * b + a, a * b, a, b + 1, b]
    have h₁ : ProvableAtᵢ τ (mulGraph ⇜ fun i ↦ #(![1, 2, 4] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr ih
    have h₂ : ProvableAtᵢ τ (succGraph ⇜ fun i ↦ #(![3, 4] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr (provableAtᵢ_succ H b)
    have h₃ : ProvableAtᵢ τ (addGraph ⇜ fun i ↦ #(![0, 1, 2] i))ⁱ w :=
      (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr
        (provableAtᵢ_add H (a * b) a)
    have h₄ : ProvableAtᵢ τ (mulGraph ⇜ fun i ↦ #(![0, 2, 3] i))ⁱ w := by
      apply provableAtᵢ_of_peano_imp H (by simp) _
        (provableAtᵢ_and (provableAtᵢ_and h₁ h₂) h₃)
      intro M _ _ e
      simp
      grind
    rw [mul_add, mul_one]
    exact (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mp h₄

/-! ## Terms and atoms -/

private lemma provableAtᵢ_comp₂ {χ : ArithmeticSemisentence 3} {ψ : ArithmeticSemisentence (n + 1)}
    (t : Fin 2 → ClosedSemiterm ℒₒᵣ n) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (a : V) (c : Fin 2 → V)
    (v : Fin n → V) (ht : ∀ i, ProvableAtᵢ τ (termGraph (t i))ⁱ (c i :> v))
    (hχ : ProvableAtᵢ τ χⁱ ![a, c 0, c 1])
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y z : M) (e : Fin n → M),
      y = (t 0).valb e → z = (t 1).valb e → M ⊧/![x, y, z] χ → M ⊧/(x :> e) ψ) :
    ProvableAtᵢ τ ψⁱ (a :> v) := by
  let w : Fin (n + 3) → V := a :> c 0 :> c 1 :> v
  have h₁ : ∀ i : Fin 2, ProvableAtᵢ τ
      (termGraph (t i) ⇜ fun j ↦ #((i.succ.castLE (by omega) :> fun j ↦ j.succ.succ.succ) j))ⁱ
      w := by
    intro i
    apply (provableAtᵢ_bvar_iff _ _ _).mpr (ht i)
    intro j
    cases j using Fin.cases
    · exact Fin.forall_fin_two (p := fun i : Fin 2 ↦ w (i.succ.castLE (by omega)) = c i) |>.mpr
        ⟨rfl, rfl⟩ i
    · rfl
  have h₂ : ProvableAtᵢ τ (χ ⇜ fun i ↦ #(![0, 1, 2] i))ⁱ w :=
    (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr hχ
  have h₃ : ProvableAtᵢ τ (ψ ⇜ fun j ↦ #((0 :> fun j ↦ j.succ.succ.succ) j))ⁱ w := by
    apply provableAtᵢ_of_peano_imp H (hψ.rew _) _
      (provableAtᵢ_and (provableAtᵢ_and (h₁ 0) (h₁ 1)) h₂)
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
    ProvableAtᵢ τ (termGraph t)ⁱ (t.valb v :> v) := by
  induction t with
  | bvar i =>
    have h : ProvableAtᵢ τ (eqGraph ⇜ fun j ↦ #(![0, i.succ] j))ⁱ (v i :> v) :=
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
      have h : ProvableAtᵢ τ ((“x. x = 0” : ArithmeticSemisentence 1) ⇜ fun j ↦ #(![0] j))ⁱ
          ((0 : V) :> v) :=
        (provableAtᵢ_bvar_iff _ _ (by simp)).mpr (provableAtᵢ_eq_zero H)
      rw [valb_zero]
      apply provableAtᵢ_of_peano_imp H (by simp) _ h
      intro M _ _ e he
      apply (eval_termGraph _ _).mpr
      rw [valb_zero]
      simpa using (eval_rename _ _ _).mp he
    case one =>
      have h : ProvableAtᵢ τ ((“x. x = 1” : ArithmeticSemisentence 1) ⇜ fun j ↦ #(![0] j))ⁱ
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
    (h : ProvableAtᵢ τ χⁱ ![(t 0).valb v, (t 1).valb v]) : ProvableAtᵢ τ (χ ⇜ t)ⁱ v := by
  have h₁ : ProvableAtᵢ τ (χ ⇜ fun i ↦ #(![1, 2] i))ⁱ
      ![0, (t 0).valb v, (t 1).valb v] :=
    (provableAtᵢ_bvar_iff _ _ (by simp [Fin.forall_fin_succ])).mpr h
  have h₂ : ProvableAtᵢ τ ((χ ⇜ t) ⇜ fun j ↦ #j.succ)ⁱ (0 :> v) := by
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

private lemma provableAtᵢ_lt {a b : V} (h : a < b) : ProvableAtᵢ τ ltGraphⁱ ![a, b] := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + (c + 1) := by
    obtain ⟨c, hc⟩ := exists_add_of_le (lt_iff_succ_le.mp h)
    exact ⟨c, by rw [hc, add_assoc, add_comm 1]⟩
  let w : Fin 4 → V := ![a + (c + 1), a, c + 1, c]
  have h₁ : ProvableAtᵢ τ (addGraph ⇜ fun i ↦ #(![0, 1, 2] i))ⁱ w :=
    (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr (provableAtᵢ_add H a (c + 1))
  have h₂ : ProvableAtᵢ τ (succGraph ⇜ fun i ↦ #(![2, 3] i))ⁱ w :=
    (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr (provableAtᵢ_succ H c)
  have h₃ : ProvableAtᵢ τ (ltGraph ⇜ fun i ↦ #(![1, 0] i))ⁱ w := by
    apply provableAtᵢ_of_peano_imp H (by simp) _ (provableAtᵢ_and h₁ h₂)
    intro M _ _ e
    suffices e 0 = e 1 + e 2 → e 2 = e 3 + 1 → e 1 < e 0 by simpa
    intro h₁ h₂
    rw [h₁, h₂]
    exact lt_add_of_pos_right _ (by simp)
  exact (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mp h₃

private lemma provableAtᵢ_ne {a b : V} (h : a ≠ b) :
    ProvableAtᵢ τ neGraphⁱ ![a, b] := by
  rcases lt_or_gt_of_ne h with (h | h)
  · apply provableAtᵢ_of_peano_imp H (by simp) _ (provableAtᵢ_lt H h)
    intro M _ _ e
    suffices e 0 < e 1 → e 0 ≠ e 1 by simpa
    exact ne_of_lt
  · have h' : ProvableAtᵢ τ (ltGraph ⇜ fun i ↦ #(![1, 0] i))ⁱ ![a, b] :=
      (provableAtᵢ_bvar_iff _ _ (by simp [Fin.forall_fin_succ])).mpr (provableAtᵢ_lt H h)
    apply provableAtᵢ_of_peano_imp H (by simp) _ h'
    intro M _ _ e
    suffices e 1 < e 0 → e 0 ≠ e 1 by simpa
    exact ne_of_gt

private lemma provableAtᵢ_nlt {a b : V} (h : ¬a < b) : ProvableAtᵢ τ nltGraphⁱ ![a, b] := by
  rcases eq_or_lt_of_le (not_lt.mp h) with (rfl | h)
  · apply provableAtᵢ_of_peano_imp H (by simp) _ (provableAtᵢ_eq H b)
    intro M _ _ e
    suffices e 0 = e 1 → e 1 ≤ e 0 by simpa
    exact ge_of_eq
  · have h' : ProvableAtᵢ τ (ltGraph ⇜ fun i ↦ #(![1, 0] i))ⁱ ![a, b] :=
      (provableAtᵢ_bvar_iff _ _ (by simp [Fin.forall_fin_succ])).mpr (provableAtᵢ_lt H h)
    apply provableAtᵢ_of_peano_imp H (by simp) _ h'
    intro M _ _ e
    suffices e 1 < e 0 → e 1 ≤ e 0 by simpa
    exact le_of_lt

/-! ## `𝚺ᴬ₁`-completeness -/

private lemma provableAtᵢ_ballGraph_succ {φ : ArithmeticSemisentence (n + 1)}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {c : V} {v : Fin n → V}
    (h₀ : ProvableAtᵢ τ (ballGraph φ)ⁱ (c :> v)) (hc : ProvableAtᵢ τ φⁱ (c :> v)) :
    ProvableAtᵢ τ (ballGraph φ)ⁱ ((c + 1) :> v) := by
  let w : Fin (n + 2) → V := (c + 1) :> c :> v
  have h₁ : ProvableAtᵢ τ (ballGraph φ ⇜ fun j ↦ #((1 :> fun j ↦ j.succ.succ) j))ⁱ w := by
    apply (provableAtᵢ_bvar_iff _ _ _).mpr h₀
    intro j
    cases j using Fin.cases <;> rfl
  have h₂ : ProvableAtᵢ τ (φ ⇜ fun j ↦ #((1 :> fun j ↦ j.succ.succ) j))ⁱ w := by
    apply (provableAtᵢ_bvar_iff _ _ _).mpr hc
    intro j
    cases j using Fin.cases <;> rfl
  have h₃ : ProvableAtᵢ τ (succGraph ⇜ fun i ↦ #(![0, 1] i))ⁱ w :=
    (provableAtᵢ_bvar_iff _ _ (by simp [w, Fin.forall_fin_succ])).mpr (provableAtᵢ_succ H c)
  have h₄ : ProvableAtᵢ τ (ballGraph φ ⇜ fun j ↦ #((0 :> fun j ↦ j.succ.succ) j))ⁱ w := by
    apply provableAtᵢ_of_peano_imp H ((hierarchy_ballGraph hφ).rew _) _
      (provableAtᵢ_and (provableAtᵢ_and h₁ h₂) h₃)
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
    (h : ∀ c < C, ProvableAtᵢ τ φⁱ (c :> v)) : ProvableAtᵢ τ (ballGraph φ)ⁱ (C :> v) := by
  suffices ∀ c, c ≤ C → ProvableAtᵢ τ (ballGraph φ)ⁱ (c :> v) from this C le_rfl
  intro c
  induction c using ISigma1.sigma1_succ_induction
  · have hB : 𝚺ᴬ₁-Predicate fun c : V ↦ ProvableAtᵢ τ (ballGraph φ)ⁱ (c :> v) :=
      definable_provableAtᵢ (u := fun c ↦ c :> v) _ <| definable_numeral_cons
        (Bounding.HierarchySymbol.DefinableFunction.var _)
        (Bounding.HierarchySymbol.DefinableFunction.const (numVec v))
    apply Bounding.HierarchySymbol.Definable.imp
    · definability
    · exact hB
  case zero =>
    intro _
    have h₁ : ProvableAtᵢ τ ((“x. x = 0” : ArithmeticSemisentence 1) ⇜ fun j ↦ #(![0] j))ⁱ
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
    (h : ∀ c < t.valb v, ProvableAtᵢ τ φⁱ (c :> v)) :
    ProvableAtᵢ τ (∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ))ⁱ v := by
  have hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ)) :=
    .ball (R := Semiformula.Operator.LT.lt) (Set.mem_singleton _)
      (Rew.positive_iff.mpr ⟨t, rfl⟩) hφ
  have h₁ : ProvableAtᵢ τ ((∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ)) ⇜ fun j ↦ #j.succ)ⁱ
      (t.valb v :> v) := by
    apply provableAtᵢ_of_peano_imp H (ψ := (∀¹ (“#0 < !!(Rew.bShift t)” 🡒 φ)) ⇜ fun j ↦ #j.succ)
      (hψ.rew _) _
      (provableAtᵢ_and (provableAtᵢ_termGraph H t v) (provableAtᵢ_ballGraph H hφ h))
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
    ProvableAtᵢ τ (FirstOrder.Semiformula.rel r t)ⁱ v := by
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
    ProvableAtᵢ τ (FirstOrder.Semiformula.nrel r t)ⁱ v := by
  cases r
  case eq =>
    rw [← nrel_subst]
    apply provableAtᵢ_atom H (by simp)
    exact provableAtᵢ_ne H (by simpa using h)
  case lt =>
    rw [← nrel_subst]
    apply provableAtᵢ_atom H (by simp)
    exact provableAtᵢ_nlt H (by simpa using h)

private lemma provableAtᵢ_of_models_sigma1 {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (v : Fin n → V) (h : V ⊧/v φ) : ProvableAtᵢ τ φⁱ v := by
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum => exact provableAtᵢ_of_peano H (by simp) (fun M _ _ e ↦ by simp) _
  | falsum => simp at h
  | rel _ _ r t => exact provableAtᵢ_rel H r t v h
  | nrel _ _ r t => exact provableAtᵢ_nrel H r t v h
  | and _ φ ψ _ _ ihφ ihψ =>
    obtain ⟨h₁, h₂⟩ : V ⊧/v φ ∧ V ⊧/v ψ := by simpa using h
    exact provableAtᵢ_and (ihφ v h₁) (ihψ v h₂)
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
  | exs _ φ _ ih =>
    obtain ⟨a, ha⟩ : ∃ a, V ⊧/(a :> v) φ := by simpa using h
    exact provableAtᵢ_exs a (ih _ ha)
  | operator R hR _ t =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    rw [Semiformula.Operator.lt_def] at h ⊢
    exact provableAtᵢ_rel H _ _ v h

lemma FefermanProvableᵢ.of_models_sigma1 {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) (h : V↓[ℒₒᵣ] ⊧ σ) :
    FefermanProvableᵢ τ.val (⌜σⁱ⌝ : V) := by
  have h₁ := provableAtᵢ_of_models_sigma1 H hσ ![] (by simpa [models_iff] using h)
  have e : substᵢ ℒₒᵣ (numVec (![] : Fin 0 → V)) (⌜σⁱ⌝ : V) = ⌜σⁱ⌝ :=
    substᵢ_eq_self (n := 0) (by simp) (by simpa using isSemitermVec_numVec (![] : Fin 0 → V) 0)
      (by simp)
  rwa [ProvableAtᵢ, e] at h₁

omit H

/-! ## Theories with a `𝚺ᴬ₁`-presentation -/

open Theoryᵢ

variable {T : ArithmeticTheoryᵢ} [𝗛𝗔 ⪯ T] {σ : ArithmeticSentence}

lemma provable_imp_fefermanProvabilityPredᵢ [T.Presentation 𝚺 1]
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗜𝚺₁ ⊢ σ 🡒 fefermanProvabilityPredᵢ (Presentation.formula T).val σⁱ :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    have hV : ∀ π ∈ T, V ⊧/![(⌜π⌝ : V)] (Presentation.formula T).val := by
      intro π hπ
      have h := nat_extention_sigmaOne V (σ := (Presentation.formula T).val/[⌜π⌝])
        ((Presentation.formula T).sigma_prop.rew _) <| by
        simpa [models_iff] using (Presentation.mem_iff π).mpr hπ
      simpa [models_iff] using h
    have H : ∀ ρ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ ρ →
        FefermanProvableᵢ (Presentation.formula T).val (⌜ρ⌝ : V) :=
      fun _ h ↦ .of_provable hV (WeakerThan.pbl h)
    simpa [models_iff] using FefermanProvableᵢ.of_models_sigma1 H hσ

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
