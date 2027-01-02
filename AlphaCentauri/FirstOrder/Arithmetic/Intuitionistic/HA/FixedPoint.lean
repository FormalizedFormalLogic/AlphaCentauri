module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Coding
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Conservativity
public import AlphaCentauri.FirstOrder.Incompleteness.ProvabilityAbstraction.Intuitionistic.Basic

@[expose] public section
/-!
# The diagonal lemma for `𝗛𝗔`

Every intuitionistic formula with one variable has a fixed point in `𝗛𝗔`. So does every finite
family of formulas simultaneously, and every formula with further variables as parameters.
-/

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open ProvabilityAbstraction Bootstrapping Bootstrapping.Arithmetic
open Semiformulaᵢ (allClosure_eq_allItr)

variable {k : ℕ}

private lemma derivable_allItr_imply_iff_of_sigma1 {γ : ArithmeticSemisentence (0 + k)}
    {t : Fin (0 + k) → ClosedSemiterm ℒₒᵣ 0} (hγ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 γ)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (y : Fin (0 + k) → V),
      V ⊧/y γ ↔ ∀ i, y i = (t i).val ![] Empty.elim) (θ : Semipropositionᵢ ℒₒᵣ (0 + k)) :
    0 ⊢ᴵ[𝗛𝗔]
      some (∀¹^[k] (Rewriting.emb γⁱ 🡒 θ) 🡘 θ ⇜ fun i ↦ Rew.emb (t i)) := by
  have hEQ : 𝗘𝗤ᵢ ℒₒᵣ ⊆ 𝗛𝗔 := fun σ h ↦ .inl (.equal σ h)
  apply Theoryᵢ.derivable_allItr_imply_iff hEQ
  · have h₁ : 𝗛𝗔 ⊢ (γ ⇜ t)ⁱ :=
      provable_of_models_sigma1 (by simpa using hγ) <| by simp [h, Function.comp_def]
    rw [← Theoryᵢ.derivable_zero_iff] at h₁
    simpa [Semiformula.toIntuitionistic_rew, Rewriting.emb_subst_eq_subst_emb,
      Rewriting.subst] using h₁
  · intro i
    have h₁ : 𝗣𝗔 ⊢ ∀¹* (γ 🡒 “#i = !!(Rew.subst ![] (t i))”) :=
      complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ by
        have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ 𝗣𝗔 inferInstance
        suffices ∀ y : Fin (0 + k) → V, (∀ i, y i = (t i).val ![] Empty.elim) →
            y i = (Rew.subst ![] (t i)).val y Empty.elim by simpa [h]
        intro y hy
        simp [hy, Semiterm.val_rew, Function.comp_def, Matrix.empty_eq]
    have h₂ := provable_imp_of_peano (by simp) h₁
    rw [allClosure_eq_allItr, ← Theoryᵢ.derivable_zero_iff] at h₂
    have e : (Rew.emb : Rew ℒₒᵣ Empty (0 + k) ℕ (0 + k)).comp (Rew.subst ![]) =
        (Rew.subst ![]).comp Rew.emb := by
      ext x
      · exact x.elim0
      · exact x.elim
    simpa [Semiformula.Operator.eq_def, ← Rew.comp_app, e] using h₂

/-! ## One formula -/

noncomputable def diag (θ : Semisentenceᵢ ℒₒᵣ 1) : Semisentenceᵢ ℒₒᵣ 1 :=
  ∀¹ ((ssnumᵢ.val ⇜ ![#0, #1, #1])ⁱ 🡒 θ ⇜ ![#0])

noncomputable def fixedpoint (θ : Semisentenceᵢ ℒₒᵣ 1) : Sentenceᵢ ℒₒᵣ :=
  (diag θ)/[⌜diag θ⌝]

private lemma rew_diag {ξ : Type*} {n : ℕ} (ω : Rew ℒₒᵣ Empty (k + 1) ξ n)
    (φ : ArithmeticSemisentence 3) (θ : Semisentenceᵢ ℒₒᵣ (k + 1)) :
    ω ▹ (∀¹ ((φ ⇜ ![#0, #1, #1])ⁱ 🡒 θ ⇜ (#0 :> fun j ↦ #j.succ.succ))) =
      ∀¹ (((Rewriting.emb φ : ArithmeticSemiformula ξ 3) ⇜
          ![#0, Rew.bShift (ω #0), Rew.bShift (ω #0)])ⁱ 🡒
        (Rewriting.emb θ : Semiformulaᵢ ℒₒᵣ ξ (k + 1)) ⇜
          (#0 :> fun j ↦ Rew.bShift (ω #j.succ))) := by
  have h₀ : ω.q #1 = Rew.bShift (ω #0) := Rew.q_bvar_succ ω 0
  have h₁ : ω.q.comp (Rew.subst ![#0, #1, #1]) =
      (Rew.subst ![#0, Rew.bShift (ω #0), Rew.bShift (ω #0)]).comp Rew.emb := by
    ext x
    · match x with
      | 0 => simp [Rew.comp_app]
      | 1 | 2 => simpa [Rew.comp_app] using h₀
    · exact x.elim
  have h₂ : ω.q.comp (Rew.subst (#0 :> fun j ↦ #j.succ.succ)) =
      (Rew.subst (#0 :> fun j ↦ Rew.bShift (ω #j.succ))).comp Rew.emb := by
    ext x
    · cases x using Fin.cases <;> simp [Rew.comp_app]
    · exact x.elim
  simp [Rewriting.subst, Rewriting.emb, Semiformula.toIntuitionistic_rew,
    ← TransitiveRewriting.comp_app, h₁, h₂]

/-- The diagonal lemma.

- [Vis82] -/
theorem diagonal (θ : Semisentenceᵢ ℒₒᵣ 1) : 𝗛𝗔 ⊢ fixedpoint θ 🡘 θ/[⌜fixedpoint θ⌝] := by
  let γ : ArithmeticSemisentence 1 :=
    ssnumᵢ.val ⇜ ![#0, Rew.bShift ⌜diag θ⌝, Rew.bShift ⌜diag θ⌝]
  have e : fixedpoint θ = ∀¹ (γⁱ 🡒 θ) := by
    have h := rew_diag (k := 0) (n := 0) (Rew.subst ![⌜diag θ⌝]) ssnumᵢ.val θ
    simpa [γ, fixedpoint, diag, Rewriting.emb, Rew.emb_eq_id, Matrix.empty_eq] using h
  have h := derivable_allItr_imply_iff_of_sigma1 (k := 1) (γ := γ) (t := ![⌜fixedpoint θ⌝])
    (by simp [γ]) (fun V _ _ y ↦ by simp [γ, fixedpoint, substNumeralᵢ_app_quote])
    (Rewriting.emb θ)
  nth_rewrite 1 [e]
  rw [← Theoryᵢ.derivable_zero_iff]
  simpa [Rewriting.emb_subst_eq_subst_emb, Matrix.constant_eq_singleton] using h

noncomputable instance : Diagonalizationᵢ 𝗛𝗔 where
  fixedpoint := fixedpoint
  diag := diagonal

/-! ## Finitely many formulas -/

/-- The first `k` variables are the codes of the instances of the formulas coded by the last `k`
variables at the numerals of the latter. -/
noncomputable def ssnumsMatrix (k : ℕ) : ArithmeticSemisentence (k + k) :=
  Matrix.conj fun j : Fin k ↦
    ssnumsᵢ.val ⇜ (#(j.addCast k) :> #(j.addNat k) :> fun l ↦ #(l.addNat k))

noncomputable def multidiag (θ : Semisentenceᵢ ℒₒᵣ k) : Semisentenceᵢ ℒₒᵣ k :=
  ∀¹^[k] ((ssnumsMatrix k)ⁱ 🡒 θ ⇜ fun j ↦ #(j.addCast k))

noncomputable def multifixedpoint (θ : Fin k → Semisentenceᵢ ℒₒᵣ k) (i : Fin k) : Sentenceᵢ ℒₒᵣ :=
  multidiag (θ i) ⇜ fun j ↦ ⌜multidiag (θ j)⌝

private lemma qpow_addCast {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ Empty n₁ Empty n₂) (i : Fin k) :
    ω.qpow k #(i.addCast n₁) = #(i.addCast n₂) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact Rew.q_bvar_zero _
    | succ i =>
      apply (Rew.q_bvar_succ (ω.qpow k) (i.addCast n₁)).trans
      rw [ih]
      rfl

private lemma val_qpow {V : Type*} [ORingStructure V] {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ Empty n₁ Empty n₂)
    (y : Fin k → V) (x : Fin n₂ → V) (i : Fin (n₁ + k)) :
    (ω.qpow k #i).val (Matrix.appendr y x) Empty.elim =
      Matrix.appendr y (fun j ↦ (ω #j).val x Empty.elim) i := by
  induction k with
  | zero => simp [Matrix.empty_eq y]
  | succ k ih =>
    rw [← Matrix.eq_vecCons y, Matrix.appendr_cons]
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [ih]

private lemma multifixedpoint_eq (θ : Fin k → Semisentenceᵢ ℒₒᵣ k) (i : Fin k) :
    multifixedpoint θ i = ∀¹^[k] (((Rew.subst fun j ↦ ⌜multidiag (θ j)⌝).qpow k ▹ ssnumsMatrix k)ⁱ 🡒
      θ i ⇜ fun j ↦ #(j.addCast 0)) := by
  have h (ω : Rew ℒₒᵣ Empty k Empty 0) :
      (ω.qpow k).comp (Rew.subst fun j : Fin k ↦ #(j.addCast k)) =
        Rew.subst fun j ↦ #(j.addCast 0) := by
    ext x
    · simp [Rew.comp_app, qpow_addCast]
    · exact x.elim
  rw [multifixedpoint, Rewriting.subst]
  generalize (Rew.subst fun j ↦ ⌜multidiag (θ j)⌝ : Rew ℒₒᵣ Empty k Empty 0) = ω
  simp [multidiag, Rewriting.subst, Semiformula.toIntuitionistic_rew,
    ← TransitiveRewriting.comp_app, h]

private lemma eval_ssnumsMatrix {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (θ : Fin k → Semisentenceᵢ ℒₒᵣ k) (y : Fin (0 + k) → V) :
    V ⊧/y ((Rew.subst fun j ↦ ⌜multidiag (θ j)⌝).qpow k ▹ ssnumsMatrix k) ↔
      ∀ j, y j = (⌜multifixedpoint θ (j.cast (zero_add k))⌝ : ClosedSemiterm ℒₒᵣ 0).val
        ![] Empty.elim := by
  have h₁ (y c : Fin k → V) :
      V ⊧/(Matrix.appendr y c) (ssnumsMatrix k) ↔ ∀ j, y j = substNumeralsᵢ (c j) c := by
    simp [ssnumsMatrix, Matrix.comp_vecCons', Function.comp_def]
  have h₂ (j : Fin (0 + k)) : ∃ l : Fin k, j = l.addCast 0 := ⟨j.cast (zero_add k), rfl⟩
  obtain ⟨y, rfl⟩ : ∃ z : Fin k → V, y = Matrix.appendr z ![] := by
    use fun j ↦ y (j.addCast 0)
    ext j
    obtain ⟨j, rfl⟩ := h₂ j
    simp
  have h₃ : Semiterm.val (Matrix.appendr y ![]) Empty.elim ∘
      (Rew.subst fun j ↦ ⌜multidiag (θ j)⌝ : Rew ℒₒᵣ Empty k Empty 0).qpow k ∘ Semiterm.bvar =
        Matrix.appendr y fun j ↦ (⌜multidiag (θ j)⌝ : V) := by
    ext j
    simp [val_qpow]
  rw [Semiformula.eval_rew, h₃, Empty.eq_elim (_ ∘ _), h₁]
  have h₄ (j : Fin k) : (j.addCast 0).cast (zero_add k) = j := rfl
  constructor
  · intro h j
    obtain ⟨j, rfl⟩ := h₂ j
    simp [h, h₄, multifixedpoint, substNumeralsᵢ_app_quote_quote]
  · intro h j
    simpa [h₄, multifixedpoint, substNumeralsᵢ_app_quote_quote] using h (j.addCast 0)

/-- The diagonal lemma for finitely many formulas simultaneously. -/
theorem multidiagonal (θ : Fin k → Semisentenceᵢ ℒₒᵣ k) (i : Fin k) :
    𝗛𝗔 ⊢ multifixedpoint θ i 🡘 θ i ⇜ fun j ↦ ⌜multifixedpoint θ j⌝ := by
  have h₁ := derivable_allItr_imply_iff_of_sigma1 (by simp [ssnumsMatrix])
    (fun _ _ _ ↦ eval_ssnumsMatrix θ) (Rewriting.emb (θ i ⇜ fun j ↦ #(j.addCast 0)))
  have h₂ (c : Fin k → ClosedSemiterm ℒₒᵣ 0) :
      (Rewriting.emb (θ i ⇜ fun j ↦ #(j.addCast 0)) : Semipropositionᵢ ℒₒᵣ (0 + k)) ⇜
        (fun j ↦ Rew.emb (c (j.cast (zero_add k)))) = Rewriting.emb (θ i ⇜ c) := by
    have h : (Rew.subst fun j : Fin (0 + k) ↦
        (Rew.emb (c (j.cast (zero_add k))) : SyntacticTerm ℒₒᵣ)).comp
          (Rew.emb.comp (Rew.subst fun j : Fin k ↦ #(j.addCast 0))) =
        Rew.emb.comp (Rew.subst c) := by
      ext x
      · simp only [Rew.comp_app, Rew.subst_bvar, Rew.emb_bvar]
        rfl
      · exact x.elim
    simp only [Rewriting.subst, Rewriting.emb, ← TransitiveRewriting.comp_app, h]
  rw [h₂ fun j ↦ ⌜multifixedpoint θ j⌝] at h₁
  nth_rewrite 1 [multifixedpoint_eq]
  rw [← Theoryᵢ.derivable_zero_iff]
  simpa using h₁

lemma exists_fixedpoint_pair (φ ψ : Semisentenceᵢ ℒₒᵣ 2) :
    ∃ σ τ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ 🡘 φ/[⌜σ⌝, ⌜τ⌝] ∧ 𝗛𝗔 ⊢ τ 🡘 ψ/[⌜σ⌝, ⌜τ⌝] := by
  have e : (fun j ↦ (⌜multifixedpoint ![φ, ψ] j⌝ : ClosedSemiterm ℒₒᵣ 0)) =
      ![⌜multifixedpoint ![φ, ψ] 0⌝, ⌜multifixedpoint ![φ, ψ] 1⌝] := Matrix.fun_eq_vec_two _
  use multifixedpoint ![φ, ψ] 0, multifixedpoint ![φ, ψ] 1
  constructor <;> rw [← e] <;> exact multidiagonal ![φ, ψ] _

/-! ## Formulas with parameters -/

noncomputable def parameterizedDiag (θ : Semisentenceᵢ ℒₒᵣ (k + 1)) : Semisentenceᵢ ℒₒᵣ (k + 1) :=
  ∀¹ (((ssnumParamsᵢ k).val ⇜ ![#0, #1, #1])ⁱ 🡒 θ ⇜ (#0 :> fun j ↦ #j.succ.succ))

noncomputable def parameterizedFixedpoint (θ : Semisentenceᵢ ℒₒᵣ (k + 1)) : Semisentenceᵢ ℒₒᵣ k :=
  parameterizedDiag θ ⇜ (⌜parameterizedDiag θ⌝ :> fun j ↦ #j)

/-- The diagonal lemma for formulas with parameters. -/
theorem parameterized_diagonal (θ : Semisentenceᵢ ℒₒᵣ (k + 1)) :
    𝗛𝗔 ⊢ ∀¹* (parameterizedFixedpoint θ 🡘 θ ⇜ (⌜parameterizedFixedpoint θ⌝ :> fun j ↦ #j)) := by
  let ω (s : Semiterm ℒₒᵣ Empty k) : Rew ℒₒᵣ Empty (k + 1) ℕ 0 :=
    (Rew.subst fun i ↦ &(i : ℕ)).comp <| Rew.emb.comp <| Rew.subst (s :> fun j ↦ #j)
  have hω (s) (φ : Semisentenceᵢ ℒₒᵣ (k + 1)) :
      (Rewriting.emb (φ ⇜ (s :> fun j ↦ #j)) : Semipropositionᵢ ℒₒᵣ k) ⇜ (fun i ↦ &(i : ℕ)) =
        ω s ▹ φ := by
    simp [ω, Rewriting.subst, Rewriting.emb, ← TransitiveRewriting.comp_app]
  have e₁ {s : Semiterm ℒₒᵣ Empty k} {t : ClosedSemiterm ℒₒᵣ 0} (h : ω s #0 = Rew.emb t)
      (φ : ArithmeticSemisentence 3) :
      ω s ▹ (∀¹ ((φ ⇜ ![#0, #1, #1])ⁱ 🡒 θ ⇜ (#0 :> fun j ↦ #j.succ.succ))) =
        ∀¹ (Rewriting.emb (φ ⇜ ![#0, Rew.bShift t, Rew.bShift t])ⁱ 🡒
          Rewriting.emb θ ⇜ (#0 :> fun j ↦ &(j : ℕ))) := by
    rw [rew_diag, h]
    have e : (fun i ↦ Rew.emb (![#0, Rew.bShift t, Rew.bShift t] i)) =
        ![(#0 : SyntacticSemiterm ℒₒᵣ 1), Rew.bShift (Rew.emb t), Rew.bShift (Rew.emb t)] := by
      ext i
      match i with
      | 0 => simp
      | 1 | 2 => simp [Rew.emb_bShift_term]
    simp [ω, Rew.comp_app, Rewriting.emb_subst_eq_subst_emb, ← Semiformula.toIntuitionistic_emb, e]
  have e₂ {s : Semiterm ℒₒᵣ Empty k} {t : ClosedSemiterm ℒₒᵣ 0} (h : ω s #0 = Rew.emb t) :
      (Rewriting.emb θ ⇜ (#0 :> fun j ↦ &(j : ℕ)) : Semipropositionᵢ ℒₒᵣ 1) ⇜
        (fun i ↦ Rew.emb (![t] i)) = ω s ▹ θ := by
    have h : (Rew.subst fun i ↦ Rew.emb (![t] i)).comp
        ((Rew.subst (#0 :> fun j ↦ &(j : ℕ))).comp Rew.emb) = ω s := by
      ext x
      · cases x using Fin.cases with
        | zero => simp [Rew.comp_app, h]
        | succ x => simp [ω, Rew.comp_app]
      · exact x.elim
    simp only [Rewriting.subst, Rewriting.emb, ← TransitiveRewriting.comp_app, h]
  have h₀ {n : ℕ} (φ : Semisentenceᵢ ℒₒᵣ n) : ω ⌜φ⌝ #0 = Rew.emb (⌜φ⌝ : ClosedSemiterm ℒₒᵣ 0) := by
    simp [ω, Rew.comp_app]
  have h := derivable_allItr_imply_iff_of_sigma1 (k := 1)
    (γ := (ssnumParamsᵢ k).val ⇜
      ![#0, Rew.bShift ⌜parameterizedDiag θ⌝, Rew.bShift ⌜parameterizedDiag θ⌝])
    (t := ![⌜parameterizedFixedpoint θ⌝]) (by simp)
    (fun V _ _ y ↦ by simp [parameterizedFixedpoint, substNumeralParamsᵢ_app_quote])
    (Rewriting.emb θ ⇜ (#0 :> fun j ↦ &(j : ℕ)))
  rw [e₂ (h₀ _), allItr_one, ← e₁ (h₀ _), ← parameterizedDiag, ← hω, ← hω,
    ← parameterizedFixedpoint] at h
  rw [← Theoryᵢ.derivable_zero_iff]
  replace h := Theoryᵢ.Derivable.allClosure_of_subst_fvar
    (φ := parameterizedFixedpoint θ 🡘 θ ⇜ (⌜parameterizedFixedpoint θ⌝ :> fun j ↦ #j))
    (by simpa [Rewriting.subst] using h)
  simpa using h

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
