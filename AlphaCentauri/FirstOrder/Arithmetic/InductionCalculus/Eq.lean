module

public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Rewrite
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Entailment
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Eq

@[expose] public section
/-!
# Replacement of equals in `InductionCalculus`

If the base theory of `𝓢` contains `𝗘𝗤ᵢ ℒₒᵣ`, then terms which are derivably equal may be
substituted for the variables of a formula in every derivable succedent.
-/

namespace FFL.FirstOrder.Arithmetic.InductionCalculus

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting

variable {𝓢 : InductionCalculus} {Γ Δ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ} {φ ψ : Propositionᵢ ℒₒᵣ}

lemma allClosure_eq_allItr {ξ : Type*} : ∀ {k} (φ : Semiformulaᵢ ℒₒᵣ ξ (0 + k)), ∀¹* φ = ∀¹^[k] φ
  | 0, _ => rfl
  | _ + 1, φ => allClosure_eq_allItr (∀¹ φ)

/-! ## Structural rules for derivability -/

namespace Derivable

lemma weaken (h : Γ ⊢ᴵ[𝓢] Ξ) (Δ : LJ.Sequent ℒₒᵣ) : Γ + Δ ⊢ᴵ[𝓢] Ξ := by
  induction Δ using Multiset.induction_on with
  | empty => simpa using h
  | cons φ Δ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨(d.weakening (φ := φ)).cast (by simp [← Multiset.add_atom_eq_cons, add_assoc]) rfl⟩

lemma of_empty (h : 0 ⊢ᴵ[𝓢] Ξ) (Γ : LJ.Sequent ℒₒᵣ) : Γ ⊢ᴵ[𝓢] Ξ := by
  simpa using h.weaken Γ

@[simp, grind .]
lemma assumption (Γ : LJ.Sequent ℒₒᵣ) (φ : Propositionᵢ ℒₒᵣ) : Γ + ⦃φ⦄ ⊢ᴵ[𝓢] some φ := by
  have h : ⦃φ⦄ ⊢ᴵ[𝓢] some φ := ⟨.ofLJ (LJ.Derivation.eta φ)⟩
  simpa [add_comm] using h.weaken Γ

lemma contract (h : Γ + Γ + Δ ⊢ᴵ[𝓢] Ξ) : Γ + Δ ⊢ᴵ[𝓢] Ξ := by
  induction Γ using Multiset.induction_on generalizing Δ with
  | empty => simpa using h
  | cons φ Γ ih =>
    obtain ⟨d⟩ := h
    have e : Γ + Γ + Δ + ⦃φ⦄ ⊢ᴵ[𝓢]! Ξ :=
      (d.cast (Δ := Γ + Γ + Δ + ⦃φ, φ⦄)
        (by simp only [← Multiset.add_atom_eq_cons]; abel) rfl).contraction
    have := ih (Δ := Δ + ⦃φ⦄) ⟨e.cast (by abel) rfl⟩
    simpa [← Multiset.add_atom_eq_cons, add_comm, add_left_comm, add_assoc] using this

@[grind →]
lemma cut (h : Γ ⊢ᴵ[𝓢] some φ) (h' : Γ + ⦃φ⦄ ⊢ᴵ[𝓢] Ξ) : Γ ⊢ᴵ[𝓢] Ξ := by
  obtain ⟨d⟩ := h
  obtain ⟨e⟩ := h'
  have : Γ + Γ + 0 ⊢ᴵ[𝓢] Ξ := ⟨(d.cut e).cast (by simp) rfl⟩
  simpa using this.contract

lemma trans_lj (h : Γ ⊢ᴵ[𝓢] some φ) (d : ⦃φ⦄ ⊢ᴸᴶ¹ Ξ) : Γ ⊢ᴵ[𝓢] Ξ :=
  h.map fun e ↦ e.cutOne (.ofLJ d)

@[grind →]
lemma mp (h : Γ ⊢ᴵ[𝓢] some (φ 🡒 ψ)) (h' : Γ ⊢ᴵ[𝓢] some φ) : Γ ⊢ᴵ[𝓢] some ψ := by
  have d : Γ + ⦃φ 🡒 ψ⦄ ⊢ᴵ[𝓢] some ψ := by
    obtain ⟨d⟩ := h'
    have e : 0 + ⦃ψ⦄ ⊢ᴵ[𝓢]! some ψ := (Derivation.ofLJ (LJ.Derivation.eta ψ)).cast (by simp) rfl
    exact ⟨(Derivation.negativeImply (Δ := 0) d e).cast (by simp) rfl⟩
  exact h.cut d

@[grind .]
lemma of_mem (h : φ ∈ Γ) : Γ ⊢ᴵ[𝓢] some φ := by
  obtain ⟨Δ, rfl⟩ := Multiset.exists_cons_of_mem h
  rw [← Multiset.add_atom_eq_cons]
  exact assumption _ _

@[grind →]
lemma cutOne (h : Γ ⊢ᴵ[𝓢] some φ) (h' : ⦃φ⦄ ⊢ᴵ[𝓢] Ξ) : Γ ⊢ᴵ[𝓢] Ξ := by
  obtain ⟨d⟩ := h
  exact h'.map d.cutOne

@[grind →]
lemma imply_intro (h : Γ + ⦃φ⦄ ⊢ᴵ[𝓢] some ψ) : Γ ⊢ᴵ[𝓢] some (φ 🡒 ψ) :=
  h.map .positiveImply

@[grind →]
lemma and_intro (h₁ : Γ ⊢ᴵ[𝓢] some φ) (h₂ : Γ ⊢ᴵ[𝓢] some ψ) : Γ ⊢ᴵ[𝓢] some (φ ⋏ ψ) :=
  have ⟨d₁⟩ := h₁
  have ⟨d₂⟩ := h₂
  ⟨d₁.positiveAnd d₂⟩

@[grind →]
lemma and_left (h : Γ ⊢ᴵ[𝓢] some (φ ⋏ ψ)) : Γ ⊢ᴵ[𝓢] some φ :=
  h.trans_lj (LJ.Derivation.andLeft (LJ.Derivation.eta _))

@[grind →]
lemma and_right (h : Γ ⊢ᴵ[𝓢] some (φ ⋏ ψ)) : Γ ⊢ᴵ[𝓢] some ψ :=
  h.trans_lj (LJ.Derivation.andRight (LJ.Derivation.eta _))

@[grind .]
lemma or_intro_left (h : Γ ⊢ᴵ[𝓢] some φ) : Γ ⊢ᴵ[𝓢] some (φ ⋎ ψ) :=
  h.map .positiveOrLeft

@[grind .]
lemma or_intro_right (h : Γ ⊢ᴵ[𝓢] some ψ) : Γ ⊢ᴵ[𝓢] some (φ ⋎ ψ) :=
  h.map .positiveOrRight

@[grind →]
lemma or_elim {χ : Propositionᵢ ℒₒᵣ} (h : Γ ⊢ᴵ[𝓢] some (φ ⋎ ψ))
    (h₁ : Γ + ⦃φ⦄ ⊢ᴵ[𝓢] some χ) (h₂ : Γ + ⦃ψ⦄ ⊢ᴵ[𝓢] some χ) : Γ ⊢ᴵ[𝓢] some χ := by
  obtain ⟨d₁⟩ := h₁
  obtain ⟨d₂⟩ := h₂
  exact h.cut ⟨d₁.negativeOr d₂⟩

@[grind →]
lemma all_intro {φ : Semipropositionᵢ ℒₒᵣ 1} (h : Γ⁺ ⊢ᴵ[𝓢] some (free φ)) :
    Γ ⊢ᴵ[𝓢] some (∀¹ φ) :=
  h.map .positiveForall

@[grind .]
lemma all_elim {φ : Semipropositionᵢ ℒₒᵣ 1} (h : Γ ⊢ᴵ[𝓢] some (∀¹ φ))
    (t : SyntacticTerm ℒₒᵣ) : Γ ⊢ᴵ[𝓢] some (φ/[t]) :=
  h.trans_lj <| LJ.Derivation.specialize (LJ.Derivation.eta _) t

@[grind →]
lemma exs_intro {φ : Semipropositionᵢ ℒₒᵣ 1} (t : SyntacticTerm ℒₒᵣ)
    (h : Γ ⊢ᴵ[𝓢] some (φ/[t])) : Γ ⊢ᴵ[𝓢] some (∃¹ φ) :=
  h.map .positiveExists

lemma shift [RewriteClosedᵢ 𝓢.inductionClass] (h : Γ ⊢ᴵ[𝓢] Ξ) : Γ⁺ ⊢ᴵ[𝓢] LJ.Head.shift Ξ := by
  have e : LJ.Head.rewrite (fun x ↦ &(x + 1)) Ξ = LJ.Head.shift Ξ := by cases Ξ <;> rfl
  rw [← e]
  exact h.rewrite fun x ↦ &(x + 1)

lemma subst_of_allClosure {k : ℕ} {φ : Semipropositionᵢ ℒₒᵣ k} (h : Γ ⊢ᴵ[𝓢] some (∀¹* φ))
    (w : Fin k → SyntacticTerm ℒₒᵣ) : Γ ⊢ᴵ[𝓢] some (φ ⇜ w) := by
  induction k with
  | zero =>
    have : φ ⇜ w = φ := by
      rw [Subsingleton.elim w ![]]
      simp [Rewriting.subst]
    rwa [this]
  | succ k ih =>
    have h' := ih (φ := ∀¹ φ) h fun i ↦ w i.succ
    simp only [Rewriting.subst, Rewriting.app_all] at h'
    have := h'.trans_lj <| LJ.Derivation.specialize (LJ.Derivation.eta _) (w 0)
    rw [Rewriting.subst, ← TransitiveRewriting.comp_app] at this
    have e : (Rew.subst ![w 0]).comp (Rew.subst fun i ↦ w i.succ).q = Rew.subst w := by
      ext x
      · cases x using Fin.cases <;> simp [Rew.comp_app]
      · simp [Rew.comp_app]
    rwa [e] at this

lemma allItr_iff [RewriteClosedᵢ 𝓢.inductionClass] {k : ℕ} {φ : Semipropositionᵢ ℒₒᵣ (0 + k)} :
    Γ ⊢ᴵ[𝓢] some (∀¹^[k] φ) ↔
      ∀ (f : ℕ → SyntacticTerm ℒₒᵣ) (w : Fin (0 + k) → SyntacticTerm ℒₒᵣ),
        Γ.map (Rew.rewrite f ▹ ·) ⊢ᴵ[𝓢] some (Rew.bind w f ▹ φ) := by
  induction k with
  | zero =>
    have e (f : ℕ → SyntacticTerm ℒₒᵣ) (w : Fin 0 → SyntacticTerm ℒₒᵣ) :
        Rew.bind w f = Rew.rewrite f := by
      ext x
      · exact x.elim0
      · simp
    constructor
    · intro h f w
      rw [e]
      exact h.rewrite f
    · intro h
      replace h := h (&·) ![]
      rw [e] at h
      simpa using h
  | succ k ih =>
    rw [allItr_succ, ih]
    constructor
    · intro h f w
      replace h := h f fun i ↦ w i.succ
      rw [Rewriting.app_all] at h
      replace h := h.trans_lj <| LJ.Derivation.specialize (LJ.Derivation.eta _) (w 0)
      rw [Rewriting.subst, ← TransitiveRewriting.comp_app] at h
      have e : (Rew.subst ![w 0]).comp (Rew.bind (fun i ↦ w i.succ) f).q = Rew.bind w f := by
        ext x
        · cases x using Fin.cases <;> simp [Rew.comp_app]
        · simp [Rew.comp_app]
      exact (congrArg (fun ω : Rew ℒₒᵣ ℕ (0 + (k + 1)) ℕ 0 ↦
        Γ.map (Rew.rewrite f ▹ ·) ⊢ᴵ[𝓢] some (ω ▹ φ)) e).mp h
    · intro h f w
      rw [Rewriting.app_all]
      apply all_intro
      have e₁ : (Rew.free.comp (Rew.bind w f).q : Rew ℒₒᵣ ℕ (0 + k + 1) ℕ 0) =
          Rew.bind (&0 :> fun i ↦ Rew.shift (w i)) fun x ↦ Rew.shift (f x) := by
        ext x
        · cases x using Fin.cases <;> simp [Rew.comp_app]
        · simp [Rew.comp_app]
      have e₂ : Rew.shift.comp (Rew.rewrite f) = Rew.rewrite fun x ↦ Rew.shift (f x) := by
        ext x <;> simp [Rew.comp_app]
      replace h : Γ.map (Rew.shift.comp (Rew.rewrite f) ▹ ·) ⊢ᴵ[𝓢]
          some ((Rew.free.comp (Rew.bind w f).q : Rew ℒₒᵣ ℕ (0 + k + 1) ℕ 0) ▹ φ) := by
        rw [e₁, e₂]
        exact h _ _
      simpa [Rewriting.shifts, TransitiveRewriting.comp_app] using h

/-- A universal closure of a formula without free variables is derivable from the empty sequent if
its instance at pairwise distinct free variables is. -/
@[grind →]
lemma allClosure_of_subst_fvar {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k}
    (h : 0 ⊢ᴵ[𝓢] some ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ k) ⇜ fun i ↦ &(i : ℕ))) :
    0 ⊢ᴵ[𝓢] some (∀¹* (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ k)) := by
  induction k with
  | zero =>
    have e : (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 0) ⇜ (fun i : Fin 0 ↦ &(i : ℕ)) =
        Rewriting.emb φ := by
      rw [Subsingleton.elim (fun i : Fin 0 ↦ (&(i : ℕ) : SyntacticTerm ℒₒᵣ)) ![]]
      simp [Rewriting.subst]
    rwa [e] at h
  | succ k ih =>
    have h' : 0 ⊢ᴵ[𝓢] some ((Rewriting.emb (∀¹ φ) : Semipropositionᵢ ℒₒᵣ k) ⇜
        fun i ↦ &(i : ℕ)) := by
      simp only [Rewriting.app_all, Rewriting.subst, Rew.q_emb]
      apply all_intro
      rw [free_q_subst_fvar_emb]
      simpa [Rewriting.shifts] using h
    simpa [allClosure_succ] using ih h'

end Derivable

/-! ## Equality -/

@[simp, grind =]
lemma rew_eq {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (t u : Semiterm ℒₒᵣ ξ₁ n₁) :
    ω ▹ (ᵢ“!!t = !!u” : Semiformulaᵢ ℒₒᵣ ξ₁ n₁) = ᵢ“!!(ω t) = !!(ω u)” := by
  simp [rew_rel, Matrix.fun_eq_vec_two]

variable (hEQ : 𝗘𝗤ᵢ ℒₒᵣ ⊆ 𝓢.theory)
include hEQ

private lemma derivable_of_isEqAxiom {σ : Sentenceᵢ ℒₒᵣ} (h : IsEqAxiomᵢ ℒₒᵣ σ) :
    0 ⊢ᴵ[𝓢] some (σ : Propositionᵢ ℒₒᵣ) := provable_of_mem (hEQ h)

@[simp, grind .]
lemma derivable_eq_refl (Γ : LJ.Sequent ℒₒᵣ) (t : SyntacticTerm ℒₒᵣ) :
    Γ ⊢ᴵ[𝓢] some ᵢ“!!t = !!t” := by
  have h : 0 ⊢ᴵ[𝓢] some (∀¹* (ᵢ“#0 = #0” : Semipropositionᵢ ℒₒᵣ 1)) := by
    simpa [allClosure_succ, Theoryᵢ.Eq.refl] using derivable_of_isEqAxiom hEQ .refl
  simpa using (h.subst_of_allClosure ![t]).of_empty Γ

@[grind →]
lemma Derivable.eq_symm {t u : SyntacticTerm ℒₒᵣ} (h : Γ ⊢ᴵ[𝓢] some ᵢ“!!t = !!u”) :
    Γ ⊢ᴵ[𝓢] some ᵢ“!!u = !!t” := by
  have a : 0 ⊢ᴵ[𝓢]
      some (∀¹* (ᵢ“#1 = #0 → #0 = #1” : Semipropositionᵢ ℒₒᵣ 2)) := by
    simpa [allClosure_succ, Theoryᵢ.Eq.symm, Matrix.fun_eq_vec_two]
      using derivable_of_isEqAxiom hEQ .symm
  have i : 0 ⊢ᴵ[𝓢] some ((ᵢ“!!t = !!u” : Propositionᵢ ℒₒᵣ) 🡒 ᵢ“!!u = !!t”) := by
    simpa using a.subst_of_allClosure ![u, t]
  exact (i.of_empty Γ).mp h

@[grind →]
lemma Derivable.eq_trans {t u v : SyntacticTerm ℒₒᵣ} (h₁ : Γ ⊢ᴵ[𝓢] some ᵢ“!!t = !!u”)
    (h₂ : Γ ⊢ᴵ[𝓢] some ᵢ“!!u = !!v”) : Γ ⊢ᴵ[𝓢] some ᵢ“!!t = !!v” := by
  have a : 0 ⊢ᴵ[𝓢]
      some (∀¹* (ᵢ“#2 = #1 → #1 = #0 → #2 = #0” : Semipropositionᵢ ℒₒᵣ 3)) := by
    simpa [allClosure_succ, Theoryᵢ.Eq.trans, Matrix.fun_eq_vec_two]
      using derivable_of_isEqAxiom hEQ .trans
  have i : 0 ⊢ᴵ[𝓢] some
      ((ᵢ“!!t = !!u” : Propositionᵢ ℒₒᵣ) 🡒 ᵢ“!!u = !!v” 🡒 ᵢ“!!t = !!v”) := by
    simpa using a.subst_of_allClosure ![v, u, t]
  exact ((i.of_empty Γ).mp h₁).mp h₂

omit hEQ in
private lemma derivable_conj {k : ℕ} {χ : Fin k → Propositionᵢ ℒₒᵣ}
    (h : ∀ i, Γ ⊢ᴵ[𝓢] some (χ i)) : Γ ⊢ᴵ[𝓢] some (Matrix.conj χ) := by
  induction k with
  | zero => exact Derivable.of_empty ⟨.verum⟩ Γ
  | succ k ih =>
    obtain ⟨d₁⟩ := h 0
    obtain ⟨d₂⟩ := ih (χ := Matrix.vecTail χ) fun i ↦ h i.succ
    exact ⟨d₁.positiveAnd d₂⟩

lemma Derivable.eq_func {k : ℕ} (f : (ℒₒᵣ).Func k) {v w : Fin k → SyntacticTerm ℒₒᵣ}
    (h : ∀ i, Γ ⊢ᴵ[𝓢] some ᵢ“!!(v i) = !!(w i)”) :
    Γ ⊢ᴵ[𝓢] some ᵢ“!!(Semiterm.func f v) = !!(Semiterm.func f w)” := by
  let σ : Semipropositionᵢ ℒₒᵣ (k + k) :=
    ᵢ“(⋀ i, #(i.addCast k) = #(i.addNat k)) →
      !!(Semiterm.func f fun i ↦ #(i.addCast k)) = !!(Semiterm.func f fun i ↦ #(i.addNat k))”
  have a : 0 ⊢ᴵ[𝓢] some (∀¹* σ) := by
    simpa [σ, Theoryᵢ.Eq.funcExt, rew_rel, Matrix.hom_conj₂,
      Function.comp_def, Matrix.fun_eq_vec_two] using derivable_of_isEqAxiom hEQ (.funcExt f)
  have e₁ (i : Fin k) : Fin.addCases v w (i.addCast k) = v i := by
    rw [show i.addCast k = Fin.castAdd k i from Fin.ext rfl, Fin.addCases_left]
  have e₂ (i : Fin k) : Fin.addCases v w (i.addNat k) = w i := by
    rw [show i.addNat k = Fin.natAdd k i from Fin.ext (by simp [add_comm]), Fin.addCases_right]
  have i : 0 ⊢ᴵ[𝓢] some ((Matrix.conj fun i ↦ (ᵢ“!!(v i) = !!(w i)” : Propositionᵢ ℒₒᵣ)) 🡒
      ᵢ“!!(Semiterm.func f v) = !!(Semiterm.func f w)”) := by
    simpa [σ, rew_rel, Matrix.hom_conj₂, Function.comp_def,
      Matrix.fun_eq_vec_two, e₁, e₂]
      using a.subst_of_allClosure (Fin.addCases v w)
  exact (i.of_empty Γ).mp (derivable_conj h)

lemma Derivable.eq_rel {k : ℕ} (r : (ℒₒᵣ).Rel k) {v w : Fin k → SyntacticTerm ℒₒᵣ}
    (h : ∀ i, Γ ⊢ᴵ[𝓢] some ᵢ“!!(v i) = !!(w i)”) (hr : Γ ⊢ᴵ[𝓢] some (rel r v)) :
    Γ ⊢ᴵ[𝓢] some (rel r w) := by
  let σ : Semipropositionᵢ ℒₒᵣ (k + k) :=
    ᵢ“(⋀ i, #(i.addCast k) = #(i.addNat k)) →
      !!(Semiformulaᵢ.rel r fun i ↦ #(i.addCast k)) →
      !!(Semiformulaᵢ.rel r fun i ↦ #(i.addNat k))”
  have a : 0 ⊢ᴵ[𝓢] some (∀¹* σ) := by
    simpa [σ, Theoryᵢ.Eq.relExt, rew_rel, Matrix.hom_conj₂,
      Function.comp_def, Matrix.fun_eq_vec_two] using derivable_of_isEqAxiom hEQ (.relExt r)
  have e₁ (i : Fin k) : Fin.addCases v w (i.addCast k) = v i := by
    rw [show i.addCast k = Fin.castAdd k i from Fin.ext rfl, Fin.addCases_left]
  have e₂ (i : Fin k) : Fin.addCases v w (i.addNat k) = w i := by
    rw [show i.addNat k = Fin.natAdd k i from Fin.ext (by simp [add_comm]), Fin.addCases_right]
  have i : 0 ⊢ᴵ[𝓢] some ((Matrix.conj fun i ↦ (ᵢ“!!(v i) = !!(w i)” : Propositionᵢ ℒₒᵣ)) 🡒
      rel r v 🡒 rel r w) := by
    simpa [σ, rew_rel, Matrix.hom_conj₂, Function.comp_def,
      Matrix.fun_eq_vec_two, e₁, e₂]
      using a.subst_of_allClosure (Fin.addCases v w)
  exact ((i.of_empty Γ).mp (derivable_conj h)).mp hr

/-! ## Replacement -/

variable {ξ : Type*} {n : ℕ} {ω₁ ω₂ : Rew ℒₒᵣ ξ n ℕ 0}

/-- Rewritings which derivably agree on the variables derivably agree on every term. -/
lemma Derivable.eq_term
    (hb : ∀ i, Γ ⊢ᴵ[𝓢] some ᵢ“!!(ω₁ #i) = !!(ω₂ #i)”)
    (hf : ∀ x, Γ ⊢ᴵ[𝓢] some ᵢ“!!(ω₁ &x) = !!(ω₂ &x)”) (t : Semiterm ℒₒᵣ ξ n) :
    Γ ⊢ᴵ[𝓢] some ᵢ“!!(ω₁ t) = !!(ω₂ t)” := by
  induction t with
  | bvar i => exact hb i
  | fvar x => exact hf x
  | func f v ih =>
    rw [Rew.func, Rew.func]
    exact Derivable.eq_func hEQ f ih

/-- Replacement of equals: rewritings which derivably agree on the variables may be exchanged in a
derivable succedent. -/
lemma Derivable.replace [RewriteClosedᵢ 𝓢.inductionClass]
    (hb : ∀ i, Γ ⊢ᴵ[𝓢] some ᵢ“!!(ω₁ #i) = !!(ω₂ #i)”)
    (hf : ∀ x, Γ ⊢ᴵ[𝓢] some ᵢ“!!(ω₁ &x) = !!(ω₂ &x)”) (φ : Semiformulaᵢ ℒₒᵣ ξ n)
    (h : Γ ⊢ᴵ[𝓢] some (ω₁ ▹ φ)) : Γ ⊢ᴵ[𝓢] some (ω₂ ▹ φ) := by
  induction φ using Semiformulaᵢ.rec' generalizing Γ with
  | hRel r v =>
    rw [rew_rel] at h ⊢
    exact Derivable.eq_rel hEQ r (fun i ↦ Derivable.eq_term hEQ hb hf (v i)) h
  | hFalsum => simpa using h
  | hAnd φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_and] at h ⊢
    obtain ⟨d₁⟩ := ihφ hb hf (h.trans_lj (LJ.Derivation.andLeft (LJ.Derivation.eta _)))
    obtain ⟨d₂⟩ := ihψ hb hf (h.trans_lj (LJ.Derivation.andRight (LJ.Derivation.eta _)))
    exact ⟨d₁.positiveAnd d₂⟩
  | hOr φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_or] at h ⊢
    apply h.cut
    have h₁ := ihφ (Γ := Γ + ⦃ω₁ ▹ φ⦄) (fun i ↦ (hb i).weaken _) (fun x ↦ (hf x).weaken _)
      (.assumption _ _)
    have h₂ := ihψ (Γ := Γ + ⦃ω₁ ▹ ψ⦄) (fun i ↦ (hb i).weaken _) (fun x ↦ (hf x).weaken _)
      (.assumption _ _)
    obtain ⟨d₁⟩ := h₁
    obtain ⟨d₂⟩ := h₂
    exact ⟨d₁.positiveOrLeft.negativeOr d₂.positiveOrRight⟩
  | hImp φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_imply] at h ⊢
    have hb' i := (hb i).weaken ⦃ω₂ ▹ φ⦄
    have hf' x := (hf x).weaken ⦃ω₂ ▹ φ⦄
    have h₁ := ihφ (ω₁ := ω₂) (ω₂ := ω₁) (fun i ↦ (hb' i).eq_symm hEQ)
      (fun x ↦ (hf' x).eq_symm hEQ) (.assumption Γ _)
    obtain ⟨d⟩ := ihψ hb' hf' ((h.weaken _).mp h₁)
    exact ⟨d.positiveImply⟩
  | hAll φ ih =>
    simp only [Rewriting.app_all] at h ⊢
    have h₀ : Γ⁺ ⊢ᴵ[𝓢] some (∀¹ Rewriting.shift (ω₁.q ▹ φ)) := by
      simpa only [LJ.Head.shift_some, Rewriting.app_all, Rew.q_shift] using h.shift
    have h₁ : Γ⁺ ⊢ᴵ[𝓢] some (free (ω₁.q ▹ φ)) := by
      rw [← app_subst_fbar_zero_comp_shift_eq_free]
      exact h₀.trans_lj <| LJ.Derivation.specialize (LJ.Derivation.eta _) &0
    rw [← TransitiveRewriting.comp_app] at h₁
    have h₂ := ih (Γ := Γ⁺) (ω₁ := Rew.free.comp ω₁.q) (ω₂ := Rew.free.comp ω₂.q)
      (Fin.cases (by simpa [Rew.comp_app] using derivable_eq_refl hEQ Γ⁺ &0)
        fun i ↦ by simpa [Rew.comp_app] using (hb i).shift)
      (fun x ↦ by simpa [Rew.comp_app] using (hf x).shift) h₁
    rw [TransitiveRewriting.comp_app] at h₂
    obtain ⟨d⟩ := h₂
    exact ⟨d.positiveForall⟩
  | hExs φ ih =>
    simp only [Rewriting.app_exs] at h ⊢
    apply h.cut
    have h₁ := ih (Γ := Γ⁺ + ⦃free (ω₁.q ▹ φ)⦄) (ω₁ := Rew.free.comp ω₁.q)
      (ω₂ := Rew.free.comp ω₂.q)
      (Fin.cases (by simpa [Rew.comp_app] using derivable_eq_refl hEQ _ &0)
        fun i ↦ by simpa [Rew.comp_app] using (hb i).shift.weaken _)
      (fun x ↦ by simpa [Rew.comp_app] using (hf x).shift.weaken _)
      (by rw [TransitiveRewriting.comp_app]; exact .assumption _ _)
    rw [TransitiveRewriting.comp_app] at h₁
    have h₂ : Γ⁺ + ⦃free (ω₁.q ▹ φ)⦄ ⊢ᴵ[𝓢] some ((Rewriting.shift (ω₂.q ▹ φ))/[&0]) := by
      rwa [app_subst_fbar_zero_comp_shift_eq_free]
    obtain ⟨d⟩ := h₂
    exact ⟨(d.positiveExists.cast rfl (by simp)).negativeExists⟩

/-- Replacement of equals in sentences: closed instances of a formula at provably equal closed
terms are provable from each other. -/
lemma provable_replace [RewriteClosedᵢ 𝓢.inductionClass] {τ₁ τ₂ : Rew ℒₒᵣ ξ n Empty 0}
    (hb : ∀ i, 𝓢 ⊢ ᵢ“!!(τ₁ #i) = !!(τ₂ #i)”) (hf : ∀ x, 𝓢 ⊢ ᵢ“!!(τ₁ &x) = !!(τ₂ &x)”)
    (φ : Semiformulaᵢ ℒₒᵣ ξ n) (h : 𝓢 ⊢ τ₁ ▹ φ) : 𝓢 ⊢ τ₂ ▹ φ := by
  have e (τ : Rew ℒₒᵣ ξ n Empty 0) :
      (Rewriting.emb (τ ▹ φ) : Propositionᵢ ℒₒᵣ) = (Rew.emb.comp τ) ▹ φ :=
    (TransitiveRewriting.comp_app ..).symm
  rw [provable_iff_derivable, e] at h ⊢
  apply Derivable.replace hEQ _ _ φ h
  · intro i
    simpa [provable_iff_derivable, Rew.comp_app] using hb i
  · intro x
    simpa [provable_iff_derivable, Rew.comp_app] using hf x

omit hEQ in
private lemma derivable_of_conj {k : ℕ} {χ : Fin k → Propositionᵢ ℒₒᵣ}
    (h : Γ ⊢ᴵ[𝓢] some (Matrix.conj χ)) (i : Fin k) : Γ ⊢ᴵ[𝓢] some (χ i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact h.and_left
    | succ i => exact ih (χ := Matrix.vecTail χ) h.and_right i

/-- Replacement of equals as a single sentence: instances of a formula at terms which are equal are
equivalent. -/
lemma provable_allClosure_eq_imp_subst_iff [RewriteClosedᵢ 𝓢.inductionClass] {m : ℕ}
    (φ : Semisentenceᵢ ℒₒᵣ n) (s t : Fin n → ClosedSemiterm ℒₒᵣ m) :
    𝓢 ⊢ ∀¹* ((Matrix.conj fun i ↦ (ᵢ“!!(s i) = !!(t i)” : Semisentenceᵢ ℒₒᵣ m)) 🡒
      (φ ⇜ s 🡘 φ ⇜ t)) := by
  rw [provable_iff_derivable, Rewriting.emb_allClosure]
  apply Derivable.allClosure_of_subst_fvar
  set ω : Rew ℒₒᵣ Empty m ℕ 0 := (Rew.subst fun i : Fin m ↦ &(i : ℕ)).comp Rew.emb
  have e (χ : Semisentenceᵢ ℒₒᵣ m) :
      (Rewriting.emb χ : Semipropositionᵢ ℒₒᵣ m) ⇜ (fun i : Fin m ↦ &(i : ℕ)) = ω ▹ χ :=
    (TransitiveRewriting.comp_app ..).symm
  have eq (Δ : LJ.Sequent ℒₒᵣ)
      (h : Δ ⊢ᴵ[𝓢] some (ω ▹ Matrix.conj fun i ↦ (ᵢ“!!(s i) = !!(t i)” : Semisentenceᵢ ℒₒᵣ m)))
      (i : Fin n) : Δ ⊢ᴵ[𝓢] some ᵢ“!!(ω (s i)) = !!(ω (t i))” := by
    rw [Matrix.hom_conj₂] at h
    simpa using derivable_of_conj h i
  have eω (u : Fin n → ClosedSemiterm ℒₒᵣ m) : ω ▹ (φ ⇜ u) = (ω.comp (Rew.subst u)) ▹ φ :=
    (TransitiveRewriting.comp_app ..).symm
  rw [e]
  simp only [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff, eω]
  apply Derivable.imply_intro
  apply Derivable.and_intro <;> apply Derivable.imply_intro
  · apply Derivable.replace hEQ (ω₁ := ω.comp (Rew.subst s)) _ (fun x ↦ x.elim) φ
      (.assumption _ _)
    intro i
    simpa [Rew.comp_app] using eq _ (.of_mem (by simp)) i
  · apply Derivable.replace hEQ (ω₁ := ω.comp (Rew.subst t)) _ (fun x ↦ x.elim) φ
      (.assumption _ _)
    intro i
    simpa [Rew.comp_app] using (eq _ (.of_mem (by simp)) i).eq_symm hEQ

lemma derivable_allItr_imply_iff [RewriteClosedᵢ 𝓢.inductionClass] {k : ℕ}
    {φ θ : Semipropositionᵢ ℒₒᵣ (0 + k)} {t : Fin (0 + k) → SyntacticTerm ℒₒᵣ}
    (h₁ : Γ ⊢ᴵ[𝓢] some (φ ⇜ t))
    (h₂ : ∀ i, Γ ⊢ᴵ[𝓢] some (∀¹^[k] (φ 🡒 ᵢ“#i = !!(Rew.subst ![] (t i))”))) :
    Γ ⊢ᴵ[𝓢] some (∀¹^[k] (φ 🡒 θ) 🡘 θ ⇜ t) := by
  apply Derivable.and_intro <;> apply Derivable.imply_intro
  · rw [← allClosure_eq_allItr]
    have h := (Derivable.assumption (𝓢 := 𝓢) Γ (∀¹* (φ 🡒 θ))).subst_of_allClosure t
    simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply] at h
    exact h.mp <| h₁.weaken _
  · apply Derivable.allItr_iff.mpr
    intro f u
    rw [LogicalConnective.HomClass.map_imply]
    apply Derivable.imply_intro
    set Δ := (Γ + ⦃θ ⇜ t⦄).map (Rew.rewrite f ▹ ·) + ⦃Rew.bind u f ▹ φ⦄
    have h (i) : Δ ⊢ᴵ[𝓢] some ᵢ“!!(u i) = !!(Rew.rewrite f (t i))” := by
      have h := (Derivable.allItr_iff.mp ((h₂ i).weaken ⦃θ ⇜ t⦄) f u).weaken ⦃Rew.bind u f ▹ φ⦄
      rw [LogicalConnective.HomClass.map_imply] at h
      have e : (Rew.bind u f).comp (Rew.subst ![]) = Rew.rewrite f := by
        ext x
        · exact x.elim0
        · simp [Rew.comp_app]
      simpa [Δ, ← Rew.comp_app, e] using h.mp (.assumption _ _)
    have hθ : Δ ⊢ᴵ[𝓢] some (((Rew.rewrite f).comp (Rew.subst t)) ▹ θ) := by
      apply Derivable.of_mem
      simp [Δ, TransitiveRewriting.comp_app, Rewriting.subst]
    apply Derivable.replace hEQ _ (fun x ↦ by simp [hEQ, Rew.comp_app]) _ hθ
    intro i
    simpa [Rew.comp_app] using (h i).eq_symm hEQ

end FFL.FirstOrder.Arithmetic.InductionCalculus
