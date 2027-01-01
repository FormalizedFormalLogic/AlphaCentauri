module

public import AlphaCentauri.FirstOrder.LJ.Entailment
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Eq

@[expose] public section
/-!
# Replacement of equals

If a theory `T` contains `𝗘𝗤ᵢ L`, then terms which are derivably equal may be substituted for the
variables of a formula in every derivable succedent.
-/

namespace FFL.FirstOrder.Theoryᵢ

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting

variable {L : Language} [L.Eq] {T : Theoryᵢ L} {Γ : LJ.Sequent L}

/-! ## Equality -/

variable (hEQ : 𝗘𝗤ᵢ L ⊆ T)
include hEQ

private lemma derivable_of_isEqAxiom {σ : Sentenceᵢ L} (h : IsEqAxiomᵢ L σ) :
    0 ⊢ᴵ[T] some (σ : Propositionᵢ L) := .axm (hEQ h)

@[simp, grind .]
lemma derivable_eq_refl (Γ : LJ.Sequent L) (t : SyntacticTerm L) :
    Γ ⊢ᴵ[T] some ᵢ“!!t = !!t” := by
  have h : 0 ⊢ᴵ[T] some (∀¹* (ᵢ“#0 = #0” : Semipropositionᵢ L 1)) := by
    simpa [allClosure_succ, Theoryᵢ.Eq.refl] using derivable_of_isEqAxiom hEQ .refl
  simpa using (h.subst_of_allClosure ![t]).of_empty Γ

@[grind →]
lemma Derivable.eq_symm {t u : SyntacticTerm L} (h : Γ ⊢ᴵ[T] some ᵢ“!!t = !!u”) :
    Γ ⊢ᴵ[T] some ᵢ“!!u = !!t” := by
  have a : 0 ⊢ᴵ[T]
      some (∀¹* (ᵢ“#1 = #0 → #0 = #1” : Semipropositionᵢ L 2)) := by
    simpa [allClosure_succ, Theoryᵢ.Eq.symm, Matrix.fun_eq_vec_two]
      using derivable_of_isEqAxiom hEQ .symm
  have i : 0 ⊢ᴵ[T] some ((ᵢ“!!t = !!u” : Propositionᵢ L) 🡒 ᵢ“!!u = !!t”) := by
    simpa using a.subst_of_allClosure ![u, t]
  exact (i.of_empty Γ).mp h

@[grind →]
lemma Derivable.eq_trans {t u v : SyntacticTerm L} (h₁ : Γ ⊢ᴵ[T] some ᵢ“!!t = !!u”)
    (h₂ : Γ ⊢ᴵ[T] some ᵢ“!!u = !!v”) : Γ ⊢ᴵ[T] some ᵢ“!!t = !!v” := by
  have a : 0 ⊢ᴵ[T]
      some (∀¹* (ᵢ“#2 = #1 → #1 = #0 → #2 = #0” : Semipropositionᵢ L 3)) := by
    simpa [allClosure_succ, Theoryᵢ.Eq.trans, Matrix.fun_eq_vec_two]
      using derivable_of_isEqAxiom hEQ .trans
  have i : 0 ⊢ᴵ[T] some
      ((ᵢ“!!t = !!u” : Propositionᵢ L) 🡒 ᵢ“!!u = !!v” 🡒 ᵢ“!!t = !!v”) := by
    simpa using a.subst_of_allClosure ![v, u, t]
  exact ((i.of_empty Γ).mp h₁).mp h₂

omit [L.Eq] hEQ in
private lemma derivable_conj {k : ℕ} {χ : Fin k → Propositionᵢ L}
    (h : ∀ i, Γ ⊢ᴵ[T] some (χ i)) : Γ ⊢ᴵ[T] some (Matrix.conj χ) := by
  induction k with
  | zero => exact (Derivable.of_lj LJ.Derivation.verum).of_empty Γ
  | succ k ih =>
    exact (h 0).and_intro (ih (χ := Matrix.vecTail χ) fun i ↦ h i.succ)

lemma Derivable.eq_func {k : ℕ} (f : L.Func k) {v w : Fin k → SyntacticTerm L}
    (h : ∀ i, Γ ⊢ᴵ[T] some ᵢ“!!(v i) = !!(w i)”) :
    Γ ⊢ᴵ[T] some ᵢ“!!(Semiterm.func f v) = !!(Semiterm.func f w)” := by
  let σ : Semipropositionᵢ L (k + k) :=
    ᵢ“(⋀ i, #(i.addCast k) = #(i.addNat k)) →
      !!(Semiterm.func f fun i ↦ #(i.addCast k)) = !!(Semiterm.func f fun i ↦ #(i.addNat k))”
  have a : 0 ⊢ᴵ[T] some (∀¹* σ) := by
    simpa [σ, Theoryᵢ.Eq.funcExt, rew_rel, Matrix.hom_conj₂,
      Function.comp_def, Matrix.fun_eq_vec_two] using derivable_of_isEqAxiom hEQ (.funcExt f)
  have e₁ (i : Fin k) : Fin.addCases v w (i.addCast k) = v i := by
    rw [show i.addCast k = Fin.castAdd k i from Fin.ext rfl, Fin.addCases_left]
  have e₂ (i : Fin k) : Fin.addCases v w (i.addNat k) = w i := by
    rw [show i.addNat k = Fin.natAdd k i from Fin.ext (by simp [add_comm]), Fin.addCases_right]
  have i : 0 ⊢ᴵ[T] some ((Matrix.conj fun i ↦ (ᵢ“!!(v i) = !!(w i)” : Propositionᵢ L)) 🡒
      ᵢ“!!(Semiterm.func f v) = !!(Semiterm.func f w)”) := by
    simpa [σ, rew_rel, Matrix.hom_conj₂, Function.comp_def,
      Matrix.fun_eq_vec_two, e₁, e₂]
      using a.subst_of_allClosure (Fin.addCases v w)
  exact (i.of_empty Γ).mp (derivable_conj h)

lemma Derivable.eq_rel {k : ℕ} (r : L.Rel k) {v w : Fin k → SyntacticTerm L}
    (h : ∀ i, Γ ⊢ᴵ[T] some ᵢ“!!(v i) = !!(w i)”) (hr : Γ ⊢ᴵ[T] some (rel r v)) :
    Γ ⊢ᴵ[T] some (rel r w) := by
  let σ : Semipropositionᵢ L (k + k) :=
    ᵢ“(⋀ i, #(i.addCast k) = #(i.addNat k)) →
      !!(Semiformulaᵢ.rel r fun i ↦ #(i.addCast k)) →
      !!(Semiformulaᵢ.rel r fun i ↦ #(i.addNat k))”
  have a : 0 ⊢ᴵ[T] some (∀¹* σ) := by
    simpa [σ, Theoryᵢ.Eq.relExt, rew_rel, Matrix.hom_conj₂,
      Function.comp_def, Matrix.fun_eq_vec_two] using derivable_of_isEqAxiom hEQ (.relExt r)
  have e₁ (i : Fin k) : Fin.addCases v w (i.addCast k) = v i := by
    rw [show i.addCast k = Fin.castAdd k i from Fin.ext rfl, Fin.addCases_left]
  have e₂ (i : Fin k) : Fin.addCases v w (i.addNat k) = w i := by
    rw [show i.addNat k = Fin.natAdd k i from Fin.ext (by simp [add_comm]), Fin.addCases_right]
  have i : 0 ⊢ᴵ[T] some ((Matrix.conj fun i ↦ (ᵢ“!!(v i) = !!(w i)” : Propositionᵢ L)) 🡒
      rel r v 🡒 rel r w) := by
    simpa [σ, rew_rel, Matrix.hom_conj₂, Function.comp_def,
      Matrix.fun_eq_vec_two, e₁, e₂]
      using a.subst_of_allClosure (Fin.addCases v w)
  exact ((i.of_empty Γ).mp (derivable_conj h)).mp hr

/-! ## Replacement -/

variable {ξ : Type*} {n : ℕ} {ω₁ ω₂ : Rew L ξ n ℕ 0}

/-- Rewritings which derivably agree on the variables derivably agree on every term. -/
lemma Derivable.eq_term
    (hb : ∀ i, Γ ⊢ᴵ[T] some ᵢ“!!(ω₁ #i) = !!(ω₂ #i)”)
    (hf : ∀ x, Γ ⊢ᴵ[T] some ᵢ“!!(ω₁ &x) = !!(ω₂ &x)”) (t : Semiterm L ξ n) :
    Γ ⊢ᴵ[T] some ᵢ“!!(ω₁ t) = !!(ω₂ t)” := by
  induction t with
  | bvar i => exact hb i
  | fvar x => exact hf x
  | func f v ih =>
    rw [Rew.func, Rew.func]
    exact Derivable.eq_func hEQ f ih

/-- Replacement of equals: rewritings which derivably agree on the variables may be exchanged in a
derivable succedent. -/
lemma Derivable.replace
    (hb : ∀ i, Γ ⊢ᴵ[T] some ᵢ“!!(ω₁ #i) = !!(ω₂ #i)”)
    (hf : ∀ x, Γ ⊢ᴵ[T] some ᵢ“!!(ω₁ &x) = !!(ω₂ &x)”) (φ : Semiformulaᵢ L ξ n)
    (h : Γ ⊢ᴵ[T] some (ω₁ ▹ φ)) : Γ ⊢ᴵ[T] some (ω₂ ▹ φ) := by
  induction φ using Semiformulaᵢ.rec' generalizing Γ with
  | hRel r v =>
    rw [rew_rel] at h ⊢
    exact Derivable.eq_rel hEQ r (fun i ↦ Derivable.eq_term hEQ hb hf (v i)) h
  | hFalsum => simpa using h
  | hAnd φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_and] at h ⊢
    exact (ihφ hb hf h.and_left).and_intro (ihψ hb hf h.and_right)
  | hOr φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_or] at h ⊢
    apply h.cut
    have h₁ := ihφ (Γ := Γ + ⦃ω₁ ▹ φ⦄) (fun i ↦ (hb i).weaken _) (fun x ↦ (hf x).weaken _)
      (.assumption _ _)
    have h₂ := ihψ (Γ := Γ + ⦃ω₁ ▹ ψ⦄) (fun i ↦ (hb i).weaken _) (fun x ↦ (hf x).weaken _)
      (.assumption _ _)
    apply (Derivable.assumption _ _).or_elim
    · exact .or_intro_left <| h₁.of_subset fun _ h ↦ by
        simp only [Multiset.mem_add] at h ⊢
        tauto
    · exact .or_intro_right <| h₂.of_subset fun _ h ↦ by
        simp only [Multiset.mem_add] at h ⊢
        tauto
  | hImp φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_imply] at h ⊢
    have hb' i := (hb i).weaken ⦃ω₂ ▹ φ⦄
    have hf' x := (hf x).weaken ⦃ω₂ ▹ φ⦄
    have h₁ := ihφ (ω₁ := ω₂) (ω₂ := ω₁) (fun i ↦ (hb' i).eq_symm hEQ)
      (fun x ↦ (hf' x).eq_symm hEQ) (.assumption Γ _)
    exact (ihψ hb' hf' ((h.weaken _).mp h₁)).imply_intro
  | hAll φ ih =>
    simp only [Rewriting.app_all] at h ⊢
    have h₁ := h.all_free
    rw [← TransitiveRewriting.comp_app] at h₁
    have h₂ := ih (Γ := Γ⁺) (ω₁ := Rew.free.comp ω₁.q) (ω₂ := Rew.free.comp ω₂.q)
      (Fin.cases (by simpa [Rew.comp_app] using derivable_eq_refl hEQ Γ⁺ &0)
        fun i ↦ by simpa [Rew.comp_app] using (hb i).shift)
      (fun x ↦ by simpa [Rew.comp_app] using (hf x).shift) h₁
    rw [TransitiveRewriting.comp_app] at h₂
    exact h₂.all_intro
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
    have h₂ : Γ⁺ + ⦃free (ω₁.q ▹ φ)⦄ ⊢ᴵ[T] some ((Rewriting.shift (ω₂.q ▹ φ))/[&0]) := by
      rwa [app_subst_fbar_zero_comp_shift_eq_free]
    apply Derivable.exs_left
    rw [LJ.Head.shift_some, Rewriting.app_exs, Rew.q_shift]
    exact .exs_intro &0 h₂

/-- Replacement of equals in sentences: closed instances of a formula at provably equal closed
terms are provable from each other. -/
lemma provable_replace {τ₁ τ₂ : Rew L ξ n Empty 0}
    (hb : ∀ i, T ⊢ ᵢ“!!(τ₁ #i) = !!(τ₂ #i)”) (hf : ∀ x, T ⊢ ᵢ“!!(τ₁ &x) = !!(τ₂ &x)”)
    (φ : Semiformulaᵢ L ξ n) (h : T ⊢ τ₁ ▹ φ) : T ⊢ τ₂ ▹ φ := by
  have e (τ : Rew L ξ n Empty 0) :
      (Rewriting.emb (τ ▹ φ) : Propositionᵢ L) = (Rew.emb.comp τ) ▹ φ :=
    (TransitiveRewriting.comp_app ..).symm
  rw [← derivable_zero_iff, e] at h ⊢
  apply Derivable.replace hEQ _ _ φ h
  · intro i
    simpa [← derivable_zero_iff, Rew.comp_app] using hb i
  · intro x
    simpa [← derivable_zero_iff, Rew.comp_app] using hf x

omit [L.Eq] hEQ in
private lemma derivable_of_conj {k : ℕ} {χ : Fin k → Propositionᵢ L}
    (h : Γ ⊢ᴵ[T] some (Matrix.conj χ)) (i : Fin k) : Γ ⊢ᴵ[T] some (χ i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact h.and_left
    | succ i => exact ih (χ := Matrix.vecTail χ) h.and_right i

/-- Replacement of equals as a single sentence: instances of a formula at terms which are equal are
equivalent. -/
lemma provable_allClosure_eq_imp_subst_iff {m : ℕ}
    (φ : Semisentenceᵢ L n) (s t : Fin n → ClosedSemiterm L m) :
    T ⊢ ∀¹* ((Matrix.conj fun i ↦ (ᵢ“!!(s i) = !!(t i)” : Semisentenceᵢ L m)) 🡒
      (φ ⇜ s 🡘 φ ⇜ t)) := by
  rw [← derivable_zero_iff, Rewriting.emb_allClosure]
  apply Derivable.allClosure_of_subst_fvar
  set ω : Rew L Empty m ℕ 0 := (Rew.subst fun i : Fin m ↦ &(i : ℕ)).comp Rew.emb
  have e (χ : Semisentenceᵢ L m) :
      (Rewriting.emb χ : Semipropositionᵢ L m) ⇜ (fun i : Fin m ↦ &(i : ℕ)) = ω ▹ χ :=
    (TransitiveRewriting.comp_app ..).symm
  have eq (Δ : LJ.Sequent L)
      (h : Δ ⊢ᴵ[T] some (ω ▹ Matrix.conj fun i ↦ (ᵢ“!!(s i) = !!(t i)” : Semisentenceᵢ L m)))
      (i : Fin n) : Δ ⊢ᴵ[T] some ᵢ“!!(ω (s i)) = !!(ω (t i))” := by
    rw [Matrix.hom_conj₂] at h
    simpa using derivable_of_conj h i
  have eω (u : Fin n → ClosedSemiterm L m) : ω ▹ (φ ⇜ u) = (ω.comp (Rew.subst u)) ▹ φ :=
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

lemma derivable_allItr_imply_iff {k : ℕ}
    {φ θ : Semipropositionᵢ L (0 + k)} {t : Fin (0 + k) → SyntacticTerm L}
    (h₁ : Γ ⊢ᴵ[T] some (φ ⇜ t))
    (h₂ : ∀ i, Γ ⊢ᴵ[T] some (∀¹^[k] (φ 🡒 ᵢ“#i = !!(Rew.subst ![] (t i))”))) :
    Γ ⊢ᴵ[T] some (∀¹^[k] (φ 🡒 θ) 🡘 θ ⇜ t) := by
  apply Derivable.and_intro <;> apply Derivable.imply_intro
  · rw [← allClosure_eq_allItr]
    have h := (Derivable.assumption (T := T) Γ (∀¹* (φ 🡒 θ))).subst_of_allClosure t
    simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply] at h
    exact h.mp <| h₁.weaken _
  · apply Derivable.allItr_iff.mpr
    intro f u
    rw [LogicalConnective.HomClass.map_imply]
    apply Derivable.imply_intro
    set Δ := (Γ + ⦃θ ⇜ t⦄).map (Rew.rewrite f ▹ ·) + ⦃Rew.bind u f ▹ φ⦄
    have h (i) : Δ ⊢ᴵ[T] some ᵢ“!!(u i) = !!(Rew.rewrite f (t i))” := by
      have h := (Derivable.allItr_iff.mp ((h₂ i).weaken ⦃θ ⇜ t⦄) f u).weaken ⦃Rew.bind u f ▹ φ⦄
      rw [LogicalConnective.HomClass.map_imply] at h
      have e : (Rew.bind u f).comp (Rew.subst ![]) = Rew.rewrite f := by
        ext x
        · exact x.elim0
        · simp [Rew.comp_app]
      simpa [Δ, ← Rew.comp_app, e] using h.mp (.assumption _ _)
    have hθ : Δ ⊢ᴵ[T] some (((Rew.rewrite f).comp (Rew.subst t)) ▹ θ) := by
      apply Derivable.of_mem
      simp [Δ, TransitiveRewriting.comp_app, Rewriting.subst]
    apply Derivable.replace hEQ _ (fun x ↦ by simp [hEQ, Rew.comp_app]) _ hθ
    intro i
    simpa [Rew.comp_app] using (h i).eq_symm hEQ

end FFL.FirstOrder.Theoryᵢ
