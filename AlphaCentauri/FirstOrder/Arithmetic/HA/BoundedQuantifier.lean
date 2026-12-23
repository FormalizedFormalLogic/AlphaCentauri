module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.Decidable
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Eq

@[expose] public section
/-!
# Bounded universal quantifiers in `𝗛𝗔`

Derivability in `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]` of facts on atoms and on universal quantifiers bounded
by a term.
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting InductionCalculus

namespace HeytingArithmetic

/-! ## Instances of the facts about `𝗶𝗣𝗔⁻` -/

private lemma equality_subset_theory : 𝗘𝗤ᵢ ℒₒᵣ ⊆ (𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]).theory :=
  fun σ h ↦ .equal σ h

private lemma derivable_of_provable_allClosure {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k}
    (h : 𝗶𝗣𝗔⁻ ⊢ ∀¹* φ) (Γ : LJ.Sequent ℒₒᵣ) (w : Fin k → SyntacticTerm ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ k) ⇜ w) := by
  have h' : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some (∀¹* (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ k)) := by
    simpa using InductionCalculus.provable_iff_derivable.mp <|
      InductionCalculus.provable_of_provable (D := fun _ ↦ True) h
  exact (h'.subst_of_allClosure w).of_empty Γ

private lemma swap_eq (v : Fin 2 → SyntacticTerm ℒₒᵣ) :
    (fun i ↦ (Rew.subst ![v 1, v 0])
      ((Rew.emb : Rew ℒₒᵣ Empty 2 ℕ 2) (![#1, #0] i))) = ![v 0, v 1] := by
  funext i
  cases i using Fin.cases <;> simp

@[simp, grind .]
lemma derivable_rel_or_not_rel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (v : Fin k → SyntacticTerm ℒₒᵣ) (Γ : LJ.Sequent ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (rel r v ⋎ ∼rel r v) := by
  cases r with
  | eq =>
    rw [show v = ![v 0, v 1] from Matrix.fun_eq_vec_two v]
    change Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some (rel Language.Eq.eq ![v 0, v 1] ⋎ ∼rel Language.Eq.eq ![v 0, v 1])
    have := derivable_of_provable_allClosure (k := 2) (φ := ᵢ“y x. x = y ∨ ¬x = y”)
      (by simp [allClosure_succ]) Γ
      ![v 1, v 0]
    simpa [Rewriting.subst, rew_rel, swap_eq] using this
  | lt =>
    rw [show v = ![v 0, v 1] from Matrix.fun_eq_vec_two v]
    change Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some (rel Language.LT.lt ![v 0, v 1] ⋎ ∼rel Language.LT.lt ![v 0, v 1])
    have := derivable_of_provable_allClosure (k := 2) (φ := ᵢ“y x. x < y ∨ ¬x < y”)
      (by simp [allClosure_succ]) Γ
      ![v 1, v 0]
    simpa [Rewriting.subst, rew_rel, swap_eq] using this

private lemma derivable_not_lt_zero (t : SyntacticTerm ℒₒᵣ) (Γ : LJ.Sequent ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (∼ᵢ“!!t < 0”) := by
  have := derivable_of_provable_allClosure (k := 1) (φ := ᵢ“x. ¬x < 0”)
    (by simp [allClosure_succ]) Γ ![t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

private lemma derivable_lt_succ_self (t : SyntacticTerm ℒₒᵣ) (Γ : LJ.Sequent ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ᵢ“!!t < !!t + 1” := by
  have := derivable_of_provable_allClosure (k := 1) (φ := ᵢ“x. x < x + 1”)
    (by simp [allClosure_succ]) Γ ![t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

private lemma derivable_lt_succ_of_lt (t u : SyntacticTerm ℒₒᵣ) (Γ : LJ.Sequent ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((ᵢ“!!t < !!u” : Propositionᵢ ℒₒᵣ) 🡒 ᵢ“!!t < !!u + 1”) := by
  have := derivable_of_provable_allClosure (k := 2) (φ := ᵢ“u x. x < u → x < u + 1”)
    (by simp [allClosure_succ]) Γ ![u, t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

private lemma derivable_lt_or_eq_of_lt_succ (t u : SyntacticTerm ℒₒᵣ) (Γ : LJ.Sequent ℒₒᵣ) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some ((ᵢ“!!t < !!u + 1” : Propositionᵢ ℒₒᵣ) 🡒 ᵢ“!!t < !!u ∨ !!t = !!u”) := by
  have := derivable_of_provable_allClosure (k := 2) (φ := ᵢ“u x. x < u + 1 → x < u ∨ x = u”)
    (by simp [allClosure_succ])
    Γ ![u, t]
  simpa [Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two] using this

/-! ## Bounded universal quantifiers -/

/-- The matrix of the universal quantifier bounded by `t`. -/
abbrev ballMatrix (t : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    Semipropositionᵢ ℒₒᵣ 1 :=
  ᵢ“x. x < !!(Rew.bShift t)” 🡒 ψ

@[simp, grind =]
lemma free_ballMatrix (t : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    free (ballMatrix t ψ) = ᵢ“&0 < !!(Rew.shift t)” 🡒 free ψ := by
  have e : (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0) (Rew.bShift t) = Rew.shift t := by
    rw [← Rew.comp_app, Rew.bShift_free_eq_shift]
  simp [ballMatrix, rew_rel, Matrix.fun_eq_vec_two, e]

@[simp, grind =]
private lemma subst_ballMatrix (t s : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    (ballMatrix t ψ)/[s] = ᵢ“!!s < !!t” 🡒 ψ/[s] := by
  simp [ballMatrix, Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two]

@[simp, grind =]
private lemma shift_ballMatrix (t : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    shift (ballMatrix t ψ) = ballMatrix (Rew.shift t) (shift ψ) := by
  have e : (Rew.shift : Rew ℒₒᵣ ℕ 1 ℕ 1) (Rew.bShift t) = Rew.bShift (Rew.shift t) := by
    rw [← Rew.q_shift, Rew.q_comp_bShift_app]
  simp [ballMatrix, rew_rel, Matrix.fun_eq_vec_two, e]

variable (φ : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ)

/-- The universal quantification bounded by `t` of `(φ 🡒 A) 🡒 A`, where `A` does not depend on
the bound variable. -/
abbrev ballDNHyp (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  ∀¹ ballMatrix t ((φ 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A)

private abbrev ballDN (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  ballDNHyp φ A t 🡒 ((∀¹ ballMatrix t φ) 🡒 A) 🡒 A

private lemma derivable_ballDN_zero : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A ‘0’) := by
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  apply Derivable.mp (φ := ∀¹ ballMatrix ‘0’ φ) (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
  apply Derivable.all_intro
  rw [free_ballMatrix]
  apply Derivable.imply_intro
  apply Derivable.trans_lj (φ := ⊥) _ LJ.Derivation.falsum.weakeningRight
  apply Derivable.mp (φ := ᵢ“&0 < 0”) _ (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
  simpa [neg_def] using derivable_not_lt_zero &0 _

private lemma derivable_ballDN_succ (a : SyntacticTerm ℒₒᵣ) :
    ⦃ballDN φ A a⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A ‘!!a + 1’) := by
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  set Γ : LJ.Sequent ℒₒᵣ := ⦃ballDN φ A a⦄ + ⦃ballDNHyp φ A ‘!!a + 1’⦄ +
    ⦃(∀¹ ballMatrix ‘!!a + 1’ φ) 🡒 A⦄ with hΓ
  have hH : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDNHyp φ A ‘!!a + 1’) := .of_mem (by simp [hΓ])
  have hK : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some ((∀¹ ballMatrix ‘!!a + 1’ φ) 🡒 A) := .of_mem (by simp [hΓ])
  have hB : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A a) := .of_mem (by simp [hΓ])
  have hHa : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDNHyp φ A a) := by
    apply Derivable.all_intro
    rw [free_ballMatrix]
    apply Derivable.imply_intro
    have h := (hH.shift.weaken ⦃ᵢ“&0 < !!(Rew.shift a)”⦄)
    rw [LJ.Head.shift_some, ballDNHyp, Rewriting.app_all, Rew.q_shift] at h
    have h := h.all_elim &0
    rw [app_subst_fbar_zero_comp_shift_eq_free, free_ballMatrix] at h
    rw [show Rew.shift ‘!!a + 1’ = ‘!!(Rew.shift a) + 1’ by simp] at h
    apply h.mp
    exact .mp (derivable_lt_succ_of_lt &0 (Rew.shift a) _)
      (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
  apply (hB.mp hHa).mp
  apply Derivable.imply_intro
  have hna : Γ + ⦃∀¹ ballMatrix a φ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ/[a] 🡒 A) 🡒 A) := by
    have h := (hH.weaken ⦃∀¹ ballMatrix a φ⦄).all_elim a
    rw [subst_ballMatrix] at h
    simpa [Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_bShift_eq_id]
      using h.mp (derivable_lt_succ_self a _)
  apply hna.mp
  apply Derivable.imply_intro
  apply Derivable.mp (hK.weaken _ |>.weaken _)
  apply Derivable.all_intro
  rw [free_ballMatrix]
  apply Derivable.imply_intro
  set Δ : LJ.Sequent ℒₒᵣ := (Γ + ⦃∀¹ ballMatrix a φ⦄ + ⦃φ/[a]⦄)⁺ +
    ⦃ᵢ“&0 < !!(Rew.shift ‘!!a + 1’)”⦄ with hΔ
  have hlt : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ᵢ“&0 < !!(Rew.shift a) + 1” :=
    .of_mem (by simp [hΔ, Matrix.fun_eq_vec_two])
  have hL : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (∀¹ ballMatrix (Rew.shift a) (shift φ)) := by
    exact .of_mem <| Multiset.mem_add.mpr <| .inl <| Multiset.mem_map.mpr
      ⟨∀¹ ballMatrix a φ, by simp, by rw [Rewriting.app_all, Rew.q_shift, shift_ballMatrix]⟩
  have ha : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (shift (φ/[a])) :=
    .of_mem (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ (by simp))))
  apply Derivable.or_elim ((derivable_lt_or_eq_of_lt_succ &0 (Rew.shift a) _).mp hlt)
  · have h := (hL.weaken ⦃ᵢ“&0 < !!(Rew.shift a)”⦄).all_elim &0
    rw [subst_ballMatrix, app_subst_fbar_zero_comp_shift_eq_free] at h
    exact h.mp (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
  · have e : shift (φ/[a]) = (shift φ)/[Rew.shift a] := by
      have e' : (Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0).comp (Rew.subst ![a]) =
          (Rew.subst ![Rew.shift a]).comp Rew.shift := by
        ext x
        · simp [Rew.comp_app]
        · simp [Rew.comp_app]
      simp only [Rewriting.shift, Rewriting.subst, ← TransitiveRewriting.comp_app, e']
    rw [← app_subst_fbar_zero_comp_shift_eq_free]
    rw [e] at ha
    apply Derivable.replace equality_subset_theory (ω₁ := Rew.subst ![Rew.shift a])
      (ω₂ := Rew.subst ![&0]) _ _ _ (ha.weaken _)
    · intro i
      have h : Δ + ⦃ᵢ“&0 = !!(Rew.shift a)”⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some ᵢ“&0 = !!(Rew.shift a)” :=
        .assumption _ _
      simpa [Fin.eq_zero i] using h.eq_symm equality_subset_theory
    · intro x
      simpa using derivable_eq_refl equality_subset_theory _ &x

/-- The induction formula whose instance at `t` is `ballDN φ A t`. -/
private abbrev ballDNFormula : Semipropositionᵢ ℒₒᵣ 1 :=
  (∀¹ (ᵢ“x u. x < u” 🡒 (φ ⇜ ![#0] 🡒 A ⇜ ![]) 🡒 A ⇜ ![])) 🡒
    ((∀¹ (ᵢ“x u. x < u” 🡒 φ ⇜ ![#0])) 🡒 A ⇜ ![]) 🡒 A ⇜ ![]

@[simp, grind =]
private lemma subst_ballDNFormula (s : SyntacticTerm ℒₒᵣ) :
    (ballDNFormula φ A)/[s] = ballDN φ A s := by
  have e₁ : (Rew.subst ![s]).q.comp (Rew.subst ![#0]) = (Rew.id : Rew ℒₒᵣ ℕ 1 ℕ 1) := by
    ext x
    · simp [Rew.comp_app]
    · simp [Rew.comp_app]
  have e₂ : (Rew.subst ![s]).q.comp (Rew.subst ![]) = (Rew.bShift : Rew ℒₒᵣ ℕ 0 ℕ 1) := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  have e₃ : (Rew.subst ![s]).comp (Rew.subst ![]) = (Rew.id : Rew ℒₒᵣ ℕ 0 ℕ 0) := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  have e₄ : (Rew.subst ![s]).q #1 = Rew.bShift s := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Rew.q_bvar_succ]
    simp
  simp [ballDNFormula, ballDN, ballDNHyp, ballMatrix, Rewriting.subst,
    ← TransitiveRewriting.comp_app, e₁, e₂, e₃, e₄, rew_rel, Matrix.fun_eq_vec_two]

@[simp, grind =]
private lemma shift_ballDNFormula :
    shift (ballDNFormula φ A) = ballDNFormula (shift φ) (shift A) := by
  have e₁ : (Rew.shift : Rew ℒₒᵣ ℕ 2 ℕ 2).comp (Rew.subst ![#0]) =
      (Rew.subst ![#0]).comp Rew.shift := by
    ext x
    · simp [Rew.comp_app]
    · simp [Rew.comp_app]
  have e₂ : (Rew.shift : Rew ℒₒᵣ ℕ 2 ℕ 2).comp (Rew.subst ![]) =
      (Rew.subst ![]).comp Rew.shift := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  have e₃ : (Rew.shift : Rew ℒₒᵣ ℕ 1 ℕ 1).comp (Rew.subst ![]) =
      (Rew.subst ![]).comp (Rew.shift : Rew ℒₒᵣ ℕ 0 ℕ 0) := by
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  simp [ballDNFormula, Rewriting.shift, Rewriting.subst, ← TransitiveRewriting.comp_app, e₁, e₂,
    e₃, rew_rel, Matrix.fun_eq_vec_two]

private lemma derivable_ballDN (t : SyntacticTerm ℒₒᵣ) :
    0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A t) := by
  have step : (0 : LJ.Sequent ℒₒᵣ)⁺ + ⦃free (ballDNFormula φ A)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some ((shift (ballDNFormula φ A))/[‘&0 + 1’]) := by
    rw [← app_subst_fbar_zero_comp_shift_eq_free, shift_ballDNFormula, subst_ballDNFormula,
      subst_ballDNFormula]
    simpa using derivable_ballDN_succ (shift φ) (shift A) &0
  have base : (0 : LJ.Sequent ℒₒᵣ) ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some ((ballDNFormula φ A)/[‘0’]) := by
    rw [subst_ballDNFormula]
    exact derivable_ballDN_zero φ A
  obtain ⟨d₀⟩ := base
  obtain ⟨d⟩ := step
  rw [← subst_ballDNFormula]
  exact ⟨.ind _ trivial t d₀ d⟩

/-- If `(φ 🡒 A) 🡒 A` holds for all numbers below `t`, then `(B 🡒 A) 🡒 A` holds, where `B` says that
`φ` holds for all numbers below `t`. -/
lemma derivable_ball_dn (φ : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ)
    (t : SyntacticTerm ℒₒᵣ) :
    ⦃ballDNHyp φ A t⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (((∀¹ ballMatrix t φ) 🡒 A) 🡒 A) :=
  ((derivable_ballDN φ A t).of_empty _).mp (.of_mem (by simp))

/-- A universal quantifier bounded by `s` gives the universal quantifier of the disjunction of the
negated bound and the matrix. -/
@[grind →]
lemma derivable_all_not_lt_or {Γ : LJ.Sequent ℒₒᵣ} {θ : Semipropositionᵢ ℒₒᵣ 1}
    {s : SyntacticTerm ℒₒᵣ}
    (h : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (∀¹ ballMatrix s θ)) :
    Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ)) := by
  apply Derivable.all_intro
  have e : free (∼(ᵢ“x. x < !!(Rew.bShift s)” : Semipropositionᵢ ℒₒᵣ 1) ⋎ θ) =
      ∼ᵢ“&0 < !!(Rew.shift s)” ⋎ free θ := by
    have e : (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0) (Rew.bShift s) = Rew.shift s := by
      rw [← Rew.comp_app, Rew.bShift_free_eq_shift]
    simp [rew_rel, Matrix.fun_eq_vec_two, e]
  rw [e]
  apply Derivable.or_elim (derivable_rel_or_not_rel Language.LT.lt ![&0, Rew.shift s] _) _
    (.or_intro_left (.assumption _ _))
  apply Derivable.or_intro_right
  have hb : Γ⁺ + ⦃ᵢ“&0 < !!(Rew.shift s)”⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some (∀¹ ballMatrix (Rew.shift s) (shift θ)) := by
    have h' := h.shift
    rw [LJ.Head.shift_some, Rewriting.app_all, Rew.q_shift, shift_ballMatrix] at h'
    exact h'.weaken _
  have hb' := hb.all_elim &0
  rw [subst_ballMatrix, app_subst_fbar_zero_comp_shift_eq_free] at hb'
  exact hb'.mp (.assumption _ _)

/-! ## Universal closures -/

/-- `𝗛𝗔` proves a universal closure if its instance at pairwise distinct free variables is
derivable. -/
@[grind →]
lemma provable_allClosure_of_derivable {k : ℕ} {χ : Semisentenceᵢ ℒₒᵣ k}
    (h : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some ((Rewriting.emb χ : Semipropositionᵢ ℒₒᵣ k) ⇜ fun i ↦ &(i : ℕ))) :
    𝗛𝗔 ⊢ ∀¹* χ := by
  apply provable_iff.mpr
  rw [InductionCalculus.provable_iff_derivable, Rewriting.emb_allClosure]
  exact h.allClosure_of_subst_fvar

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
