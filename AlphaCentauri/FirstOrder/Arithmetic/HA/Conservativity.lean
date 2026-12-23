module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Friedman
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.GödelGentzen
public import AlphaCentauri.FirstOrder.LJ.GödelGentzen
public import Foundation.FirstOrder.Arithmetic.R0.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.Decidable
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Eq
public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Friedman
public import Foundation.FirstOrder.Arithmetic.Basic.Hierarchy
public import Foundation.FirstOrder.LJ.GoedelGentzen

@[expose] public section
/-!
# Conservativity of `𝗣𝗔` over `𝗛𝗔`

If `𝗣𝗔` proves `∀ x, φ x → ψ x` for a `Σ₁` formula `ψ`, then `𝗛𝗔` proves the intuitionistic
reading of it. Hence `𝗣𝗔` is `Π₂`-conservative over `𝗛𝗔`, `𝗛𝗔` proves every true
`Σ₁` sentence, and `𝗛𝗔` is closed under Markov's rule for `Σ₁` formulas.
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

private lemma derivable_rel_or_not_rel {k : ℕ} (r : (ℒₒᵣ).Rel k)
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
private abbrev bounded (t : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    Semipropositionᵢ ℒₒᵣ 1 :=
  ᵢ“x. x < !!(Rew.bShift t)” 🡒 ψ

@[simp, grind =]
private lemma free_bounded (t : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    free (bounded t ψ) = ᵢ“&0 < !!(Rew.shift t)” 🡒 free ψ := by
  have e : (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0) (Rew.bShift t) = Rew.shift t := by
    rw [← Rew.comp_app, Rew.bShift_free_eq_shift]
  simp [bounded, rew_rel, Matrix.fun_eq_vec_two, e]

@[simp, grind =]
private lemma subst_bounded (t s : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    (bounded t ψ)/[s] = ᵢ“!!s < !!t” 🡒 ψ/[s] := by
  simp [bounded, Rewriting.subst, rew_rel, Matrix.fun_eq_vec_two]

@[simp, grind =]
private lemma shift_bounded (t : SyntacticTerm ℒₒᵣ) (ψ : Semipropositionᵢ ℒₒᵣ 1) :
    shift (bounded t ψ) = bounded (Rew.shift t) (shift ψ) := by
  have e : (Rew.shift : Rew ℒₒᵣ ℕ 1 ℕ 1) (Rew.bShift t) = Rew.bShift (Rew.shift t) := by
    rw [← Rew.q_shift, Rew.q_comp_bShift_app]
  simp [bounded, rew_rel, Matrix.fun_eq_vec_two, e]

variable (φ : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ)

private abbrev hyp (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  ∀¹ bounded t ((φ 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A)

private abbrev ballDN (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  hyp φ A t 🡒 ((∀¹ bounded t φ) 🡒 A) 🡒 A

private lemma derivable_ballDN_zero : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A ‘0’) := by
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  apply Derivable.mp (φ := ∀¹ bounded ‘0’ φ) (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
  apply Derivable.all_intro
  rw [free_bounded]
  apply Derivable.imply_intro
  apply Derivable.trans_lj (φ := ⊥) _ LJ.Derivation.falsum.weakeningRight
  apply Derivable.mp (φ := ᵢ“&0 < 0”) _ (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
  simpa [neg_def] using derivable_not_lt_zero &0 _

private lemma derivable_ballDN_succ (a : SyntacticTerm ℒₒᵣ) :
    ⦃ballDN φ A a⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A ‘!!a + 1’) := by
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  set Γ : LJ.Sequent ℒₒᵣ := ⦃ballDN φ A a⦄ + ⦃hyp φ A ‘!!a + 1’⦄ +
    ⦃(∀¹ bounded ‘!!a + 1’ φ) 🡒 A⦄ with hΓ
  have hH : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (hyp φ A ‘!!a + 1’) := .of_mem (by simp [hΓ])
  have hK : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some ((∀¹ bounded ‘!!a + 1’ φ) 🡒 A) := .of_mem (by simp [hΓ])
  have hB : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ballDN φ A a) := .of_mem (by simp [hΓ])
  have hHa : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (hyp φ A a) := by
    apply Derivable.all_intro
    rw [free_bounded]
    apply Derivable.imply_intro
    have h := (hH.shift.weaken ⦃ᵢ“&0 < !!(Rew.shift a)”⦄)
    rw [LJ.Head.shift_some, hyp, Rewriting.app_all, Rew.q_shift] at h
    have h := h.all_elim &0
    rw [app_subst_fbar_zero_comp_shift_eq_free, free_bounded] at h
    rw [show Rew.shift ‘!!a + 1’ = ‘!!(Rew.shift a) + 1’ by simp] at h
    apply h.mp
    exact .mp (derivable_lt_succ_of_lt &0 (Rew.shift a) _)
      (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
  apply (hB.mp hHa).mp
  apply Derivable.imply_intro
  have hna : Γ + ⦃∀¹ bounded a φ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ/[a] 🡒 A) 🡒 A) := by
    have h := (hH.weaken ⦃∀¹ bounded a φ⦄).all_elim a
    rw [subst_bounded] at h
    simpa [Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_bShift_eq_id]
      using h.mp (derivable_lt_succ_self a _)
  apply hna.mp
  apply Derivable.imply_intro
  apply Derivable.mp (hK.weaken _ |>.weaken _)
  apply Derivable.all_intro
  rw [free_bounded]
  apply Derivable.imply_intro
  set Δ : LJ.Sequent ℒₒᵣ := (Γ + ⦃∀¹ bounded a φ⦄ + ⦃φ/[a]⦄)⁺ +
    ⦃ᵢ“&0 < !!(Rew.shift ‘!!a + 1’)”⦄ with hΔ
  have hlt : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ᵢ“&0 < !!(Rew.shift a) + 1” :=
    .of_mem (by simp [hΔ, Matrix.fun_eq_vec_two])
  have hL : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (∀¹ bounded (Rew.shift a) (shift φ)) := by
    exact .of_mem <| Multiset.mem_add.mpr <| .inl <| Multiset.mem_map.mpr
      ⟨∀¹ bounded a φ, by simp, by rw [Rewriting.app_all, Rew.q_shift, shift_bounded]⟩
  have ha : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (shift (φ/[a])) :=
    .of_mem (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ (by simp))))
  apply Derivable.or_elim ((derivable_lt_or_eq_of_lt_succ &0 (Rew.shift a) _).mp hlt)
  · have h := (hL.weaken ⦃ᵢ“&0 < !!(Rew.shift a)”⦄).all_elim &0
    rw [subst_bounded, app_subst_fbar_zero_comp_shift_eq_free] at h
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
  simp [ballDNFormula, ballDN, hyp, bounded, Rewriting.subst, ← TransitiveRewriting.comp_app, e₁,
    e₂, e₃, e₄, rew_rel, Matrix.fun_eq_vec_two]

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

private lemma derivable_ball_dn (φ : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ)
    (t : SyntacticTerm ℒₒᵣ) :
    ⦃hyp φ A t⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (((∀¹ bounded t φ) 🡒 A) 🡒 A) :=
  ((derivable_ballDN φ A t).of_empty _).mp (.of_mem (by simp))

/-! ## `Σ₁` formulas -/

private lemma derivable_dn_of_friedman_rel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (v : Fin k → SyntacticTerm ℒₒᵣ) (A : Propositionᵢ ℒₒᵣ) :
    ⦃((rel r v ⋎ A) 🡒 A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((rel r v 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  apply Derivable.mp (φ := (rel r v ⋎ A) 🡒 A) (.of_mem (Multiset.mem_add.mpr (.inl (by simp))))
  apply Derivable.imply_intro
  apply Derivable.or_elim
    (.of_mem (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)))) _ (.assumption _ _)
  exact .mp (φ := rel r v) (.of_mem (by simp)) (.assumption _ _)

private lemma derivable_dn_of_friedman_nrel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (v : Fin k → SyntacticTerm ℒₒᵣ) (A : Propositionᵢ ℒₒᵣ) :
    ⦃(rel r v ⋎ A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((∼rel r v 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  apply Derivable.or_elim (derivable_rel_or_not_rel r v _)
  · exact .mp (φ := rel r v ⋎ A) (.of_mem (by simp)) (.or_intro_left (.assumption _ _))
  · exact .mp (φ := ∼rel r v) (.of_mem (by simp)) (.assumption _ _)

private lemma derivable_dn_of_friedman_and {X Y φ ψ A : Propositionᵢ ℒₒᵣ}
    (hφ : ⦃X⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ 🡒 A) 🡒 A))
    (hψ : ⦃Y⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((ψ 🡒 A) 🡒 A)) :
    ⦃X ⋏ Y⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ ⋏ ψ 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  have hX : ⦃X ⋏ Y⦄ + ⦃φ ⋏ ψ 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (X ⋏ Y) :=
    .of_mem (Multiset.mem_add.mpr (.inl (by simp)))
  apply Derivable.mp (hX.and_left.cutOne hφ)
  apply Derivable.imply_intro
  apply Derivable.mp ((hX.and_right.weaken _).cutOne hψ)
  apply Derivable.imply_intro
  exact .mp (φ := φ ⋏ ψ) (.of_mem (by simp)) <| .and_intro (.of_mem (by simp)) (.assumption _ _)

private lemma derivable_dn_of_friedman_or {X Y φ ψ A : Propositionᵢ ℒₒᵣ}
    (hφ : ⦃X⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ 🡒 A) 🡒 A))
    (hψ : ⦃Y⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((ψ 🡒 A) 🡒 A)) :
    ⦃(X 🡒 A) ⋏ (Y 🡒 A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ ⋎ ψ 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  apply Derivable.mp (φ := (X 🡒 A) ⋏ (Y 🡒 A)) (.of_mem (Multiset.mem_add.mpr (.inl (by simp))))
  apply Derivable.and_intro
  · apply Derivable.imply_intro
    apply Derivable.mp ((Derivable.assumption _ _).cutOne hφ)
    apply Derivable.imply_intro
    exact .mp (φ := φ ⋎ ψ) (.of_mem (by simp)) (.or_intro_left (.assumption _ _))
  · apply Derivable.imply_intro
    apply Derivable.mp ((Derivable.assumption _ _).cutOne hψ)
    apply Derivable.imply_intro
    exact .mp (φ := φ ⋎ ψ) (.of_mem (by simp)) (.or_intro_right (.assumption _ _))

private lemma derivable_dn_of_friedman_exs {φ : Semipropositionᵢ ℒₒᵣ 1}
    {X : Semipropositionᵢ ℒₒᵣ 1} {A : Propositionᵢ ℒₒᵣ}
    (h : ⦃(free X)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((free φ 🡒 shift A) 🡒 shift A)) :
    ⦃∀¹ (X 🡒 Rew.bShift ▹ A) 🡒 A⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((∃¹ φ 🡒 A) 🡒 A) := by
  apply Derivable.imply_intro
  apply Derivable.mp (φ := ∀¹ (X 🡒 Rew.bShift ▹ A))
    (.of_mem (Multiset.mem_add.mpr (.inl (by simp))))
  apply Derivable.all_intro
  simp only [LogicalConnective.HomClass.map_imply, free_bShift]
  apply Derivable.imply_intro
  apply Derivable.mp ((Derivable.assumption _ _).cutOne h)
  apply Derivable.imply_intro
  apply Derivable.mp (φ := shift (∃¹ φ))
  · exact .of_mem <| Multiset.mem_add.mpr <| .inl <| Multiset.mem_add.mpr <| .inl <|
      Multiset.mem_map.mpr ⟨∃¹ φ 🡒 A, by simp, by simp⟩
  · rw [Rewriting.app_exs, Rew.q_shift]
    apply Derivable.exs_intro &0
    rw [app_subst_fbar_zero_comp_shift_eq_free]
    exact .assumption _ _

private lemma derivable_dn_of_friedman_ball {θ X : Semipropositionᵢ ℒₒᵣ 1}
    {A : Propositionᵢ ℒₒᵣ} {s : SyntacticTerm ℒₒᵣ}
    (h : ⦃(free X)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((free θ 🡒 shift A) 🡒 shift A)) :
    ⦃∀¹ ((((ᵢ“x. x < !!(Rew.bShift s)” ⋎ Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) ⋏
      (X 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A)⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
        some ((∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ) 🡒 A) 🡒 A) := by
  set χ : Propositionᵢ ℒₒᵣ :=
    ∀¹ ((((ᵢ“x. x < !!(Rew.bShift s)” ⋎ Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) ⋏
      (X 🡒 Rew.bShift ▹ A) 🡒 Rew.bShift ▹ A) with hχ
  apply Derivable.imply_intro
  set Γ : LJ.Sequent ℒₒᵣ := ⦃χ⦄ + ⦃∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ) 🡒 A⦄ with hΓ
  have hH : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (hyp θ A s) := by
    apply Derivable.all_intro
    rw [free_bounded]
    simp only [LogicalConnective.HomClass.map_imply, free_bShift]
    apply Derivable.imply_intro
    apply Derivable.imply_intro
    set Δ : LJ.Sequent ℒₒᵣ :=
      Γ⁺ + ⦃ᵢ“&0 < !!(Rew.shift s)”⦄ + ⦃free θ 🡒 shift A⦄ with hΔ
    have hχ' : Δ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (shift χ) :=
      .of_mem (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
        (Multiset.mem_map_of_mem _ (by simp [hΓ]))))))
    rw [hχ, Rewriting.app_all, Rew.q_shift] at hχ'
    have hbody := hχ'.all_elim &0
    rw [app_subst_fbar_zero_comp_shift_eq_free] at hbody
    have e : (Rew.free : Rew ℒₒᵣ ℕ 1 ℕ 0) (Rew.bShift s) = Rew.shift s := by
      rw [← Rew.comp_app, Rew.bShift_free_eq_shift]
    simp only [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, free_bShift] at hbody
    apply hbody.mp
    apply Derivable.and_intro <;> apply Derivable.imply_intro
    · apply Derivable.mp (.assumption _ _)
      apply Derivable.or_intro_left
      apply Derivable.of_mem
      simp [hΔ, rew_rel, Matrix.fun_eq_vec_two, e]
    · apply Derivable.mp ((Derivable.assumption _ _).cutOne h)
      exact .of_mem (by simp [hΔ])
  have hL : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((∀¹ bounded s θ 🡒 A) 🡒 A) :=
    hH.cutOne (derivable_ball_dn θ A s)
  apply hL.mp
  apply Derivable.imply_intro
  apply Derivable.mp (φ := ∀¹ (∼ᵢ“x. x < !!(Rew.bShift s)” ⋎ θ))
    (.of_mem (Multiset.mem_add.mpr (.inl (by simp [hΓ]))))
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
  have hb : (Γ + ⦃∀¹ bounded s θ⦄)⁺ + ⦃ᵢ“&0 < !!(Rew.shift s)”⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some (∀¹ bounded (Rew.shift s) (shift θ)) := by
    exact .of_mem <| Multiset.mem_add.mpr <| .inl <| Multiset.mem_map.mpr
      ⟨∀¹ bounded s θ, by simp, by rw [Rewriting.app_all, Rew.q_shift, shift_bounded]⟩
  have hb' := hb.all_elim &0
  rw [subst_bounded, app_subst_fbar_zero_comp_shift_eq_free] at hb'
  exact hb'.mp (.assumption _ _)

private lemma derivable_dn_of_friedman_rew {n : ℕ} {φ : ArithmeticSemiproposition n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (ω : Rew ℒₒᵣ ℕ n ℕ 0) (A : Propositionᵢ ℒₒᵣ) :
    ⦃(ω ▹ φ)ᴺ^[A]⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (((ω ▹ φ)ⁱ 🡒 A) 🡒 A) := by
  revert ω A
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum n =>
    intro ω A
    exact .imply_intro <| .mp (φ := ⊤) (.of_mem (Multiset.mem_add.mpr (.inr (by simp))))
      (.of_empty ⟨.verum⟩ _)
  | falsum n =>
    intro ω A
    exact .imply_intro <| .of_mem (Multiset.mem_add.mpr (.inl (by simp)))
  | rel n k r v =>
    intro ω A
    simpa [Semiformula.rew_rel, neg_def] using derivable_dn_of_friedman_rel r (ω ∘ v) A
  | nrel n k r v =>
    intro ω A
    simpa [Semiformula.rew_nrel, neg_def] using derivable_dn_of_friedman_nrel r (ω ∘ v) A
  | and n φ ψ _ _ ihφ ihψ =>
    intro ω A
    simpa using derivable_dn_of_friedman_and (ihφ ω A) (ihψ ω A)
  | or n φ ψ _ _ ihφ ihψ =>
    intro ω A
    simpa [neg_def] using derivable_dn_of_friedman_or (ihφ ω A) (ihψ ω A)
  | ball R hR n t φ _ ih =>
    intro ω A
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    have h := derivable_dn_of_friedman_ball (θ := (ω.q ▹ φ)ⁱ)
      (X := (ω.q ▹ φ)ᴺ^[Rew.bShift ▹ A]) (A := A) (s := ω t) <| by
        simpa [free, ← TransitiveRewriting.comp_app, free_friedmanTranslation,
          Semiformula.rew_doubleNegation, Semiformula.toIntuitionistic_rew,
          Rew.bShift_free_eq_shift, Semiformulaᵢ.rew_friedmanTranslation]
          using ih (Rew.free.comp ω.q) (shift A)
    simpa [Semiformula.ball_eq, Semiformula.imp_eq, Semiformula.Operator.lt_def,
      Semiformula.rew_rel, Semiformula.rew_nrel, Matrix.fun_eq_vec_two, neg_def] using h
  | exs n φ _ ih =>
    intro ω A
    have h := derivable_dn_of_friedman_exs (φ := (ω.q ▹ φ)ⁱ)
      (X := (ω.q ▹ φ)ᴺ^[Rew.bShift ▹ A]) (A := A) <| by
        simpa [free, ← TransitiveRewriting.comp_app, free_friedmanTranslation,
          Semiformula.rew_doubleNegation, Semiformula.toIntuitionistic_rew,
          Rew.bShift_free_eq_shift, Semiformulaᵢ.rew_friedmanTranslation]
          using ih (Rew.free.comp ω.q) (shift A)
    simpa [neg_def] using h
  | operator R hR n t =>
    intro ω A
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    simpa [Semiformula.Operator.lt_def, Semiformula.rew_rel, neg_def]
      using derivable_dn_of_friedman_rel Language.LT.lt (ω ∘ ![#0, Rew.bShift t]) A

/-! ## Theorems of `𝗛𝗔` -/

private lemma provable_allClosure_of_derivable {k : ℕ} {χ : Semisentenceᵢ ℒₒᵣ k}
    (h : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]
      some ((Rewriting.emb χ : Semipropositionᵢ ℒₒᵣ k) ⇜ fun i ↦ &(i : ℕ))) :
    𝗛𝗔 ⊢ ∀¹* χ := by
  apply provable_iff.mpr
  rw [InductionCalculus.provable_iff_derivable, Rewriting.emb_allClosure]
  exact h.allClosure_of_subst_fvar

private lemma derivable_of_provable_allClosure_heyting {k : ℕ} {χ : Semisentenceᵢ ℒₒᵣ k}
    (h : 𝗛𝗔 ⊢ ∀¹* χ) (w : Fin k → SyntacticTerm ℒₒᵣ) :
    0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((Rewriting.emb χ : Semipropositionᵢ ℒₒᵣ k) ⇜ w) := by
  have h := InductionCalculus.provable_iff_derivable.mp (provable_iff.mp h)
  rw [Rewriting.emb_allClosure] at h
  exact h.subst_of_allClosure w

/-! ## Conservativity of `𝗣𝗔` -/

private lemma derivable_toIntuitionistic_of_doubleNegation_imp {k : ℕ}
    {φ ψ : ArithmeticProposition} {χ : ArithmeticSemiproposition k}
    (hχ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 χ) (ω : Rew ℒₒᵣ ℕ k ℕ 0) (e : ω ▹ χ = ψ)
    (h : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ((φ 🡒 ψ)ᴺ)) :
    ⦃φⁱ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ψⁱ := by
  have hneg : ⦃φᴺ⦄ + ⦃∼ψᴺ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ⊥ := by
    rw [Semiformula.doubleNegation_imply] at h
    apply Derivable.mp (h.of_empty _)
    apply Derivable.and_intro _ (.assumption _ _)
    exact (Derivable.of_mem (Multiset.mem_add.mpr (.inl (by simp)))).trans_lj
      (LJ.Derivation.negDoubleNegation' φ).2
  have hψ : 0 ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (ψᴺ^[ψⁱ] 🡒 ψⁱ) := by
    apply Derivable.imply_intro
    rw [zero_add]
    have h := derivable_dn_of_friedman_rew hχ ω ψⁱ
    rw [e] at h
    apply h.mp
    apply Derivable.imply_intro
    exact .assumption _ _
  have hF : ⦃φᴺ^[ψⁱ]⦄ + ⦃ψᴺ^[ψⁱ] 🡒 ψⁱ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ψⁱ := by
    simpa [neg_def] using derivable_friedmanTranslation hneg ψⁱ
  have hφ : ⦃φᴺ^[ψⁱ]⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some ψⁱ := (hψ.of_empty _).cut hF
  have hi : ⦃φⁱ⦄ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]] some (φᴺ^[ψⁱ]) :=
    ⟨.ofLJ (LJ.Derivation.friedmanOfToIntuitionistic φ ψⁱ)⟩
  exact hi.cutOne hφ

/-- If `𝗣𝗔` proves `∀ x, φ x → ψ x` for a `Σ₁` formula `ψ`, then `𝗛𝗔` proves
`∀ x, φⁱ x 🡒 ψⁱ x`.

- [Fri78]
- [TvD88]
- [Vis82] -/
theorem provable_imp_of_peano {k : ℕ} {φ ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (h : 𝗣𝗔 ⊢ ∀¹* (φ 🡒 ψ)) : 𝗛𝗔 ⊢ ∀¹* (φⁱ 🡒 ψⁱ) := by
  have hN := Peano.provable_iff_doubleNegation_heytingArithmetic.mp h
  rw [Semiformula.doubleNegation_allClosure] at hN
  have hs := derivable_of_provable_allClosure_heyting hN fun i ↦ &(i : ℕ)
  rw [Semiformula.emb_doubleNegation, Rewriting.subst, Semiformula.rew_doubleNegation] at hs
  simp only [LogicalConnective.HomClass.map_imply] at hs
  apply provable_allClosure_of_derivable
  simp only [LogicalConnective.HomClass.map_imply]
  apply Derivable.imply_intro
  rw [zero_add]
  simpa [Rewriting.subst, Semiformula.toIntuitionistic_rew] using
    derivable_toIntuitionistic_of_doubleNegation_imp
      (χ := (Rewriting.emb ψ : ArithmeticSemiproposition k)) (by simpa using hψ)
      (Rew.subst fun i ↦ &(i : ℕ)) rfl hs

/-- `𝗣𝗔` is `Π₂`-conservative over `𝗛𝗔`. -/
theorem provable_of_peano_pi2 {k : ℕ} {ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (h : 𝗣𝗔 ⊢ ∀¹* ψ) : 𝗛𝗔 ⊢ ∀¹* ψⁱ := by
  have h' : 𝗣𝗔 ⊢ ∀¹* (⊤ 🡒 ψ) := by
    apply Theory.Proof.small_complete
    apply consequence_iff.mpr
    intro M _ _ hM
    simpa [models_iff] using models_of_provable hM h
  have himp := derivable_of_provable_allClosure_heyting
    (provable_imp_of_peano hψ h') fun i ↦ &(i : ℕ)
  simp only [LogicalConnective.HomClass.map_imply, Semiformula.toIntuitionistic_verum,
    LogicalConnective.HomClass.map_top] at himp
  apply provable_allClosure_of_derivable
  exact himp.mp ⟨.ofLJ LJ.Derivation.verum⟩

/-- `𝗛𝗔` proves every true `Σ₁` sentence. -/
theorem provable_of_models_sigma1 {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) (h : ℕ↓[ℒₒᵣ] ⊧ σ) : 𝗛𝗔 ⊢ σⁱ :=
  provable_of_peano_pi2 (k := 0) hσ (sigma_one_completeness hσ h)

/-- Markov's rule: if `𝗛𝗔` proves `∀ x, ¬¬ψⁱ x` for a `Σ₁` formula `ψ`, then it proves
`∀ x, ψⁱ x`. -/
theorem provable_of_provable_dneg {k : ℕ} {ψ : ArithmeticSemisentence k}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (h : 𝗛𝗔 ⊢ ∀¹* (∼∼ψⁱ)) : 𝗛𝗔 ⊢ ∀¹* ψⁱ := by
  apply provable_of_peano_pi2 hψ
  apply Theory.Proof.small_complete
  apply consequence_iff.mpr
  intro M _ _ hM
  simpa [models_iff, Semiformulaᵢ.neg_def] using eval_of_provable h hM

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
