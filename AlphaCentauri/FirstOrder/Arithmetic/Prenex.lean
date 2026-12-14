module

public import Foundation.FirstOrder.Arithmetic.IOpen.Basic
public import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex

/-!
# Prenex sentences of arithmetic

Prenex normal forms of arithmetic sentences in models of fragments of arithmetic.
-/

@[expose] public section

namespace FFL.FirstOrder
namespace Semiterm

lemma val_comp_vecCons {L : Language} {M : Type*} [Tarski.Structure L M] {ξ : Type*}
    {k n : ℕ} (e : Fin n → M) (f : ξ → M) (t : Semiterm L ξ n) (w : Fin k → Semiterm L ξ n) :
    (fun i ↦ Semiterm.val e f ((t :> w) i)) =
      Semiterm.val e f t :> fun i ↦ Semiterm.val e f (w i) :=
  funext <| Fin.cases rfl fun _ ↦ rfl

end Semiterm

namespace Bounding.Prenex

open Arithmetic

variable {ξ : Type*}

/-- `φ` as a prenex formula of a level `t ≥ s`, with vacuous outermost quantifiers. -/
def raise {L : Language} {ℬ : Bounding L} {Γ : Polarity} {s n : ℕ} (φ : ℬ.Prenex Γ s ξ n) {t : ℕ}
    (h : s ≤ t) : ℬ.Prenex Γ t ξ n :=
  Nat.leRec φ (fun _ _ ψ ↦ ψ.succ) h

lemma models_raise {L : Language} {ℬ : Bounding L} {Γ : Polarity} {s n : ℕ} {M : Type*}
    [Tarski.Structure L M] [Nonempty M] {f : ξ → M} (φ : ℬ.Prenex Γ s ξ n) {t : ℕ} (h : s ≤ t)
    (e : Fin n → M) : Semiformula.Eval e f (φ.raise h).val ↔ Semiformula.Eval e f φ.val := by
  induction t, h using Nat.le_induction with
  | base => simp [raise]
  | succ t h ih =>
    rw [raise, Nat.leRec_succ _ _ h]
    exact (models_succ _ e).trans ih

/-- `φ` with its first two free variables replaced by the two components of a single one. -/
def contract : {Γ : Polarity} → {s n : ℕ} →
    ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 2) → ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 1)
  | Γ, 0, n, φ =>
    bexs ‘#0 + 1’ <| bexs ‘#1 + 1’ <|
      (⟨⟨Rew.embSubsts ![#2, #1, #0] ▹ pairDef.val,
          (Hierarchy.zero_iff_bounded.mp pairDef.sigma_prop).rew _⟩⟩ :
        ℬ[<, ℒₒᵣ].Prenex Γ 0 ξ (n + 3)) ⋏
        φ.rew (Rew.subst (#1 :> #0 :> fun i ↦ #i.succ.succ.succ))
  | 𝚺, _ + 1, _, φ =>
    ((contract (φ.sigmaInv.rew (Rew.subst (#2 :> #0 :> #1 :> fun i ↦ #i.succ.succ.succ)))).rew
      (Rew.subst (#1 :> #0 :> fun i ↦ #i.succ.succ))).sigma
  | 𝚷, _ + 1, _, φ =>
    ((contract (φ.piInv.rew (Rew.subst (#2 :> #0 :> #1 :> fun i ↦ #i.succ.succ.succ)))).rew
      (Rew.subst (#1 :> #0 :> fun i ↦ #i.succ.succ))).pi

/-- The conjunction of two prenex formulas of the same polarity and level, with the two
existential quantifiers at each `𝚺` level merged by pairing. -/
def pairAnd : {Γ : Polarity} → {s n : ℕ} →
    ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, φ, ψ => φ ⋏ ψ
  | 𝚺, _ + 1, _, φ, ψ =>
    (contract (pairAnd (φ.sigmaInv.rew (Rew.subst (#0 :> fun i ↦ #i.succ.succ)))
      (ψ.sigmaInv.rew (Rew.subst (#1 :> fun i ↦ #i.succ.succ))))).sigma
  | 𝚷, _ + 1, _, φ, ψ => (pairAnd φ.piInv ψ.piInv).pi

/-- The disjunction of two prenex formulas of the same polarity and level, with the two
universal quantifiers at each `𝚷` level merged by pairing. -/
def pairOr : {Γ : Polarity} → {s n : ℕ} →
    ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, φ, ψ => φ ⋎ ψ
  | 𝚺, _ + 1, _, φ, ψ => (pairOr φ.sigmaInv ψ.sigmaInv).sigma
  | 𝚷, _ + 1, _, φ, ψ =>
    (contract (pairOr (φ.piInv.rew (Rew.subst (#0 :> fun i ↦ #i.succ.succ)))
      (ψ.piInv.rew (Rew.subst (#1 :> fun i ↦ #i.succ.succ))))).pi

/-- The existential quantification of a prenex `𝚺 (s + 1)` formula, with its two outermost
existential quantifiers merged by pairing. -/
def pairExs {s n : ℕ} (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)) : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ n :=
  (contract φ.sigmaInv).sigma

/-- The universal quantification of a prenex `𝚷 (s + 1)` formula, with its two outermost
universal quantifiers merged by pairing. -/
def pairAll {s n : ℕ} (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1)) : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ n :=
  (contract φ.piInv).pi

variable {Γ : Polarity} {s n : ℕ} {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻]
  {f : ξ → V}

lemma eval_contract (φ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 2)) (z : V) (e : Fin n → V) :
    Semiformula.Eval (z :> e) f (contract φ).val ↔
      Semiformula.Eval (π₁ z :> π₂ z :> e) f φ.val := by
  induction s generalizing Γ n with
  | zero =>
    simp only [val, Nat.add_zero, contract, and_zero, bexs_zero, Rew.finitary2, Rew.bShift_bvar,
      Fin.succ_one_eq_two, Rew.finitary0, Fin.succ_zero_eq_one, Polarity.quantItr_zero,
      Semiformula.eval_bexs, Semiformula.eval_operator, Matrix.comp₂, Semiterm.val_bvar,
      Matrix.cons_val_zero, Semiterm.val_operator, Matrix.cons_val_one, Matrix.comp₀,
      Tarski.Structure.numeral_eq_numeral, ORingStructure.one_eq_one, Tarski.Structure.Add.add,
      Tarski.Structure.lt_iff_lt, Matrix.cons_val_fin_one, Arithmetic.lt_succ_iff_le,
      Matrix.cons_app_two, LogicalConnective.HomClass.map_and, Semiformula.eval_embSubsts,
      Matrix.comp₃, HierarchySymbol.Defined.iff, LogicalConnective.Prop.and_eq]
    simp only [Prenex.rew, Rew.qpow_zero, Bounding.Semiformula.val_rew, Semiformula.eval_rew,
      Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
      Semiterm.val_comp_vecCons]
    constructor
    · rintro ⟨a, -, b, -, rfl, hφ⟩
      simpa using hφ
    · intro hφ
      use π₁ z, pi₁_le_self z, π₂ z, pi₂_le_self z, by simp, hφ
  | succ s ih =>
    rcases Γ with _ | _
    · simp only [contract, models_sigma, val_rew, Semiformula.eval_rew,
        Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
        Semiterm.val_comp_vecCons,
        Semiterm.val_bvar, Matrix.cons_val, Matrix.cons_val_succ, ih, ← models_sigmaInv]
    · simp only [contract, models_pi, val_rew, Semiformula.eval_rew,
        Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
        Semiterm.val_comp_vecCons,
        Semiterm.val_bvar, Matrix.cons_val, Matrix.cons_val_succ, ih, ← models_piInv]

lemma eval_pairAnd (φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) (e : Fin n → V) :
    Semiformula.Eval e f (pairAnd φ ψ).val ↔
      Semiformula.Eval e f φ.val ∧ Semiformula.Eval e f ψ.val := by
  induction s generalizing Γ n with
  | zero => simp [pairAnd, Prenex.val]
  | succ s ih =>
    rcases Γ with _ | _
    · simp only [pairAnd, models_sigma, eval_contract, ih, val_rew, Semiformula.eval_rew,
        Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
        Semiterm.val_comp_vecCons,
        models_sigmaInv φ, models_sigmaInv ψ]
      constructor
      · rintro ⟨z, ha, hb⟩
        exact ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        use ⟪a, b⟫
        and_intros <;> simpa
    · simp only [pairAnd, models_pi, ih, models_piInv φ, models_piInv ψ, forall_and]

lemma eval_pairOr (φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) (e : Fin n → V) :
    Semiformula.Eval e f (pairOr φ ψ).val ↔
      Semiformula.Eval e f φ.val ∨ Semiformula.Eval e f ψ.val := by
  induction s generalizing Γ n with
  | zero => simp [pairOr, Prenex.val]
  | succ s ih =>
    rcases Γ with _ | _
    · simp only [pairOr, models_sigma, ih, models_sigmaInv φ, models_sigmaInv ψ, exists_or]
    · simp only [pairOr, models_pi, eval_contract, ih, val_rew, Semiformula.eval_rew,
        Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
        Semiterm.val_comp_vecCons,
        models_piInv φ, models_piInv ψ]
      constructor
      · intro h
        by_contra! hn
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hn
        rcases h ⟪a, b⟫ with h | h
        · exact ha (by simpa using h)
        · exact hb (by simpa using h)
      · rintro (h | h) z
        · exact Or.inl <| h _
        · exact Or.inr <| h _

lemma eval_pairExs (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)) (e : Fin n → V) :
    Semiformula.Eval e f (pairExs φ).val ↔ ∃ x, Semiformula.Eval (x :> e) f φ.val := by
  simp only [pairExs, models_sigma, eval_contract, models_sigmaInv φ]
  constructor
  · rintro ⟨z, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x, y, h⟩
    use ⟪y, x⟫
    simpa using h

lemma eval_pairAll (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1)) (e : Fin n → V) :
    Semiformula.Eval e f (pairAll φ).val ↔ ∀ x, Semiformula.Eval (x :> e) f φ.val := by
  simp only [pairAll, models_pi, eval_contract, models_piInv φ]
  constructor
  · intro h x y
    simpa using h ⟪y, x⟫
  · intro h z
    exact h _ _

end Bounding.Prenex

namespace Arithmetic

variable {Γ Γ' : Polarity} {m n : ℕ} (T : ArithmeticTheory) [𝗕𝚺m ⪯ T]

/-- Over `𝗕𝚺 m`, every `Γ'ᴬ_[m]` sentence is equivalent to a prenex `Γ n`
sentence if `Γ = Γ'` and `m ≤ n`, or if `m < n`. -/
lemma exists_prenexHierarchy_provable_iff (σ : Γ'ᴬ_[m].Sentence)
    (hn : Γ = Γ' ∧ m ≤ n ∨ m < n) : ∃ ψ : ℬ[<, ℒₒᵣ].Prenex Γ n Empty 0, T ⊢ σ.val 🡘 ψ.val := by
  obtain ⟨φ, hφ⟩ := exists_prenex_of_hierarchy T σ.polarity_prop;
  obtain ⟨_, ⟨ψ, rfl⟩, hφψ⟩ : ∃ ψ, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n ψ ∧
      ∀ (M : Type) [Tarski.Structure ℒₒᵣ M] [Nonempty M] (e : Fin 0 → M) (f : Empty → M),
        Semiformula.Eval e f φ.val ↔ Semiformula.Eval e f ψ := by
    rcases hn with ⟨rfl, hn⟩ | hn;
    · exact φ.val_prenexHierarchy.exists_eval_iff_of_le hn;
    · exact φ.val_prenexHierarchy.exists_eval_iff_of_lt Γ hn;
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := eq_weakerThan_of_BSigma (s := m);
  use ψ;
  apply complete;
  intro (V : Type) _ _;
  have := models_of_provable (M := V) inferInstance hφ;
  simpa [models_iff, hφψ, -Bounding.Prenex.val_sigmaInv] using this

namespace ISigma1

lemma exists_prenexHierarchy_refutable (Γ : Polarity) (n : ℕ) :
    ∃ χ : ℬ[<, ℒₒᵣ].Prenex Γ n Empty 0, 𝗜𝚺₁ ⊢ ∼χ.val := by
  use .falsum;
  apply complete;
  intro (V : Type) _ _;
  simp [models_iff, Bounding.Prenex.models_falsum]

end ISigma1

end Arithmetic
end FFL.FirstOrder
