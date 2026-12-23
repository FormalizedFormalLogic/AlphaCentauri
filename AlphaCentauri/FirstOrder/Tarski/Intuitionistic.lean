module

public import Foundation.FirstOrder.Tarski.Operator
public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.ToClassical
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Tarski semantics of intuitionistic formulas

A Tarski structure evaluates the formulas of intuitionistic first-order logic classically, and
the derivations of LJ are sound for this evaluation.
-/

namespace FFL.FirstOrder

variable {L : Language} {M : Type*} [s : Tarski.Structure L M] {ξ : Type*}

namespace Semiformulaᵢ

/-- Evaluation of an intuitionistic semiformula with bound variables `b` and free variables `f`,
reading every connective classically. -/
def Eval {n : ℕ} (b : Fin n → M) (f : ξ → M) : Semiformulaᵢ L ξ n → Prop
  | .falsum => False
  | .rel r v => s.rel r fun i ↦ (v i).val b f
  | .and φ ψ => Eval b f φ ∧ Eval b f ψ
  | .or φ ψ => Eval b f φ ∨ Eval b f ψ
  | .imp φ ψ => Eval b f φ → Eval b f ψ
  | .all φ => ∀ x : M, Eval (x :> b) f φ
  | .exs φ => ∃ x : M, Eval (x :> b) f φ

variable {n : ℕ} {b : Fin n → M} {f : ξ → M}

@[simp, grind .]
lemma eval_falsum : ¬Eval b f (⊥ : Semiformulaᵢ L ξ n) := id

@[simp, grind =]
lemma eval_rel {k : ℕ} {r : L.Rel k} {v : Fin k → Semiterm L ξ n} :
    Eval b f (rel r v) ↔ s.rel r fun i ↦ (v i).val b f := Iff.rfl

@[simp, grind =]
lemma eval_and {φ ψ : Semiformulaᵢ L ξ n} :
    Eval b f (φ ⋏ ψ) ↔ Eval b f φ ∧ Eval b f ψ := Iff.rfl

@[simp, grind =]
lemma eval_or {φ ψ : Semiformulaᵢ L ξ n} :
    Eval b f (φ ⋎ ψ) ↔ Eval b f φ ∨ Eval b f ψ := Iff.rfl

@[simp, grind =]
lemma eval_imp {φ ψ : Semiformulaᵢ L ξ n} :
    Eval b f (φ 🡒 ψ) ↔ (Eval b f φ → Eval b f ψ) := Iff.rfl

@[simp, grind =]
lemma eval_neg {φ : Semiformulaᵢ L ξ n} : Eval b f (∼φ) ↔ ¬Eval b f φ := Iff.rfl

@[simp, grind .]
lemma eval_verum : Eval b f (⊤ : Semiformulaᵢ L ξ n) := id

@[simp, grind =]
lemma eval_iff {φ ψ : Semiformulaᵢ L ξ n} :
    Eval b f (φ 🡘 ψ) ↔ (Eval b f φ ↔ Eval b f ψ) := by
  simp [LogicalConnective.iff, iff_iff_implies_and_implies]

@[simp high, grind =]
lemma eval_rel_eq [L.Eq] (t u : Semiterm L ξ n) :
    Eval b f (rel Language.Eq.eq ![t, u]) ↔
      (Semiformula.Operator.Eq.eq (L := L)).val ![t.val b f, u.val b f] := by
  simp [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq, Matrix.fun_eq_vec_two]

@[simp high, grind =]
lemma eval_rel_lt [L.LT] (t u : Semiterm L ξ n) :
    Eval b f (rel Language.LT.lt ![t, u]) ↔
      (Semiformula.Operator.LT.lt (L := L)).val ![t.val b f, u.val b f] := by
  simp [Semiformula.Operator.val, Semiformula.Operator.LT.sentence_eq, Matrix.fun_eq_vec_two]

@[simp, grind =]
lemma eval_all {φ : Semiformulaᵢ L ξ (n + 1)} :
    Eval b f (∀¹ φ) ↔ ∀ x : M, Eval (x :> b) f φ := Iff.rfl

@[simp, grind =]
lemma eval_exs {φ : Semiformulaᵢ L ξ (n + 1)} :
    Eval b f (∃¹ φ) ↔ ∃ x : M, Eval (x :> b) f φ := Iff.rfl

@[simp, grind =]
lemma eval_conj {k : ℕ} {v : Fin k → Semiformulaᵢ L ξ n} :
    Eval b f (Matrix.conj v) ↔ ∀ i, Eval b f (v i) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Matrix.conj, ih, Fin.forall_fin_succ, Matrix.vecTail]

@[simp, grind =]
lemma eval_allClosure {k : ℕ} {b : Fin 0 → M} {φ : Semiformulaᵢ L ξ k} :
    Eval b f (∀¹* φ) ↔ ∀ e, Eval e f φ :=
  match k with
  | 0 => by simp [Matrix.empty_eq]
  | k + 1 => by
    simpa [allClosure_succ, eval_allClosure (k := k), Matrix.vecForall_iff] using forall_comm

@[grind =]
lemma eval_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} {b₂ : Fin n₂ → M} {f₂ : ξ₂ → M}
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformulaᵢ L ξ₁ n₁) :
    Eval b₂ f₂ (ω ▹ φ) ↔
      Eval (Semiterm.val (s := s) b₂ f₂ ∘ ω ∘ Semiterm.bvar)
        (Semiterm.val (s := s) b₂ f₂ ∘ ω ∘ Semiterm.fvar) φ := by
  match φ with
  | .rel r v =>
    simp only [rew_rel, eval_rel]; apply iff_of_eq
    congr; funext i
    simp [Semiterm.val_rew]
  | .falsum => exact Iff.rfl
  | .and φ ψ => exact and_congr (eval_rew ω φ) (eval_rew ω ψ)
  | .or φ ψ => exact or_congr (eval_rew ω φ) (eval_rew ω ψ)
  | .imp φ ψ => exact imp_congr (eval_rew ω φ) (eval_rew ω ψ)
  | .all φ =>
    change Eval b₂ f₂ (∀¹ (ω.q ▹ φ)) ↔ Eval _ _ (∀¹ φ)
    simpa [Function.comp_def, eval_rew ω.q φ] using
      iff_of_eq <| forall_congr fun x ↦ by congr; funext i; cases i using Fin.cases <;> simp
  | .exs φ =>
    change Eval b₂ f₂ (∃¹ (ω.q ▹ φ)) ↔ Eval _ _ (∃¹ φ)
    simpa [Function.comp_def, eval_rew ω.q φ] using
      exists_congr fun x ↦ iff_of_eq <| by congr; funext i; cases i using Fin.cases <;> simp

@[simp, grind =]
lemma eval_substs {k : ℕ} (w : Fin k → Semiterm L ξ n) (φ : Semiformulaᵢ L ξ k) :
    Eval b f (φ ⇜ w) ↔ Eval (Semiterm.val b f ∘ w) f φ := by
  simp [Rewriting.subst, eval_rew, Function.comp_def]

@[simp, grind =]
lemma eval_emb (φ : Semiformulaᵢ L Empty n) :
    Eval b f (Rewriting.emb (ξ := ξ) φ) ↔ Eval b Empty.elim φ := by
  simp [Rewriting.emb, eval_rew, Function.comp_def, Empty.eq_elim]

@[simp, grind =]
lemma eval_free (a : M) (f : ℕ → M) (φ : Semipropositionᵢ L (n + 1)) :
    Eval b (a :>ₙ f) (Rewriting.free φ) ↔ Eval (b <: a) f φ := by
  simp only [Rewriting.free, eval_rew, Function.comp_def, Rew.free_fvar, Semiterm.val_fvar,
    Nat.cases_succ]
  apply iff_of_eq; congr; funext x; cases x using Fin.lastCases <;> simp

@[simp, grind =]
lemma eval_shift (a : M) (f : ℕ → M) (φ : Semipropositionᵢ L n) :
    Eval b (a :>ₙ f) (Rewriting.shift φ) ↔ Eval b f φ := by
  simp [Rewriting.shift, eval_rew, Function.comp_def]

@[simp, grind =]
lemma eval_toClassical (φ : Semiformulaᵢ L ξ n) :
    Semiformula.Eval b f φᶜ ↔ Eval b f φ := by
  induction φ using rec' <;> simp [*, Function.comp_def, Semiformula.eval_rel]

@[simp, grind =]
lemma eval_toIntuitionistic (φ : Semiformula L ξ n) :
    Eval b f φⁱ ↔ Semiformula.Eval b f φ := by
  induction φ using Semiformula.rec' <;>
    simp [*, Function.comp_def, Semiformula.eval_rel, Semiformula.eval_nrel]

end Semiformulaᵢ

namespace LJ.Derivation

open Semiformulaᵢ

/-- Soundness of LJ for the classical evaluation in a Tarski structure. -/
theorem sound_tarski {Γ : LJ.Sequent L} {Ξ : LJ.Head L} :
    (d : Γ ⊢ᴸᴶ¹ Ξ) → (f : ℕ → M) → (∀ φ ∈ Γ, Eval ![] f φ) → Ξ.elim False (Eval ![] f)
  | .identity R v, f, hΓ => hΓ _ (by simp)
  | .cut dφ d, f, hΓ => by
      obtain ⟨hΓ, hΔ⟩ := Multiset.forall_mem_add.mp hΓ
      exact sound_tarski d f <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa using sound_tarski dφ f hΓ⟩
  | .contraction d, f, hΓ =>
      sound_tarski d f (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, and_self] using hΓ)
  | .weakening d, f, hΓ =>
      sound_tarski d f fun φ hφ ↦ hΓ φ (Multiset.mem_add.mpr (Or.inl hφ))
  | .weakeningRight d, f, hΓ => (sound_tarski d f hΓ).elim
  | .verum, _, _ => by simp
  | .falsum, _, hΓ => hΓ (⊥ : Propositionᵢ L) (by simp)
  | .positiveImply d, f, hΓ => fun hφ ↦
      sound_tarski d f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
  | .negativeImply dφ dψ, f, hΓ => by
      obtain ⟨⟨hΓ, hΔ⟩, hi⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      exact sound_tarski dψ f <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa using hi (sound_tarski dφ f hΓ)⟩
  | .positiveAnd dφ dψ, f, hΓ => ⟨sound_tarski dφ f hΓ, sound_tarski dψ f hΓ⟩
  | .negativeAnd d, f, hΓ =>
      sound_tarski d f (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom,
        Multiset.insert_eq_cons, Multiset.forall_mem_cons, eval_and, and_assoc] using hΓ)
  | .positiveOrLeft d, f, hΓ => Or.inl <| sound_tarski d f hΓ
  | .positiveOrRight d, f, hΓ => Or.inr <| sound_tarski d f hΓ
  | .negativeOr dφ dψ, f, hΓ => by
      obtain ⟨hΓ, hφ | hψ⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      · exact sound_tarski dφ f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
      · exact sound_tarski dψ f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hψ⟩
  | .positiveForall (φ := φ) d, f, hΓ => fun x ↦ by
      have := sound_tarski d (x :>ₙ f) fun χ hχ ↦ by
        rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
        simpa using hΓ ψ hψ
      simpa [Matrix.empty_eq] using this
  | .negativeForall (φ := φ) (t := t) d, f, hΓ => by
      obtain ⟨hΓ, hAll⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      exact sound_tarski d f <| Multiset.forall_mem_add.mpr ⟨hΓ, by
        simpa [Matrix.constant_eq_singleton] using hAll (t.val ![] f)⟩
  | .positiveExists (t := t) d, f, hΓ =>
      ⟨t.val ![] f, by simpa [Matrix.constant_eq_singleton] using sound_tarski d f hΓ⟩
  | .negativeExists (φ := φ) (Ξ := Ξ) d, f, hΓ => by
      obtain ⟨hΓ, x, hx⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      have hd := sound_tarski d (x :>ₙ f) (fun χ hχ ↦ by
        rcases Multiset.mem_add.mp hχ with hχ | hχ
        · rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
          simpa using hΓ ψ hψ
        · have : χ = Rewriting.free φ := by simpa using hχ
          simpa [this, Matrix.empty_eq] using hx)
      cases Ξ with
      | none => exact hd
      | some ψ => simpa [LJ.Head.shift] using hd

end LJ.Derivation

/-- `M ⊧ᵢ σ` says that the intuitionistic sentence `σ` is true in `M`, read classically. -/
scoped[FFL.FirstOrder] notation:45 X:46 " ⊧ᵢ " σ:46 =>
  Semiformulaᵢ.Eval (M := X) ![] Empty.elim σ

set_option quotPrecheck false in
/-- `M ⊧ᵢ* T` says that every sentence of the intuitionistic theory `T` is true in `M`, read
classically. -/
scoped[FFL.FirstOrder] notation:45 X:46 " ⊧ᵢ* " T:46 =>
  ∀ σ ∈ T, Semiformulaᵢ.Eval (M := X) ![] Empty.elim σ

end FFL.FirstOrder
