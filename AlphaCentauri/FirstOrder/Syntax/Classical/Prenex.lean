module

public import AlphaCentauri.FirstOrder.Syntax
public import Foundation.FirstOrder.Tarski.Basic

/-!
# Prenex normal form

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Semiformula

variable {L : Language} {ξ : Type*} {n m : ℕ}

@[simp]
lemma open_lMap_iff {L' : Language} (Φ : L →ᵥ L') {φ : Semiformula L ξ n} :
    (φ.lMap Φ).Open ↔ φ.Open := by
  induction φ using rec' <;> simp [lMap_rel, lMap_nrel, *]

@[simp]
lemma open_matrixConj_iff {φ : Fin m → Semiformula L ξ n} :
    (Matrix.conj φ).Open ↔ ∀ i, (φ i).Open := by
  induction m <;> simp [Matrix.conj, Matrix.vecTail, Fin.forall_fin_succ, *]

/-- A formula is prenex if it is a block of quantifiers followed by an open formula. -/
inductive IsPrenex : {n : ℕ} → Semiformula L ξ n → Prop
  | of_open {n : ℕ} {φ : Semiformula L ξ n} : φ.Open → IsPrenex φ
  | all {n : ℕ} {φ : Semiformula L ξ (n + 1)} : IsPrenex φ → IsPrenex (∀¹ φ)
  | exs {n : ℕ} {φ : Semiformula L ξ (n + 1)} : IsPrenex φ → IsPrenex (∃¹ φ)

namespace IsPrenex

lemma neg {φ : Semiformula L ξ n} (h : φ.IsPrenex) : (∼φ).IsPrenex := by
  induction h with
  | of_open h => exact .of_open <| open_neg.mpr h
  | all _ ih => simpa using ih.exs
  | exs _ ih => simpa using ih.all

@[simp]
lemma all_iff {φ : Semiformula L ξ (n + 1)} : (∀¹ φ).IsPrenex ↔ φ.IsPrenex := by
  constructor
  · rintro (h | h)
    · simp at h
    · exact h
  · exact .all

@[simp]
lemma exs_iff {φ : Semiformula L ξ (n + 1)} : (∃¹ φ).IsPrenex ↔ φ.IsPrenex := by
  constructor
  · rintro (h | _ | h)
    · simp at h
    · exact h
  · exact .exs

lemma rew {ξ' : Type*} {n' : ℕ} {φ : Semiformula L ξ n} (h : φ.IsPrenex) (ω : Rew L ξ n ξ' n') :
    (ω ▹ φ).IsPrenex := by
  induction h generalizing n' with
  | of_open h => exact .of_open <| rew_open_iff.mpr h
  | all _ ih => simpa using ih ω.q
  | exs _ ih => simpa using ih ω.q

end IsPrenex

/-- The disjunction of `φ` and `ψ` with their leading quantifiers, those of `φ` first, moved to the
front. -/
def prenexOr : {n : ℕ} → Semiformula L ξ n → Semiformula L ξ n → Semiformula L ξ n
  | _, ∀¹ φ, ψ => ∀¹ prenexOr φ (Rew.bShift ▹ ψ)
  | _, ∃¹ φ, ψ => ∃¹ prenexOr φ (Rew.bShift ▹ ψ)
  | _, φ, ∀¹ ψ => ∀¹ prenexOr (Rew.bShift ▹ φ) ψ
  | _, φ, ∃¹ ψ => ∃¹ prenexOr (Rew.bShift ▹ φ) ψ
  | _, φ, ψ => φ ⋎ ψ
termination_by _ φ ψ => φ.complexity + ψ.complexity

lemma isPrenex_prenexOr {φ ψ : Semiformula L ξ n} (hφ : φ.IsPrenex) (hψ : ψ.IsPrenex) :
    (prenexOr φ ψ).IsPrenex := by
  fun_induction prenexOr φ ψ with
  | case1 _ φ ψ ih => exact (ih (IsPrenex.all_iff.mp hφ) (hψ.rew _)).all
  | case2 _ φ ψ ih => exact (ih (IsPrenex.exs_iff.mp hφ) (hψ.rew _)).exs
  | case3 _ φ ψ _ _ ih => exact (ih (hφ.rew _) (IsPrenex.all_iff.mp hψ)).all
  | case4 _ φ ψ _ _ ih => exact (ih (hφ.rew _) (IsPrenex.exs_iff.mp hψ)).exs
  | case5 _ φ ψ =>
    cases hφ <;> cases hψ <;> simp_all [IsPrenex.of_open, all_eq, exs_eq]

/-- A prenex formula logically equivalent to `φ`. -/
def prenex : {n : ℕ} → Semiformula L ξ n → Semiformula L ξ n
  | _, φ ⋏ ψ => ∼prenexOr (∼φ.prenex) (∼ψ.prenex)
  | _, φ ⋎ ψ => prenexOr φ.prenex ψ.prenex
  | _, ∀¹ φ => ∀¹ φ.prenex
  | _, ∃¹ φ => ∃¹ φ.prenex
  | _, φ => φ

theorem isPrenex_prenex (φ : Semiformula L ξ n) : φ.prenex.IsPrenex := by
  induction φ using rec' with
  | hverum | hfalsum | hrel | hnrel => exact .of_open rfl
  | hand φ ψ ihφ ihψ => exact (isPrenex_prenexOr ihφ.neg ihψ.neg).neg
  | hor φ ψ ihφ ihψ => exact isPrenex_prenexOr ihφ ihψ
  | hall φ ih => exact ih.all
  | hexs φ ih => exact ih.exs

section

variable {M : Type*} [Nonempty M] [Tarski.Structure L M] {e : Fin n → M} {f : ξ → M}

@[simp]
lemma eval_prenexOr {φ ψ : Semiformula L ξ n} :
    (prenexOr φ ψ).Eval e f ↔ φ.Eval e f ∨ ψ.Eval e f := by
  fun_induction prenexOr φ ψ <;>
    simp [*, ← all_eq, ← exs_eq, forall_or_left, forall_or_right, exists_or]

@[simp]
theorem eval_prenex {φ : Semiformula L ξ n} : φ.prenex.Eval e f ↔ φ.Eval e f := by
  induction φ using rec' <;> simp [prenex, *]

end

end FFL.FirstOrder.Semiformula
