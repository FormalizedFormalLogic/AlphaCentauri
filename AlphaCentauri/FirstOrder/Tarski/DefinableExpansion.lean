module

public import Foundation.FirstOrder.Tarski.Definability
public import Foundation.FirstOrder.Tarski.Model

/-! # Expansions of structures by definable relations and functions -/

@[expose] public section

namespace FFL.FirstOrder

variable {L L' : Language} {M : Type*} [Tarski.Structure L M] [Tarski.Structure L' M]

variable (L L' M) in
/-- The symbols of `L'` are interpreted in `M` by relations and functions definable with
parameters. -/
structure IsDefinableExpansion : Prop where
  func {k : ℕ} (f : L'.Func k) : L.DefinableFunction (Tarski.Structure.func (M := M) f)
  rel {k : ℕ} (r : L'.Rel k) : L.Definable (Tarski.Structure.rel (M := M) r)

namespace IsDefinableExpansion

variable [L.Eq] [Tarski.Structure.Eq L M] {ξ : Type*} (h : IsDefinableExpansion L L' M)

include h

lemma definableFunction_val {n : ℕ} (t : Semiterm (L.add L') ξ n) (e : ξ → M) :
    L.DefinableFunction fun v : Fin n → M ↦ t.val v e := by
  have hf {k : ℕ} (f : (L.add L').Func k) :
      L.DefinableFunction (Tarski.Structure.func (M := M) f) := by
    rcases f with f | f
    · have : L.DefinableFunction (Tarski.Structure.func (M := M) f) :=
        ⟨“y. y = !!(.func f fun i ↦ #i.succ)”, fun v ↦ by
          simp [Semiterm.val_func, Function.comp_def]⟩
      exact this
    · exact h.func f
  induction t with
  | bvar i => exact .projection i
  | fvar x => exact .const (e x)
  | func f v ih => simpa [Semiterm.val_func, Function.comp_def] using (hf f).substitution ih

/-- A formula with the symbols of `L'` defines in `M` a relation definable in `L`. -/
lemma definable_eval {n : ℕ} (φ : Semiformula (L.add L') ξ n) (e : ξ → M) :
    L.Definable fun v : Fin n → M ↦ φ.Eval v e := by
  have hr {k : ℕ} (r : (L.add L').Rel k) :
      L.Definable (Tarski.Structure.rel (M := M) r) := by
    rcases r with r | r
    · use .rel r fun i ↦ #i
      intro v
      rfl
    · exact h.rel r
  induction φ using Semiformula.rec' with
  | hverum | hfalsum => simp
  | hrel r v =>
    simpa [Semiformula.eval_rel, Function.comp_def] using
      (hr r).substitution fun i ↦ h.definableFunction_val (v i) e
  | hnrel r v =>
    simpa [Semiformula.eval_nrel, Function.comp_def] using
      ((hr r).substitution fun i ↦ h.definableFunction_val (v i) e).not
  | hand φ ψ ihφ ihψ => simpa using ihφ.and ihψ
  | hor φ ψ ihφ ihψ => simpa using ihφ.or ihψ
  | hall φ ih => simpa [Semiformula.eval_all] using .all (by simpa using ih)
  | hexs φ ih => simpa [Semiformula.eval_ex] using .exs (by simpa using ih)

end IsDefinableExpansion

end FFL.FirstOrder
