module

public import AlphaCentauri.FirstOrder.Arithmetic.PRA.Basic
public import Foundation.FirstOrder.Arithmetic.Basic.Model
meta import Lean.PrettyPrinter.Delaborator.SubExpr

/-!
# The translation of `ℒₒᵣ` into `ℒₚᵣ`
-/

@[expose] public section

namespace FFL.FirstOrder

open Language

/-- `x < y` in `ℒₚᵣ` abbreviates the atomic formula `S x ∸ y = 0`. -/
instance : Semiformula.Operator.LT ℒₚᵣ :=
  ⟨⟨.rel Eq.eq ![.func PrimrecCode.tsub ![.func PrimrecCode.succ ![#0], #1],
    .func PrimrecCode.zero ![]]⟩⟩

lemma Semiformula.Operator.primrec_lt_def {ξ n} (t u : Semiterm ℒₚᵣ ξ n) :
    op(<).operator ![t, u] =
      .rel Language.Eq.eq ![.func PrimrecCode.tsub ![.func PrimrecCode.succ ![t], u],
        .func PrimrecCode.zero ![]] := by
  simp [Operator.operator, Operator.LT.lt]

/-- The bounding of `ℒₚᵣ` by `<`. -/
def Bounding.primrecLT : Bounding ℒₚᵣ := ⟨{Semiformula.Operator.LT.lt}⟩

variable {ξ : Type*} {n : ℕ}

namespace Semiterm

/-- The translation of `ℒₒᵣ`-terms into `ℒₚᵣ`-terms, sending `1` to `S 0`. -/
def toPrimrec : Semiterm ℒₒᵣ ξ n → Semiterm ℒₚᵣ ξ n
  | #x => #x
  | &x => &x
  | func ORing.Func.zero _ => func PrimrecCode.zero ![]
  | func ORing.Func.one _ => func PrimrecCode.succ ![func PrimrecCode.zero ![]]
  | func ORing.Func.add v => func PrimrecCode.add ![(v 0).toPrimrec, (v 1).toPrimrec]
  | func ORing.Func.mul v => func PrimrecCode.mul ![(v 0).toPrimrec, (v 1).toPrimrec]

@[simp]
lemma positive_toPrimrec {t : Semiterm ℒₒᵣ ξ (n + 1)} : t.toPrimrec.Positive ↔ t.Positive := by
  induction t with
  | bvar => simp [toPrimrec]
  | fvar => simp [toPrimrec]
  | func f v ih => cases f <;> simp [toPrimrec, Fin.forall_fin_two, ih]

end Semiterm

namespace Semiformula

/-- The underlying function of `Semiformula.toPrimrec`. -/
def toPrimrecAux {n} : Semiformula ℒₒᵣ ξ n → Semiformula ℒₚᵣ ξ n
  | ⊤ => ⊤
  | ⊥ => ⊥
  | rel ORing.Rel.eq v => rel Eq.eq ![(v 0).toPrimrec, (v 1).toPrimrec]
  | rel ORing.Rel.lt v => Operator.LT.lt.operator ![(v 0).toPrimrec, (v 1).toPrimrec]
  | nrel ORing.Rel.eq v => nrel Eq.eq ![(v 0).toPrimrec, (v 1).toPrimrec]
  | nrel ORing.Rel.lt v => ∼Operator.LT.lt.operator ![(v 0).toPrimrec, (v 1).toPrimrec]
  | φ ⋏ ψ => φ.toPrimrecAux ⋏ ψ.toPrimrecAux
  | φ ⋎ ψ => φ.toPrimrecAux ⋎ ψ.toPrimrecAux
  | ∀¹ φ => ∀¹ φ.toPrimrecAux
  | ∃¹ φ => ∃¹ φ.toPrimrecAux

lemma toPrimrecAux_neg (φ : Semiformula ℒₒᵣ ξ n) : (∼φ).toPrimrecAux = ∼φ.toPrimrecAux := by
  induction φ using Semiformula.rec' with
  | hrel r v => cases r <;> simp [toPrimrecAux]
  | hnrel r v => cases r <;> simp [toPrimrecAux]
  | _ => simp [toPrimrecAux, *]

/-- The translation `τ` of `ℒₒᵣ` into `ℒₚᵣ`. -/
def toPrimrec : Semiformula ℒₒᵣ ξ n →ˡᶜ Semiformula ℒₚᵣ ξ n where
  toTr := toPrimrecAux
  map_top' := rfl
  map_bot' := rfl
  map_and' _ _ := rfl
  map_or' _ _ := rfl
  map_neg' := toPrimrecAux_neg
  map_imply' _ _ := by simp [imp_eq, ← neg_eq, toPrimrecAux_neg, toPrimrecAux]

@[inherit_doc]
postfix:max "ᴾᴿ" => toPrimrec

open Lean PrettyPrinter.Delaborator SubExpr in
/-- Shows `toPrimrec φ` as `φᴾᴿ`. -/
@[delab app.DFunLike.coe]
meta def delabToPrimrec : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard <| e.getAppNumArgs = 6 && (e.getArg! 4).isAppOf ``toPrimrec
  let φ ← withAppArg delab
  `($φᴾᴿ)

@[simp]
lemma toPrimrec_rel_eq (v : Fin 2 → Semiterm ℒₒᵣ ξ n) :
    (rel ORing.Rel.eq v)ᴾᴿ = rel Eq.eq ![(v 0).toPrimrec, (v 1).toPrimrec] := rfl

@[simp]
lemma toPrimrec_rel_lt (v : Fin 2 → Semiterm ℒₒᵣ ξ n) :
    (rel ORing.Rel.lt v)ᴾᴿ = Operator.LT.lt.operator ![(v 0).toPrimrec, (v 1).toPrimrec] := rfl

@[simp]
lemma toPrimrec_nrel_eq (v : Fin 2 → Semiterm ℒₒᵣ ξ n) :
    (nrel ORing.Rel.eq v)ᴾᴿ = nrel Eq.eq ![(v 0).toPrimrec, (v 1).toPrimrec] := rfl

@[simp]
lemma toPrimrec_nrel_lt (v : Fin 2 → Semiterm ℒₒᵣ ξ n) :
    (nrel ORing.Rel.lt v)ᴾᴿ = ∼Operator.LT.lt.operator ![(v 0).toPrimrec, (v 1).toPrimrec] := rfl

@[simp]
lemma toPrimrec_all (φ : Semiformula ℒₒᵣ ξ (n + 1)) : (∀¹ φ)ᴾᴿ = ∀¹ φᴾᴿ := rfl

@[simp]
lemma toPrimrec_exs (φ : Semiformula ℒₒᵣ ξ (n + 1)) : (∃¹ φ)ᴾᴿ = ∃¹ φᴾᴿ := rfl

@[simp]
lemma open_toPrimrec {φ : Semiformula ℒₒᵣ ξ n} : φᴾᴿ.Open ↔ φ.Open := by
  induction φ using Semiformula.rec' with
  | hrel r v => cases r <;> simp [Operator.primrec_lt_def]
  | hnrel r v => cases r <;> simp [Operator.primrec_lt_def]
  | _ => simp [*]

@[simp]
lemma toPrimrec_ball (φ ψ : Semiformula ℒₒᵣ ξ (n + 1)) : (∀¹[φ] ψ)ᴾᴿ = ∀¹[φᴾᴿ] ψᴾᴿ := by
  simp [ball]

@[simp]
lemma toPrimrec_bexs (φ ψ : Semiformula ℒₒᵣ ξ (n + 1)) : (∃¹[φ] ψ)ᴾᴿ = ∃¹[φᴾᴿ] ψᴾᴿ := by
  simp [bexs]

lemma toPrimrec_lt (t u : Semiterm ℒₒᵣ ξ n) :
    (op(<).operator ![t, u])ᴾᴿ = op(<).operator ![t.toPrimrec, u.toPrimrec] := by
  rw [Operator.lt_def]
  rfl

/-- `τ` sends bounded formulas of `ℒₒᵣ` to bounded formulas of `ℒₚᵣ`. -/
lemma closure_toPrimrec {φ : Semiformula ℒₒᵣ ξ n} (hφ : ℬ[<, ℒₒᵣ].Closure φ) :
    Bounding.primrecLT.Closure φᴾᴿ := by
  induction hφ with
  | verum => simp
  | falsum => simp
  | rel r v => cases r <;> simp [Operator.primrec_lt_def]
  | nrel r v => cases r <;> simp [Operator.primrec_lt_def]
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ball hR ht _ ih =>
    rcases hR
    rw [toPrimrec_ball, toPrimrec_lt]
    exact .ball rfl (by simpa using ht) ih
  | bexs hR ht _ ih =>
    rcases hR
    rw [toPrimrec_bexs, toPrimrec_lt]
    exact .bexs rfl (by simpa using ht) ih

end Semiformula

end FFL.FirstOrder

namespace FFL.FirstOrder.Arithmetic

open Language

/-- An `ℒₚᵣ`-structure read as an `ℒₒᵣ`-structure, with `0`, `1`, `+` and `·` interpreted as `0`,
`S 0`, `PrimrecCode.add` and `PrimrecCode.mul`, and `x < y` as `S x ∸ y = 0`. -/
def PrimrecORing (W : Type*) : Type _ := W

namespace PrimrecORing

variable {W : Type*} [Tarski.Structure ℒₚᵣ W]

instance [h : Nonempty W] : Nonempty (PrimrecORing W) := h

instance : Tarski.Structure ℒₚᵣ (PrimrecORing W) := inferInstanceAs (Tarski.Structure ℒₚᵣ W)

instance [h : Tarski.Structure.Eq ℒₚᵣ W] : Tarski.Structure.Eq ℒₚᵣ (PrimrecORing W) := h

instance [Nonempty W] {T : Theory ℒₚᵣ} [h : W↓[ℒₚᵣ] ⊧* T] : (PrimrecORing W)↓[ℒₚᵣ] ⊧* T := h

instance : Zero (PrimrecORing W) := ⟨Tarski.Structure.func (L := ℒₚᵣ) (M := W) PrimrecCode.zero ![]⟩

instance : One (PrimrecORing W) :=
  ⟨Tarski.Structure.func (L := ℒₚᵣ) (M := W) PrimrecCode.succ ![(0 : PrimrecORing W)]⟩

instance : Add (PrimrecORing W) :=
  ⟨fun a b ↦ Tarski.Structure.func (L := ℒₚᵣ) (M := W) PrimrecCode.add ![a, b]⟩

instance : Mul (PrimrecORing W) :=
  ⟨fun a b ↦ Tarski.Structure.func (L := ℒₚᵣ) (M := W) PrimrecCode.mul ![a, b]⟩

instance : LT (PrimrecORing W) :=
  ⟨fun a b ↦ Tarski.Structure.func (L := ℒₚᵣ) (M := W) PrimrecCode.tsub
    ![Tarski.Structure.func (L := ℒₚᵣ) (M := W) PrimrecCode.succ ![a], b] = (0 : PrimrecORing W)⟩

variable {ξ : Type*} {n : ℕ}

lemma val_toPrimrec (t : Semiterm ℒₒᵣ ξ n) (e : Fin n → W) (ε : ξ → W) :
    t.toPrimrec.val e ε = (t.val (M := PrimrecORing W) e ε : PrimrecORing W) := by
  induction t with
  | bvar => rfl
  | fvar => rfl
  | func f v ih =>
    cases f <;> simp [Semiterm.toPrimrec, Semiterm.val_func, ih] <;> rfl

variable [Tarski.Structure.Eq ℒₚᵣ W]

lemma eval_toPrimrec (φ : Semiformula ℒₒᵣ ξ n) (e : Fin n → W) (ε : ξ → W) :
    Semiformula.Eval e ε φᴾᴿ ↔ Semiformula.Eval (M := PrimrecORing W) e ε φ := by
  induction φ using Semiformula.rec' with
  | hrel r v => cases r <;> simp [Semiformula.Operator.primrec_lt_def, val_toPrimrec] <;> rfl
  | hnrel r v => cases r <;> simp [Semiformula.Operator.primrec_lt_def, val_toPrimrec] <;> rfl
  | hall φ ih => exact forall_congr' fun x ↦ ih (x :> e)
  | hexs φ ih => exact exists_congr fun x ↦ ih (x :> e)
  | _ => simp [*]

end PrimrecORing

end FFL.FirstOrder.Arithmetic
