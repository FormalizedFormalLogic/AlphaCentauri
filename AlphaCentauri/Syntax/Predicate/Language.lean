module

public import AlphaCentauri.ToMathlib.Computability.PrimrecCode
public import Foundation.Syntax.Predicate.Language
public import Mathlib.Logic.Encodable.Basic

/-!
# Languages of first-order logic

Decidable equality and codes of symbols of constant and summed languages, and the language `ℒₑₓₚ`
of ordered rings with exponentiation.
-/

@[expose] public section

namespace FFL.FirstOrder.Language

variable (C : Type*) (L₁ L₂ : Language) (k : ℕ)

instance [DecidableEq C] : DecidableEq (Constant.Func C k)
  | .const c, .const d => decidable_of_iff (c = d) (by simp)

instance [Encodable C] : Encodable (Constant.Func C k) where
  encode | .const c => Encodable.encode c
  decode e :=
    match k with
    | 0 => (Encodable.decode e).map .const
    | _ + 1 => none
  encodek | .const c => by simp

instance [DecidableEq C] : DecidableEq ((constant C).Func k) :=
  inferInstanceAs (DecidableEq (Constant.Func C k))

instance : DecidableEq ((constant C).Rel k) := inferInstanceAs (DecidableEq PEmpty)

instance [Encodable C] : Encodable ((constant C).Func k) :=
  inferInstanceAs (Encodable (Constant.Func C k))

instance : Encodable ((constant C).Rel k) := inferInstanceAs (Encodable PEmpty)

instance [∀ k, DecidableEq (L₁.Func k)] [∀ k, DecidableEq (L₂.Func k)] :
    DecidableEq ((L₁.add L₂).Func k) :=
  inferInstanceAs (DecidableEq (L₁.Func k ⊕ L₂.Func k))

instance [∀ k, DecidableEq (L₁.Rel k)] [∀ k, DecidableEq (L₂.Rel k)] :
    DecidableEq ((L₁.add L₂).Rel k) :=
  inferInstanceAs (DecidableEq (L₁.Rel k ⊕ L₂.Rel k))

instance [∀ k, Encodable (L₁.Func k)] [∀ k, Encodable (L₂.Func k)] :
    Encodable ((L₁.add L₂).Func k) :=
  inferInstanceAs (Encodable (L₁.Func k ⊕ L₂.Func k))

instance [∀ k, Encodable (L₁.Rel k)] [∀ k, Encodable (L₂.Rel k)] :
    Encodable ((L₁.add L₂).Rel k) :=
  inferInstanceAs (Encodable (L₁.Rel k ⊕ L₂.Rel k))

end FFL.FirstOrder.Language

namespace FFL.FirstOrder.Language

namespace ORingExp

/-- The function symbols of `ℒₑₓₚ`: those of `ℒₒᵣ` and a unary symbol for `x ↦ 2 ^ x`. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | one : Func 0
  | add : Func 2
  | mul : Func 2
  | exp : Func 1

end ORingExp

/-- The language of ordered rings with a function symbol for `x ↦ 2 ^ x`. -/
def oRingExp : Language where
  Func := ORingExp.Func
  Rel := ORing.Rel

@[inherit_doc]
notation "ℒₑₓₚ" => oRingExp

instance : Language.ORing ℒₑₓₚ where
  eq := ORing.Rel.eq
  lt := ORing.Rel.lt
  zero := ORingExp.Func.zero
  one := ORingExp.Func.one
  add := ORingExp.Func.add
  mul := ORingExp.Func.mul

instance : Language.Exp ℒₑₓₚ := ⟨ORingExp.Func.exp⟩

/-- The inclusion of `ℒₒᵣ` into `ℒₑₓₚ`. -/
def Hom.oRingExp : ℒₒᵣ →ᵥ ℒₑₓₚ where
  func
    | .zero => ORingExp.Func.zero
    | .one => ORingExp.Func.one
    | .add => ORingExp.Func.add
    | .mul => ORingExp.Func.mul
  rel := id

/-- The language with equality as its only relation symbol and a `k`-ary function symbol for each
code in `PrimrecCode k`. -/
@[reducible]
def primrec : Language where
  Func := PrimrecCode
  Rel := EqRel

@[inherit_doc]
notation "ℒₚᵣ" => primrec

instance : Language.Eq ℒₚᵣ := ⟨EqRel.equal⟩

end FFL.FirstOrder.Language
