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

/-!
## The language of a single predicate symbol, and sums of languages
-/

namespace FFL.FirstOrder.Language

inductive PredicateRel (k : ℕ) : ℕ → Type
  | pred : PredicateRel k k

/-- The language with a single predicate symbol of arity `k`, and no function symbol. -/
@[reducible]
def predicate (k : ℕ) : Language where
  Func _ := PEmpty
  Rel := PredicateRel k

namespace predicate

variable (k n : ℕ)

instance : (predicate k).Relational := ⟨fun _ ↦ inferInstanceAs (IsEmpty PEmpty)⟩

instance : DecidableEq ((predicate k).Func n) := inferInstanceAs (DecidableEq PEmpty)

instance : DecidableEq ((predicate k).Rel n) := fun R S ↦ isTrue <| by
  cases R
  cases S
  rfl

instance : _root_.Encodable ((predicate k).Func n) := inferInstanceAs (_root_.Encodable PEmpty)

instance : _root_.Encodable ((predicate k).Rel n) where
  encode _ := 0
  decode _ := if h : n = k then some (h ▸ PredicateRel.pred) else none
  encodek R := by
    cases R
    simp

instance : (predicate k).Finite where
  func := ⟨∅, fun ⟨_, f⟩ ↦ f.elim⟩
  rel := ⟨{⟨k, PredicateRel.pred⟩}, fun ⟨_, R⟩ ↦ by
    cases R
    simp⟩

end predicate

section add

variable (L S : Language)

instance [L.DecidableEq] [S.DecidableEq] : (L.add S).DecidableEq :=
  ⟨fun k ↦ inferInstanceAs (_root_.DecidableEq (L.Func k ⊕ S.Func k)),
    fun k ↦ inferInstanceAs (_root_.DecidableEq (L.Rel k ⊕ S.Rel k))⟩

instance [L.Encodable] [S.Encodable] : (L.add S).Encodable :=
  ⟨fun k ↦ inferInstanceAs (_root_.Encodable (L.Func k ⊕ S.Func k)),
    fun k ↦ inferInstanceAs (_root_.Encodable (L.Rel k ⊕ S.Rel k))⟩

instance [L.Finite] [S.Finite] : (L.add S).Finite where
  func :=
    have : Fintype ((k : ℕ) × L.Func k) := Finite.func
    have : Fintype ((k : ℕ) × S.Func k) := Finite.func
    Fintype.ofEquiv _ (Equiv.sigmaSumDistrib L.Func S.Func).symm
  rel :=
    have : Fintype ((k : ℕ) × L.Rel k) := Finite.rel
    have : Fintype ((k : ℕ) × S.Rel k) := Finite.rel
    Fintype.ofEquiv _ (Equiv.sigmaSumDistrib L.Rel S.Rel).symm

instance [L.ORing] : (L.add S).ORing where

end add

section embedding

variable (L : Language) [L.ORing]

@[simp, grind =]
lemma ORing.embedding_func_zero :
    (ORing.embedding L).func Zero.zero = (Zero.zero : L.Func 0) := rfl

@[simp, grind =]
lemma ORing.embedding_func_one :
    (ORing.embedding L).func One.one = (One.one : L.Func 0) := rfl

@[simp, grind =]
lemma ORing.embedding_func_add :
    (ORing.embedding L).func Add.add = (Add.add : L.Func 2) := rfl

@[simp, grind =]
lemma ORing.embedding_func_mul :
    (ORing.embedding L).func Mul.mul = (Mul.mul : L.Func 2) := rfl

@[simp, grind =]
lemma ORing.embedding_rel_eq : (ORing.embedding L).rel Eq.eq = (Eq.eq : L.Rel 2) := rfl

@[simp, grind =]
lemma ORing.embedding_rel_lt : (ORing.embedding L).rel LT.lt = (LT.lt : L.Rel 2) := rfl

@[simp, grind =]
lemma ORing.embedding_oRing : ORing.embedding ℒₒᵣ = .id ℒₒᵣ := by
  ext k s <;> cases s <;> rfl

@[simp, grind =]
lemma ORing.embedding_add (S : Language) :
    ORing.embedding (Language.add ℒₒᵣ S) = Hom.add₁ ℒₒᵣ S := by
  ext k s <;> cases s <;> rfl

end embedding

end FFL.FirstOrder.Language
