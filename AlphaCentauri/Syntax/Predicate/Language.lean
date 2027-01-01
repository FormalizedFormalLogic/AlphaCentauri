module

public import Foundation.Syntax.Predicate.Language

@[expose] public section
/-!
# The language of a single predicate symbol, and sums of languages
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

end FFL.FirstOrder.Language
