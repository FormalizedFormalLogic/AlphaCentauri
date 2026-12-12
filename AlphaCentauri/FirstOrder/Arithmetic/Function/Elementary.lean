module

public import AlphaCentauri.ToMathlib.Computability.ElementaryClosure
public import Foundation.FirstOrder.Arithmetic.Basic

/-!
# Bounded formulas and the elementary closure

The characteristic functions of bounded arithmetic formulas lie in every elementary closure.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic

namespace FFL.FirstOrder.Arithmetic

variable {K : ∀ k, Set ((Fin k → ℕ) → ℕ)} {n : ℕ}

lemma elementaryClosure_valb (t : Semiterm ℒₒᵣ Empty n) :
    Nat.ElementaryClosure K (fun v : Fin n → ℕ ↦ t.valb v) := by
  induction t with
  | bvar i => exact .proj i
  | fvar x => exact x.elim
  | func f w ih =>
    cases f with
    | zero => exact .const 0
    | one => exact .const 1
    | add => exact (ih 0).fun_add (ih 1)
    | mul => exact (ih 0).fun_mul (ih 1)

open scoped Classical in
/-- The characteristic function of a bounded arithmetic formula, evaluated in `ℕ`, lies in the
elementary closure of every family `K`. -/
theorem elementaryClosure_ite_evalb {θ : ArithmeticSemisentence n} (hθ : ℬ[<, ℒₒᵣ].Closure θ) :
    Nat.ElementaryClosure K (fun v : Fin n → ℕ ↦ if θ.Evalb v then 1 else 0) := by
  induction hθ with
  | verum => simpa using Nat.ElementaryClosure.const 1
  | falsum => simpa using Nat.ElementaryClosure.const 0
  | rel r w =>
    cases r with
    | eq =>
      exact .ite_of_iff (.ite_eq (elementaryClosure_valb (w 0)) (elementaryClosure_valb (w 1)))
        fun _ ↦ .rfl
    | lt =>
      exact .ite_of_iff (.ite_lt (elementaryClosure_valb (w 0)) (elementaryClosure_valb (w 1)))
        fun _ ↦ .rfl
  | nrel r w =>
    cases r with
    | eq =>
      exact .ite_of_iff
        (.ite_not (.ite_eq (elementaryClosure_valb (w 0)) (elementaryClosure_valb (w 1))))
        fun _ ↦ .rfl
    | lt =>
      exact .ite_of_iff
        (.ite_not (.ite_lt (elementaryClosure_valb (w 0)) (elementaryClosure_valb (w 1))))
        fun _ ↦ .rfl
  | and _ _ ih₁ ih₂ => exact .ite_of_iff (ih₁.ite_and ih₂) fun _ ↦ by simp
  | or _ _ ih₁ ih₂ => exact .ite_of_iff (ih₁.ite_or ih₂) fun _ ↦ by simp
  | ball hR ht _ ih =>
    obtain rfl : _ = op(<) := Set.mem_singleton_iff.mp hR
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp ht
    exact .ite_of_iff (.ite_not (.ite_exists_lt (elementaryClosure_valb u) ih.ite_not))
      fun _ ↦ by simp
  | bexs hR ht _ ih =>
    obtain rfl : _ = op(<) := Set.mem_singleton_iff.mp hR
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp ht
    exact .ite_of_iff (.ite_exists_lt (elementaryClosure_valb u) ih) fun _ ↦ by simp

end FFL.FirstOrder.Arithmetic
