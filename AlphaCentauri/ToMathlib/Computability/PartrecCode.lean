module

public import Mathlib.Computability.Halting

/-!
# Domains of the partial recursive functions
-/

@[expose] public section

open Encodable

namespace Nat.Partrec.Code

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- The set of the inputs on which the function with code `c` is defined, written `W_c` in the
literature. -/
def domain (c : Code) : Set α := {a | (c.eval (encode a)).Dom}

@[simp, grind =]
lemma mem_domain {c : Code} {a : α} : a ∈ c.domain ↔ (c.eval (encode a)).Dom := Iff.rfl

lemma rePred_mem_iff_exists_domain_eq {W : Set α} :
    REPred (· ∈ W) ↔ ∃ c : Code, c.domain = W := by
  constructor
  · intro hW
    obtain ⟨c, hc⟩ := exists_code.mp hW
    use c
    ext a
    simp [hc, Part.assert]
  · rintro ⟨c, rfl⟩
    exact (eval_part.comp (.const c) Computable.encode).dom_re

/-- A code for each section of an r.e. relation can be computed from the parameter. -/
lemma exists_computable_domain_eq {R : β → α → Prop}
    (hR : REPred fun x : β × α ↦ R x.1 x.2) :
    ∃ s : β → Code, Computable s ∧ ∀ b, (s b).domain = {a | R b a} := by
  obtain ⟨c, hc⟩ := rePred_mem_iff_exists_domain_eq (W := {x : β × α | R x.1 x.2}) |>.mp hR
  refine ⟨fun b ↦ curry c (encode b),
    primrec₂_curry.to_comp.comp (.const c) Computable.encode, ?_⟩
  intro b
  ext a
  rw [mem_domain, eval_curry]
  exact Set.ext_iff.mp hc (b, a)

end Nat.Partrec.Code
