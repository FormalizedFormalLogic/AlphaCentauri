module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Parameters
public import AlphaCentauri.Propositional.Entailment.PrimeFactorization

/-!
# Substitutional prime factorization

Sets of modal formulas all of whose substitution instances are finite disjunctions of prime
instances of members.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic

open Entailment Formula

variable {ν π : Type*} {T : Logic (ν ⊕ π)} {Γ : Set (Formula (ν ⊕ π))}

/-- For every `A` in `Γ` and every substitution `θ` for the variables, `θ(A)` is equivalent in `T`
to a finite disjunction of formulas `θ(E)` that are prime in `T`, with `E` in `Γ`.

- [Moj22] -/
def HasSubstitutionalPrimeFactorization (T : Logic (ν ⊕ π)) (Γ : Set (Formula (ν ⊕ π))) : Prop :=
  ∀ A ∈ Γ, ∀ θ : VarSubstitution ν π, ∃ l : List (Formula (ν ⊕ π)),
    (∀ E ∈ l, E ∈ Γ ∧ IsPrime T (E.substVar θ)) ∧ T ⊢ A.substVar θ 🡘 ⋁(l.map (substVar θ))

lemma hasSubstitutionalPrimeFactorization_iff_forall_image :
    T.HasSubstitutionalPrimeFactorization Γ ↔
      ∀ θ : VarSubstitution ν π, HasPrimeFactorization T (substVar θ '' Γ) := by
  constructor
  · rintro h θ _ ⟨A, hA, rfl⟩
    obtain ⟨l, hl, h₁⟩ := h A hA θ
    use l.map (substVar θ)
    grind
  · intro h A hA θ
    obtain ⟨l, hl, h₁⟩ := h θ _ <| Set.mem_image_of_mem _ hA
    obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map fun E : Γ ↦ E.val.substVar θ) := by
      rw [Set.range_list_map]
      intro B hB
      obtain ⟨E, hE, rfl⟩ := (hl B hB).1
      exact ⟨⟨E, hE⟩, rfl⟩
    use l.map Subtype.val
    simp_all

lemma HasSubstitutionalPrimeFactorization.hasPrimeFactorization
    (h : T.HasSubstitutionalPrimeFactorization Γ) : HasPrimeFactorization T Γ := by
  simpa using hasSubstitutionalPrimeFactorization_iff_forall_image.mp h fun x ↦ atom (.inl x)

end FFL.IntuitionisticProvabilityLogic.Logic

end
