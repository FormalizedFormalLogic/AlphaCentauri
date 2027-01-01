module

public import AlphaCentauri.Propositional.Interpret

/-!
# Admissible propositional rules

A rule `A / B` is admissible in a logic if every substitution instance of `B` is provable whenever
that of `A` is, and admissible in an intuitionistic first-order theory if the same holds for its
interpretations under realizations.

- [AB05]
- [Vis02]
-/

@[expose] public section

namespace FFL

open FirstOrder FFL.Entailment Propositional.Formula
open Propositional (Realization)
open scoped Propositional.Formula

variable {α : Type*} {L : Language} {A B C : Propositional.Formula α}

/-- The rule `A / B` is admissible in the logic `Λ`. -/
def Propositional.Logic.Admissible (Λ : Propositional.Logic α) (A B : Propositional.Formula α) :
    Prop :=
  ∀ s : Substitution α α, Λ ⊢ A⟦s⟧ → Λ ⊢ B⟦s⟧

/-- The rule `A / B` is admissible in the theory `T`. -/
def FirstOrder.Theoryᵢ.Admissible (T : Theoryᵢ L) (A B : Propositional.Formula α) : Prop :=
  ∀ f : Realization α L, T ⊢ A.interpret f → T ⊢ B.interpret f

namespace Propositional.Logic

variable {Λ : Propositional.Logic α}

@[simp, grind .]
lemma Admissible.refl (A : Propositional.Formula α) : Λ.Admissible A A := fun _ h ↦ h

lemma Admissible.trans (h₁ : Λ.Admissible A B) (h₂ : Λ.Admissible B C) : Λ.Admissible A C :=
  fun s h ↦ h₂ s (h₁ s h)

lemma Admissible.and [Entailment.Minimal Λ] (h₁ : Λ.Admissible A B) (h₂ : Λ.Admissible A C) :
    Λ.Admissible A (B ⋏ C) :=
  fun s h ↦ K_intro (h₁ s h) (h₂ s h)

lemma Int.admissible_of_provable_imp (h : 𝐈𝐧𝐭 ⊢ A 🡒 B) :
    (𝐈𝐧𝐭 : Propositional.Logic α).Admissible A B :=
  fun s hA ↦ Propositional.Logic.minimalOf.subst h s ⨀ hA

end Propositional.Logic

namespace FirstOrder.Theoryᵢ

variable {T : Theoryᵢ L}

@[simp, grind .]
lemma Admissible.refl (A : Propositional.Formula α) : T.Admissible A A := fun _ h ↦ h

lemma Admissible.trans (h₁ : T.Admissible A B) (h₂ : T.Admissible B C) : T.Admissible A C :=
  fun f h ↦ h₂ f (h₁ f h)

lemma Admissible.and (h₁ : T.Admissible A B) (h₂ : T.Admissible A C) : T.Admissible A (B ⋏ C) :=
  fun f h ↦ K_intro (h₁ f h) (h₂ f h)

lemma admissible_of_provable_imp (h : 𝐈𝐧𝐭 ⊢ A 🡒 B) : T.Admissible A B :=
  fun _ hA ↦ Propositional.Logic.Int.provable_interpret h ⨀ hA

/-- A rule admissible in a theory whose propositional logic is contained in `𝐈𝐧𝐭` is admissible in
`𝐈𝐧𝐭`.

- [Vis02] -/
theorem Admissible.int_admissible (h : T.Admissible A B)
    (hT : ∀ C : Propositional.Formula α, (∀ f : Realization α L, T ⊢ C.interpret f) → 𝐈𝐧𝐭 ⊢ C) :
    (𝐈𝐧𝐭 : Propositional.Logic α).Admissible A B := by
  intro s hA
  apply hT
  intro f
  rw [interpret_subst]
  apply h
  rw [← interpret_subst]
  exact Propositional.Logic.Int.provable_interpret hA

end FirstOrder.Theoryᵢ

end FFL

end
