module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Propositional
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Coding
public import AlphaCentauri.Propositional.Lindenbaum

/-!
# The Lindenbaum algebra of `𝗛𝗔`

The free Heyting algebra on `α` embeds into the Lindenbaum algebra of `𝗛𝗔` if and only if `α` is
countable.

- [AB05]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open FFL.Entailment
open Propositional (Logic Realization)

variable {α : Type*} [DecidableEq α]

lemma lindenbaumHom_uniformRealization_injective [Encodable α] :
    Function.Injective ((uniformRealization : Realization α ℒₒᵣ).lindenbaumHom 𝗛𝗔) :=
  (Realization.lindenbaumHom_injective_iff _ _).mpr
    fun _ ↦ provable_interpret_uniformRealization_iff

/-- The Lindenbaum algebra of intuitionistic propositional logic over `α`, which is the free
Heyting algebra on `α`, embeds into that of `𝗛𝗔` if and only if `α` is countable.

- [AB05] -/
theorem exists_injective_heytingHom_iff :
    (∃ h : HeytingHom (LindenbaumAlgebra (𝐈𝐧𝐭 : Logic α)) (LindenbaumAlgebra 𝗛𝗔),
      Function.Injective h) ↔ Countable α := by
  constructor
  · rintro ⟨h, hh⟩
    exact (hh.comp Propositional.Logic.Int.mk_atom_injective).countable
  · intro _
    have := Encodable.ofCountable α
    exact ⟨_, lindenbaumHom_uniformRealization_injective⟩

end FFL.FirstOrder.Arithmetic.HeytingArithmetic

end
