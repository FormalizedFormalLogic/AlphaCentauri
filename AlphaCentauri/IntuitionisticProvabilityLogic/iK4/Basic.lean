module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Logic

/-!
# The logic `iK4`
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A`.

- [AM18]
-/
abbrev Logic.iK4 {α : Type*} : Logic α := normalOf {□A 🡒 □□A | A}

notation "𝐢𝐊𝟒" => Logic.iK4

open Entailment

@[simp, grind .]
lemma Logic.iK4.axiom4 {α : Type*} {A : Formula α} : 𝐢𝐊𝟒 ⊢ □A 🡒 □□A := normalOf.axm (by simp)

end FFL.IntuitionisticProvabilityLogic

end
