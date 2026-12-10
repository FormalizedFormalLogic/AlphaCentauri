module

public import AlphaCentauri.InterpretabilityLogic.Logic.CL.Basic

/-!
# The logic `𝐂𝐋` extended by `M*` and principles of `𝚺ᴬ₁`-conservativity
-/

@[expose] public section

namespace FFL.InterpretabilityLogic

open Entailment Formula

variable {α : Type*}

/-- `θ(A) = ◇A ⋏ (A ▷ (A ⋏ ◇A))`, the formula equivalent to
`⟨1⟩A` under the arithmetical interpretation of `▷` as `𝚺ᴬ₁`-conservativity.

- [Ign92, Theorem 8.1]
- [Ign93, Theorem 12.1]
-/
abbrev Formula.sigma1Possibility (A : Formula α) : Formula α := ◇A ⋏ (A ▷ (A ⋏ ◇A))

namespace Axioms

variable (A B C : Formula α)

/-- - [Ign91, §10]
- [Ign92, Theorem 8.2]
- [Ign93, Theorem 12.2]
-/
protected abbrev Mstar : Formula α := A ▷ B 🡒 (A ⋏ ◇C) ▷ (B ⋏ ◇C)

/-- The principle `A5*` with `θ(A)` in place of `⟨1⟩A`.

- [Ign92, Theorem 8.2]
- [Ign93, Theorem 12.2]
-/
protected abbrev J5star : Formula α := A.sigma1Possibility ▷ A

/-- The principle `P*` with `θ(A ▷ B)` in place of `⟨1⟩(A ▷ B)`.

- [Ign92, Theorem 8.2]
- [Ign93, Theorem 12.2]
-/
protected abbrev Pstar : Formula α := (A ▷ B).sigma1Possibility 🡒 A ▷ B

/-- The principle `A2*` with `θ` in place of `⟨1⟩`.

- [Ign92, Theorem 8.2]
- [Ign93, Theorem 12.2]
-/
protected abbrev J4star : Formula α := A ▷ B 🡒 A.sigma1Possibility 🡒 B.sigma1Possibility

/-- The principle `C` with `θ(A)` in place of `⟨1⟩A`.

- [Ign92, Theorem 8.2]
- [Ign93, Theorem 12.2]
-/
protected abbrev C : Formula α := A.sigma1Possibility 🡒 ⊤ ▷ A

/-- The principle `D` with `θ(B)` in place of `⟨1⟩B`.

- [Ign92, Theorem 8.2]
- [Ign93, Theorem 12.2]
-/
protected abbrev D : Formula α := A ▷ (B ⋏ ◇A) 🡒 ◇A 🡒 B.sigma1Possibility

end Axioms

/-- - [Ign91, §10] -/
abbrev Logic.CLMStar : Logic α := Logic.ofCLAxioms {Axioms.Mstar A B C | (A) (B) (C)}

notation "𝐂𝐋𝐌*" => Logic.CLMStar

end FFL.InterpretabilityLogic
