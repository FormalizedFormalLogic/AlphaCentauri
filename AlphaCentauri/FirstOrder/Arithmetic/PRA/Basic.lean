module

public import AlphaCentauri.Syntax.Predicate.Language
public import Foundation.FirstOrder.Syntax.Classical.BoundingHierarchy
public import Foundation.FirstOrder.Syntax.Classical.Eq

/-!
# Primitive recursive arithmetic and its extensions in `ℒₚᵣ`

The `ℒₚᵣ`-theories `𝗣𝗥𝗔`, `𝗜𝚺[n](PR)` and `𝗣𝗔(PR)`, whose induction schemata are written with
the symbols of zero and successor.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Language Semiterm

/-- The induction axiom for `φ`, with zero and successor read as the symbols `PrimrecCode.zero`
and `PrimrecCode.succ`. -/
def primrecSuccInd {ξ} (φ : Semiformula ℒₚᵣ ξ 1) : Formula ℒₚᵣ ξ :=
  “!φ !!(func PrimrecCode.zero ![]) → (∀ x, !φ x → !φ !!(func PrimrecCode.succ ![#0])) →
    ∀ x, !φ x”

/-- The universal closures of `primrecSuccInd φ` for the formulas `φ` in `Γ`. -/
def primrecInductionOn (Γ : Semiformula ℒₚᵣ ℕ 1 → Prop) : Set (Sentence ℒₚᵣ) :=
  { σ | ∃ φ : Semiformula ℒₚᵣ ℕ 1, Γ φ ∧ σ = .univCl (primrecSuccInd φ) }

/-- The defining equations of the function symbols of `ℒₚᵣ` coded by projection, composition and
primitive recursion. -/
def primrecDefiningEquations : Set (Sentence ℒₚᵣ) :=
  { σ | ∃ k, ∃ i : Fin k, σ = ∀¹* “!!(func (PrimrecCode.proj i) (#·)) = !!(#i)” } ∪
  { σ | ∃ m k, ∃ g : PrimrecCode m, ∃ h : Fin m → PrimrecCode k,
      σ = ∀¹* “!!(func (PrimrecCode.comp g h) (#·)) = !!(func g fun j ↦ func (h j) (#·))” } ∪
  { σ | ∃ k, ∃ g : PrimrecCode k, ∃ h : PrimrecCode (k + 2),
      σ = ∀¹* “!!(func (PrimrecCode.prec g h) (func PrimrecCode.zero ![] :> (#·))) =
        !!(func g (#·))” } ∪
  { σ | ∃ k, ∃ g : PrimrecCode k, ∃ h : PrimrecCode (k + 2),
      σ = ∀¹* “!!(func (PrimrecCode.prec g h) (func PrimrecCode.succ ![#0] :> (#·.succ))) =
        !!(func h (#0 :> func (PrimrecCode.prec g h) (#0 :> (#·.succ)) :> (#·.succ)))” }

/-- Primitive recursive arithmetic: the defining equations, the successor axioms and induction for
open formulas. -/
abbrev PrimitiveRecursiveArithmetic : Theory ℒₚᵣ :=
  𝗘𝗤 ℒₚᵣ ∪ primrecDefiningEquations ∪
    {“∀ x, !!(func PrimrecCode.succ ![#0]) ≠ !!(func PrimrecCode.zero ![])”,
      “∀ x y, !!(func PrimrecCode.succ ![#1]) = !!(func PrimrecCode.succ ![#0]) → x = y”} ∪
    primrecInductionOn Semiformula.Open

@[inherit_doc]
notation "𝗣𝗥𝗔" => PrimitiveRecursiveArithmetic

/-- `𝗣𝗥𝗔` with induction for the prenex `𝚺` formulas of `ℒₚᵣ` of level `n`, `n` alternating
quantifiers beginning with `∃` before an open formula. -/
abbrev ISigmaPrimrec (n : ℕ) : Theory ℒₚᵣ := 𝗣𝗥𝗔 ∪ primrecInductionOn (ℬ[ℒₚᵣ].PrenexHierarchy 𝚺 n)

@[inherit_doc]
notation "𝗜𝚺[" n "](PR)" => ISigmaPrimrec n

@[inherit_doc]
notation "𝗜𝚺₁(PR)" => ISigmaPrimrec 1

/-- `𝗣𝗥𝗔` with induction for all formulas of `ℒₚᵣ`. -/
abbrev PeanoPrimrec : Theory ℒₚᵣ := 𝗣𝗥𝗔 ∪ primrecInductionOn fun _ ↦ True

@[inherit_doc]
notation "𝗣𝗔(PR)" => PeanoPrimrec

instance : 𝗘𝗤 ℒₚᵣ ⪯ 𝗣𝗥𝗔 := Entailment.WeakerThan.ofSubset fun _ h ↦ .inl (.inl (.inl h))

instance (n : ℕ) : 𝗘𝗤 ℒₚᵣ ⪯ 𝗜𝚺[n](PR) :=
  Entailment.WeakerThan.ofSubset fun _ h ↦ .inl (.inl (.inl (.inl h)))

instance : 𝗘𝗤 ℒₚᵣ ⪯ 𝗣𝗔(PR) := Entailment.WeakerThan.ofSubset fun _ h ↦ .inl (.inl (.inl (.inl h)))

end FFL.FirstOrder.Arithmetic
