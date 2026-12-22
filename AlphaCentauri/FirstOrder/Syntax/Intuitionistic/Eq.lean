module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.BinderNotation
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Equality axioms for intuitionistic first-order logic
-/

namespace FFL.FirstOrder

variable {L : Language} [L.Eq]

namespace Theoryᵢ.Eq

variable (L)

def refl : Sentenceᵢ L := ᵢ“∀ x, x = x”

def symm : Sentenceᵢ L := ᵢ“∀ x y, x = y → y = x”

def trans : Sentenceᵢ L := ᵢ“∀ x y z, x = y → y = z → x = z”

variable {L}

def funcExt {k : ℕ} (f : L.Func k) : Sentenceᵢ L :=
  let σ : Semisentenceᵢ L (k + k) :=
    ᵢ“(⋀ i, #(i.addCast k) = #(i.addNat k)) →
      !!(Semiterm.func f fun i ↦ #(i.addCast k)) = !!(Semiterm.func f fun i ↦ #(i.addNat k))”
  ∀¹* σ

def relExt {k : ℕ} (r : L.Rel k) : Sentenceᵢ L :=
  let σ : Semisentenceᵢ L (k + k) :=
    ᵢ“(⋀ i, #(i.addCast k) = #(i.addNat k)) →
      !!(Semiformulaᵢ.rel r fun i ↦ #(i.addCast k)) → !!(Semiformulaᵢ.rel r fun i ↦ #(i.addNat k))”
  ∀¹* σ

end Theoryᵢ.Eq

variable (L)

inductive IsEqAxiomᵢ : Sentenceᵢ L → Prop
  | refl : IsEqAxiomᵢ (Theoryᵢ.Eq.refl L)
  | symm : IsEqAxiomᵢ (Theoryᵢ.Eq.symm L)
  | trans : IsEqAxiomᵢ (Theoryᵢ.Eq.trans L)
  | funcExt {k} (f : L.Func k) : IsEqAxiomᵢ (Theoryᵢ.Eq.funcExt f)
  | relExt {k} (r : L.Rel k) : IsEqAxiomᵢ (Theoryᵢ.Eq.relExt r)

/-- The equality axioms of the language `L`, as a theory of intuitionistic logic. -/
def Theoryᵢ.equality : Theoryᵢ L := {φ | IsEqAxiomᵢ L φ}

@[inherit_doc]
notation "𝗘𝗤ᵢ" => Theoryᵢ.equality

end FFL.FirstOrder
