module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.BinderNotation
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Equality axioms for intuitionistic first-order logic
-/

namespace FFL.FirstOrder

variable {L : Language} [L.Eq]

@[simp, grind =]
lemma Semiformulaᵢ.rew_eq {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂)
    (t u : Semiterm L ξ₁ n₁) :
    ω ▹ (ᵢ“!!t = !!u” : Semiformulaᵢ L ξ₁ n₁) = ᵢ“!!(ω t) = !!(ω u)” := by
  simp [rew_rel, Matrix.fun_eq_vec_two]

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

@[simp, grind .]
lemma Theoryᵢ.Eq.finite [L.Finite] : Set.Finite (𝗘𝗤ᵢ L) := by
  have : Fintype ((k : ℕ) × L.Func k) := Language.Finite.func
  have : Fintype ((k : ℕ) × L.Rel k) := Language.Finite.rel
  apply ((Set.toFinite {refl L, symm L, trans L}).union
    (Set.finite_range fun f : (k : ℕ) × L.Func k ↦ funcExt f.2) |>.union
    (Set.finite_range fun r : (k : ℕ) × L.Rel k ↦ relExt r.2)).subset
  rintro σ (⟨⟩ : IsEqAxiomᵢ L σ)
  case funcExt k f => exact .inl <| .inr ⟨⟨k, f⟩, rfl⟩
  case relExt k r => exact .inr ⟨⟨k, r⟩, rfl⟩
  all_goals simp

end FFL.FirstOrder
