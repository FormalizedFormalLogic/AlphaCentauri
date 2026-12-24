module

public import AlphaCentauri.FirstOrder.Arithmetic.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Coding
public import AlphaCentauri.FirstOrder.Incompleteness.ProvabilityAbstraction.Intuitionistic.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Logic

/-!
# Arithmetical interpretations of intuitionistic modal formulas

A realization assigns a sentence to each propositional variable, and the interpretation of a
formula sends `□` to an abstract provability predicate. The provability logic of a theory consists
of the formulas all of whose interpretations it proves.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open FirstOrder FirstOrder.ProvabilityAbstraction Formula

variable {α : Type*} {L : Language} [L.ReferenceableByᵢ L] {T₀ T : Theoryᵢ L}

/-- An assignment of a sentence to each propositional variable. -/
structure Realization (α : Type*) (L : Language) where
  val : α → Sentenceᵢ L

namespace Formula

/-- The interpretation of a formula under a realization, with `□` read as `𝔅`. -/
@[simp, grind]
def interpret (f : Realization α L) (𝔅 : Provabilityᵢ T₀ T) : Formula α → Sentenceᵢ L
  | #a    => f.val a
  | ⊥     => ⊥
  | A ⋏ B => A.interpret f 𝔅 ⋏ B.interpret f 𝔅
  | A ⋎ B => A.interpret f 𝔅 ⋎ B.interpret f 𝔅
  | A 🡒 B => A.interpret f 𝔅 🡒 B.interpret f 𝔅
  | □A    => 𝔅 (A.interpret f 𝔅)

variable {f : Realization α L} {𝔅 : Provabilityᵢ T₀ T} {A B : Formula α}

@[simp, grind =]
lemma interpret_neg : (∼A).interpret f 𝔅 = ∼A.interpret f 𝔅 := rfl

@[simp, grind =]
lemma interpret_top : (⊤ : Formula α).interpret f 𝔅 = ⊤ := rfl

lemma interpret_subst {β : Type*} {s : Substitution β α} {A : Formula β} :
    (A⟦s⟧).interpret f 𝔅 = A.interpret ⟨fun a ↦ (s a).interpret f 𝔅⟩ 𝔅 := by
  induction A <;> simp_all

end Formula

/-- The provability logic of `T` for `𝔅` relative to `U`: the formulas whose interpretation under
every realization is provable in `U`. -/
def _root_.FFL.FirstOrder.ArithmeticTheoryᵢ.provabilityLogicRelativeTo (T : ArithmeticTheoryᵢ)
    {T₀ : ArithmeticTheoryᵢ} (𝔅 : Provabilityᵢ T₀ T) (U : ArithmeticTheoryᵢ) : Logic α :=
  {A | ∀ f : Realization α ℒₒᵣ, U ⊢ A.interpret f 𝔅}

/-- The provability logic of `T` for `𝔅`. -/
abbrev _root_.FFL.FirstOrder.ArithmeticTheoryᵢ.provabilityLogic (T : ArithmeticTheoryᵢ)
    {T₀ : ArithmeticTheoryᵢ} (𝔅 : Provabilityᵢ T₀ T) : Logic α :=
  T.provabilityLogicRelativeTo 𝔅 T

end FFL.IntuitionisticProvabilityLogic
