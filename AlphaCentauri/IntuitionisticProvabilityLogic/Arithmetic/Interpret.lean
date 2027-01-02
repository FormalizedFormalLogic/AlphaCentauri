module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Coding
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

open Entailment FirstOrder FirstOrder.ProvabilityAbstraction Formula
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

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

@[simp, grind =]
lemma interpret_conj₂ : ∀ Γ : List (Formula α),
    (⋀Γ).interpret f 𝔅 = ⋀(Γ.map fun A ↦ A.interpret f 𝔅)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A.interpret f 𝔅 ⋏ ·) <| interpret_conj₂ (B :: Γ)

@[simp, grind =]
lemma interpret_disj₂ : ∀ Γ : List (Formula α),
    (⋁Γ).interpret f 𝔅 = ⋁(Γ.map fun A ↦ A.interpret f 𝔅)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A.interpret f 𝔅 ⋎ ·) <| interpret_disj₂ (B :: Γ)

@[simp, grind =]
lemma interpret_conj {Γ : FormulaFinset α} :
    Γ.conj.interpret f 𝔅 = ⩕ A ∈ Γ, A.interpret f 𝔅 := by
  have h (l : List (Formula α)) : (⋀l).interpret f 𝔅 = l.conj' (·.interpret f 𝔅) := by
    induction l with
    | nil => simp
    | cons A l ih => cases l <;> simp_all
  exact h _

lemma interpret_subst {β : Type*} {s : Substitution β α} {A : Formula β} :
    (A⟦s⟧).interpret f 𝔅 = A.interpret ⟨fun a ↦ (s a).interpret f 𝔅⟩ 𝔅 := by
  induction A <;> simp_all

end Formula

/-- The theorems of `normalOf 𝔸` are provable in `T₀` under `f` if the formulas in `𝔸` are. -/
theorem Logic.normalOf.arithmetical_soundness [T₀ ⪯ T] {𝔅 : Provabilityᵢ T₀ T} [𝔅.HBL1] [𝔅.HBL2]
    {f : Realization α L} {𝔸 : Set (Formula α)} {A : Formula α}
    (h𝔸 : ∀ B ∈ 𝔸, T₀ ⊢ B.interpret f 𝔅) (h : Logic.normalOf 𝔸 ⊢ A) : T₀ ⊢ A.interpret f 𝔅 := by
  induction h with
  | axm hA => exact h𝔸 _ hA
  | nec _ ih => exact 𝔅.D1 <| WeakerThan.pbl ih
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | axiomK => exact 𝔅.D2
  | verum => exact Entailment.verum
  | implyK => exact Entailment.implyK
  | implyS => exact Entailment.implyS
  | andElimL => exact and₁
  | andElimR => exact and₂
  | andIntro => exact and₃
  | orIntroL => exact or₁
  | orIntroR => exact or₂
  | orElim => exact or₃
  | efq => exact Entailment.efq

/-- The provability logic of `T` for `𝔅` relative to `U`: the formulas whose interpretation under
every realization is provable in `U`. -/
def _root_.FFL.FirstOrder.ArithmeticTheoryᵢ.provabilityLogicRelativeTo (T : ArithmeticTheoryᵢ)
    {T₀ : ArithmeticTheoryᵢ} (𝔅 : Provabilityᵢ T₀ T) (U : ArithmeticTheoryᵢ) : Logic α :=
  {A | ∀ f : Realization α ℒₒᵣ, U ⊢ A.interpret f 𝔅}

/-- The provability logic of `T` for `𝔅`. -/
abbrev _root_.FFL.FirstOrder.ArithmeticTheoryᵢ.provabilityLogic (T : ArithmeticTheoryᵢ)
    {T₀ : ArithmeticTheoryᵢ} (𝔅 : Provabilityᵢ T₀ T) : Logic α :=
  T.provabilityLogicRelativeTo 𝔅 T

/-! ### Realizations in a class of sentences -/

/-- A realization sending every atom to the intuitionistic reading of a sentence in `Γ`. -/
structure RealizationOn (α : Type*) (Γ : ArithmeticSentence → Prop) extends Realization α ℒₒᵣ where
  mem : ∀ a, ∃ σ, Γ σ ∧ val a = σⁱ

/-- - [AM18] -/
abbrev Sigma1Realization (α : Type*) := RealizationOn α (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)

/-- The formulas whose interpretations by realizations in `Γ` are all provable in `U`. -/
def _root_.FFL.FirstOrder.ArithmeticTheoryᵢ.provabilityLogicRelativeToOn (T : ArithmeticTheoryᵢ)
    {T₀ : ArithmeticTheoryᵢ} (𝔅 : Provabilityᵢ T₀ T) (U : ArithmeticTheoryᵢ)
    (Γ : ArithmeticSentence → Prop) : Logic α :=
  {A | ∀ f : RealizationOn α Γ, U ⊢ A.interpret f.toRealization 𝔅}

/-- For `Γ` the class of `𝚺ᴬ₁` sentences, this is the `𝚺ᴬ₁`-provability logic of `T`.

- [AM18] -/
abbrev _root_.FFL.FirstOrder.ArithmeticTheoryᵢ.provabilityLogicOn (T : ArithmeticTheoryᵢ)
    {T₀ : ArithmeticTheoryᵢ} (𝔅 : Provabilityᵢ T₀ T) (Γ : ArithmeticSentence → Prop) : Logic α :=
  T.provabilityLogicRelativeToOn 𝔅 T Γ

section

variable {T₀ T U : ArithmeticTheoryᵢ} {𝔅 : Provabilityᵢ T₀ T} {Γ Γ₁ Γ₂ : ArithmeticSentence → Prop}
  {A : Formula α}

lemma provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn :
    T.provabilityLogicRelativeTo 𝔅 U (α := α) ⪯ T.provabilityLogicRelativeToOn 𝔅 U Γ :=
  ⟨fun _ hA f ↦ hA f.toRealization⟩

lemma provabilityLogicRelativeToOn_weakerThan_of_imp (h : ∀ σ, Γ₁ σ → Γ₂ σ) :
    T.provabilityLogicRelativeToOn 𝔅 U Γ₂ (α := α) ⪯ T.provabilityLogicRelativeToOn 𝔅 U Γ₁ :=
  ⟨fun _ hA f ↦ hA ⟨f.toRealization, fun a ↦ (f.mem a).imp fun _ ↦ .imp_left (h _)⟩⟩

instance : ModusPonens (T.provabilityLogicRelativeToOn 𝔅 U Γ (α := α)) :=
  ⟨fun h₁ h₂ f ↦ h₁ f ⨀ h₂ f⟩

@[grind ←]
lemma provabilityLogicOn_nec [𝔅.HBL1] [T₀ ⪯ T] (h : T.provabilityLogicOn 𝔅 Γ ⊢ A) :
    T.provabilityLogicOn 𝔅 Γ ⊢ □A :=
  fun f ↦ WeakerThan.pbl (𝔅.D1 (h f))

end

end FFL.IntuitionisticProvabilityLogic
