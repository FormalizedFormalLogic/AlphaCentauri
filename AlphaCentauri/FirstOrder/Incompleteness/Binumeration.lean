module

public import AlphaCentauri.FirstOrder.Arithmetic.PA.Induction
public import AlphaCentauri.FirstOrder.Incompleteness.FefermanProvability
public import AlphaCentauri.FirstOrder.Incompleteness.Reflexive

/-!
# Binumerations

Formulas deciding an axiom set inside a theory, and Feferman's binumeration, whose consistency
statement is provable in `𝗣𝗔`.

- [Lin97]
- [HP98]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.Entailment

namespace FFL.FirstOrder

/-- A formula which binumerates `S` in `T`: `T` proves it of the members of `S`, and refutes it of
the other sentences. -/
structure ArithmeticTheory.Binumeration (T S : ArithmeticTheory) where
  formula : ArithmeticSemisentence 1
  provable : ∀ σ ∈ S, T ⊢ formula/[⌜σ⌝]
  provable_neg : ∀ σ ∉ S, T ⊢ ∼formula/[⌜σ⌝]

namespace Arithmetic

open Bootstrapping

namespace Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `φ` is derivable in pure logic from finitely many sentences up to `x` satisfying `τ`. -/
def FefermanProvableUpTo (τ : ArithmeticSemisentence 1) (x φ : V) : Prop :=
  ∃ s : V, Derivable (∅ : ArithmeticTheory) s ∧
    ∀ y ∈ s, y = φ ∨ ∃ a ≤ x, (ℒₒᵣ).IsSentence a ∧ V ⊧/![a] τ ∧ y = neg ℒₒᵣ a

/-- The formula defining `FefermanProvableUpTo τ`. -/
noncomputable def fefermanProvableUpTo (τ : ArithmeticSemisentence 1) : ArithmeticSemisentence 2 :=
  “x φ. ∃ s, !(derivable (∅ : ArithmeticTheory)) s ∧
    ∀ y ∈' s, y = φ ∨ ∃ a <⁺ x, !(isSentence ℒₒᵣ).sigma a ∧ !τ a ∧ !(negGraph ℒₒᵣ) y a”

/-- `x` satisfies `τ`, and the sentences up to `x` satisfying `τ` are consistent. -/
noncomputable def fefermanNumeration (τ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. !τ x ∧ ¬!(fefermanProvableUpTo τ) x ⌜(⊥ : ArithmeticSentence)⌝”

variable {τ : ArithmeticSemisentence 1} {x φ : V}

instance fefermanProvableUpTo_defined :
    ℒₒᵣ-relation[V] (FefermanProvableUpTo τ) via fefermanProvableUpTo τ :=
  .mk fun v ↦ by simp [fefermanProvableUpTo, FefermanProvableUpTo]

@[simp]
lemma models_fefermanNumeration_iff :
    V ⊧/![x] (fefermanNumeration τ) ↔
      V ⊧/![x] τ ∧ ¬FefermanProvableUpTo τ x (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simp [fefermanNumeration]

/-- `𝗣𝗔` proves the consistency of the sentences satisfying `fefermanNumeration τ`.
- [Lin97]
- [HP98] -/
theorem provable_fefermanCon_fefermanNumeration (τ : ArithmeticSemisentence 1) :
    𝗣𝗔 ⊢ fefermanCon (fefermanNumeration τ) :=
  complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    apply models_fefermanCon_iff.mpr
    rintro ⟨s, hs, H⟩
    let P (a : V) : Prop :=
      (ℒₒᵣ).IsSentence a ∧ V ⊧/![a] (fefermanNumeration τ) ∧ neg ℒₒᵣ a ∈ s
    have hP : ℒₒᵣ-predicate P := by
      have h₁ : ℒₒᵣ-relation fun a s : V ↦
          (ℒₒᵣ).IsSentence a ∧ V ⊧/![a] (fefermanNumeration τ) ∧ neg ℒₒᵣ a ∈ s :=
        Defined.to_definable (φ := “a s. !(isSentence ℒₒᵣ).sigma a ∧ !(fefermanNumeration τ) a ∧
          ∃ y ∈' s, !(negGraph ℒₒᵣ) y a”) <| .mk fun v ↦ by simp
      exact h₁.comp (.projection 0) (.const s)
    by_cases h : ∃ a, P a
    · obtain ⟨t, ht, -⟩ := sigma₁_replacement (f := neg ℒₒᵣ) (by definability) s
      obtain ⟨a, ⟨-, haτ, -⟩, ha⟩ := Peano.greatest_number hP h (b := t) <| by
        rintro a ⟨ha, -, has⟩
        exact (lt_of_mem <| (ht a).mpr ⟨_, has, ha.isSemiformula.isUFormula.neg_neg.symm⟩).le
      apply (models_fefermanNumeration_iff.mp haτ).right
      use s, hs
      intro x hx
      refine (H x hx).imp_right ?_
      rintro ⟨a', ha', haτ', rfl⟩
      exact ⟨a', ha a' ⟨ha', haτ', hx⟩, ha', (models_fefermanNumeration_iff.mp haτ').left, rfl⟩
    · have h₁ := Peano.reflexive ∅ (Set.empty_subset _) Set.finite_empty
      let _ := Theory.Presentation.ofFinite (∅ : ArithmeticTheory) Set.finite_empty
      apply (consistent.defined ∅).mp <| models_of_provable (M := V) inferInstance h₁
      apply hs.of_empty.toProvable_of_forall_neg (by simp)
      intro x hx
      refine (H x hx).imp_right ?_
      rintro ⟨a, ha, haτ, rfl⟩
      exact absurd ⟨a, ha, haτ, hx⟩ h

end Bootstrapping

end Arithmetic

namespace ArithmeticTheory

open Arithmetic Bootstrapping

namespace Binumeration

variable {T S : ArithmeticTheory}

lemma models_formula_iff (b : T.Binumeration S) {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    [V↓[ℒₒᵣ] ⊧* T] {σ : ArithmeticSentence} : V ⊧/![⌜σ⌝] b.formula ↔ σ ∈ S := by
  by_cases h : σ ∈ S
  · simpa [models_iff, h] using models_of_provable (M := V) inferInstance (b.provable σ h)
  · simpa [models_iff, h] using models_of_provable (M := V) inferInstance (b.provable_neg σ h)

/-- If `T` proves the consistency of every finite subset of `S`, then `fefermanNumeration` turns a
binumeration of `S` in `T` into another one.
- [Lin97]
- [HP98] -/
noncomputable def feferman [𝗜𝚺₁ ⪯ T] (b : T.Binumeration S)
    (h : ∀ W ⊆ S, ∀ hW : W.Finite,
      let _ := Theory.Presentation.ofFinite W hW
      T ⊢ W.consistent.val) : T.Binumeration S where
  formula := fefermanNumeration b.formula
  provable σ hσ := complete.{0} T _ fun V _ _ ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ T inferInstance
    suffices ¬FefermanProvableUpTo b.formula (⌜σ⌝ : V) ⌜(⊥ : ArithmeticSentence)⌝ by
      simpa [models_iff, b.models_formula_iff, hσ]
    rintro ⟨s, hs, H⟩
    have hW : {π ∈ S | (⌜π⌝ : ℕ) ≤ ⌜σ⌝}.Finite := by
      apply Set.Finite.of_injOn (f := fun π ↦ (⌜π⌝ : ℕ)) (t := Set.Iic ⌜σ⌝) _ _ (Set.finite_Iic _)
      · exact fun π hπ ↦ hπ.right
      · intro π _ π' _ h
        simpa using h
    have h₁ := h _ (Set.sep_subset _ _) hW
    let _ := Theory.Presentation.ofFinite _ hW
    apply (consistent.defined _).mp <| models_of_provable (M := V) inferInstance h₁
    apply hs.of_empty.toProvable_of_forall_neg (by simp)
    intro y hy
    refine (H y hy).imp_right ?_
    rintro ⟨a, haσ, ha, haτ, rfl⟩
    rw [← Sentence.coe_quote_eq_quote] at haσ
    obtain ⟨n, rfl⟩ := eq_nat_of_le_nat haσ
    obtain ⟨π, rfl⟩ := Language.IsSemisentence.sound_natCast (n := 0) (by simpa using ha)
    rw [Sentence.coe_quote_eq_quote] at haτ ⊢
    exact ⟨_, rfl, internalize_provability <| by_axm <|
      And.intro (b.models_formula_iff.mp haτ) (by exact_mod_cast haσ)⟩
  provable_neg σ hσ := complete.{0} T _ fun V _ _ ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ T inferInstance
    simp [models_iff, b.models_formula_iff, hσ]

/-- If `T` has a binumeration in itself, it has one whose consistency statement `𝗣𝗔` proves.
- [Lin97]
- [HP98] -/
theorem exists_provable_fefermanCon [𝗣𝗔 ⪯ T] (b : T.Binumeration T) :
    ∃ b' : T.Binumeration T, 𝗣𝗔 ⊢ fefermanCon b'.formula :=
  have : 𝗜𝚺₁ ⪯ T := WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔) inferInstance
  ⟨b.feferman reflexive_of_Peano_le, provable_fefermanCon_fefermanNumeration _⟩

end Binumeration

end ArithmeticTheory

end FFL.FirstOrder
