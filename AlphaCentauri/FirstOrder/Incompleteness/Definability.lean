module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Incompleteness
public import AlphaCentauri.FirstOrder.Arithmetic.EA.IteratedExponentialBound
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! # Presentations of arithmetic theories -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic.EA

namespace FFL.FirstOrder.Theory.ElementaryPresented

open Arithmetic

/-- A theory with a `𝚫ᴬ₁` presentation proper in every model of `𝗘𝗔` is elementary presented. -/
noncomputable abbrev ofΔ₁ (T : ArithmeticTheory) [T.Δ₁]
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔], T.Δ₁ch.ProperOn V) :
    T.ElementaryPresented := Classical.choice <| by
  obtain ⟨θ, m, hθ⟩ := exists_strictSigma1_matrix_of_properOn T.Δ₁ch h
  exact ⟨{
    ax := ⟨“x. ∃ w < !!(EA.expIterate m #0), !(Semiformula.lMap Language.Hom.oRingExp θ.val) w x”,
      by simp [EA.closure_lMap_oRingExp θ.bounded]⟩
    mem_iff φ := by
      rw [← Theory.Δ₁.mem_iff (T := T) φ, (hθ ℕ ![(⌜φ⌝ : ℕ)]).2 (⌜φ⌝ : ℕ) _
        (Fin.forall_fin_one.mpr (Or.inl rfl)) (EA.iteratedExponential_iterate _ m)]
      simp }⟩

end FFL.FirstOrder.Theory.ElementaryPresented

namespace FFL.FirstOrder.Arithmetic

open Theory.ElementaryPresented

noncomputable instance PeanoMinus.elementaryPresented :
    (𝗣𝗔⁻ : ArithmeticTheory).ElementaryPresented :=
  ofFinite _ PeanoMinus.finite

/-- - [AB05, §3.2] -/
noncomputable instance ElementaryArithmetic.elementaryPresented : 𝗘𝗔.ElementaryPresented :=
  ofΔ₁ _ fun V _ _ ↦ (inferInstance : EA.LocallyDelta0Axioms _ V).properOn

noncomputable instance ISigma.elementaryPresented (n : ℕ) : (𝗜𝚺 n).ElementaryPresented :=
  ofΔ₁ _ fun V _ _ ↦ (inferInstance : EA.LocallyDelta0Axioms _ V).properOn

/-- - [AB05, §3.2] -/
noncomputable instance Peano.elementaryPresented : 𝗣𝗔.ElementaryPresented :=
  ofΔ₁ _ fun V _ _ ↦ (inferInstance : EA.LocallyDelta0Axioms _ V).properOn

open Bootstrapping

instance : Theory.Δ₁.Sentential (𝗣𝗔⁻ : ArithmeticTheory) where
  isSentence {V _ _ p} h := by
    have H : ∀ l : List ArithmeticSentence,
        @Theory.Δ₁.Sentential _ _ _ {φ | φ ∈ l} (Theory.Δ₁.ofList l) := by
      intro l
      induction l with
      | nil =>
        apply @Theory.Δ₁.Sentential.mk _ _ _ _ (Theory.Δ₁.ofList [])
        intro V _ _ p h
        change V ⊧/![p] (⊥ : 𝚺ᴬ₁.Semisentence 1).val at h
        simp at h
      | cons φ l ih =>
        apply @Theory.Δ₁.Sentential.mk _ _ _ _ (Theory.Δ₁.ofList (φ :: l))
        intro V _ _ p h
        let := Theory.Δ₁.singleton φ
        let := Theory.Δ₁.ofList l
        rcases (Theory.Δ₁Class.mem_union (T := {φ}) (U := {φ | φ ∈ l})).mp h with h' | h'
        · exact Theory.Δ₁.Sentential.isSentence (T := {φ}) h'
        · exact ih.isSentence h'
    exact (H PeanoMinus.finite.toFinset.toList).isSentence
      (T := {φ | φ ∈ PeanoMinus.finite.toFinset.toList}) h

instance : Theory.Δ₁.Sentential (𝗣𝗔 : ArithmeticTheory) where
  isSentence {V _ _ p} h := by
    rcases Peano.mem_Δ₁Class_iff.mp h with h | ⟨m, -, b, -, rfl, hU, hsh, hbv, -⟩
    · exact Theory.Δ₁.Sentential.isSentence h
    · have hb : Language.IsSemisentence ℒₒᵣ m b :=
        .of_shift_eq (hbv ▸ hU.isSemiformula) hsh
      exact Language.IsSemisentence.qqAlls (by simpa using hb)

end FFL.FirstOrder.Arithmetic
