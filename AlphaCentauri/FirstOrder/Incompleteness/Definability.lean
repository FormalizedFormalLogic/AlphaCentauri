module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Incompleteness
public import AlphaCentauri.FirstOrder.Arithmetic.EA.IteratedExponentialBound

/-! # Elementary presentations of arithmetic theories -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Theory.ElementaryPresented

open Arithmetic

/-- A theory with a `𝚫ᴬ₁` presentation proper in every model of `𝗘𝗔` is elementary presented. -/
noncomputable abbrev ofΔ₁ (T : ArithmeticTheory) [T.Δ₁]
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔], T.Δ₁ch.ProperOn V) :
    T.ElementaryPresented := Classical.choice <| by
  obtain ⟨θ, m, hθ⟩ := exists_iteratedExponential_bound_of_properOn T.Δ₁ch fun V _ _ ↦ h V
  exact ⟨{
    ax := ⟨“x b. ∃ w < b, !θ.val w x”, by simp [θ.bounded]⟩
    height := m
    mem_iff φ b hb := by
      rw [← Theory.Δ₁.mem_iff (T := T) φ,
        hθ ℕ ![(⌜φ⌝ : ℕ)] (⌜φ⌝ : ℕ) b (Fin.forall_fin_one.mpr (Or.inl rfl)) hb]
      simp }⟩

variable {T U : ArithmeticTheory}

/-- A finite extension of an elementary presented theory is elementary presented.
- [AB05, §3.2] -/
noncomputable instance insert (σ : ArithmeticSentence) [T.ElementaryPresented] :
    (insert σ T).ElementaryPresented :=
  letI := toΔ₁ T
  ofΔ₁ _ fun V _ _ ↦
    haveI := locallyDelta0Axioms T (V := V)
    (inferInstance : EA.LocallyDelta0Axioms _ V).properOn

noncomputable instance union [T.ElementaryPresented] [U.ElementaryPresented] :
    (T ∪ U).ElementaryPresented :=
  letI := toΔ₁ T
  letI := toΔ₁ U
  ofΔ₁ _ fun V _ _ ↦
    haveI := locallyDelta0Axioms T (V := V)
    haveI := locallyDelta0Axioms U (V := V)
    (inferInstance : EA.LocallyDelta0Axioms _ V).properOn

end FFL.FirstOrder.Theory.ElementaryPresented

namespace FFL.FirstOrder.Arithmetic

open Theory.ElementaryPresented

noncomputable instance PeanoMinus.elementaryPresented :
    (𝗣𝗔⁻ : ArithmeticTheory).ElementaryPresented :=
  ofΔ₁ _ fun V _ _ ↦ (inferInstance : EA.LocallyDelta0Axioms _ V).properOn

/-- - [AB05, §3.2] -/
noncomputable instance ElementaryArithmetic.elementaryPresented : 𝗘𝗔.ElementaryPresented :=
  ofΔ₁ _ fun V _ _ ↦ (inferInstance : EA.LocallyDelta0Axioms _ V).properOn

noncomputable instance ISigma.elementaryPresented (n : ℕ) : (𝗜𝚺 n).ElementaryPresented :=
  ofΔ₁ _ fun V _ _ ↦ (inferInstance : EA.LocallyDelta0Axioms _ V).properOn

/-- - [AB05, §3.2] -/
noncomputable instance Peano.elementaryPresented : 𝗣𝗔.ElementaryPresented :=
  ofΔ₁ _ fun V _ _ ↦ (inferInstance : EA.LocallyDelta0Axioms _ V).properOn

end FFL.FirstOrder.Arithmetic
