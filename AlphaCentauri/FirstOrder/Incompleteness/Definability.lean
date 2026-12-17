module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Incompleteness
public import AlphaCentauri.FirstOrder.Arithmetic.EA.IteratedExponentialBound

/-! # Elementary presentations of arithmetic theories -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic.EA

namespace FFL.FirstOrder.Theory.ElementaryPresented

open Arithmetic

/-- A theory with a `𝚫ᴬ₁` presentation proper in every model of `𝗘𝗔` is elementary presented. -/
noncomputable abbrev ofΔ₁ (T : ArithmeticTheory) [T.Δ₁]
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔], T.Δ₁ch.ProperOn V) :
    T.ElementaryPresented := Classical.choice <| by
  obtain ⟨θ, m, hθ⟩ := exists_iteratedExponential_bound_of_properOn T.Δ₁ch fun V _ _ ↦ h V
  exact ⟨{
    ax := ⟨“x. ∃ w < !!(EA.expIterate m #0), !(Semiformula.lMap Language.Hom.oRingExp θ.val) w x”,
      by simp [EA.closure_lMap_oRingExp θ.bounded]⟩
    mem_iff φ := by
      rw [← Theory.Δ₁.mem_iff (T := T) φ, hθ ℕ ![(⌜φ⌝ : ℕ)] (⌜φ⌝ : ℕ) _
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

end FFL.FirstOrder.Arithmetic
