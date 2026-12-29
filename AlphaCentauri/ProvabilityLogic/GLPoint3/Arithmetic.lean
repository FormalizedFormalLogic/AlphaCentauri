module

public import AlphaCentauri.ProvabilityLogic.Arithmetic.Interpret
public import AlphaCentauri.ProvabilityLogic.GLPoint3.Letterless
public import Foundation.ProvabilityLogic.GL.Arithmetic

/-!
# Arithmetical completeness of `𝐆𝐋.𝟑` for consistency assertions

## References

- [VS83]
-/

@[expose] public section

namespace FFL

namespace FirstOrder.ProvabilityAbstraction

variable {L : Language} [L.ReferenceableBy L] {T₀ T : Theory L}

/-- The sentences generated from `𝔅 ⊥` by `𝔅` and the connectives.

- [VS83]
-/
inductive Provability.IsConsistencyAssertion (𝔅 : Provability T₀ T) : Sentence L → Prop
  | incon : 𝔅.IsConsistencyAssertion (𝔅 ⊥)
  | prov {σ} : 𝔅.IsConsistencyAssertion σ → 𝔅.IsConsistencyAssertion (𝔅 σ)
  | neg {σ} : 𝔅.IsConsistencyAssertion σ → 𝔅.IsConsistencyAssertion (∼σ)
  | and {σ τ} : 𝔅.IsConsistencyAssertion σ → 𝔅.IsConsistencyAssertion τ →
    𝔅.IsConsistencyAssertion (σ ⋏ τ)
  | or {σ τ} : 𝔅.IsConsistencyAssertion σ → 𝔅.IsConsistencyAssertion τ →
    𝔅.IsConsistencyAssertion (σ ⋎ τ)
  | imp {σ τ} : 𝔅.IsConsistencyAssertion σ → 𝔅.IsConsistencyAssertion τ →
    𝔅.IsConsistencyAssertion (σ 🡒 τ)

end FirstOrder.ProvabilityAbstraction

namespace ProvabilityLogic

open Entailment FirstOrder ProvabilityAbstraction Formula

/-- A realization by consistency assertions.

- [VS83]
-/
structure ConsistencyRealization (α : Type*) {L : Language} [L.ReferenceableBy L]
    {T₀ T : Theory L} (𝔅 : Provability T₀ T) extends Realization α L where
  isConsistencyAssertion : ∀ a, 𝔅.IsConsistencyAssertion (val a)

section

variable {α : Type*} {L : Language} [L.ReferenceableBy L] {T₀ T : Theory L} [T₀ ⪯ T]
  {𝔅 : Provability T₀ T} [𝔅.HBL2] {f : Realization Empty L}

lemma LetterlessFormula.exists_isConsistencyAssertion (A : LetterlessFormula) :
    ∃ σ, 𝔅.IsConsistencyAssertion σ ∧ T₀ ⊢ σ 🡘 A.interpret f 𝔅 := by
  induction A with
  | atom a => exact a.elim
  | falsum =>
    refine ⟨𝔅 ⊥ ⋏ ∼𝔅 ⊥, .and .incon (.neg .incon), ?_⟩
    dsimp only [interpret]
    cl_prover
  | imp A B ihA ihB =>
    obtain ⟨σ, hσ, hA⟩ := ihA
    obtain ⟨τ, hτ, hB⟩ := ihB
    refine ⟨σ 🡒 τ, .imp hσ hτ, ?_⟩
    dsimp only [interpret]
    cl_prover [hA, hB]
  | box A ih =>
    obtain ⟨σ, hσ, hA⟩ := ih
    exact ⟨𝔅 σ, .prov hσ, 𝔅.ext' hA⟩

lemma exists_letterlessFormula_of_isConsistencyAssertion {σ : Sentence L}
    (h : 𝔅.IsConsistencyAssertion σ) :
    ∃ A : LetterlessFormula, T₀ ⊢ σ 🡘 A.interpret f 𝔅 := by
  induction h with
  | incon => exact ⟨□⊥, E_id⟩
  | prov _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨□A, 𝔅.ext' hA⟩
  | neg _ ih =>
    obtain ⟨A, hA⟩ := ih
    use ∼A
    dsimp only [interpret]
    cl_prover [hA]
  | and _ _ ih₁ ih₂ =>
    obtain ⟨A, hA⟩ := ih₁
    obtain ⟨B, hB⟩ := ih₂
    use A ⋏ B
    dsimp only [interpret]
    exact E_trans (EKK_of_E_of_E hA hB) (by cl_prover)
  | or _ _ ih₁ ih₂ =>
    obtain ⟨A, hA⟩ := ih₁
    obtain ⟨B, hB⟩ := ih₂
    use A ⋎ B
    dsimp only [interpret]
    cl_prover [hA, hB]
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨A, hA⟩ := ih₁
    obtain ⟨B, hB⟩ := ih₂
    use A 🡒 B
    dsimp only [interpret]
    cl_prover [hA, hB]

end

namespace Logic.GLPoint3

section

variable {α : Type*} {L : Language} [L.ReferenceableBy L] {T U : Theory L} [Diagonalization T]
  [T ⪯ U] {𝔅 : Provability T U} [𝔅.HBL] {A : Formula α}

/-- - [VS83] -/
theorem arithmetical_soundness (h : 𝐆𝐋.𝟑 ⊢ A) (f : ConsistencyRealization α 𝔅) :
    T ⊢ A.interpret f.toRealization 𝔅 := by
  classical
  choose s hs using fun a ↦
    exists_letterlessFormula_of_isConsistencyAssertion (f := ⟨Empty.elim⟩)
      (f.isConsistencyAssertion a)
  have h₁ : T ⊢ A⟦s⟧.interpret ⟨Empty.elim⟩ 𝔅 :=
    GL.arithmetical_soundness (GL_subst_letterless h s)
  rw [interpret_subst] at h₁
  exact K_right (interpret_iff_of_atoms fun a _ ↦ hs a) ⨀ h₁

end

universe u

variable {α : Type u} {A : Formula α} {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T]

theorem arithmetical_completeness_of_height_eq_top (height : T.height = ⊤)
    (h : ∀ f : ConsistencyRealization α T.standardProvability, T ⊢ f.toRealization T A) :
    𝐆𝐋.𝟑 ⊢ A := by
  classical
  apply iff_forall_GL_subst_letterless.mpr
  intro s
  apply GL.arithmetical_completeness_of_height_eq_top height
  intro g
  choose σ hσ hs using fun a ↦
    LetterlessFormula.exists_isConsistencyAssertion (𝔅 := T.standardProvability) (f := g) (s a)
  have h₁ : T ⊢ A.interpret ⟨σ⟩ T.standardProvability := h ⟨⟨σ⟩, hσ⟩
  rw [standardInterpret, interpret_subst]
  exact K_left (WeakerThan.pbl (interpret_iff_of_atoms fun a _ ↦ hs a)) ⨀ h₁

/-- - [VS83] -/
theorem arithmetical_completeness_iff [T.SoundOnHierarchy 𝚺 1] :
    𝐆𝐋.𝟑 ⊢ A ↔
      ∀ f : ConsistencyRealization α T.standardProvability, T ⊢ f.toRealization T A :=
  ⟨fun h f ↦ WeakerThan.pbl (arithmetical_soundness h f),
    arithmetical_completeness_of_height_eq_top (Arithmetic.height_eq_top_of_sigma1_sound T)⟩

end Logic.GLPoint3

end ProvabilityLogic

end FFL

end
