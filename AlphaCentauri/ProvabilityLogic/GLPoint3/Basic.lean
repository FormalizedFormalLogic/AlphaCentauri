module

public import AlphaCentauri.ProvabilityLogic.GLPoint3.Gentzen.Kripke
public import Foundation.ProvabilityLogic.GL.Basic

/-!
# The logic `𝐆𝐋.𝟑`

## References

- [VS83]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

/-- `𝐆𝐋` extended by the axiom `.3`, also known as `𝐆𝐋ₗᵢₙ` and `𝐊𝟒.𝟑𝐖`.

- [VS83]
-/
abbrev Logic.GLPoint3 {α : Type*} : Logic α :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {linearityAxiom A B | (A) (B)})

notation "𝐆𝐋.𝟑" => Logic.GLPoint3

namespace Logic.GLPoint3

section

variable {α : Type*} {A B : Formula α}

lemma of_GL (h : 𝐆𝐋 ⊢ A) : 𝐆𝐋.𝟑 ⊢ A := by
  induction (h : NormalOf _ A) with
  | axm hA => exact normalOf.axm (.inl hA)
  | mdp _ _ ihAB ihA => exact normalOf.mdp ihAB ihA
  | nec _ ih => exact normalOf.nec ih
  | axiomK => exact normalOf.axiomK
  | _ => simp

instance : (𝐆𝐋 : Logic α) ⪯ 𝐆𝐋.𝟑 := ⟨fun _ ↦ of_GL⟩

@[simp] lemma axiomPoint3 : 𝐆𝐋.𝟑 ⊢ □(⊡A 🡒 B) ⋎ □(⊡B 🡒 A) := normalOf.axm (.inr ⟨A, B, rfl⟩)

theorem sound {κ : Type*} [Nonempty κ] (M : Model κ α) [M.IsGL] [M.IsLinear] (h : 𝐆𝐋.𝟑 ⊢ A) :
    M ⊧ A := by
  apply normalOf.sound _ h
  rintro _ (hA | ⟨B, C, rfl⟩)
  · exact GL.sound M (normalOf.axm hA)
  · exact fun _ ↦ forces_linearityAxiom

instance : Consistent (𝐆𝐋.𝟑 : Logic α) :=
  .of_unprovable (φ := ⊥) fun h ↦ sound (finiteLineModel 0 α) h 0

end

/-! ### Completeness -/

universe u

variable {α : Type u} {A : Formula α}

theorem complete
    (h : ∀ {κ : Type u} [Nonempty κ] (M : Model κ α), [M.IsFiniteGL] → [M.IsLinear] → M ⊧ A) :
    𝐆𝐋.𝟑 ⊢ A := by
  classical
  let Γ : FormulaFinset α := (A.subfmls ×ˢ A.subfmls).image fun B ↦ linearityAxiom B.1 B.2
  have hΓ : 𝐆𝐋.𝟑 ⊢ Γ.conj := FConj_iff_forall_provable.mpr fun B hB ↦ by
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hB
    exact axiomPoint3
  suffices 𝐆𝐋 ⊢ ⊡Γ.conj 🡒 A from of_GL this ⨀ K_intro hΓ (normalOf.nec hΓ)
  apply GL.iff_root_forces.mpr
  intro κ _ M _ hM
  replace hM (x : M.World) : x ⊩ Γ.conj := by
    rcases eq_or_ne x M.root with rfl | hx
    exacts [(forces_boxdot.mp hM).1, (forces_boxdot.mp hM).2 x (M.root_rel x hx)]
  let X (x : M.World) : Set (Formula α) := {B | □B ∈ A.subfmls ∧ x ⊮ □B}
  have hX (x : M.World) (hx : (X x).Nonempty) : ∃ y, x ≺ y ∧ X x ⊆ X y ∪ {B | y ⊮ B} := by
    obtain ⟨B, hB⟩ := hx
    obtain ⟨y, Rxy, hy⟩ := exists_rel_not_forces_boxdot (x := x)
      (Δ := A.subfmls.prebox.filter (x ⊮ □·)) ⟨B, by simpa [X] using hB⟩
      (fun B hB C hC ↦ forces_conj.mp (hM x) _ <|
        Finset.mem_image.mpr ⟨(B, C), by grind, rfl⟩) (by simp)
    use y, Rxy
    intro C hC
    have := hy C (by simpa [X] using hC)
    grind
  obtain ⟨C, hrC, -, hchain, hC⟩ := M.exists_linear_set hX M.root
  have : Nonempty C := ⟨M.root, hrC⟩
  have := isLinear_restrict hchain
  have ht (B) (hB : B ∈ A.subfmls) (x : (M.restrict C).World) :
      x ⊩ B ↔ x.val ⊩[M.toModel] B := by
    induction B generalizing x with
    | atom | falsum => rfl
    | imp B D ihB ihD => exact imp_congr (ihB (by grind) x) (ihD (by grind) x)
    | box B ih =>
      constructor
      · intro hx
        by_contra hxB
        obtain ⟨y, hy, Rxy, hyB⟩ := hC x x.prop B ⟨hB, hxB⟩
        exact hyB <| (ih (by grind) ⟨y, hy⟩).mp (hx _ Rxy)
      · exact fun hx y Rxy ↦ (ih (by grind) y).mpr (hx y Rxy)
  exact (ht A (by simp) ⟨M.root, hrC⟩).mp (h (M.restrict C) _)

/-- - [VS83] -/
theorem provability_TFAE [DecidableEq α] : [
    𝐆𝐋.𝟑 ⊢ A,
    ⊢ᴳ[𝐆𝐋.𝟑] ∅ ⟹ {A},
    ∀ {κ : Type u} [Nonempty κ] (M : Model κ α), [M.IsFiniteGL] → [M.IsLinear] → M ⊧ A,
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α), [M.IsFiniteGL] → [M.IsLinear] →
      M.root ⊩ A
  ].TFAE := by
  tfae_have 1 → 3 := fun h _ _ M _ _ ↦ sound M h
  tfae_have 3 → 1 := complete
  tfae_have 3 → 2 := fun h ↦ GLPoint3.Gentzen.complete fun M _ _ x _ ↦ ⟨A, by simp, h M x⟩
  tfae_have 2 → 3 := fun h _ _ M _ _ x ↦
    validateSequent_singleton_iff.mp (GLPoint3.Gentzen.sound M h) x (by simp)
  tfae_have 3 → 4 := fun h _ _ M _ _ ↦ h M.toModel M.root
  tfae_have 4 → 3 := fun h _ _ M _ _ x ↦ Model.forces_cone.mp <| h (M.cone x)
  tfae_finish

lemma iff_provable_gentzen [DecidableEq α] : 𝐆𝐋.𝟑 ⊢ A ↔ ⊢ᴳ[𝐆𝐋.𝟑] ∅ ⟹ {A} :=
  provability_TFAE.out 1 2

lemma iff_valid_finite : 𝐆𝐋.𝟑 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : Model κ α), [M.IsFiniteGL] → [M.IsLinear] → M ⊧ A := by
  classical
  exact provability_TFAE.out 1 3

lemma iff_root_forces : 𝐆𝐋.𝟑 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α), [M.IsFiniteGL] → [M.IsLinear] →
      M.root ⊩ A := by
  classical
  exact provability_TFAE.out 1 4

end Logic.GLPoint3

end FFL.ProvabilityLogic

end
