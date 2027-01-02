module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.ModelClass
public import AlphaCentauri.IntuitionisticProvabilityLogic.ProvabilityModel.Based
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Basic

/-!
# Soundness of `𝐢𝐆𝐋` for provability models

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke.Model ProvabilityModel Logic.normalOf

namespace Logic.iGL

variable {κ α : Type*} {P : ProvabilityModel κ α} [IsConverseWellFounded κ P.MRel']
  {S : Set α} {Δ : Set (Formula α)}

/-- Strong soundness of `𝐢𝐆𝐋` with the axioms `#a 🡒 □#a` for the atoms `a` in `S`.

- [Moj22]
-/
theorem stronglySound_union_atoms (hP : P.IsIntuitionistic) (hN : P.ClosedUnderNec)
    (hΔ : (normalOf
      ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom a 🡒 □(atom a) | a ∈ S})).IsAxiomatizing Δ)
    (hF : P.IsFull Δ) (hSΔ : ∀ a ∈ S, atom a ∈ Δ)
    (hS : ∀ a ∈ S, ∀ x y : P.World, x ⊏ y → P.Val' x a → P.Val' y a) :
    P.StronglySound (normalOf
      ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom a 🡒 □(atom a) | a ∈ S})) := by
  apply stronglySound_normalOf hP hN hΔ hF
  rintro x hT _ ((⟨A, rfl⟩ | ⟨A, rfl⟩) | ⟨a, ha, rfl⟩) z Rxz hz y Rzy
  · exact hN y ⟨z, Rzy⟩ A (hz y Rzy)
  · have := hP y ⟨z, Rzy⟩
    have h₁ : P.theory y ⊢ □(□A 🡒 A) 🡒 □A :=
      hT y (P.mRel_of_iRel_mRel Rxz Rzy) _ <| axm <| by simp
    exact hz y Rzy ⨀ (h₁ ⨀ hN y ⟨z, Rzy⟩ _ (hz y Rzy))
  · apply hF _ (hSΔ a ha) y
    use z, Rzy
    intro w Rzw
    induction Rzw with
    | single Rzw => exact hS a ha _ _ Rzw hz
    | tail _ Rvw ih => exact hS a ha _ _ Rvw ih

/-- Strong soundness of `𝐢𝐆𝐋`.

- [Moj22]
-/
theorem stronglySound (hP : P.IsIntuitionistic) (hN : P.ClosedUnderNec)
    (hΔ : (𝐢𝐆𝐋 : Logic α).IsAxiomatizing Δ) (hF : P.IsFull Δ) :
    P.StronglySound 𝐢𝐆𝐋 := by
  simpa using stronglySound_union_atoms (S := ∅) hP hN (by simpa using hΔ) hF

/-- Strong soundness of `𝐢𝐆𝐋` with the axioms `#a 🡒 □#a` for the atoms `a` in `S`, for based
provability models.

- [Moj22]
-/
theorem stronglySound_union_atoms_of_isBased {ν π : Type*} {P : ProvabilityModel κ (ν ⊕ π)}
    {S : Set (ν ⊕ π)} {Γ Δ : Set (Formula (ν ⊕ π))} (hP : P.IsBased Δ Γ)
    (hΔ : (normalOf
      ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom a 🡒 □(atom a) | a ∈ S})).IsAxiomatizing Δ)
    (hb : ∀ A, □A ∈ Δ) (hSΔ : ∀ a ∈ S, atom a ∈ Δ) (hS : P.toModel.AscendingOn S) :
    P.StronglySound (normalOf
      ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom a 🡒 □(atom a) | a ∈ S})) := by
  obtain ⟨K, _, Φ, rfl, hΦ, _⟩ := hP
  have : IsConverseWellFounded κ (based K Δ Φ).MRel' := ‹IsConverseWellFounded κ K.MRel'›
  exact stronglySound_union_atoms based.isIntuitionistic (based.closedUnderNec hb hΦ) hΔ
    based.isStronglyFull.isFull hSΔ fun a ha x y Rxy ↦ hS ha Rxy

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic

end
