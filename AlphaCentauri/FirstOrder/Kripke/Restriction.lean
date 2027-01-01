module

public import AlphaCentauri.FirstOrder.Kripke.Basic

@[expose] public section
/-!
# Restriction of a Kripke model to the worlds accessible from a world

The restriction `K.restrict x` has `x` as a root, and it forces at each of its worlds what `K`
forces there.
-/

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} {K : Kripke.Structure L} {ξ : Type*} {n : ℕ} {x : K.World}

/-- The restriction of `K` to the worlds accessible from `x`, with the domains and structures of
`K`. -/
def restrict (K : Kripke.Structure L) (x : K.World) : Kripke.Structure L where
  World := {y : K.World // x ≼ y}
  nonempty := ⟨⟨x, K.rel_refl x⟩⟩
  Rel' y z := y.val ≼ z.val
  rel_refl y := K.rel_refl y.val
  rel_trans := K.rel_trans
  Carrier := K.Carrier
  Domain y := K.Domain y.val
  domain_nonempty y := K.domain_nonempty y.val
  domain_monotone h := K.domain_monotone h
  str y := K.str y.val
  func_mem y _ f _ ha := K.func_mem y.val f ha
  func_eq h _ f _ ha := K.func_eq h f ha
  rel_monotone h _ R _ ha := K.rel_monotone h R ha

/-- The world `x` is a root of the restriction of `K` to `x`. -/
lemma restrict_root (y : (K.restrict x).World) :
    (⟨x, K.rel_refl x⟩ : (K.restrict x).World) ≼ y := y.property

/-- Restriction does not change forcing. -/
@[simp, grind =]
lemma forces_restrict_iff {y : (K.restrict x).World} {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier}
    {φ : Semiformulaᵢ L ξ n} : y ⊩[K.restrict x][bv|fv] φ ↔ y.val ⊩[K][bv|fv] φ := by
  have hmem {y : (K.restrict x).World} {z : K.World} (hz : y.val ≼ z) : x ≼ z :=
    K.rel_trans y.property hz
  induction φ using Semiformulaᵢ.rec' generalizing y with
  | hRel R t => exact Iff.rfl
  | hFalsum => exact iff_of_false Forces.falsum Forces.falsum
  | hAnd φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | hOr φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | hImp φ ψ ihφ ihψ =>
    exact ⟨fun h z hz hφ ↦ ihψ.mp <| h ⟨z, hmem hz⟩ hz <| ihφ.mpr hφ,
      fun h z hz hφ ↦ ihψ.mpr <| h z.val hz <| ihφ.mp hφ⟩
  | hAll φ ih =>
    exact ⟨fun h z hz c hc ↦ ih.mp <| h ⟨z, hmem hz⟩ hz c hc,
      fun h z hz c hc ↦ ih.mpr <| h z.val hz c hc⟩
  | hExs φ ih => exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ih

/-- The restriction of a model of `T` is a model of `T`. -/
lemma models_restrict {T : Theoryᵢ L} (h : K ⊧* T) (x : K.World) : K.restrict x ⊧* T :=
  ⟨fun _ hσ y ↦ forces_restrict_iff.mpr <| h.models_set hσ y.val⟩

end FFL.FirstOrder.Kripke.Structure
