module

public import AlphaCentauri.FirstOrder.Kripke.Truth
public import Foundation.FirstOrder.LJ.GoedelGentzen

@[expose] public section
/-!
# Weakly classical worlds

A world of a Kripke model is weakly classical if it forces `φ ⋎ ∼φ` for all sentences `φ` with
parameters in its domain. At such a world, forcing the Gödel–Gentzen translation `φᴺ` is the same
as truth of `φ` in the classical structure on the domain of the world.

- [AH02]
-/

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} {K : Kripke.Structure L} {x : K.World} {n : ℕ}

/-- The world `x` forces `φ ⋎ ∼φ` for every sentence `φ` with parameters in the domain of `x`.

- [AH02] -/
def IsWeaklyClassical (K : Kripke.Structure L) (x : K.World) : Prop :=
  ∀ {n : ℕ} (φ : Semisentenceᵢ L n) (bv : Fin n → K.Domain x),
    x ⊩[fun i ↦ bv i|Empty.elim] (φ ⋎ ∼φ)

/-- A world which is accessible from every world accessible from it, in particular a maximal world,
is weakly classical. -/
lemma isWeaklyClassical_of_forall_rel (h : ∀ y, x ≼ y → y ≼ x) : K.IsWeaklyClassical x := by
  intro n φ bv
  rw [Forces.or, or_iff_not_imp_left]
  intro hφ y hy hc
  exact hφ <| hc.monotone (fun i ↦ K.domain_monotone hy (bv i).property) (fun i ↦ i.elim) (h y hy)

namespace IsWeaklyClassical

variable {bv : Fin n → K.Domain x}

lemma forces_not_iff (hx : K.IsWeaklyClassical x) {φ : Semisentenceᵢ L n} :
    x ⊩[fun i ↦ bv i|Empty.elim] (∼φ) ↔ x ⊮[fun i ↦ bv i|Empty.elim] φ := by
  constructor
  · intro h hφ
    exact Forces.not.mp h x (K.rel_refl x) hφ
  · exact (hx φ bv).resolve_left

/-- At a weakly classical world `x`, the Gödel–Gentzen translation of `φ` is forced if and only if
`φ` is true in the classical structure on the domain of `x`.

- [AH02] -/
theorem forces_doubleNegation_iff_eval (hx : K.IsWeaklyClassical x) (φ : Semisentence L n)
    (bv : Fin n → K.Domain x) :
    x ⊩[fun i ↦ bv i|Empty.elim] φᴺ ↔ φ.Eval (s := K.domainStructure x) bv Empty.elim := by
  have e : (fun i ↦ ((Empty.elim i : K.Domain x) : K.Carrier)) = Empty.elim :=
    Subsingleton.elim _ _
  induction φ using Semiformula.rec' with
  | hverum => exact iff_of_true (fun _ _ ↦ by rintro ⟨⟩) trivial
  | hfalsum => simp
  | hrel R v => simp [hx.forces_not_iff, e, -Forces.not]
  | hnrel R v => simp [hx.forces_not_iff, e, -Forces.not]
  | hand φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hor φ ψ ihφ ihψ =>
    simp only [Semiformula.doubleNegation_or, hx.forces_not_iff, Forces.and, ihφ, ihψ,
      LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq]
    tauto
  | hall φ ih =>
    have hcons (a : K.Domain x) : (a : K.Carrier) :> (fun i ↦ (bv i : K.Carrier)) =
        fun i ↦ ((a :> bv) i : K.Carrier) :=
      (Matrix.comp_vecCons' Subtype.val a bv).symm
    rw [Semiformula.doubleNegation_all, Semiformula.eval_all]
    constructor
    · intro h a
      apply (ih (a :> bv)).mp
      rw [← hcons]
      exact h x (K.rel_refl x) a a.property
    · intro h
      have hφ : ∀ a ∈ K.Domain x, x ⊩[a :> fun i ↦ (bv i : K.Carrier)|Empty.elim] φᴺ := by
        intro a ha
        rw [hcons ⟨a, ha⟩]
        exact (ih _).mpr (h _)
      by_contra hc
      rcases hx (∃¹ ∼φᴺ) bv with ⟨a, ha, hn⟩ | hn
      · exact Forces.not.mp hn x (K.rel_refl x) (hφ a ha)
      apply hc
      intro y hy a ha
      have hbv : ∀ i, (a :> fun i ↦ (bv i : K.Carrier)) i ∈ K.Domain y :=
        Fin.cases (by simpa using ha) fun i ↦ by
          simpa using K.domain_monotone hy (bv i).property
      apply (Forces.not_not_iff (Semiformula.doubleNegation_isNegative φ) hbv fun i ↦ i.elim).mp
      intro z hz hnz
      exact hn z (K.rel_trans hy hz) ⟨a, K.domain_monotone hz ha, hnz⟩
  | hexs φ ih =>
    have hcons (a : K.Domain x) : (a : K.Carrier) :> (fun i ↦ (bv i : K.Carrier)) =
        fun i ↦ ((a :> bv) i : K.Carrier) :=
      (Matrix.comp_vecCons' Subtype.val a bv).symm
    rw [Semiformula.doubleNegation_ex, hx.forces_not_iff, Semiformula.eval_ex]
    constructor
    · intro h
      rcases hx (∃¹ φᴺ) bv with ⟨a, ha, hφ⟩ | hn
      · use ⟨a, ha⟩
        apply (ih _).mp
        rwa [← hcons]
      exfalso
      apply h
      intro y hy a ha z hz hφ
      exact hn z (K.rel_trans hy hz) ⟨a, K.domain_monotone hz ha, hφ⟩
    · rintro ⟨a, h⟩ hall
      apply Forces.not.mp (hall x (K.rel_refl x) a a.property) x (K.rel_refl x)
      rw [hcons]
      exact (ih _).mpr h

end IsWeaklyClassical

end FFL.FirstOrder.Kripke.Structure
