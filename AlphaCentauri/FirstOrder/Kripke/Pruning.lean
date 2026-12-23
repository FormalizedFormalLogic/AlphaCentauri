module

public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Friedman

@[expose] public section
/-!
# Pruning of Kripke models and Friedman's translation

The pruning of a Kripke model at a world `w` by a sentence `F` with parameters consists of the
worlds accessible from `w` which do not force `F`. Forcing in the pruned model is forcing of
Friedman's translation in the original model.
-/

namespace FFL.FirstOrder

namespace Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} {K : Kripke.Structure L} {ξ : Type*} {n : ℕ} {w v : K}
  {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier}

namespace Forces

/-- If every world accessible from `w` forces `A`, then `w` forces every Friedman translation by
`A`. -/
@[grind .]
lemma friedmanTranslation_of_forall_le {A φ : Semiformulaᵢ L ξ n}
    (h : ∀ u ≤ w, u ⊩[bv|fv] A) : w ⊩[bv|fv] φ^[A] := by
  induction φ using Semiformulaᵢ.rec' generalizing w with
  | hRel R t => exact Or.inr (h w le_rfl)
  | hFalsum => exact h w le_rfl
  | hAnd φ ψ ihφ ihψ => exact ⟨ihφ h, ihψ h⟩
  | hOr φ ψ ihφ _ => exact Or.inl (ihφ h)
  | hImp φ ψ _ ihψ =>
    intro v hv _
    exact ihψ fun u hu ↦ h u (hu.trans hv)
  | hAll φ ih =>
    intro v hv x _
    exact ih fun u hu ↦ bShift.mpr <| h u (hu.trans hv)
  | hExs φ ih =>
    obtain ⟨x, hx⟩ := K.domain_nonempty w
    exact ⟨x, hx, ih fun u hu ↦ bShift.mpr <| h u hu⟩

end Forces

/-- The pruning of `K` at `w` by the sentence `F` with parameters: the worlds accessible from `w`
which do not force `F`, with the domains and structures of `K`.

- [vDMKV86] -/
def prune (K : Kripke.Structure L) (w : K) (F : Semiformulaᵢ L ξ 0) (fv : ξ → K.Carrier)
    (h : w ⊮[![]|fv] F) : Kripke.Structure L where
  World := {v : K // v ≤ w ∧ v ⊮[![]|fv] F}
  nonempty := ⟨⟨w, le_rfl, h⟩⟩
  Carrier := K.Carrier
  Domain v := K.Domain v.val
  domain_nonempty v := K.domain_nonempty v.val
  domain_antimonotone h := K.domain_antimonotone h
  str v := K.str v.val
  func_mem v _ f _ hx := K.func_mem v.val f hx
  func_eq h _ f _ hx := K.func_eq h f hx
  rel_monotone h _ R _ hx := K.rel_monotone h R hx

variable {F : Semiformulaᵢ L ξ 0} {h : w ⊮[![]|fv] F}

/-- Forcing in the pruning is forcing of Friedman's translation in the original model.

- [vDMKV86] -/
@[grind =]
theorem forces_prune_iff (hfv : ∀ x, fv x ∈ K.Domain w) {v : K.prune w F fv h}
    {φ : Semiformulaᵢ L ξ n} {bv : Fin n → K.Carrier} :
    v ⊩[bv|fv] φ ↔ v.val ⊩[bv|fv] φ^[Rew.subst ![] ▹ F] := by
  induction φ using Semiformulaᵢ.rec' generalizing v with
  | hRel R t =>
    exact (or_iff_left (a := v.val ⊩[bv|fv] .rel R t) <| mt Forces.subst_nil.mp v.property.2).symm
  | hFalsum => exact (iff_false_right <| mt Forces.subst_nil.mp v.property.2).mpr id
  | hAnd φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | hOr φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | hImp φ ψ ihφ ihψ =>
    constructor
    · intro H u hu hφ
      by_cases hF : u ⊩[![]|fv] F
      · apply Forces.friedmanTranslation_of_forall_le
        intro t ht
        exact Forces.subst_nil.mpr <| Forces.monotone (fun i ↦ i.elim0)
          (fun x ↦ K.domain_antimonotone (hu.trans v.property.1) (hfv x)) hF ht
      · let u' : K.prune w F fv h := ⟨u, hu.trans v.property.1, hF⟩
        exact ihψ.mp <| H u' hu <| ihφ.mpr hφ
    · intro H u hu hφ
      exact ihψ.mpr <| H u.val hu <| ihφ.mp hφ
  | hAll φ ih =>
    rw [Semiformulaᵢ.friedmanTranslation_all, Semiformulaᵢ.bShift_subst_nil]
    constructor
    · intro H u hu x hx
      by_cases hF : u ⊩[![]|fv] F
      · apply Forces.friedmanTranslation_of_forall_le
        intro t ht
        exact Forces.subst_nil.mpr <| Forces.monotone (fun i ↦ i.elim0)
          (fun x ↦ K.domain_antimonotone (hu.trans v.property.1) (hfv x)) hF ht
      · let u' : K.prune w F fv h := ⟨u, hu.trans v.property.1, hF⟩
        exact ih.mp <| H u' hu x hx
    · intro H u hu x hx
      exact ih.mpr <| H u.val hu x hx
  | hExs φ ih =>
    rw [Semiformulaᵢ.friedmanTranslation_exs, Semiformulaᵢ.bShift_subst_nil]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ ih

/-- Forcing of a formula without bound variables in the pruning is forcing of its Friedman
translation by `F` in the original model. -/
@[grind =]
lemma forces_prune_iff_zero (hfv : ∀ x, fv x ∈ K.Domain w) {v : K.prune w F fv h}
    {φ : Semiformulaᵢ L ξ 0} :
    v ⊩[![]|fv] φ ↔ v.val ⊩[![]|fv] φ^[F] := by
  have : (Rew.subst ![] ▹ F : Semiformulaᵢ L ξ 0) = F :=
    (Semiformulaᵢ.rew_eq_of_funEqOn (ω₂ := Rew.id) (fun x ↦ x.elim0) fun x _ ↦ by simp).trans
      (ReflectiveRewriting.id_app _)
  exact (forces_prune_iff hfv).trans <| iff_of_eq <| by congr 2

end Kripke.Structure

end FFL.FirstOrder
