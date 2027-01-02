module

public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Friedman

@[expose] public section
/-!
# Pruning of Kripke models and Friedman's translation

The pruning of a Kripke model at a world `x` by a sentence `F` with parameters consists of the
worlds accessible from `x` which do not force `F`. Forcing in the pruned model is forcing of
Friedman's translation in the original model.
-/

namespace FFL.FirstOrder

namespace Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} {K : Kripke.Structure L} {ξ : Type*} {n : ℕ} {x y : K.World}
  {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier}

namespace Forces

/-- If every world accessible from `x` forces `A`, then `x` forces every Friedman translation by
`A`. -/
@[grind .]
lemma friedmanTranslation_of_forall_rel {A φ : Semiformulaᵢ L ξ n}
    (h : ∀ z, x ≼ z → z ⊩[bv|fv] A) : x ⊩[bv|fv] φ^[A] := by
  induction φ using Semiformulaᵢ.rec' generalizing x with
  | hRel R t => exact Or.inr (h x (K.rel_refl x))
  | hFalsum => exact h x (K.rel_refl x)
  | hAnd φ ψ ihφ ihψ => exact ⟨ihφ h, ihψ h⟩
  | hOr φ ψ ihφ _ => exact Or.inl (ihφ h)
  | hImp φ ψ _ ihψ =>
    intro y hy _
    exact ihψ fun z hz ↦ h z (K.rel_trans hy hz)
  | hAll φ ih =>
    intro y hy a _
    exact ih fun z hz ↦ bShift.mpr <| h z (K.rel_trans hy hz)
  | hExs φ ih =>
    obtain ⟨a, ha⟩ := K.domain_nonempty x
    exact ⟨a, ha, ih fun z hz ↦ bShift.mpr <| h z hz⟩

end Forces

/-- The pruning of `K` at `x` by the sentence `F` with parameters: the worlds accessible from `x`
which do not force `F`, with the domains and structures of `K`.

- [vDMKV86] -/
def prune (K : Kripke.Structure L) (x : K.World) (F : Semiformulaᵢ L ξ 0) (fv : ξ → K.Carrier)
    (h : x ⊮[![]|fv] F) : Kripke.Structure L where
  World := {y : K.World // x ≼ y ∧ y ⊮[![]|fv] F}
  nonempty := ⟨⟨x, K.rel_refl x, h⟩⟩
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

variable {F : Semiformulaᵢ L ξ 0} {h : x ⊮[![]|fv] F}

/-- Forcing in the pruning is forcing of Friedman's translation in the original model.

- [vDMKV86] -/
@[grind =]
theorem forces_prune_iff (hfv : ∀ i, fv i ∈ K.Domain x) {y : (K.prune x F fv h).World}
    {φ : Semiformulaᵢ L ξ n} {bv : Fin n → K.Carrier} :
    y ⊩[bv|fv] φ ↔ y.val ⊩[bv|fv] φ^[Rew.subst ![] ▹ F] := by
  induction φ using Semiformulaᵢ.rec' generalizing y with
  | hRel R t =>
    exact (or_iff_left (a := y.val ⊩[bv|fv] .rel R t) <|
      mt Forces.subst_nil.mp y.property.2).symm
  | hFalsum => exact (iff_false_right <| mt Forces.subst_nil.mp y.property.2).mpr id
  | hAnd φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | hOr φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | hImp φ ψ ihφ ihψ =>
    constructor
    · intro H z hz hφ
      by_cases hF : z ⊩[![]|fv] F
      · apply Forces.friedmanTranslation_of_forall_rel
        intro w hw
        exact Forces.subst_nil.mpr <| Forces.monotone (fun i ↦ i.elim0)
          (fun i ↦ K.domain_monotone (K.rel_trans y.property.1 hz) (hfv i)) hF hw
      · let z' : (K.prune x F fv h).World := ⟨z, K.rel_trans y.property.1 hz, hF⟩
        exact ihψ.mp <| H z' hz <| ihφ.mpr hφ
    · intro H z hz hφ
      exact ihψ.mpr <| H z.val hz <| ihφ.mp hφ
  | hAll φ ih =>
    rw [Semiformulaᵢ.friedmanTranslation_all, Semiformulaᵢ.bShift_subst_nil]
    constructor
    · intro H z hz a ha
      by_cases hF : z ⊩[![]|fv] F
      · apply Forces.friedmanTranslation_of_forall_rel
        intro w hw
        exact Forces.subst_nil.mpr <| Forces.monotone (fun i ↦ i.elim0)
          (fun i ↦ K.domain_monotone (K.rel_trans y.property.1 hz) (hfv i)) hF hw
      · let z' : (K.prune x F fv h).World := ⟨z, K.rel_trans y.property.1 hz, hF⟩
        exact ih.mp <| H z' hz a ha
    · intro H z hz a ha
      exact ih.mpr <| H z.val hz a ha
  | hExs φ ih =>
    rw [Semiformulaᵢ.friedmanTranslation_exs, Semiformulaᵢ.bShift_subst_nil]
    exact exists_congr fun a ↦ and_congr_right fun _ ↦ ih

/-- Forcing of a formula without bound variables in the pruning is forcing of its Friedman
translation by `F` in the original model. -/
@[grind =]
lemma forces_prune_iff_zero (hfv : ∀ i, fv i ∈ K.Domain x) {y : (K.prune x F fv h).World}
    {φ : Semiformulaᵢ L ξ 0} :
    y ⊩[![]|fv] φ ↔ y.val ⊩[![]|fv] φ^[F] := by
  have : (Rew.subst ![] ▹ F : Semiformulaᵢ L ξ 0) = F :=
    (Semiformulaᵢ.rew_eq_of_funEqOn (ω₂ := Rew.id) (fun i ↦ i.elim0) fun i _ ↦ by simp).trans
      (ReflectiveRewriting.id_app _)
  exact (forces_prune_iff hfv).trans <| iff_of_eq <| by congr 2

end Kripke.Structure

end FFL.FirstOrder
