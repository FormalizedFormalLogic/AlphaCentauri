module

public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.RelSubst

/-!
# Reducts of Kripke models along a homomorphism of languages
-/

@[expose] public section

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L₁ L₂ : Language} (Φ : L₁ →ᵥ L₂) {K : Kripke.Structure L₂} {ξ : Type*} {n : ℕ}
  {x : K.World} {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier}

/-- The reduct of `K` along `Φ`, with the worlds and the domains of `K`. -/
def lMap (K : Kripke.Structure L₂) : Kripke.Structure L₁ where
  World := K.World
  nonempty := K.nonempty
  Rel' := K.Rel'
  rel_refl := K.rel_refl
  rel_trans := K.rel_trans
  Carrier := K.Carrier
  Domain := K.Domain
  domain_nonempty := K.domain_nonempty
  domain_monotone := K.domain_monotone
  str x := (K.str x).lMap Φ
  func_mem x _ f _ ha := K.func_mem x (Φ.func f) ha
  func_eq h _ f _ ha := K.func_eq h (Φ.func f) ha
  rel_monotone h _ R _ ha := K.rel_monotone h (Φ.rel R) ha

@[simp]
lemma val_lMap (t : Semiterm L₁ ξ n) :
    K.val x bv fv (t.lMap Φ) = (K.lMap Φ).val x bv fv t := by
  induction t with
  | bvar i => rfl
  | fvar i => rfl
  | func f v ih => exact congrArg _ (funext ih)

/-- A world forces the renaming of a formula if and only if it forces the formula in the reduct. -/
@[simp, grind =]
lemma Forces.lMap {φ : Semiformulaᵢ L₁ ξ n} :
    x ⊩[K][bv|fv] (Semiformulaᵢ.lMap Φ φ) ↔ x ⊩[K.lMap Φ][bv|fv] φ := by
  induction φ using Semiformulaᵢ.rec' generalizing x with
  | hRel R v =>
    simp only [Semiformulaᵢ.lMap_rel, Forces.rel, val_lMap]
    exact Iff.rfl
  | hFalsum => exact Iff.rfl
  | hAnd φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | hOr φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | hImp φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_imply, Forces.imply, ihφ, ihψ]
    exact Iff.rfl
  | hAll φ ih =>
    simp only [Semiformulaᵢ.substRel_all, Forces.all, ih]
    exact Iff.rfl
  | hExs φ ih =>
    simp only [Semiformulaᵢ.substRel_exs, Forces.ex, ih]
    exact Iff.rfl

@[simp, grind =]
lemma models_lMap {σ : Sentenceᵢ L₁} : K ⊧ Semiformulaᵢ.lMap Φ σ ↔ K.lMap Φ ⊧ σ :=
  forall_congr' fun _ ↦ Forces.lMap Φ

end FFL.FirstOrder.Kripke.Structure
