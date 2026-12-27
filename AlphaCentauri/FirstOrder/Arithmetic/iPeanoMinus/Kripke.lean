module

public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.Decidable
public import AlphaCentauri.FirstOrder.Kripke.Soundness
public import AlphaCentauri.FirstOrder.Kripke.Truth
public import Foundation.FirstOrder.Tarski.Elementary

@[expose] public section
/-!
# Kripke models of `𝗶𝗣𝗔⁻`

In a Kripke model of `𝗶𝗣𝗔⁻`, the classical structure on the domain of a world is a substructure of
the one of every later world.
-/

namespace FFL.FirstOrder.Arithmetic.IntuitionisticPeanoMinus

open Kripke.Structure
open scoped FFL.FirstOrder.KripkeStructure

attribute [local instance] domainStructure

variable {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗶𝗣𝗔⁻) {x y : K.World}

include hK

@[grind =>]
lemma str_rel_iff_of_rel (h : x ≼ y) {k : ℕ} (R : Language.Rel ℒₒᵣ k) {a : Fin k → K.Carrier}
    (ha : ∀ i, a i ∈ K.Domain x) : (K.str y).rel R a ↔ (K.str x).rel R a := by
  have e : ∀ (a : Fin 2 → K.Carrier) (z : K.World), (fun i ↦ K.val z ![a 1, a 0] Empty.elim
      ((![#1, #0] : Fin 2 → ClosedSemiterm ℒₒᵣ 2) i)) = a :=
    fun _ _ ↦ funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have h₁ : (K.str x).rel R a ∨ ∀ z, x ≼ z → ¬(K.str z).rel R a := by
    cases R with
    | eq =>
      have h₂ := K.sound_theory provable_eq_or_not_eq hK x x (K.rel_refl x) _ (ha 0)
        x (K.rel_refl x) _ (ha 1)
      exact h₂.imp (e a x ▸ ·) fun h₃ z hz ↦ e a z ▸ h₃ z hz
    | lt =>
      have h₂ := K.sound_theory provable_lt_or_not_lt hK x x (K.rel_refl x) _ (ha 0)
        x (K.rel_refl x) _ (ha 1)
      exact h₂.imp (e a x ▸ ·) fun h₃ z hz ↦ e a z ▸ h₃ z hz
  exact ⟨fun hy ↦ h₁.resolve_right fun h₂ ↦ h₂ y h hy, K.rel_monotone h R⟩

/-- In a Kripke model of `𝗶𝗣𝗔⁻`, a world forces the negation of an atomic formula if and only if the
formula is false in the classical structure on the domain of the world. -/
@[grind =>]
lemma forces_not_rel_iff_not_eval {ξ : Type*} {n k : ℕ} {R : Language.Rel ℒₒᵣ k}
    {t : Fin k → Semiterm ℒₒᵣ ξ n} {bv : Fin n → K.Domain x} {fv : ξ → K.Domain x} :
    x ⊩[fun i ↦ bv i|fun i ↦ fv i] (∼(.rel R t)) ↔
      ¬(Semiformula.rel R t).Eval bv fv := by
  have hbv : ∀ i, (bv i : K.Carrier) ∈ K.Domain x := fun i ↦ (bv i).property
  have hfv : ∀ i, (fv i : K.Carrier) ∈ K.Domain x := fun i ↦ (fv i).property
  have h₁ : ∀ y, x ≼ y → (y ⊩[fun i ↦ bv i|fun i ↦ fv i] (.rel R t) ↔
      x ⊩[fun i ↦ bv i|fun i ↦ fv i] (.rel R t)) := by
    intro y hy
    simp only [Forces.rel, val_eq_of_rel hy hbv hfv]
    exact str_rel_iff_of_rel hK hy R fun i ↦ val_mem hbv hfv (t i)
  have h₂ : (Semiformula.rel R t).Eval bv fv ↔
      x ⊩[fun i ↦ bv i|fun i ↦ fv i] (.rel R t) := by
    simp
  rw [h₂, Forces.not]
  exact ⟨fun h ↦ h x (K.rel_refl x), fun h y hy ↦ (h₁ y hy).not.mpr h⟩

/-- In a Kripke model of `𝗶𝗣𝗔⁻`, a world forces an open formula if and only if the formula is true
in the classical structure on the domain of the world. -/
theorem forces_toIntuitionistic_iff_eval_of_open {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₒᵣ ξ n}
    (hφ : φ.Open) {bv : Fin n → K.Domain x} {fv : ξ → K.Domain x} :
    x ⊩[fun i ↦ bv i|fun i ↦ fv i] φⁱ ↔ φ.Eval bv fv := by
  induction φ using Semiformula.rec' with
  | hverum | hfalsum | hrel => simp
  | hnrel => simpa using forces_not_rel_iff_not_eval hK
  | hand | hor => simp_all
  | hall | hexs => simp at hφ

/-- In a Kripke model of `𝗶𝗣𝗔⁻`, the classical structure on the domain of a world is a substructure
of the one of every later world. -/
def domainEmbedding (h : x ≼ y) : K.Domain x ↪ₛ[ℒₒᵣ] K.Domain y where
  toFun := Set.inclusion (K.domain_monotone h)
  func' f a := Subtype.ext (K.func_eq h f fun i ↦ (a i).property).symm
  rel' R a := (str_rel_iff_of_rel hK h R fun i ↦ (a i).property).mpr
  rel_inv' R a := (str_rel_iff_of_rel hK h R fun i ↦ (a i).property).mp
  toFun_inj := Set.inclusion_injective _

@[simp, grind =]
lemma coe_domainEmbedding (h : x ≼ y) (a : K.Domain x) :
    (domainEmbedding hK h a : K.Carrier) = a := rfl

end FFL.FirstOrder.Arithmetic.IntuitionisticPeanoMinus
