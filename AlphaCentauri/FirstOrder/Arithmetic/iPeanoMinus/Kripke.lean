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

variable {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗶𝗣𝗔⁻) {w v : K}

include hK

@[grind =>]
lemma str_rel_iff_of_le (h : v ≤ w) {k : ℕ} (R : Language.Rel ℒₒᵣ k) {x : Fin k → K.Carrier}
    (hx : ∀ i, x i ∈ K.Domain w) : (K.str v).rel R x ↔ (K.str w).rel R x := by
  have e : ∀ (x : Fin 2 → K.Carrier) (u : K), (fun i ↦ K.val u ![x 1, x 0] Empty.elim
      ((![#1, #0] : Fin 2 → ClosedSemiterm ℒₒᵣ 2) i)) = x :=
    fun _ _ ↦ funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have h₁ : (K.str w).rel R x ∨ ∀ u ≤ w, ¬(K.str u).rel R x := by
    cases R with
    | eq =>
      have h₂ := K.sound_theory provable_eq_or_not_eq hK w w le_rfl _ (hx 0) w le_rfl _ (hx 1)
      exact h₂.imp (e x w ▸ ·) fun h₃ u hu ↦ e x u ▸ h₃ u hu
    | lt =>
      have h₂ := K.sound_theory provable_lt_or_not_lt hK w w le_rfl _ (hx 0) w le_rfl _ (hx 1)
      exact h₂.imp (e x w ▸ ·) fun h₃ u hu ↦ e x u ▸ h₃ u hu
  exact ⟨fun hv ↦ h₁.resolve_right fun h₂ ↦ h₂ v h hv, K.rel_monotone h R⟩

/-- In a Kripke model of `𝗶𝗣𝗔⁻`, a world forces the negation of an atomic formula if and only if the
formula is false in the classical structure on the domain of the world. -/
@[grind =>]
lemma forces_not_rel_iff_not_eval {ξ : Type*} {n k : ℕ} {R : Language.Rel ℒₒᵣ k}
    {t : Fin k → Semiterm ℒₒᵣ ξ n} {bv : Fin n → K.Domain w} {fv : ξ → K.Domain w} :
    w ⊩[fun i ↦ bv i|fun x ↦ fv x] (∼(.rel R t)) ↔
      ¬(Semiformula.rel R t).Eval bv fv := by
  have hbv : ∀ i, (bv i : K.Carrier) ∈ K.Domain w := fun i ↦ (bv i).property
  have hfv : ∀ x, (fv x : K.Carrier) ∈ K.Domain w := fun x ↦ (fv x).property
  have h₁ : ∀ v ≤ w, v ⊩[fun i ↦ bv i|fun x ↦ fv x] (.rel R t) ↔
      w ⊩[fun i ↦ bv i|fun x ↦ fv x] (.rel R t) := by
    intro v hv
    simp only [Forces.rel, val_eq_of_le hv hbv hfv]
    exact str_rel_iff_of_le hK hv R fun i ↦ val_mem hbv hfv (t i)
  have h₂ : (Semiformula.rel R t).Eval bv fv ↔
      w ⊩[fun i ↦ bv i|fun x ↦ fv x] (.rel R t) := by
    simp
  rw [h₂, Forces.not]
  exact ⟨fun h ↦ h w le_rfl, fun h v hv ↦ (h₁ v hv).not.mpr h⟩

/-- In a Kripke model of `𝗶𝗣𝗔⁻`, a world forces an open formula if and only if the formula is true
in the classical structure on the domain of the world. -/
theorem forces_toIntuitionistic_iff_eval_of_open {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₒᵣ ξ n}
    (hφ : φ.Open) {bv : Fin n → K.Domain w} {fv : ξ → K.Domain w} :
    w ⊩[fun i ↦ bv i|fun x ↦ fv x] φⁱ ↔ φ.Eval bv fv := by
  induction φ using Semiformula.rec' with
  | hverum | hfalsum | hrel => simp
  | hnrel => simpa using forces_not_rel_iff_not_eval hK
  | hand | hor => simp_all
  | hall | hexs => simp at hφ

/-- In a Kripke model of `𝗶𝗣𝗔⁻`, the classical structure on the domain of a world is a substructure
of the one of every later world. -/
def domainEmbedding (h : v ≤ w) : K.Domain w ↪ₛ[ℒₒᵣ] K.Domain v where
  toFun := Set.inclusion (K.domain_antimonotone h)
  func' f x := Subtype.ext (K.func_eq h f fun i ↦ (x i).property).symm
  rel' R x := (str_rel_iff_of_le hK h R fun i ↦ (x i).property).mpr
  rel_inv' R x := (str_rel_iff_of_le hK h R fun i ↦ (x i).property).mp
  toFun_inj := Set.inclusion_injective _

@[simp, grind =]
lemma coe_domainEmbedding (h : v ≤ w) (x : K.Domain w) :
    (domainEmbedding hK h x : K.Carrier) = x := rfl

end FFL.FirstOrder.Arithmetic.IntuitionisticPeanoMinus
