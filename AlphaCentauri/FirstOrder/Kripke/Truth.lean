module

public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import Foundation.FirstOrder.LJ.GoedelGentzen

@[expose] public section
/-!
# The classical structure on the domain of a world

Each world `x` of a Kripke model carries a classical structure on its domain `K.Domain x`. A
classical formula `φ` is true there if `x` forces its intuitionistic reading `φⁱ`.
-/

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} {K : Kripke.Structure L} {ξ : Type*} {n : ℕ}

instance (x : K.World) : Nonempty (K.Domain x) := (K.domain_nonempty x).to_subtype

/-- The classical structure of the world `x` on its domain. -/
@[instance_reducible]
def domainStructure (x : K.World) : Tarski.Structure L (K.Domain x) where
  func _ f a := ⟨(K.str x).func f fun i ↦ a i, K.func_mem x f fun i ↦ (a i).property⟩
  rel _ R a := (K.str x).rel R fun i ↦ a i

variable {x : K.World} {bv : Fin n → K.Domain x} {fv : ξ → K.Domain x}

@[simp, grind =]
lemma coe_domainStructure_func {k} (f : L.Func k) (a : Fin k → K.Domain x) :
    ((K.domainStructure x).func f a : K.Carrier) = (K.str x).func f fun i ↦ a i := rfl

@[simp, grind =]
lemma domainStructure_rel {k} (R : L.Rel k) (a : Fin k → K.Domain x) :
    (K.domainStructure x).rel R a ↔ (K.str x).rel R fun i ↦ a i := Iff.rfl

@[simp, grind =]
lemma coe_val_domainStructure (t : Semiterm L ξ n) :
    ((t.val (s := K.domainStructure x) bv fv : K.Domain x) : K.Carrier) =
      K.val x (fun i ↦ bv i) (fun i ↦ fv i) t := by
  induction t with
  | bvar i => rfl
  | fvar i => rfl
  | func f u ih => exact congrArg ((K.str x).func f) (funext ih)

/-- If the world `x` forces the intuitionistic reading `φⁱ`, then `φ` is true in the classical
structure on the domain of `x`. -/
theorem Forces.eval_of_toIntuitionistic {φ : Semiformula L ξ n}
    (h : x ⊩[fun i ↦ bv i|fun i ↦ fv i] φⁱ) : φ.Eval (s := K.domainStructure x) bv fv := by
  have hcons : ∀ {m} (a : K.Domain x) (b : Fin m → K.Domain x),
      (fun i ↦ ((a :> b) i : K.Carrier)) = (a : K.Carrier) :> fun i ↦ (b i : K.Carrier) :=
    fun _ _ ↦ funext <| Fin.cases rfl fun _ ↦ rfl
  induction φ using Semiformula.rec' with
  | hverum => trivial
  | hfalsum => exact (Forces.falsum h).elim
  | hrel R t => simpa [Semiformula.eval_rel', Forces.rel] using h
  | hnrel R t =>
    simpa [Semiformula.eval_nrel', Forces.rel] using Forces.not.mp h x (K.rel_refl x)
  | hand φ ψ ihφ ihψ => simpa using ⟨ihφ h.1, ihψ h.2⟩
  | hor φ ψ ihφ ihψ => simpa using h.imp ihφ ihψ
  | hall φ ih =>
    rw [Semiformula.eval_all]
    intro a
    apply ih
    rw [hcons]
    exact h x (K.rel_refl x) a a.property
  | hexs φ ih =>
    obtain ⟨a, ha, h⟩ := h
    rw [Semiformula.eval_ex]
    use ⟨a, ha⟩
    apply ih
    rwa [hcons]

/-- No world forces the intuitionistic readings of both `φ` and `∼φ`. -/
lemma Forces.not_toIntuitionistic_neg {φ : Semiformula L ξ n}
    (h : x ⊩[fun i ↦ bv i|fun i ↦ fv i] φⁱ) :
    x ⊮[fun i ↦ bv i|fun i ↦ fv i] (∼φ)ⁱ := fun h' ↦ by
  have h₁ := h'.eval_of_toIntuitionistic
  rw [LogicalConnective.HomClass.map_neg] at h₁
  exact h₁ h.eval_of_toIntuitionistic

/-- No world forces both the intuitionistic reading of `φ` and the negative translation of `∼φ`. -/
lemma Forces.not_doubleNegation_neg {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier}
    (hbv : ∀ i, bv i ∈ K.Domain x) (hfv : ∀ i, fv i ∈ K.Domain x) {φ : Semiformula L ξ n}
    (h : x ⊩[bv|fv] φⁱ) : x ⊮[bv|fv] (∼φ)ᴺ := by
  have hcons {m} {y : K.World} {bv : Fin m → K.Carrier} (hbv : ∀ i, bv i ∈ K.Domain y) {a}
      (ha : a ∈ K.Domain y) : ∀ i, (a :> bv) i ∈ K.Domain y := Fin.cases ha hbv
  induction φ using Semiformula.rec' generalizing x with
  | hverum => exact Forces.falsum
  | hfalsum => exact h.elim
  | hrel R t => exact fun h' ↦ h' x (K.rel_refl x) h
  | hnrel R t => exact fun h' ↦ h' x (K.rel_refl x) h
  | hand φ ψ ihφ ihψ =>
    intro h'
    apply h' x (K.rel_refl x)
    constructor
    · intro y hy
      exact ihφ (fun i ↦ K.domain_monotone hy (hbv i)) (fun i ↦ K.domain_monotone hy (hfv i))
        (h.1.monotone hbv hfv hy)
    · intro y hy
      exact ihψ (fun i ↦ K.domain_monotone hy (hbv i)) (fun i ↦ K.domain_monotone hy (hfv i))
        (h.2.monotone hbv hfv hy)
  | hor φ ψ ihφ ihψ => exact fun h' ↦ h.elim (ihφ hbv hfv · h'.1) (ihψ hbv hfv · h'.2)
  | hall φ ih =>
    intro h'
    apply h' x (K.rel_refl x)
    intro y hy a ha z hz
    have hxz := K.rel_trans hy hz
    exact ih (hcons (fun i ↦ K.domain_monotone hxz (hbv i)) (K.domain_monotone hz ha))
      (fun i ↦ K.domain_monotone hxz (hfv i)) (h z hxz a (K.domain_monotone hz ha))
  | hexs φ ih =>
    obtain ⟨a, ha, h⟩ := h
    exact fun h' ↦ ih (hcons hbv ha) hfv h (h' x (K.rel_refl x) a ha)

lemma Forces.toIntuitionistic_subst {m : ℕ} {φ : Semisentence L m} {bv : Fin n → K.Carrier}
    {t : Fin m → ClosedSemiterm L n} (ht : ∀ i, K.Stable x bv Empty.elim (t i)) :
    x ⊩[bv|Empty.elim] (φ ⇜ t)ⁱ ↔
      x ⊩[fun i ↦ K.val x bv Empty.elim (t i)|Empty.elim] φⁱ := by
  rw [Rewriting.subst, Semiformula.toIntuitionistic_rew]
  apply (Forces.rew (by simpa using ht) fun i ↦ i.elim).trans
  apply iff_of_eq
  congr 1

/-- If the intuitionistic reading of `σ` holds in a Kripke model, then `σ` is true in the classical
structure on the domain of every world. -/
lemma domainStructure_models_of_models_toIntuitionistic {σ : Sentence L} (h : K ⊧ σⁱ)
    (x : K.World) : (K.domainStructure x).toStruc ⊧ σ := by
  apply Forces.eval_of_toIntuitionistic
  rw [Matrix.empty_eq fun i : Fin 0 ↦ ((![] : Fin 0 → K.Domain x) i : K.Carrier),
    Subsingleton.elim (fun i : Empty ↦ ((i.elim : K.Domain x) : K.Carrier)) Empty.elim]
  exact h x

end FFL.FirstOrder.Kripke.Structure
