module

public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic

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

lemma Forces.toIntuitionistic_subst {m : ℕ} {φ : Semisentence L m} {bv : Fin n → K.Carrier}
    {t : Fin m → ClosedSemiterm L n} (ht : ∀ i, K.Stable x bv Empty.elim (t i)) :
    x ⊩[bv|Empty.elim] (φ ⇜ t)ⁱ ↔
      x ⊩[fun i ↦ K.val x bv Empty.elim (t i)|Empty.elim] φⁱ := by
  rw [Rewriting.subst, Semiformula.toIntuitionistic_rew]
  apply (Forces.rew (by simpa using ht) fun i ↦ i.elim).trans
  apply iff_of_eq
  congr 1

lemma Forces.toIntuitionistic_subst_of_val_eq {m : ℕ} {φ : Semisentence L m}
    {bv : Fin n → K.Carrier} {bv' : Fin m → K.Carrier} {t : Fin m → ClosedSemiterm L n}
    (ht : ∀ i, K.Stable x bv Empty.elim (t i)) (h : ∀ i, K.val x bv Empty.elim (t i) = bv' i) :
    x ⊩[bv|Empty.elim] (φ ⇜ t)ⁱ ↔ x ⊩[bv'|Empty.elim] φⁱ := by
  rw [toIntuitionistic_subst ht, funext h]

/-- If the intuitionistic reading of `σ` holds in a Kripke model, then `σ` is true in the classical
structure on the domain of every world. -/
lemma domainStructure_models_of_models_toIntuitionistic {σ : Sentence L} (h : K ⊧ σⁱ)
    (x : K.World) : (K.domainStructure x).toStruc ⊧ σ := by
  apply Forces.eval_of_toIntuitionistic
  rw [Matrix.empty_eq fun i : Fin 0 ↦ ((![] : Fin 0 → K.Domain x) i : K.Carrier),
    Subsingleton.elim (fun i : Empty ↦ ((i.elim : K.Domain x) : K.Carrier)) Empty.elim]
  exact h x

end FFL.FirstOrder.Kripke.Structure
