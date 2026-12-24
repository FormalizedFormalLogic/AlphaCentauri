module

public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic

@[expose] public section
/-!
# The classical structure on the domain of a world

Each world `w` of a Kripke model carries a classical structure on its domain `K.Domain w`. A
classical formula `φ` is true there if `w` forces its intuitionistic reading `φⁱ`.
-/

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} {K : Kripke.Structure L} {ξ : Type*} {n : ℕ}

instance (w : K) : Nonempty (K.Domain w) := (K.domain_nonempty w).to_subtype

/-- The classical structure of the world `w` on its domain. -/
@[instance_reducible]
def domainStructure (w : K) : Tarski.Structure L (K.Domain w) where
  func _ f x := ⟨(K.str w).func f fun i ↦ x i, K.func_mem w f fun i ↦ (x i).property⟩
  rel _ R x := (K.str w).rel R fun i ↦ x i

variable {w : K} {bv : Fin n → K.Domain w} {fv : ξ → K.Domain w}

@[simp, grind =]
lemma coe_domainStructure_func {k} (f : L.Func k) (x : Fin k → K.Domain w) :
    ((K.domainStructure w).func f x : K.Carrier) = (K.str w).func f fun i ↦ x i := rfl

@[simp, grind =]
lemma domainStructure_rel {k} (R : L.Rel k) (x : Fin k → K.Domain w) :
    (K.domainStructure w).rel R x ↔ (K.str w).rel R fun i ↦ x i := Iff.rfl

@[simp, grind =]
lemma coe_val_domainStructure (t : Semiterm L ξ n) :
    ((t.val (s := K.domainStructure w) bv fv : K.Domain w) : K.Carrier) =
      K.val w (fun i ↦ bv i) (fun x ↦ fv x) t := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func f u ih => exact congrArg ((K.str w).func f) (funext ih)

/-- If the world `w` forces the intuitionistic reading `φⁱ`, then `φ` is true in the classical
structure on the domain of `w`. -/
theorem Forces.eval_of_toIntuitionistic {φ : Semiformula L ξ n}
    (h : w ⊩[fun i ↦ bv i|fun x ↦ fv x] φⁱ) : φ.Eval (s := K.domainStructure w) bv fv := by
  have hcons : ∀ {m} (x : K.Domain w) (b : Fin m → K.Domain w),
      (fun i ↦ ((x :> b) i : K.Carrier)) = (x : K.Carrier) :> fun i ↦ (b i : K.Carrier) :=
    fun _ _ ↦ funext <| Fin.cases rfl fun _ ↦ rfl
  induction φ using Semiformula.rec' with
  | hverum => trivial
  | hfalsum => exact (Forces.falsum h).elim
  | hrel R t => simpa [Semiformula.eval_rel', Forces.rel] using h
  | hnrel R t =>
    simpa [Semiformula.eval_nrel', Forces.rel] using Forces.not.mp h w le_rfl
  | hand φ ψ ihφ ihψ => simpa using ⟨ihφ h.1, ihψ h.2⟩
  | hor φ ψ ihφ ihψ => simpa using h.imp ihφ ihψ
  | hall φ ih =>
    rw [Semiformula.eval_all]
    intro x
    apply ih
    rw [hcons]
    exact h w le_rfl x x.property
  | hexs φ ih =>
    obtain ⟨x, hx, h⟩ := h
    rw [Semiformula.eval_ex]
    use ⟨x, hx⟩
    apply ih
    rwa [hcons]

/-- No world forces the intuitionistic readings of both `φ` and `∼φ`. -/
lemma Forces.not_toIntuitionistic_neg {φ : Semiformula L ξ n}
    (h : w ⊩[fun i ↦ bv i|fun x ↦ fv x] φⁱ) : w ⊮[fun i ↦ bv i|fun x ↦ fv x] (∼φ)ⁱ := fun h' ↦ by
  have h₁ := h'.eval_of_toIntuitionistic
  rw [LogicalConnective.HomClass.map_neg] at h₁
  exact h₁ h.eval_of_toIntuitionistic

lemma Forces.toIntuitionistic_subst {m : ℕ} {φ : Semisentence L m} {bv : Fin n → K.Carrier}
    {t : Fin m → ClosedSemiterm L n} (ht : ∀ i, K.Stable w bv Empty.elim (t i)) :
    w ⊩[bv|Empty.elim] (φ ⇜ t)ⁱ ↔
      w ⊩[fun i ↦ K.val w bv Empty.elim (t i)|Empty.elim] φⁱ := by
  rw [Rewriting.subst, Semiformula.toIntuitionistic_rew]
  apply (Forces.rew (by simpa using ht) fun x ↦ x.elim).trans
  apply iff_of_eq
  congr 1

/-- If the intuitionistic reading of `σ` holds in a Kripke model, then `σ` is true in the classical
structure on the domain of every world. -/
lemma domainStructure_models_of_models_toIntuitionistic {σ : Sentence L} (h : K ⊧ σⁱ) (w : K) :
    (K.domainStructure w).toStruc ⊧ σ := by
  apply Forces.eval_of_toIntuitionistic
  rw [Matrix.empty_eq fun i : Fin 0 ↦ ((![] : Fin 0 → K.Domain w) i : K.Carrier),
    Subsingleton.elim (fun x : Empty ↦ ((x.elim : K.Domain w) : K.Carrier)) Empty.elim]
  exact h w

end FFL.FirstOrder.Kripke.Structure
