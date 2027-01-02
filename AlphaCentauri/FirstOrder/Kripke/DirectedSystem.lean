module

public import AlphaCentauri.FirstOrder.Kripke.Represents
public import AlphaCentauri.FirstOrder.Kripke.Truth
public import Foundation.FirstOrder.Tarski.Elementary
public import Mathlib.Order.DirectedInverseSystem

/-!
# Kripke structures from directed systems of structures

A system of structures `M x`, indexed by a preorder, with homomorphisms `e x y : M x → M y` for
`x ≤ y` gives a Kripke structure on the preorder with the structure `M x` at the world `x`.
-/

@[expose] public section

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

section

variable {L : Language} {P : Type*} [Preorder P] [Nonempty P] {M : P → Type*}
  [∀ x, Tarski.Structure L (M x)] [∀ x, Nonempty (M x)] (e : ∀ x y, x ≤ y → M x →ₛ[L] M y)
  [DirectedSystem M (e · · ·)]

/-- The Kripke structure of the directed system `M`. An element of the domain of `x` is an element
of `M x` with its images in the `M y` for `x ≤ y`; its values elsewhere have no meaning. -/
noncomputable abbrev ofDirectedSystem : Kripke.Structure L where
  World := P
  Rel' := (· ≤ ·)
  rel_refl := le_refl
  rel_trans := le_trans
  Carrier := ∀ x, M x
  Domain x := {c | ∀ y (h : x ≤ y), c y = e x y h (c x)}
  domain_nonempty x := by
    classical
    let a : M x := Classical.arbitrary _
    use fun y ↦ if h : x ≤ y then e x y h a else Classical.arbitrary _
    intro y h
    simpa [h] using congrArg (e x y h) (DirectedSystem.map_self (f := (e · · ·)) a).symm
  domain_monotone {x y} h c hc z hz := by
    rw [hc z (h.trans hz), hc y h]
    exact (DirectedSystem.map_map (f := (e · · ·)) h hz _).symm
  str x :=
    { func := fun _ f v y ↦ Tarski.Structure.func f fun i ↦ v i y
      rel := fun _ R v ↦ ∀ y, x ≤ y → Tarski.Structure.rel R fun i ↦ v i y }
  func_mem x _ f v hv y h := by
    exact (congrArg _ <| funext fun i ↦ hv i y h).trans
      (Tarski.Structure.HomClass.map_func (e x y h) f _).symm
  func_eq _ _ _ _ _ := rfl
  rel_monotone h _ _ _ hR y hy := hR y (h.trans hy)

namespace ofDirectedSystem

variable {e} {ξ : Type*} {n : ℕ} {x : P}

lemma exists_mem_domain (a : M x) : ∃ c ∈ (ofDirectedSystem e).Domain x, c x = a := by
  classical
  have h₁ : e x x le_rfl a = a := DirectedSystem.map_self (f := (e · · ·)) a
  use fun y ↦ if h : x ≤ y then e x y h a else Classical.arbitrary _
  constructor
  · intro y h
    simp [h, h₁]
  · simpa using h₁

@[simp]
lemma val_apply (x : P) (bv : Fin n → (ofDirectedSystem e).Carrier)
    (fv : ξ → (ofDirectedSystem e).Carrier) (t : Semiterm L ξ n) (y : P) :
    (ofDirectedSystem e).val x bv fv t y = t.val (M := M y) (fun i ↦ bv i y) fun i ↦ fv i y := by
  induction t with
  | bvar => rfl
  | fvar => rfl
  | func f v ih => exact congrArg _ (funext ih)

lemma rel_iff {k : ℕ} (R : L.Rel k) {v : Fin k → (ofDirectedSystem e).Carrier}
    (hv : ∀ i, v i ∈ (ofDirectedSystem e).Domain x) :
    ((ofDirectedSystem e).str x).rel R v ↔ Tarski.Structure.rel R fun i ↦ v i x := by
  constructor
  · exact fun h ↦ h x le_rfl
  · intro h y hy
    rw [show (fun i ↦ v i y) = e x y hy ∘ fun i ↦ v i x from funext fun i ↦ hv i y hy]
    exact Tarski.Structure.HomClass.map_rel _ R _ h

/-- The world `x` represents the structure `M x`. -/
lemma represents (x : P) :
    (ofDirectedSystem e).Represents x (Subtype.val : (ofDirectedSystem e).Domain x → _)
      (fun c ↦ c.val x) where
  surjective a := by
    obtain ⟨c, hc, h⟩ := exists_mem_domain (e := e) a
    exact ⟨⟨c, hc⟩, h⟩
  domain_eq := Subtype.range_coe.symm
  func f c := ⟨⟨_, (ofDirectedSystem e).func_mem x f fun i ↦ (c i).property⟩, rfl, rfl⟩
  rel R c := rel_iff R fun i ↦ (c i).property

lemma eval_domainStructure_iff {φ : Semiformula L ξ n}
    {bv : Fin n → (ofDirectedSystem e).Domain x} {fv : ξ → (ofDirectedSystem e).Domain x} :
    φ.Eval (s := (ofDirectedSystem e).domainStructure x) bv fv ↔
      φ.Eval (M := M x) (fun i ↦ (bv i).val x) fun i ↦ (fv i).val x := by
  have hcons {n : ℕ} (c : (ofDirectedSystem e).Domain x)
      (bv : Fin n → (ofDirectedSystem e).Domain x) :
      (fun i ↦ ((c :> bv) i).val x) = c.val x :> fun i ↦ (bv i).val x :=
    Matrix.comp_vecCons' (fun c : (ofDirectedSystem e).Domain x ↦ c.val x) c bv
  have hrel {n k : ℕ} (R : L.Rel k) (t : Fin k → Semiterm L ξ n)
      (bv : Fin n → (ofDirectedSystem e).Domain x) :
      (Semiformula.rel R t).Eval (s := (ofDirectedSystem e).domainStructure x) bv fv ↔
        (Semiformula.rel R t).Eval (M := M x) (fun i ↦ (bv i).val x) fun i ↦ (fv i).val x := by
    rw [Semiformula.eval_rel, Semiformula.eval_rel]
    apply (rel_iff (e := e) R fun i ↦
      ((t i).val (s := (ofDirectedSystem e).domainStructure x) bv fv).property).trans
    apply iff_of_eq
    congr 1
    funext i
    exact (congrFun (coe_val_domainStructure (K := ofDirectedSystem e) (t i)) x).trans
      (val_apply _ _ _ _ _)
  induction φ using Semiformula.rec' with
  | hverum => simp
  | hfalsum => simp
  | hrel R t => exact hrel R t bv
  | hnrel R t => exact not_congr (hrel R t bv)
  | hand φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hor φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hall φ ih =>
    rw [Semiformula.eval_all, Semiformula.eval_all]
    simp only [ih, hcons]
    exact ((represents (e := e) x).surjective.forall (p := fun a ↦
      φ.Eval (a :> fun i ↦ (bv i).val x) fun i ↦ (fv i).val x)).symm
  | hexs φ ih =>
    rw [Semiformula.eval_ex, Semiformula.eval_ex]
    simp only [ih, hcons]
    exact ((represents (e := e) x).surjective.exists (p := fun a ↦
      φ.Eval (a :> fun i ↦ (bv i).val x) fun i ↦ (fv i).val x)).symm

instance : Nonempty ((ofDirectedSystem e).Domain x) :=
  ((ofDirectedSystem e).domain_nonempty x).to_subtype

/-- The classical structure on the domain of the world `x` is elementarily equivalent to `M x`. -/
lemma domainStructure_models_iff {σ : Sentence L} :
    ((ofDirectedSystem e).domainStructure x).toStruc ⊧ σ ↔ (M x)↓[L] ⊧ σ := by
  apply (eval_domainStructure_iff (e := e)).trans
  simp [models_iff, Matrix.empty_eq, Empty.eq_elim]

/-- An implication between coherent formulas that is true in every `M x` holds in the Kripke
structure of the directed system. -/
lemma models_of_isCoherentImplication {σ : Sentenceᵢ L} (hσ : σ.IsCoherentImplication)
    (h : ∀ x, (M x)↓[L] ⊧ σᶜ) : ofDirectedSystem e ⊧ σ := by
  have hmono {n : ℕ} {x y : P} {bv : Fin n → (ofDirectedSystem e).Carrier} (hxy : x ≤ y)
      (hbv : ∀ i, bv i ∈ (ofDirectedSystem e).Domain x) (i : Fin n) :
      bv i ∈ (ofDirectedSystem e).Domain y :=
    (ofDirectedSystem e).domain_monotone hxy (hbv i)
  have h₁ {n : ℕ} {φ : Semiformulaᵢ L Empty n} (hφ : φ.IsCoherent) {x : P}
      {bv : Fin n → (ofDirectedSystem e).Carrier}
      (hbv : ∀ i, bv i ∈ (ofDirectedSystem e).Domain x) :
      x ⊩[ofDirectedSystem e][bv|Empty.elim] φ ↔
        φᶜ.Eval (M := M x) (fun i ↦ bv i x) Empty.elim := by
    have h₂ := (represents (e := e) x).forces_iff_eval hφ (a := fun i ↦ ⟨bv i, hbv i⟩)
      (g := Empty.elim)
    rwa [Empty.eq_elim (Subtype.val ∘ Empty.elim), Empty.eq_elim (_ ∘ Empty.elim)] at h₂
  have h₂ {n : ℕ} {φ : Semiformulaᵢ L Empty n} (hφ : φ.IsCoherentImplication) :
      ∀ (x : P) (bv : Fin n → (ofDirectedSystem e).Carrier),
        (∀ i, bv i ∈ (ofDirectedSystem e).Domain x) →
        (∀ y, x ≤ y → φᶜ.Eval (M := M y) (fun i ↦ bv i y) Empty.elim) →
        x ⊩[ofDirectedSystem e][bv|Empty.elim] φ := by
    induction hφ with
    | of_isCoherent hφ => exact fun x bv hbv hM ↦ (h₁ hφ hbv).mpr (hM x le_rfl)
    | and _ _ ihφ ihψ =>
      intro x bv hbv hM
      simp only [Semiformulaᵢ.toClassical_and, LogicalConnective.HomClass.map_and] at hM
      exact ⟨ihφ x bv hbv fun y hy ↦ (hM y hy).1, ihψ x bv hbv fun y hy ↦ (hM y hy).2⟩
    | imply hφ _ ih =>
      intro x bv hbv hM z hz hf
      apply ih z bv (hmono hz hbv)
      intro y hy
      apply Semiformula.eval_toClassical_imp.mp <| hM y (hz.trans hy)
      exact (h₁ hφ (hmono (hz.trans hy) hbv)).mp <| hf.monotone (hmono hz hbv) (·.elim) hy
    | all _ ih =>
      intro x bv hbv hM z hz c hc
      apply ih z (c :> bv) <| Fin.cases hc (hmono hz hbv)
      intro y hy
      have h₃ := hM y (hz.trans hy)
      rw [Semiformulaᵢ.toClassical_all, Semiformula.eval_all] at h₃
      rw [Matrix.comp_vecCons' (fun c : (ofDirectedSystem e).Carrier ↦ c y) c bv]
      exact h₃ (c y)
  intro x
  apply h₂ hσ x ![] finZeroElim
  intro y _
  simpa [models_iff, Matrix.empty_eq, Empty.eq_elim] using h y

end ofDirectedSystem

end

end FFL.FirstOrder.Kripke.Structure
