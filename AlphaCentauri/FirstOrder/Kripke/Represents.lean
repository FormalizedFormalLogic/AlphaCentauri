module

public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.FirstOrder.Tarski.Intuitionistic

@[expose] public section
/-!
# Worlds of Kripke models representing a classical structure

A world `x` represents a classical structure `N` if the elements of its domain are named by the
elements of a type, each name has a value in `N`, and functions and relations at `x` are computed on
the values. At such a world forcing of a coherent formula is its truth in `N`.
-/

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} {K : Kripke.Structure L} {ξ : Type*} {n : ℕ} {x : K.World}
  {A N : Type*} [s : Tarski.Structure L N] {e : A → K.Carrier} {v : A → N}
  {a : Fin n → A} {g : ξ → A}

/-- The domain of the world `x` consists of the elements `e c` for `c : A`, and at `x` the
functions and relations are those of `N` on the values `v c`. -/
structure Represents (K : Kripke.Structure L) (x : K.World) (e : A → K.Carrier) (v : A → N) :
    Prop where
  surjective : Function.Surjective v
  domain_eq : K.Domain x = Set.range e
  func : ∀ {k} (f : L.Func k) (c : Fin k → A),
    ∃ d, (K.str x).func f (e ∘ c) = e d ∧ v d = s.func f (v ∘ c)
  rel : ∀ {k} (R : L.Rel k) (c : Fin k → A), (K.str x).rel R (e ∘ c) ↔ s.rel R (v ∘ c)

namespace Represents

private lemma comp_cons (b : A) : e ∘ (b :> a) = e b :> e ∘ a := Matrix.comp_vecCons' e b a

variable (h : K.Represents x e v)
include h

lemma mem (c : A) : e c ∈ K.Domain x := by
  rw [h.domain_eq]
  exact Set.mem_range_self c

lemma exists_val (t : Semiterm L ξ n) (a : Fin n → A) (g : ξ → A) :
    ∃ c, K.val x (e ∘ a) (e ∘ g) t = e c ∧ v c = t.val (M := N) (v ∘ a) (v ∘ g) := by
  induction t with
  | bvar i => exact ⟨a i, rfl, rfl⟩
  | fvar i => exact ⟨g i, rfl, rfl⟩
  | func f u ih =>
    choose c hc hc' using ih
    obtain ⟨d, hd, hd'⟩ := h.func f c
    use d
    and_intros
    · exact (congrArg ((K.str x).func f) (funext hc)).trans hd
    · exact hd'.trans (congrArg (s.func f) (funext hc'))

/-- A world representing `N` forces a coherent formula if and only if the formula is true in `N`. -/
lemma forces_iff_eval {φ : Semiformulaᵢ L ξ n} (hφ : φ.IsCoherent) :
    x ⊩[e ∘ a|e ∘ g] φ ↔ φᶜ.Eval (M := N) (v ∘ a) (v ∘ g) := by
  have hcons : ∀ {m} (b : A) (a : Fin m → A), v ∘ (b :> a) = v b :> v ∘ a :=
    fun b a ↦ Matrix.comp_vecCons' v b a
  induction hφ with
  | falsum => simp
  | verum => exact iff_of_true Forces.verum (by simp)
  | rel r t =>
    choose c hc hc' using fun i ↦ h.exists_val (t i) a g
    rw [Forces.rel, Semiformulaᵢ.toClassical_rel, Semiformula.eval_rel,
      show (fun i ↦ K.val x (e ∘ a) (e ∘ g) (t i)) = e ∘ c from funext hc, h.rel]
    exact iff_of_eq <| congrArg (s.rel r) <| funext hc'
  | and _ _ ihφ ihψ => simp [ihφ, ihψ]
  | or _ _ ihφ ihψ => simp [ihφ, ihψ]
  | exs _ ih =>
    rw [Forces.ex, Semiformulaᵢ.toClassical_exs, Semiformula.eval_ex, h.domain_eq]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, hb⟩
      rw [← comp_cons] at hb
      use v b
      rw [← hcons]
      exact ih.mp hb
    · rintro ⟨m, hm⟩
      obtain ⟨b, rfl⟩ := h.surjective m
      use e b, Set.mem_range_self b
      rw [← comp_cons]
      apply ih.mpr
      rwa [hcons]

omit h in
/-- Let every world satisfying `P` represent `N`. Such a world forces an implication between
coherent formulas, and more generally a formula built from these, if and only if the formula is true
in `N` and is forced at every later world not satisfying `P`. -/
lemma forces_iff_eval_and_forall {P : K.World → Prop} (hP : ∀ y, P y → K.Represents y e v)
    (hx : P x) {φ : Semiformulaᵢ L ξ n} (hφ : φ.IsCoherentImplication) :
    x ⊩[e ∘ a|e ∘ g] φ ↔ φᶜ.Eval (M := N) (v ∘ a) (v ∘ g) ∧
      ∀ y, x ≼ y → ¬P y → y ⊩[e ∘ a|e ∘ g] φ := by
  have hcons : ∀ {m} (b : A) (a : Fin m → A), v ∘ (b :> a) = v b :> v ∘ a :=
    fun b a ↦ Matrix.comp_vecCons' v b a
  have h := hP x hx
  have hmono : ∀ {m} {a : Fin m → A} {φ : Semiformulaᵢ L ξ m} {y z}, P y → y ≼ z →
      y ⊩[e ∘ a|e ∘ g] φ → z ⊩[e ∘ a|e ∘ g] φ :=
    fun hy hyz hφ ↦ hφ.monotone (fun _ ↦ (hP _ hy).mem _) (fun _ ↦ (hP _ hy).mem _) hyz
  constructor
  · intro hf
    and_intros
    · clear hmono
      induction hφ with
      | of_isCoherent hφ => exact (h.forces_iff_eval hφ).mp hf
      | and _ _ ihφ ihψ =>
        rw [Semiformulaᵢ.toClassical_and, LogicalConnective.HomClass.map_and]
        exact ⟨ihφ hf.1, ihψ hf.2⟩
      | imply hφ _ ih =>
        apply Semiformula.eval_toClassical_imp.mpr
        intro h'
        exact ih <| hf x (K.rel_refl x) <| (h.forces_iff_eval hφ).mpr h'
      | all _ ih =>
        rw [Semiformulaᵢ.toClassical_all, Semiformula.eval_all]
        intro m
        obtain ⟨b, rfl⟩ := h.surjective m
        rw [← hcons]
        apply ih
        rw [comp_cons]
        exact hf x (K.rel_refl x) _ (h.mem b)
    · intro y hy _
      exact hmono hx hy hf
  · rintro ⟨hN, hrest⟩
    induction hφ generalizing x with
    | of_isCoherent hφ => exact (h.forces_iff_eval hφ).mpr hN
    | and _ _ ihφ ihψ =>
      rw [Semiformulaᵢ.toClassical_and, LogicalConnective.HomClass.map_and] at hN
      exact ⟨ihφ hx h hN.1 fun y hy hy' ↦ (hrest y hy hy').1,
        ihψ hx h hN.2 fun y hy hy' ↦ (hrest y hy hy').2⟩
    | imply hφ _ ih =>
      intro z hz hf
      by_cases hz' : P z
      · apply ih hz' (hP z hz') <| Semiformula.eval_toClassical_imp.mp hN <|
          ((hP z hz').forces_iff_eval hφ).mp hf
        intro y hy hy'
        exact hrest y (K.rel_trans hz hy) hy' y (K.rel_refl y) (hmono hz' hy hf)
      · exact hrest z hz hz' z (K.rel_refl z) hf
    | all _ ih =>
      rw [Semiformulaᵢ.toClassical_all, Semiformula.eval_all] at hN
      intro z hz c hc
      by_cases hz' : P z
      · rw [(hP z hz').domain_eq] at hc
        obtain ⟨b, rfl⟩ := hc
        rw [← comp_cons]
        apply ih hz' (hP z hz')
        · rw [hcons]
          exact hN (v b)
        intro y hy hy'
        rw [comp_cons]
        exact hrest y (K.rel_trans hz hy) hy' y (K.rel_refl y) _
          (K.domain_monotone hy ((hP z hz').mem b))
      · exact hrest z hz hz' z (K.rel_refl z) c hc

end Represents

end FFL.FirstOrder.Kripke.Structure
