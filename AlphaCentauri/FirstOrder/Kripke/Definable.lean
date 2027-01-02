module

public import AlphaCentauri.FirstOrder.Kripke.Eq
public import AlphaCentauri.FirstOrder.Kripke.Truth
public import AlphaCentauri.FirstOrder.Tarski.DefinableStructure

/-!
# Kripke structures definable in a structure

A Kripke structure is definable in a structure `M` if its worlds and the elements of their domains
are named by elements of `M` so that the order, the domains and forcing of atomic formulas are
definable in `M` with parameters. Forcing of every formula is then definable in `M`.

- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L L₁ L₂ : Language} [L.Eq] {K : Kripke.Structure L} {M N : Type*}
  [Tarski.Structure L₁ M] [Tarski.Structure L₂ N] {ξ : Type*} {n : ℕ}

/-- The Kripke structure `K` is definable with parameters in the structure `M`. A world `x` has the
name `world x`, and an element `a` of its domain has the name `elem x a`, which may depend on `x`.
Two elements have the same name at `x` if they are equal there.

- [Tro73] -/
structure DefinableNaming (K : Kripke.Structure L) (L₁ : Language) (M : Type*)
    [Tarski.Structure L₁ M] where
  /-- The name of a world. -/
  world : K.World → M
  world_injective : Function.Injective world
  /-- The name of an element of the domain of a world. -/
  elem : K.World → K.Carrier → M
  elem_eq_iff {x a b} : a ∈ K.Domain x → b ∈ K.Domain x →
    (elem x a = elem x b ↔ (K.str x).rel Language.Eq.eq ![a, b])
  definable_world : L₁-predicate[M] (· ∈ Set.range world)
  definable_order : ∃ Q : M → M → Prop, (L₁-relation Q) ∧
    ∀ x y, Q (world x) (world y) ↔ x ≼ y
  definable_domain : ∃ Q : M → M → Prop, (L₁-relation Q) ∧
    ∀ x c, Q c (world x) ↔ ∃ a ∈ K.Domain x, elem x a = c
  definable_transition : ∃ Q : M → M → M → M → Prop, (L₁-relation₄ Q) ∧
    ∀ x y, x ≼ y → ∀ a ∈ K.Domain x, ∀ c, Q c (world x) (world y) (elem x a) ↔ c = elem y a
  definable_func {k : ℕ} (f : L.Func k) : ∃ Q : (Fin (k + 2) → M) → Prop, L₁.Definable Q ∧
    ∀ x v, (∀ i, v i ∈ K.Domain x) →
      ∀ c, Q (c :> world x :> elem x ∘ v) ↔ c = elem x ((K.str x).func f v)
  definable_rel {k : ℕ} (R : L.Rel k) : ∃ Q : (Fin (k + 1) → M) → Prop, L₁.Definable Q ∧
    ∀ x v, (∀ i, v i ∈ K.Domain x) → (Q (world x :> elem x ∘ v) ↔ (K.str x).rel R v)

namespace DefinableNaming

/-- If `K` is definable in `N` and `N` is definable in `M`, then `K` is definable in `M`.

- [Tro73] -/
def ofDefinableNaming [L₁.Eq] [Tarski.Structure.Eq L₁ M] [L₂.Eq] [Tarski.Structure.Eq L₂ N]
    (h : K.DefinableNaming L₂ N) {ι : N → M} (hι : FirstOrder.DefinableNaming L₁ L₂ ι) :
    K.DefinableNaming L₁ M where
  world := ι ∘ h.world
  world_injective := hι.injective.comp h.world_injective
  elem x := ι ∘ h.elem x
  elem_eq_iff ha hb := hι.injective.eq_iff.trans (h.elem_eq_iff ha hb)
  definable_world := by
    apply (hι.definable_image h.definable_world).of_iff
    intro w
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨![h.world x], funext fun i ↦ by simp [← hx], x, rfl⟩
    · rintro ⟨v, rfl, x, hx⟩
      exact ⟨x, congrArg ι hx⟩
  definable_order := by
    obtain ⟨Q, hQ, hQ'⟩ := h.definable_order
    use fun a b ↦ ∃ v : Fin 2 → N, ι ∘ v = ![a, b] ∧ Q (v 0) (v 1)
    use (hι.definable_image hQ).of_iff fun w ↦ by
      beta_reduce
      rw [← Matrix.fun_eq_vec_two w]
    intro x y
    rw [show ![(ι ∘ h.world) x, (ι ∘ h.world) y] = ι ∘ ![h.world x, h.world y] by simp,
      hι.image_iff]
    exact hQ' x y
  definable_domain := by
    obtain ⟨Q, hQ, hQ'⟩ := h.definable_domain
    use fun a b ↦ ∃ v : Fin 2 → N, ι ∘ v = ![a, b] ∧ Q (v 0) (v 1)
    use (hι.definable_image hQ).of_iff fun w ↦ by
      beta_reduce
      rw [← Matrix.fun_eq_vec_two w]
    intro x c
    rw [show ![c, (ι ∘ h.world) x] = c :> ι ∘ ![h.world x] by simp, hι.image_cons_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hQ']
    exact ⟨fun ⟨_, hb, a, ha, h'⟩ ↦ ⟨a, ha, (congrArg ι h').trans hb⟩,
      fun ⟨a, ha, h'⟩ ↦ ⟨_, h', a, ha, rfl⟩⟩
  definable_transition := by
    obtain ⟨Q, hQ, hQ'⟩ := h.definable_transition
    use fun a b c d ↦ ∃ v : Fin 4 → N, ι ∘ v = ![a, b, c, d] ∧ Q (v 0) (v 1) (v 2) (v 3)
    use (hι.definable_image hQ).of_iff fun w ↦ by
      beta_reduce
      rw [← Matrix.fun_eq_vec_four w]
    intro x y hy a ha c
    rw [show ![c, (ι ∘ h.world) x, (ι ∘ h.world) y, (ι ∘ h.elem x) a] =
      c :> ι ∘ ![h.world x, h.world y, h.elem x a] by simp, hι.image_cons_iff]
    simpa [hQ' x y hy a ha] using eq_comm
  definable_func f := by
    obtain ⟨Q, hQ, hQ'⟩ := h.definable_func f
    use fun w ↦ ∃ v, ι ∘ v = w ∧ Q v, hι.definable_image hQ
    intro x v hv c
    rw [show c :> (ι ∘ h.world) x :> (ι ∘ h.elem x) ∘ v =
      c :> ι ∘ (h.world x :> h.elem x ∘ v) by simp [Function.comp_assoc], hι.image_cons_iff]
    simpa [hQ' x v hv] using eq_comm
  definable_rel R := by
    obtain ⟨Q, hQ, hQ'⟩ := h.definable_rel R
    use fun w ↦ ∃ v, ι ∘ v = w ∧ Q v, hι.definable_image hQ
    intro x v hv
    rw [show (ι ∘ h.world) x :> (ι ∘ h.elem x) ∘ v =
      ι ∘ (h.world x :> h.elem x ∘ v) by simp [Function.comp_assoc], hι.image_iff]
    exact hQ' x v hv

/-- The relation `P` between the worlds of `K` and the elements of their domains is definable on the
names. -/
def IsDefinable (h : K.DefinableNaming L₁ M) (P : K.World → (Fin n → K.Carrier) → Prop) : Prop :=
  ∃ Q : (Fin (n + 1) → M) → Prop, L₁.Definable Q ∧
    ∀ x v, (∀ i, v i ∈ K.Domain x) → (Q (h.world x :> h.elem x ∘ v) ↔ P x v)

variable {h : K.DefinableNaming L₁ M} {P P₁ : K.World → (Fin n → K.Carrier) → Prop}

namespace IsDefinable

lemma and (hP : h.IsDefinable P) (hP₁ : h.IsDefinable P₁) :
    h.IsDefinable fun x v ↦ P x v ∧ P₁ x v := by
  obtain ⟨Q, hQ, hQ'⟩ := hP
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := hP₁
  exact ⟨_, hQ.and hQ₁, fun x v hv ↦ and_congr (hQ' x v hv) (hQ₁' x v hv)⟩

lemma or (hP : h.IsDefinable P) (hP₁ : h.IsDefinable P₁) :
    h.IsDefinable fun x v ↦ P x v ∨ P₁ x v := by
  obtain ⟨Q, hQ, hQ'⟩ := hP
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := hP₁
  exact ⟨_, hQ.or hQ₁, fun x v hv ↦ or_congr (hQ' x v hv) (hQ₁' x v hv)⟩

lemma imp (hP : h.IsDefinable P) (hP₁ : h.IsDefinable P₁) :
    h.IsDefinable fun x v ↦ P x v → P₁ x v := by
  obtain ⟨Q, hQ, hQ'⟩ := hP
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := hP₁
  exact ⟨_, hQ.imp hQ₁, fun x v hv ↦ imp_congr (hQ' x v hv) (hQ₁' x v hv)⟩

lemma exs {P : K.World → (Fin (n + 1) → K.Carrier) → Prop} (hP : h.IsDefinable P) :
    h.IsDefinable fun x v ↦ ∃ a ∈ K.Domain x, P x (a :> v) := by
  obtain ⟨Q, hQ, hQ'⟩ := hP
  obtain ⟨D, hD, hD'⟩ := h.definable_domain
  use fun w ↦ ∃ c, D c (w 0) ∧ Q (w 0 :> c :> (w ·.succ))
  and_intros
  · apply Language.Definable.exs
    apply (hD.retraction ![0, 1]).and
    apply (hQ.retraction (1 :> 0 :> (·.succ.succ))).of_iff
    intro w
    apply iff_of_eq
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  · intro x v hv
    have h₁ : ∀ a ∈ K.Domain x, Q (h.world x :> h.elem x a :> h.elem x ∘ v) ↔ P x (a :> v) := by
      intro a ha
      rw [← hQ' x (a :> v) (Fin.cases ha hv), Matrix.comp_vecCons'']
    constructor
    · rintro ⟨c, hc, h'⟩
      obtain ⟨a, ha, rfl⟩ := (hD' x c).mp hc
      exact ⟨a, ha, (h₁ a ha).mp h'⟩
    · rintro ⟨a, ha, h'⟩
      exact ⟨h.elem x a, (hD' x _).mpr ⟨a, ha, rfl⟩, (h₁ a ha).mpr h'⟩

lemma not (hP : h.IsDefinable P) : h.IsDefinable fun x v ↦ ¬P x v := by
  obtain ⟨Q, hQ, hQ'⟩ := hP
  exact ⟨_, hQ.not, fun x v hv ↦ not_congr (hQ' x v hv)⟩

lemma all {P : K.World → (Fin (n + 1) → K.Carrier) → Prop} (hP : h.IsDefinable P) :
    h.IsDefinable fun x v ↦ ∀ a ∈ K.Domain x, P x (a :> v) := by
  simpa using hP.not.exs.not

/-- What holds at every later world is definable if it is definable at a world. -/
lemma forall_rel [L₁.Eq] [Tarski.Structure.Eq L₁ M] (hP : h.IsDefinable P) :
    h.IsDefinable fun x v ↦ ∀ y, x ≼ y → P y v := by
  obtain ⟨Q, hQ, hQ'⟩ := hP
  obtain ⟨O, hO, hO'⟩ := h.definable_order
  obtain ⟨T, hT, hT'⟩ := h.definable_transition
  have hW := h.definable_world
  use fun w ↦ ∀ b, b ∈ Set.range h.world → O (w 0) b →
    ∃ c : Fin n → M, (∀ i, T (c i) (w 0) b (w i.succ)) ∧ Q (b :> c)
  and_intros
  · apply Language.Definable.all
    apply (hW.retraction ![0]).imp
    apply (hO.retraction ![1, 0]).imp
    apply Language.Definable.exsVec_graph
      (T := fun i w ↦ T (w 0) (w 2) (w 1) (w i.succ.succ.succ)) (F := fun w c ↦ Q (w 0 :> c))
    · exact fun i ↦ hT.retraction ![0, 2, 1, i.succ.succ.succ]
    · apply (hQ.retraction (Fin.castAdd n 0 :> Fin.natAdd (n + 2))).of_iff
      intro w
      apply iff_of_eq
      congr 1
      funext j
      cases j using Fin.cases <;> simp
  · intro x v hv
    have h₁ : ∀ y, x ≼ y → ((∃ c : Fin n → M,
        (∀ i, T (c i) (h.world x) (h.world y) (h.elem x (v i))) ∧ Q (h.world y :> c)) ↔ P y v) := by
      intro y hy
      rw [← hQ' y v fun i ↦ K.domain_monotone hy (hv i)]
      constructor
      · rintro ⟨c, hc, h'⟩
        obtain rfl : c = h.elem y ∘ v := funext fun i ↦ (hT' x y hy _ (hv i) _).mp (hc i)
        exact h'
      · exact fun h' ↦ ⟨_, fun i ↦ (hT' x y hy _ (hv i) _).mpr rfl, h'⟩
    constructor
    · intro h' y hy
      exact (h₁ y hy).mp <| h' _ ⟨y, rfl⟩ <| (hO' x y).mpr hy
    · rintro h' _ ⟨y, rfl⟩ hy
      have hy := (hO' x y).mp hy
      exact (h₁ y hy).mpr <| h' y hy

end IsDefinable

section

variable [L₁.Eq] [Tarski.Structure.Eq L₁ M] (h : K.DefinableNaming L₁ M) {fv : ξ → K.Carrier}
  (hfv : ∀ x i, fv i ∈ K.Domain x)
  (hfv' : ∀ i, ∃ Q : M → M → Prop, (L₁-relation Q) ∧
    ∀ x c, Q c (h.world x) ↔ c = h.elem x (fv i))
include hfv hfv'

private lemma exists_definable_val (t : Semiterm L ξ n) :
    ∃ Q : (Fin (n + 2) → M) → Prop, L₁.Definable Q ∧
      ∀ x bv, (∀ i, bv i ∈ K.Domain x) →
        ∀ c, Q (c :> h.world x :> h.elem x ∘ bv) ↔ c = h.elem x (K.val x bv fv t) := by
  induction t with
  | bvar i => exact ⟨fun w ↦ w 0 = w i.succ.succ, by definability, by simp⟩
  | fvar i =>
    obtain ⟨Q, hQ, hQ'⟩ := hfv' i
    exact ⟨fun w ↦ Q (w 0) (w 1), hQ.retraction ![0, 1], fun x bv _ c ↦ hQ' x c⟩
  | @func k f u ih =>
    choose T hT hT' using ih
    obtain ⟨F, hF, hF'⟩ := h.definable_func f
    use fun w ↦ ∃ c : Fin k → M, (∀ i, T i (c i :> (w ·.succ))) ∧ F (w 0 :> w 1 :> c)
    and_intros
    · apply Language.Definable.exsVec_graph (T := fun i w ↦ T i (w 0 :> (w ·.succ.succ)))
        (F := fun w c ↦ F (w 0 :> w 1 :> c))
      · intro i
        apply ((hT i).retraction (0 :> (·.succ.succ))).of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext j
        cases j using Fin.cases <;> simp
      · apply (hF.retraction (Fin.castAdd k 0 :> Fin.castAdd k 1 :> Fin.natAdd (n + 2))).of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext j
        cases j using Fin.cases with
        | zero => simp
        | succ j => cases j using Fin.cases <;> simp
    · intro x bv hbv a
      have h₁ : ∀ i, K.val x bv fv (u i) ∈ K.Domain x := fun i ↦ val_mem hbv (hfv x) _
      constructor
      · rintro ⟨c, hc, h'⟩
        obtain rfl : c = h.elem x ∘ fun i ↦ K.val x bv fv (u i) :=
          funext fun i ↦ (hT' i x bv hbv _).mp (hc i)
        exact (hF' x _ h₁ a).mp h'
      · exact fun h' ↦ ⟨h.elem x ∘ fun i ↦ K.val x bv fv (u i),
          fun i ↦ (hT' i x bv hbv _).mpr rfl, (hF' x _ h₁ a).mpr h'⟩

private lemma isDefinable_forces_aux (φ : Semiformulaᵢ L ξ n) :
    h.IsDefinable fun x bv ↦ x ⊩[bv|fv] φ := by
  induction φ using Semiformulaᵢ.rec' with
  | @hRel n k R t =>
    choose T hT hT' using fun i ↦ h.exists_definable_val hfv hfv' (t i)
    obtain ⟨Q, hQ, hQ'⟩ := h.definable_rel R
    use fun w ↦ ∃ c : Fin k → M, (∀ i, T i (c i :> w)) ∧ Q (w 0 :> c)
    and_intros
    · apply Language.Definable.exsVec_graph (F := fun w c ↦ Q (w 0 :> c)) hT
      apply (hQ.retraction (Fin.castAdd k 0 :> Fin.natAdd (n + 1))).of_iff
      intro w
      apply iff_of_eq
      congr 1
      funext j
      cases j using Fin.cases <;> simp
    · intro x bv hbv
      have h₁ : ∀ i, K.val x bv fv (t i) ∈ K.Domain x := fun i ↦ val_mem hbv (hfv x) _
      apply Iff.trans _ (hQ' x _ h₁)
      constructor
      · rintro ⟨c, hc, h'⟩
        obtain rfl : c = h.elem x ∘ fun i ↦ K.val x bv fv (t i) :=
          funext fun i ↦ (hT' i x bv hbv _).mp (hc i)
        exact h'
      · exact fun h' ↦ ⟨_, fun i ↦ (hT' i x bv hbv _).mpr rfl, h'⟩
  | hFalsum => exact ⟨fun _ ↦ False, by simp, by simp⟩
  | hAnd φ ψ ihφ ihψ => exact ihφ.and ihψ
  | hOr φ ψ ihφ ihψ => exact ihφ.or ihψ
  | hImp φ ψ ihφ ihψ => exact (ihφ.imp ihψ).forall_rel
  | hAll φ ih => exact ih.all.forall_rel
  | hExs φ ih => exact ih.exs

end

variable [L₁.Eq] [Tarski.Structure.Eq L₁ M] (h : K.DefinableNaming L₁ M)

/-- In a structure in which `K` is definable, forcing of a formula is definable.

- [Tro73] -/
theorem isDefinable_forces (φ : Semisentenceᵢ L n) :
    h.IsDefinable fun x bv ↦ x ⊩[bv|Empty.elim] φ :=
  h.isDefinable_forces_aux (fun _ i ↦ i.elim) (fun i ↦ i.elim) φ

/-- In a structure in which `K` is definable, forcing of a formula with parameters from the domain
of a least world is definable. -/
theorem isDefinable_forces_of_forall_rel {x : K.World} (hx : ∀ y, x ≼ y) {fv : ξ → K.Carrier}
    (hfv : ∀ i, fv i ∈ K.Domain x) (φ : Semiformulaᵢ L ξ n) :
    h.IsDefinable fun y bv ↦ y ⊩[bv|fv] φ := by
  apply h.isDefinable_forces_aux (fun y i ↦ K.domain_monotone (hx y) (hfv i))
  intro i
  obtain ⟨T, hT, hT'⟩ := h.definable_transition
  use fun c b ↦ T c (h.world x) b (h.elem x (fv i))
  constructor
  · exact Language.DefinableRel₄.comp (.projection 0) (.const _) (.projection 1) (.const _)
  · exact fun y c ↦ hT' x y (hx y) _ (hfv i) c

section

open Tarski.Structure

attribute [local instance] domainStructure

/-- If `K` is definable in `M`, then so is the structure of every world of `K`, up to equality. -/
lemma exists_definableNaming_quotEq (x : K.World) [(K.Domain x)↓[L] ⊧* 𝗘𝗤 L] :
    ∃ κ : Eq.QuotEq L (K.Domain x) → M, FirstOrder.DefinableNaming L₁ L κ ∧
      ∀ a : K.Domain x, κ (Quotient.mk _ a) = h.elem x a := by
  have h₁ (a b : K.Domain x) :
      Eq.eqv L a b ↔ h.elem x a = h.elem x b := by
    rw [h.elem_eq_iff a.property b.property]
    simp [Eq.eqv, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq,
      Matrix.comp_vecCons' (Subtype.val : K.Domain x → K.Carrier), Matrix.constant_eq_singleton]
  let κ : Eq.QuotEq L (K.Domain x) → M :=
    Quotient.lift (fun a : K.Domain x ↦ h.elem x a) fun a b h ↦ (h₁ a b).mp h
  have hκ {k : ℕ} (u : Fin k → Eq.QuotEq L (K.Domain x)) : ∃ v : Fin k → K.Domain x,
      u = (fun i ↦ Quotient.mk _ (v i)) ∧ κ ∘ u = h.elem x ∘ fun i ↦ (v i : K.Carrier) := by
    choose v hv using fun i ↦ Quotient.exists_rep (u i)
    exact ⟨v, funext fun i ↦ (hv i).symm, funext fun i ↦ congrArg κ (hv i).symm⟩
  have h₂ : FirstOrder.DefinableNaming L₁ L κ := by
    constructor
    · intro a b
      induction a using Quotient.ind
      induction b using Quotient.ind
      exact fun h ↦ Quotient.sound <| (h₁ _ _).mpr h
    · obtain ⟨Q, hQ, hQ'⟩ := h.definable_domain
      apply (Language.DefinableRel.comp (P := Q) (.projection 0) (.const (h.world x))).of_iff
      intro v
      apply Iff.trans _ (hQ' x _).symm
      constructor
      · rintro ⟨a, ha⟩
        induction a using Quotient.ind with | _ a
        exact ⟨a, a.property, ha⟩
      · rintro ⟨a, ha, h'⟩
        exact ⟨Quotient.mk _ ⟨a, ha⟩, h'⟩
    · intro k f
      obtain ⟨Q, hQ, hQ'⟩ := h.definable_func f
      use fun w ↦ Q (w 0 :> h.world x :> (w ·.succ))
      constructor
      · apply (hQ.substitution
          (f := (fun w ↦ w 0) :> (fun _ ↦ h.world x) :> fun i w ↦ w i.succ) <|
            Fin.cases (.projection 0) <| Fin.cases (.const _) fun i ↦ .projection i.succ).of_iff
        intro w
        exact iff_of_eq <| congrArg Q <| funext <| Fin.cases rfl <| Fin.cases rfl fun _ ↦ rfl
      · intro c u
        obtain ⟨v, rfl, hv⟩ := hκ u
        rw [hv, Eq.QuotEq.funk_mk]
        exact hQ' x _ (fun i ↦ (v i).property) c
    · intro k R
      obtain ⟨Q, hQ, hQ'⟩ := h.definable_rel R
      use fun w ↦ Q (h.world x :> w)
      constructor
      · apply (hQ.substitution (f := (fun _ ↦ h.world x) :> fun i w ↦ w i) <|
          Fin.cases (.const _) fun i ↦ .projection i).of_iff
        intro w
        exact iff_of_eq <| congrArg Q <| funext <| Fin.cases rfl fun _ ↦ rfl
      · intro u
        obtain ⟨v, rfl, hv⟩ := hκ u
        rw [hv, hQ' x _ fun i ↦ (v i).property]
        exact (Eq.QuotEq.rel_mk R v).symm
  exact ⟨κ, h₂, fun _ ↦ rfl⟩

end

end DefinableNaming

end FFL.FirstOrder.Kripke.Structure
