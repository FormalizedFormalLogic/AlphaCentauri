module

public import Foundation.FirstOrder.LK.Interpretation
public import Foundation.FirstOrder.Tarski.Definability

/-!
# Structures definable in a structure

A structure `N` is definable in a structure `M` if its elements are named by elements of `M` so
that its domain, functions and relations are definable in `M` with parameters. What is definable in
`N` is then definable in `M`.

- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder

variable {L₁ L₂ L₃ : Language} {M N O : Type*} [Tarski.Structure L₁ M] [Tarski.Structure L₂ N]
  [Tarski.Structure L₃ O] {k m : ℕ}

/-- A relation between tuples given by definable graphs is definable. -/
lemma Language.Definable.exsVec_graph {T : Fin m → (Fin (k + 1) → M) → Prop}
    {F : (Fin k → M) → (Fin m → M) → Prop} (hT : ∀ i, L₁.Definable (T i))
    (hF : L₁.Definable fun w : Fin (k + m) → M ↦
      F (fun i ↦ w (i.castAdd m)) fun j ↦ w (j.natAdd k)) :
    L₁.Definable fun v ↦ ∃ a : Fin m → M, (∀ i, T i (a i :> v)) ∧ F v a := by
  apply exsVec (P := fun v a ↦ (∀ i, T i (a i :> v)) ∧ F v a)
  apply and _ hF
  apply fintype_all
  intro i
  apply ((hT i).retraction (i.natAdd k :> fun j ↦ j.castAdd m)).of_iff
  intro w
  apply iff_of_eq
  congr 1
  funext j
  cases j using Fin.cases <;> simp

/-- The `L₂`-structure `N` is definable with parameters in the `L₁`-structure `M`, where `ι a` is
the name of the element `a` of `N`.

- [Tro73] -/
structure DefinableNaming (L₁ L₂ : Language) {M N : Type*} [Tarski.Structure L₁ M]
    [Tarski.Structure L₂ N] (ι : N → M) : Prop where
  injective : Function.Injective ι
  range : L₁-predicate[M] (· ∈ Set.range ι)
  func {k : ℕ} (f : L₂.Func k) : ∃ Q : (Fin (k + 1) → M) → Prop, L₁.Definable Q ∧
    ∀ c v, Q (c :> ι ∘ v) ↔ c = ι (Tarski.Structure.func f v)
  rel {k : ℕ} (R : L₂.Rel k) : ∃ Q : (Fin k → M) → Prop, L₁.Definable Q ∧
    ∀ v, Q (ι ∘ v) ↔ Tarski.Structure.rel R v

namespace DefinableNaming

variable [L₁.Eq] [Tarski.Structure.Eq L₁ M] {ι : N → M} (hι : DefinableNaming L₁ L₂ ι)
include hι

private lemma exists_definable_val (t : Semiterm L₂ N k) :
    ∃ Q : (Fin (k + 1) → M) → Prop, L₁.Definable Q ∧
      ∀ c v, Q (c :> ι ∘ v) ↔ c = ι (t.val v id) := by
  induction t with
  | bvar i => exact ⟨fun w ↦ w 0 = w i.succ, by definability, by simp⟩
  | fvar b => exact ⟨fun w ↦ w 0 = ι b, by definability, by simp⟩
  | @func m f u ih =>
    choose T hT hT' using ih
    obtain ⟨F, hF, hF'⟩ := hι.func f
    use fun w ↦ ∃ c : Fin m → M, (∀ i, T i (c i :> (w ·.succ))) ∧ F (w 0 :> c)
    and_intros
    · apply Language.Definable.exsVec_graph (T := fun i w ↦ T i (w 0 :> (w ·.succ.succ)))
        (F := fun w c ↦ F (w 0 :> c))
      · intro i
        apply ((hT i).retraction (0 :> (·.succ.succ))).of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext j
        cases j using Fin.cases <;> simp
      · apply (hF.retraction (Fin.castAdd m 0 :> Fin.natAdd (k + 1))).of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext j
        cases j using Fin.cases <;> simp
    · intro a v
      constructor
      · rintro ⟨c, hc, h⟩
        obtain rfl : c = ι ∘ fun i ↦ (u i).val v id := funext fun i ↦ (hT' i _ v).mp (hc i)
        exact (hF' a _).mp h
      · intro h
        use ι ∘ fun i ↦ (u i).val v id
        exact ⟨fun i ↦ (hT' i _ v).mpr rfl, (hF' _ _).mpr h⟩

/-- What is definable in `N` is definable in `M` on the names. -/
theorem exists_definable_iff {P : (Fin k → N) → Prop} (hP : L₂.Definable P) :
    ∃ Q : (Fin k → M) → Prop, L₁.Definable Q ∧ ∀ v, Q (ι ∘ v) ↔ P v := by
  obtain ⟨φ, hφ⟩ := hP
  suffices ∃ Q : (Fin k → M) → Prop, L₁.Definable Q ∧ ∀ v, Q (ι ∘ v) ↔ φ.Eval v id by
    simpa [hφ.iff] using this
  have hr := hι.range
  have hrel {n m : ℕ} (R : L₂.Rel m) (t : Fin m → Semiterm L₂ N n) :
      ∃ Q : (Fin n → M) → Prop, L₁.Definable Q ∧
        ∀ v, Q (ι ∘ v) ↔ (Semiformula.rel R t).Eval v id := by
    choose T hT hT' using fun i ↦ hι.exists_definable_val (t i)
    obtain ⟨Q, hQ, hQ'⟩ := hι.rel R
    use fun w ↦ ∃ c : Fin m → M, (∀ i, T i (c i :> w)) ∧ Q c
    and_intros
    · exact Language.Definable.exsVec_graph (F := fun _ c ↦ Q c) hT (hQ.retraction _)
    · intro v
      rw [Semiformula.eval_rel]
      constructor
      · rintro ⟨c, hc, h⟩
        obtain rfl : c = ι ∘ fun i ↦ (t i).val v id := funext fun i ↦ (hT' i _ v).mp (hc i)
        exact (hQ' _).mp h
      · intro h
        use ι ∘ fun i ↦ (t i).val v id
        exact ⟨fun i ↦ (hT' i _ v).mpr rfl, (hQ' _).mpr h⟩
  clear hφ P
  induction φ using Semiformula.rec' with
  | hverum => exact ⟨fun _ ↦ True, by simp, by simp⟩
  | hfalsum => exact ⟨fun _ ↦ False, by simp, by simp⟩
  | hrel R t => exact hrel R t
  | hnrel R t =>
    obtain ⟨Q, hQ, hQ'⟩ := hrel R t
    exact ⟨fun v ↦ ¬Q v, hQ.not, fun v ↦ by simp [hQ', Semiformula.eval_rel, Semiformula.eval_nrel]⟩
  | hand φ ψ ihφ ihψ =>
    obtain ⟨Q, hQ, hQ'⟩ := ihφ
    obtain ⟨Q₁, hQ₁, hQ₁'⟩ := ihψ
    exact ⟨_, hQ.and hQ₁, fun v ↦ by simp [hQ', hQ₁']⟩
  | hor φ ψ ihφ ihψ =>
    obtain ⟨Q, hQ, hQ'⟩ := ihφ
    obtain ⟨Q₁, hQ₁, hQ₁'⟩ := ihψ
    exact ⟨_, hQ.or hQ₁, fun v ↦ by simp [hQ', hQ₁']⟩
  | hall φ ih =>
    obtain ⟨Q, hQ, hQ'⟩ := ih
    use fun v ↦ ∀ a, a ∈ Set.range ι → Q (a :> v)
    and_intros
    · apply Language.Definable.all
      apply (hr.retraction ![0]).imp
      exact hQ.of_iff fun w ↦ iff_of_eq <| congrArg Q <| Matrix.cons_head_tail w
    · intro v
      simp [← hQ']
  | hexs φ ih =>
    obtain ⟨Q, hQ, hQ'⟩ := ih
    use fun v ↦ ∃ a, a ∈ Set.range ι ∧ Q (a :> v)
    and_intros
    · apply Language.Definable.exs
      apply (hr.retraction ![0]).and
      exact hQ.of_iff fun w ↦ iff_of_eq <| congrArg Q <| Matrix.cons_head_tail w
    · intro v
      simp [← hQ']

/-- The names of what is definable in `N` form a definable relation in `M`. -/
lemma definable_image {P : (Fin k → N) → Prop} (hP : L₂.Definable P) :
    L₁.Definable fun w ↦ ∃ v, ι ∘ v = w ∧ P v := by
  obtain ⟨Q, hQ, hQ'⟩ := hι.exists_definable_iff hP
  have hr := hι.range
  have h₁ : L₁.Definable fun w : Fin k → M ↦ ∀ i, w i ∈ Set.range ι :=
    Language.Definable.fintype_all fun i ↦ hr.retraction ![i]
  apply (h₁.and hQ).of_iff
  intro w
  constructor
  · rintro ⟨v, rfl, h⟩
    exact ⟨fun i ↦ Set.mem_range_self _, (hQ' v).mpr h⟩
  · rintro ⟨hw, h⟩
    choose v hv using hw
    obtain rfl : ι ∘ v = w := funext hv
    exact ⟨v, rfl, (hQ' v).mp h⟩

omit [L₁.Eq] [Tarski.Structure.Eq L₁ M] in
@[simp]
lemma image_iff {P : (Fin k → N) → Prop} {v : Fin k → N} :
    (∃ u, ι ∘ u = ι ∘ v ∧ P u) ↔ P v := by
  simp [hι.injective.comp_left.eq_iff]

omit [L₁.Eq] [Tarski.Structure.Eq L₁ M] in
@[simp]
lemma image_cons_iff {P : (Fin (k + 1) → N) → Prop} {c : M} {v : Fin k → N} :
    (∃ u, ι ∘ u = c :> ι ∘ v ∧ P u) ↔ ∃ b, ι b = c ∧ P (b :> v) := by
  constructor
  · rintro ⟨u, hu, h⟩
    use u 0, congrFun hu 0
    have h₁ : (u ·.succ) = v := hι.injective.comp_left <| funext fun i ↦ congrFun hu i.succ
    rw [← h₁]
    exact Matrix.cons_head_tail u ▸ h
  · rintro ⟨b, rfl, h⟩
    exact ⟨b :> v, by simp, h⟩

/-- The graph of a function definable in `N` is definable in `M` on the names. -/
lemma exists_definable_graph [L₂.Eq] [Tarski.Structure.Eq L₂ N] {g : (Fin k → N) → N}
    (hg : L₂.DefinableFunction g) : ∃ Q : (Fin (k + 1) → M) → Prop, L₁.Definable Q ∧
      ∀ c v, Q (c :> ι ∘ v) ↔ c = ι (g v) := by
  use fun w ↦ ∃ v, ι ∘ v = w ∧ v 0 = g (v ·.succ), hι.definable_image hg
  intro c v
  rw [hι.image_cons_iff]
  simp [eq_comm]

/-- Definability of structures is transitive. -/
theorem comp [L₂.Eq] [Tarski.Structure.Eq L₂ N] {κ : O → N} (hκ : DefinableNaming L₂ L₃ κ) :
    DefinableNaming L₁ L₃ (ι ∘ κ) where
  injective := hι.injective.comp hκ.injective
  range := by
    apply (hι.definable_image hκ.range).of_iff
    intro w
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨![κ a], funext fun i ↦ by simp [← ha], Set.mem_range_self a⟩
    · rintro ⟨v, rfl, a, ha⟩
      exact ⟨a, congrArg ι ha⟩
  func f := by
    obtain ⟨Q, hQ, hQ'⟩ := hκ.func f
    use fun w ↦ ∃ v, ι ∘ v = w ∧ Q v, hι.definable_image hQ
    intro c v
    rw [Function.comp_assoc, hι.image_cons_iff]
    simp [hQ', eq_comm]
  rel R := by
    obtain ⟨Q, hQ, hQ'⟩ := hκ.rel R
    use fun w ↦ ∃ v, ι ∘ v = w ∧ Q v, hι.definable_image hQ
    intro v
    rw [Function.comp_assoc, hι.image_iff]
    exact hQ' v

omit hι in
variable (L₁ M) in
/-- Every structure is definable in itself. -/
lemma refl : DefinableNaming L₁ L₁ (id : M → M) where
  injective := Function.injective_id
  range := by simp
  func f := ⟨fun w ↦ w 0 = Tarski.Structure.func f (w ·.succ),
    ⟨“#0 = !!(.func f (#·.succ))”, fun w ↦ by simp [Semiterm.val_func, Function.comp_def]⟩,
    fun a v ↦ by simp [Function.comp_def]⟩
  rel R := ⟨fun w ↦ Tarski.Structure.rel R w,
    ⟨.rel R (#·), fun w ↦ by simp [Semiformula.eval_rel, Function.comp_def]⟩, fun _ ↦ Iff.rfl⟩

omit hι in
/-- The structure given by a translation in `M` is definable in `M`. -/
lemma model {T : Theory L₁} [𝗘𝗤 L₁ ⪯ T] [L₂.Eq] [Nonempty M] [M↓[L₁] ⊧* T]
    (π : DirectTranslation T L₂) :
    DefinableNaming L₁ L₂ (DirectTranslation.Model.val : π.Model M → M) := by
  have h₁ {k : ℕ} (o : Semiformula.Operator L₁ k) :
      L₁.Definable fun v : Fin k → M ↦ o.val v :=
    Defined.to_definable (φ := o.sentence) ⟨fun _ ↦ Iff.rfl⟩
  constructor
  · exact fun _ _ h ↦ DirectTranslation.Model.val_inj_iff.mp h
  · apply (h₁ π.domain).of_iff
    intro v
    rw [show v = ![v 0] from funext fun i ↦ by simp]
    constructor
    · rintro ⟨a, ha⟩
      exact (show a.val = v 0 from ha) ▸ a.dom
    · exact fun h ↦ ⟨⟨v 0, h⟩, rfl⟩
  · intro k f
    use fun v ↦ π.domain.val ![v 0] ∧ (π.func f).val v
    exact ⟨((h₁ π.domain).retraction ![0]).and (h₁ (π.func f)) |>.of_iff fun v ↦ by
        simp [Matrix.constant_eq_singleton],
      fun _ _ ↦ DirectTranslation.Model.func_iff'.symm⟩
  · exact fun R ↦ ⟨(π.rel R).val, h₁ _, fun _ ↦ Iff.rfl⟩

end DefinableNaming

end FFL.FirstOrder
