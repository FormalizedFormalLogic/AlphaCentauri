module

public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic

/-!
# Coded derivations of bounded complexity

Derivability on codes in the Tait calculus by derivations in which every formula has complexity at
most `n`, where the complexity is the nesting of connectives and quantifiers. Such a derivation is
given by a finite set of coded derivations that contains the premises of its elements.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Presentation 𝚺 1]

variable {C C' d m n p s : V}

/-! ### The rules -/

/-- The sequent `s` follows by one rule of the Tait calculus, with the axioms of `T`, from sequents
satisfying `D`. -/
inductive Step (T : Theory L) [T.Presentation 𝚺 1] (D : V → Prop) (s : V) : Prop
  | axL (p : V) : p ∈ s → neg L p ∈ s → Step T D s
  | verum : ^⊤ ∈ s → Step T D s
  | and (p q : V) : p ^⋏ q ∈ s → D (insert p s) → D (insert q s) → Step T D s
  | or (p q : V) : p ^⋎ q ∈ s → D (insert p (insert q s)) → Step T D s
  | all (p : V) : ^∀ p ∈ s → D (insert (free L p) (setShift L s)) → Step T D s
  | exs (p t : V) : ^∃ p ∈ s → IsTerm L t → D (insert (substs1 L t p) s) → Step T D s
  | weakening (s' : V) : s' ⊆ s → D s' → Step T D s
  | shift (s' : V) : s = setShift L s' → D s' → Step T D s
  | cut (p : V) : D (insert p s) → D (insert (neg L p) s) → Step T D s
  | axm (p : V) : p ∈ s → L.IsSentence p → p ∈ T.axiomClass → Step T D s

namespace Step

lemma mono {D D' : V → Prop} (hD : ∀ s, D s → D' s) (h : Step T D s) : Step T D' s := by
  cases h with
  | axL p h h' => exact .axL p h h'
  | verum h => exact .verum h
  | and p q h h₁ h₂ => exact .and p q h (hD _ h₁) (hD _ h₂)
  | or p q h h₁ => exact .or p q h (hD _ h₁)
  | all p h h₁ => exact .all p h (hD _ h₁)
  | exs p t h ht h₁ => exact .exs p t h ht (hD _ h₁)
  | weakening s' h h₁ => exact .weakening s' h (hD _ h₁)
  | shift s' h h₁ => exact .shift s' h (hD _ h₁)
  | cut p h₁ h₂ => exact .cut p (hD _ h₁) (hD _ h₂)
  | axm p h hσ hp => exact .axm p h hσ hp

/-- The premises of a rule in a directed union are in one member of it. -/
lemma exists_of_directed {ι : Type*} [Nonempty ι] {D : ι → V → Prop} (hD : Directed (· ≤ ·) D)
    (h : Step T (fun s ↦ ∃ i, D i s) s) : ∃ i, Step T (D i) s := by
  have h₂ {s₁ s₂ : V} : (∃ i, D i s₁) → (∃ i, D i s₂) → ∃ i, D i s₁ ∧ D i s₂ := by
    rintro ⟨i, h₁⟩ ⟨j, h₂⟩
    obtain ⟨k, hi, hj⟩ := hD i j
    exact ⟨k, hi _ h₁, hj _ h₂⟩
  have i₀ := Classical.arbitrary ι
  cases h with
  | axL p h h' => exact ⟨i₀, .axL p h h'⟩
  | verum h => exact ⟨i₀, .verum h⟩
  | and p q h h₁ h₂' =>
    obtain ⟨i, h₁, h₂⟩ := h₂ h₁ h₂'
    exact ⟨i, .and p q h h₁ h₂⟩
  | or p q h h₁ => exact h₁.imp fun _ ↦ .or p q h
  | all p h h₁ => exact h₁.imp fun _ ↦ .all p h
  | exs p t h ht h₁ => exact h₁.imp fun _ ↦ .exs p t h ht
  | weakening s' h h₁ => exact h₁.imp fun _ ↦ .weakening s' h
  | shift s' h h₁ => exact h₁.imp fun _ ↦ .shift s' h
  | cut p h₁ h₂' =>
    obtain ⟨i, h₁, h₂⟩ := h₂ h₁ h₂'
    exact ⟨i, .cut p h₁ h₂⟩
  | axm p h hσ hp => exact ⟨i₀, .axm p h hσ hp⟩

end Step

private lemma step_of_phi {C : Set V} (h : Derivation.Phi T C d) :
    Step T (fun s ↦ ∃ d ∈ C, fstIdx d = s) (fstIdx d) := by
  obtain ⟨-, ⟨s, p, rfl, h, h'⟩ | ⟨s, rfl, h⟩ | ⟨s, p, q, d₁, d₂, rfl, h, h₁, h₂⟩ |
    ⟨s, p, q, d, rfl, h, h₁⟩ | ⟨s, p, d, rfl, h, h₁⟩ | ⟨s, p, t, d, rfl, h, ht, h₁⟩ |
    ⟨s, d, rfl, h, h₁⟩ | ⟨s, d, rfl, h, h₁⟩ | ⟨s, p, d₁, d₂, rfl, h₁, h₂⟩ |
    ⟨s, p, w, rfl, h, hσ, hw⟩⟩ := h
  · exact .axL p (by simpa using h) (by simpa using h')
  · exact .verum (by simpa using h)
  · exact .and p q (by simpa using h) ⟨d₁, by simpa using h₁.symm⟩ ⟨d₂, by simpa using h₂.symm⟩
  · exact .or p q (by simpa using h) ⟨d, by simpa using h₁.symm⟩
  · exact .all p (by simpa using h) ⟨d, by simpa using h₁.symm⟩
  · exact .exs p t (by simpa using h) ht ⟨d, by simpa using h₁.symm⟩
  · exact .weakening (fstIdx d) (by simpa using h) ⟨d, h₁, rfl⟩
  · exact .shift (fstIdx d) (by simpa using h) ⟨d, h₁, rfl⟩
  · exact .cut p ⟨d₁, by simpa using h₁.symm⟩ ⟨d₂, by simpa using h₂.symm⟩
  · exact .axm p (by simpa using h) hσ (Theory.mem_axiomClass_iff.mpr ⟨w, hw⟩)

private lemma exists_phi_of_step {C : Set V} (hs : IsFormulaSet L s)
    (h : Step T (fun s ↦ ∃ d ∈ C, fstIdx d = s) s) : ∃ d, fstIdx d = s ∧ Derivation.Phi T C d := by
  cases h with
  | axL p h h' =>
    use axL s p, by simp, by simpa
    disj 1
    exact ⟨s, p, rfl, h, h'⟩
  | verum h =>
    use verumIntro s, by simp, by simpa
    disj 2
    exact ⟨s, rfl, h⟩
  | and p q h h₁ h₂ =>
    obtain ⟨d₁, h₁⟩ := h₁
    obtain ⟨d₂, h₂⟩ := h₂
    use andIntro s p q d₁ d₂, by simp, by simpa
    disj 3
    exact ⟨s, p, q, d₁, d₂, rfl, h, h₁.symm, h₂.symm⟩
  | or p q h h₁ =>
    obtain ⟨d, h₁⟩ := h₁
    use orIntro s p q d, by simp, by simpa
    disj 4
    exact ⟨s, p, q, d, rfl, h, h₁.symm⟩
  | all p h h₁ =>
    obtain ⟨d, h₁⟩ := h₁
    use allIntro s p d, by simp, by simpa
    disj 5
    exact ⟨s, p, d, rfl, h, h₁.symm⟩
  | exs p t h ht h₁ =>
    obtain ⟨d, h₁⟩ := h₁
    use exsIntro s p t d, by simp, by simpa
    disj 6
    exact ⟨s, p, t, d, rfl, h, ht, h₁.symm⟩
  | weakening s' h h₁ =>
    obtain ⟨d, hd, rfl⟩ := h₁
    use wkRule s d, by simp, by simpa
    disj 7
    exact ⟨s, d, rfl, h, hd⟩
  | shift s' h h₁ =>
    obtain ⟨d, hd, rfl⟩ := h₁
    use shiftRule s d, by simp, by simpa
    disj 8
    exact ⟨s, d, rfl, h, hd⟩
  | cut p h₁ h₂ =>
    obtain ⟨d₁, h₁⟩ := h₁
    obtain ⟨d₂, h₂⟩ := h₂
    use cutRule s p d₁ d₂, by simp, by simpa
    disj 9
    exact ⟨s, p, d₁, d₂, rfl, h₁.symm, h₂.symm⟩
  | axm p h hσ hp =>
    obtain ⟨w, hw⟩ := Theory.mem_axiomClass_iff.mp hp
    use axm s p w, by simp, by simpa
    disj 10
    exact ⟨s, p, w, rfl, h, hσ, hw⟩

/-! ### Derivability of bounded complexity -/

section

variable (T)

/-- `C` is a finite set of coded derivations from `T` that contains the premises of its elements,
and the formulas in the sequents derived by its elements have complexity at most `n`. -/
def IsDerivationSet (n C : V) : Prop :=
  ∀ d ∈ C, Derivation.Phi T {x | x ∈ C} d ∧ ∀ p ∈ fstIdx d, formulaComplexity L p ≤ n

/-- The sequent `s` has a derivation from `T` in which every formula has complexity at most `n`. -/
def BoundedDerivable (n s : V) : Prop := ∃ C, IsDerivationSet T n C ∧ ∃ d ∈ C, fstIdx d = s

/-- The formula `p` has a derivation from `T` in which every formula has complexity at most `n`. -/
def BoundedProvable (n p : V) : Prop := BoundedDerivable T n {p}

noncomputable def isDerivationSet : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “n C. ∀ d ∈' C, !(Derivation.blueprint T).core.sigma d C ∧
    ∃ s, !fstIdxDef s d ∧ ∀ p ∈' s, ∃ m, !(formulaComplexityGraph L) m p ∧ m ≤ n”

noncomputable def boundedDerivable : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “n s. ∃ C, !(isDerivationSet T) n C ∧ ∃ d ∈' C, !fstIdxDef s d”

noncomputable def boundedProvable : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “n p. ∃ s, !insertDef s p 0 ∧ !(boundedDerivable T) n s”

variable {T}

instance IsDerivationSet.defined :
    𝚺ᴬ₁-Relation[V] IsDerivationSet T via isDerivationSet T := .mk fun v ↦ by
  have h := (Derivation.Phi_definable (V := V) T).df
  simp [isDerivationSet, IsDerivationSet, Bounding.HierarchySymbol.Semiformula.val_sigma, h]

instance BoundedDerivable.defined :
    𝚺ᴬ₁-Relation[V] BoundedDerivable T via boundedDerivable T := .mk fun v ↦ by
  simp [boundedDerivable, BoundedDerivable, IsDerivationSet.defined.df, eq_comm]

instance BoundedDerivable.definable : 𝚺ᴬ₁-Relation[V] BoundedDerivable T :=
  BoundedDerivable.defined.to_definable

/-- instance for definability tactic -/
instance BoundedDerivable.definable' : 𝚺ᴬ_[0 + 1]-Relation[V] BoundedDerivable T :=
  BoundedDerivable.definable

instance BoundedProvable.defined :
    𝚺ᴬ₁-Relation[V] BoundedProvable T via boundedProvable T := .mk fun v ↦ by
  simp [boundedProvable, BoundedProvable, BoundedDerivable.defined.df, singleton_eq_insert,
    emptyset_def]

instance BoundedProvable.definable : 𝚺ᴬ₁-Relation[V] BoundedProvable T :=
  BoundedProvable.defined.to_definable

end

lemma IsDerivationSet.union (hC : IsDerivationSet T n C) (hC' : IsDerivationSet T n C') :
    IsDerivationSet T n (C ∪ C') := by
  intro d hd
  rcases mem_cup_iff.mp hd with h | h
  · exact ⟨(Derivation.construction T).monotone (v := ![]) (fun x hx ↦ mem_cup_iff.mpr (.inl hx))
      (hC d h).1, (hC d h).2⟩
  · exact ⟨(Derivation.construction T).monotone (v := ![]) (fun x hx ↦ mem_cup_iff.mpr (.inr hx))
      (hC' d h).1, (hC' d h).2⟩

/-- A sequent of formulas of complexity at most `n` that follows by a rule from derivable sequents
is derivable. -/
lemma BoundedDerivable.of_step (hs : IsFormulaSet L s) (hsn : ∀ p ∈ s, formulaComplexity L p ≤ n)
    (h : Step T (BoundedDerivable T n) s) : BoundedDerivable T n s := by
  let D (C : {C : V // IsDerivationSet T n C}) (s : V) : Prop := ∃ d ∈ C.val, fstIdx d = s
  have : Nonempty {C : V // IsDerivationSet T n C} := ⟨∅, by simp [IsDerivationSet]⟩
  have hD : Directed (· ≤ ·) D := fun C C' ↦
    ⟨⟨_, C.property.union C'.property⟩, fun _ ⟨d, hd, e⟩ ↦ ⟨d, mem_cup_iff.mpr (.inl hd), e⟩,
      fun _ ⟨d, hd, e⟩ ↦ ⟨d, mem_cup_iff.mpr (.inr hd), e⟩⟩
  obtain ⟨⟨C, hC⟩, h⟩ := Step.exists_of_directed hD <|
    h.mono fun _ ⟨C, hC, h⟩ ↦ ⟨⟨C, hC⟩, h⟩
  obtain ⟨d, rfl, hd⟩ := exists_phi_of_step (C := {x | x ∈ C}) hs h
  have hsub : {y | y ∈ C} ⊆ {y | y ∈ insert d C} := fun y hy ↦ by simp_all
  use insert d C
  and_intros
  · intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact ⟨(Derivation.construction T).monotone (v := ![]) hsub hd, hsn⟩
    · exact ⟨(Derivation.construction T).monotone (v := ![]) hsub (hC x hx).1, (hC x hx).2⟩
  · exact ⟨d, by simp, rfl⟩

/-- Induction on derivations of bounded complexity. -/
lemma BoundedDerivable.induction {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (H : ∀ s, IsFormulaSet L s → (∀ p ∈ s, formulaComplexity L p ≤ n) →
      Step T (fun s ↦ BoundedDerivable T n s ∧ P s) s → P s)
    (h : BoundedDerivable T n s) : P s := by
  obtain ⟨C, hC, d, hd, rfl⟩ := h
  induction d using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind d ih =>
    have h := Fixpoint.Construction.StrongFinite.strong_finite
      (c := Derivation.construction (V := V) T) (v := ![]) (hC d hd).1
    apply H _ h.1 (hC d hd).2
    apply (step_of_phi h).mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨C, hC, x, hx.1, rfl⟩, ih x hx.2 hx.1⟩

lemma BoundedDerivable.isFormulaSet (h : BoundedDerivable T n s) : IsFormulaSet L s := by
  obtain ⟨C, hC, d, hd, rfl⟩ := h
  exact (hC d hd).1.1

lemma BoundedDerivable.formulaComplexity_le (h : BoundedDerivable T n s) :
    ∀ p ∈ s, formulaComplexity L p ≤ n := by
  obtain ⟨C, hC, d, hd, rfl⟩ := h
  exact (hC d hd).2

@[grind →]
lemma BoundedDerivable.mono (hnm : n ≤ m) (h : BoundedDerivable T n s) :
    BoundedDerivable T m s := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, fun d hd ↦ ⟨(hC d hd).1, fun p hp ↦ ((hC d hd).2 p hp).trans hnm⟩, h⟩

/-- A derivation is a derivation of some bounded complexity. -/
theorem derivable_iff_exists_boundedDerivable :
    Derivable T s ↔ ∃ n, BoundedDerivable T n s := by
  constructor
  · rintro ⟨d, rfl, hd⟩
    obtain ⟨C, hC, -⟩ : ∃! C : V, ∀ x, x ∈ C ↔ x < d + 1 ∧ Derivation T x :=
      finite_comprehension₁! (Γ := 𝚺) (by definability) ⟨d + 1, fun i hi ↦ hi.1⟩
    use hfsImage (formulaComplexity L) (under (d + 1)), C
    and_intros
    · intro x hx
      obtain ⟨hxd, hx⟩ := (hC x).mp hx
      constructor
      · apply (Derivation.construction T).monotone (v := ![]) _ <|
          Fixpoint.Construction.StrongFinite.strong_finite <|
          (Derivation.construction T).case.mp hx
        intro y (hy : Derivation T y ∧ y < x)
        exact (hC y).mpr ⟨hy.2.trans hxd, hy.1⟩
      · intro p hp
        apply le_of_lt <| lt_of_mem <| mem_hfsImage_iff.mpr ⟨p, _, rfl⟩
        exact mem_under_iff.mpr <| (lt_of_mem hp).trans <| (fstIdx_le_self x).trans_lt hxd
    · exact ⟨d, (hC d).mpr ⟨by simp, hd⟩, rfl⟩
  · rintro ⟨n, h⟩
    apply h.induction (by definability)
    intro s hs _ h
    cases h with
    | axL p h h' => exact .em hs p h h'
    | verum h => exact .verum hs h
    | and p q h h₁ h₂ => exact .and_m h h₁.2 h₂.2
    | or p q h h₁ => exact .or_m h h₁.2
    | all p h h₁ => exact .all_m h h₁.2
    | exs p t h ht h₁ => exact .ex_m h ht h₁.2
    | weakening s' h h₁ => exact .wk hs h h₁.2
    | shift s' h h₁ => exact h ▸ h₁.2.shift
    | cut p h₁ h₂ => exact .cut p h₁.2 h₂.2
    | axm p h hσ hp => exact .by_axm hs p h hσ hp

theorem provable_iff_exists_boundedProvable : Provable T p ↔ ∃ n, BoundedProvable T n p :=
  derivable_iff_exists_boundedDerivable

end FFL.FirstOrder.Arithmetic.Bootstrapping
