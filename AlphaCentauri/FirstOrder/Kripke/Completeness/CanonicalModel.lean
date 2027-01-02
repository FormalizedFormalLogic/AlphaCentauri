module

public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.FirstOrder.Kripke.Completeness.Saturation

@[expose] public section
/-!
# The canonical Kripke model of an intuitionistic theory
-/

namespace FFL.FirstOrder.Kripke.Canonical

open scoped FFL.FirstOrder.KripkeStructure

universe u

variable {L : Language.{u}} (T : Theoryᵢ L)

/-- A world of the canonical model of `T`: a set of constants with infinite complement and a set
of propositions saturated over it and containing `T`. -/
@[ext]
structure World where
  /-- The constants of the world. -/
  consts : Set ℕ
  /-- The propositions true at the world. -/
  theory : Set (Propositionᵢ L)
  consts_nonempty : consts.Nonempty
  consts_compl_infinite : constsᶜ.Infinite
  subset : ∀ σ ∈ T, (σ : Propositionᵢ L) ∈ theory
  saturated : LJ.Saturated consts theory

attribute [grind .] World.consts_nonempty World.consts_compl_infinite World.saturated

/-- The term structure of a world: a relation symbol holds of terms if the atom belongs to the
theory of the world. -/
@[instance_reducible]
def str (x : World T) : Tarski.Structure L (SyntacticTerm L) where
  func _ f v := Semiterm.func f v
  rel _ R v := Semiformulaᵢ.rel R v ∈ x.theory

@[simp]
lemma str_func (x : World T) {k} (f : L.Func k) (v : Fin k → SyntacticTerm L) :
    (str T x).func f v = Semiterm.func f v := rfl

@[simp]
lemma str_rel (x : World T) {k} (R : L.Rel k) (v : Fin k → SyntacticTerm L) :
    (str T x).rel R v ↔ Semiformulaᵢ.rel R v ∈ x.theory := Iff.rfl

/-- The canonical Kripke model of `T`, whose worlds are ordered by componentwise inclusion, and
whose domain at a world consists of the terms over its constants. -/
@[implicit_reducible]
def model [Nonempty (World T)] : Kripke.Structure.{u, u} L where
  World := World T
  Rel' x y := x.consts ⊆ y.consts ∧ x.theory ⊆ y.theory
  rel_refl _ := ⟨subset_rfl, subset_rfl⟩
  rel_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  Carrier := SyntacticTerm L
  Domain x := {t | ∀ i ∈ t.fvarList, i ∈ x.consts}
  domain_nonempty x := ⟨&x.consts_nonempty.some, by simp [x.consts_nonempty.some_mem]⟩
  domain_monotone h _ ht i hi := h.1 (ht i hi)
  str := str T
  func_mem _ _ f t ht i hi := by
    obtain ⟨j, hi⟩ := Semiterm.mem_fvarList_func.mp hi
    exact ht j i hi
  func_eq _ _ _ _ _ := rfl
  rel_monotone h _ _ _ hR := h.2 hR

variable {T}

lemma val_eq (x y : World T) {n} (bv : Fin n → SyntacticTerm L) (fv : ℕ → SyntacticTerm L)
    (t : Semiterm L ℕ n) : t.val (s := str T y) bv fv = t.val (s := str T x) bv fv := by
  induction t with
  | bvar i => rfl
  | fvar i => rfl
  | func f u ih => exact congrArg (Semiterm.func f) (funext ih)

section model

variable [Nonempty (World T)]

@[grind =]
lemma rel_iff {x y : (model T).World} :
    x ≼ y ↔ x.consts ⊆ y.consts ∧ x.theory ⊆ y.theory := Iff.rfl

@[simp, grind .]
lemma stable (x : (model T).World) {n} (bv : Fin n → SyntacticTerm L)
    (fv : ℕ → SyntacticTerm L) (t : Semiterm L ℕ n) : (model T).Stable x bv fv t :=
  fun y _ ↦ val_eq x y bv fv t

@[simp]
lemma val_fvar (x : (model T).World) (t : SyntacticTerm L) :
    (model T).val x ![] Semiterm.fvar t = t := by
  induction t with
  | bvar i => exact i.elim0
  | fvar i => rfl
  | func f u ih => exact congrArg (Semiterm.func f) (funext ih)

@[grind =]
lemma forces_subst₁ {x : (model T).World} {φ : Semipropositionᵢ L 1} {t : SyntacticTerm L} :
    x ⊩[![t]|Semiterm.fvar] φ ↔
      x ⊩[![]|Semiterm.fvar] (φ/[t]) := by
  have h := Kripke.Structure.Forces.subst₁ (K := model T) (φ := φ) (stable x ![] Semiterm.fvar t)
  rw [val_fvar] at h
  exact h.symm

end model

/-- A set of propositions containing `T` and not deriving `φ` is contained in a world of the
canonical model omitting `φ`. -/
lemma exists_world [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)] {C : Set ℕ}
    (hC : Cᶜ.Infinite) {Γ : Set (Propositionᵢ L)} (hΓ : ∀ ψ ∈ Γ, ∀ i ∈ ψ.freeVariables, i ∈ C)
    (hT : ∀ σ ∈ T, (σ : Propositionᵢ L) ∈ Γ) {φ : Propositionᵢ L}
    (hφ : ∀ i ∈ φ.freeVariables, i ∈ C) (h : ¬LJ.Derivable Γ φ) :
    ∃ x : World T, C ⊆ x.consts ∧ Γ ⊆ x.theory ∧ φ ∉ x.theory := by
  obtain ⟨C', Γ', hCC', hC', hne, hΓΓ', hsat, hφΓ'⟩ := LJ.exists_saturated hC hΓ hφ h
  exact ⟨⟨C', Γ', hne, hC', fun σ hσ ↦ hΓΓ' (hT σ hσ), hsat⟩, hCC', hΓΓ', hφΓ'⟩

/-- A world of the canonical model forces a proposition over its constants if and only if the
proposition belongs to its theory. -/
@[grind =]
theorem truth [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)] [Nonempty (World T)]
    (x : (model T).World) {φ : Propositionᵢ L} (hφ : ∀ i ∈ φ.freeVariables, i ∈ x.consts) :
    x ⊩[![]|Semiterm.fvar] φ ↔ φ ∈ x.theory := by
  induction hn : φ.complexity using Nat.strong_induction_on generalizing φ x with
  | _ n ih =>
    subst hn
    have S := x.saturated
    have inst : ∀ (y : World T) (ψ : Semipropositionᵢ L 1) (t : SyntacticTerm L),
        (∀ i ∈ ψ.freeVariables, i ∈ y.consts) → (∀ i ∈ t.fvarList, i ∈ y.consts) →
        ∀ i ∈ (ψ/[t]).freeVariables, i ∈ y.consts := fun y ψ t hψ ht i hi ↦
      (Multiset.mem_add.mp (Semiformulaᵢ.freeVariables_subst₁ ψ t hi)).elim (hψ i) (ht i)
    cases φ using Semiformulaᵢ.cases' with
    | hRel R u =>
      change Semiformulaᵢ.rel R (fun i ↦ (model T).val x ![] Semiterm.fvar (u i)) ∈ x.theory ↔ _
      rw [show (fun i ↦ (model T).val x ![] Semiterm.fvar (u i)) = u from
        funext fun i ↦ val_fvar x (u i)]
    | hFalsum => exact iff_of_false Kripke.Structure.Forces.falsum S.consistent
    | hAnd ψ₁ ψ₂ =>
      simp only [Semiformulaᵢ.freeVariables_and, Multiset.mem_add, or_imp, forall_and] at hφ
      rw [Kripke.Structure.Forces.and, ih _ (by simp [Nat.lt_add_one_iff]) x hφ.1 rfl,
        ih _ (by simp [Nat.lt_add_one_iff]) x hφ.2 rfl]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact S.closed _ (by simpa [or_imp, forall_and] using hφ)
          (LJ.Derivable.and_iff.mpr ⟨.of_mem h₁, .of_mem h₂⟩)
      · intro h
        have h := LJ.Derivable.and_iff.mp (.of_mem h)
        exact ⟨S.closed _ hφ.1 h.1, S.closed _ hφ.2 h.2⟩
    | hOr ψ₁ ψ₂ =>
      have hfv := hφ
      simp only [Semiformulaᵢ.freeVariables_or, Multiset.mem_add, or_imp, forall_and] at hφ
      rw [Kripke.Structure.Forces.or, ih _ (by simp [Nat.lt_add_one_iff]) x hφ.1 rfl,
        ih _ (by simp [Nat.lt_add_one_iff]) x hφ.2 rfl]
      constructor
      · rintro (h | h)
        · exact S.closed _ hfv (LJ.Derivable.of_mem h).or_intro_left
        · exact S.closed _ hfv (LJ.Derivable.of_mem h).or_intro_right
      · exact S.prime
    | hExs ψ =>
      have hψ : ∀ i ∈ ψ.freeVariables, i ∈ x.consts := hφ
      constructor
      · rintro ⟨t, ht, h⟩
        replace h := (ih _ (by simp) x (inst x ψ t hψ ht) rfl).mp (forces_subst₁.mp h)
        exact S.closed _ hφ (LJ.Derivable.exs_intro t (.of_mem h))
      · intro h
        obtain ⟨c, hc, h⟩ := S.witness h
        have ht : ∀ i ∈ (&c : SyntacticTerm L).fvarList, i ∈ x.consts := by simpa using hc
        exact ⟨&c, ht, forces_subst₁.mpr <|
          (ih _ (by simp) x (inst x ψ _ hψ ht) rfl).mpr h⟩
    | hImp ψ₁ ψ₂ =>
      have hfv := hφ
      simp only [Semiformulaᵢ.freeVariables_imp, Multiset.mem_add, or_imp, forall_and] at hφ
      constructor
      · intro h
        by_contra hn
        have hnd : ¬LJ.Derivable (insert ψ₁ x.theory) ψ₂ :=
          fun hd ↦ hn <| S.closed _ hfv (LJ.Derivable.deduct_iff.mp hd)
        obtain ⟨y, hCy, hΓy, hy⟩ := exists_world x.consts_compl_infinite
          (Γ := insert ψ₁ x.theory)
          (fun θ hθ ↦ hθ.elim (fun e ↦ e ▸ hφ.1) (S.freeVariables_subset θ))
          (fun σ hσ ↦ Set.mem_insert_of_mem _ (x.subset σ hσ)) hφ.2 hnd
        have hxy : (model T).Rel x y := ⟨hCy, fun θ hθ ↦ hΓy (Set.mem_insert_of_mem _ hθ)⟩
        have h₁ := (ih _ (by simp [Nat.lt_add_one_iff]) y (fun i hi ↦ hCy (hφ.1 i hi)) rfl).mpr
          (hΓy (Set.mem_insert _ _))
        exact hy <| (ih _ (by simp [Nat.lt_add_one_iff]) y (fun i hi ↦ hCy (hφ.2 i hi)) rfl).mp
          (h y hxy h₁)
      · intro h y hy h₁
        have hle := rel_iff.mp hy
        replace h₁ :=
          (ih _ (by simp [Nat.lt_add_one_iff]) y (fun i hi ↦ hle.1 (hφ.1 i hi)) rfl).mp h₁
        exact (ih _ (by simp [Nat.lt_add_one_iff]) y (fun i hi ↦ hle.1 (hφ.2 i hi)) rfl).mpr <|
          y.saturated.closed _ (fun i hi ↦ hle.1 (hφ.2 i hi)) <|
            (LJ.Derivable.of_mem (hle.2 h)).mp (.of_mem h₁)
    | hAll ψ =>
      have hψ : ∀ i ∈ ψ.freeVariables, i ∈ x.consts := hφ
      constructor
      · intro h
        by_contra hn
        obtain ⟨c, hc⟩ := x.consts_compl_infinite.nonempty
        have hΓ : ∀ θ ∈ x.theory, c ∉ θ.freeVariables :=
          fun θ hθ hcθ ↦ hc (S.freeVariables_subset θ hθ c hcθ)
        have hnd : ¬LJ.Derivable x.theory (ψ/[&c]) :=
          fun hd ↦ hn <| S.closed _ hφ (.all_of_fresh hΓ (fun h ↦ hc (hψ c h)) hd)
        have hC : (insert c x.consts)ᶜ.Infinite := by
          apply (x.consts_compl_infinite.sdiff (Set.finite_singleton c)).mono
          intro i hi
          simpa [not_or] using And.symm hi
        have ht : ∀ i ∈ (&c : SyntacticTerm L).fvarList, i ∈ insert c x.consts := by simp
        have hψ' : ∀ i ∈ ψ.freeVariables, i ∈ insert c x.consts :=
          fun i hi ↦ .inr (hψ i hi)
        obtain ⟨y, hCy, hΓy, hy⟩ := exists_world hC (Γ := x.theory) (φ := ψ/[&c])
          (fun θ hθ i hi ↦ .inr (S.freeVariables_subset θ hθ i hi)) x.subset
          (fun i hi ↦ (Multiset.mem_add.mp (Semiformulaᵢ.freeVariables_subst₁ ψ _ hi)).elim
            (hψ' i) (ht i)) hnd
        have hxy : (model T).Rel x y := ⟨(Set.subset_insert _ _).trans hCy, hΓy⟩
        have hty : ∀ i ∈ (&c : SyntacticTerm L).fvarList, i ∈ y.consts :=
          fun i hi ↦ hCy (ht i hi)
        exact hy <| (ih _ (by simp) y (inst y ψ _ (fun i hi ↦ hCy (hψ' i hi)) hty) rfl).mp <|
          forces_subst₁.mp (h y hxy _ hty)
      · intro h y hy t ht
        have hle := rel_iff.mp hy
        have hfv := inst y ψ t (fun i hi ↦ hle.1 (hψ i hi)) ht
        exact forces_subst₁.mpr <| (ih _ (by simp) y hfv rfl).mpr <|
          y.saturated.closed _ hfv <| LJ.Derivable.all_elim (.of_mem (hle.2 h)) t

end FFL.FirstOrder.Kripke.Canonical
