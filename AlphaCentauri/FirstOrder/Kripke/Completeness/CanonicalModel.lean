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

/-- Worlds are ordered by componentwise inclusion, later worlds being the smaller ones. -/
instance : Preorder (World T) where
  le w v := v.consts ⊆ w.consts ∧ v.theory ⊆ w.theory
  le_refl _ := ⟨subset_rfl, subset_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

variable {T} in
@[grind =]
lemma World.le_def {w v : World T} : w ≤ v ↔ v.consts ⊆ w.consts ∧ v.theory ⊆ w.theory := Iff.rfl

/-- The term structure of a world: a relation symbol holds of terms if the atom belongs to the
theory of the world. -/
@[instance_reducible]
def str (w : World T) : Tarski.Structure L (SyntacticTerm L) where
  func _ f v := Semiterm.func f v
  rel _ R v := Semiformulaᵢ.rel R v ∈ w.theory

@[simp]
lemma str_func (w : World T) {k} (f : L.Func k) (v : Fin k → SyntacticTerm L) :
    (str T w).func f v = Semiterm.func f v := rfl

@[simp]
lemma str_rel (w : World T) {k} (R : L.Rel k) (v : Fin k → SyntacticTerm L) :
    (str T w).rel R v ↔ Semiformulaᵢ.rel R v ∈ w.theory := Iff.rfl

/-- The canonical Kripke model of `T`, whose domain at a world consists of the terms over its
constants. -/
@[implicit_reducible]
def model [Nonempty (World T)] : Kripke.Structure.{u, u} L where
  World := World T
  Carrier := SyntacticTerm L
  Domain w := {t | ∀ x ∈ t.fvarList, x ∈ w.consts}
  domain_nonempty w := ⟨&w.consts_nonempty.some, by simp [w.consts_nonempty.some_mem]⟩
  domain_antimonotone h _ ht x hx :=
    (World.le_def.mp h).1 (ht x hx)
  str := str T
  func_mem _ _ f t ht x hx := by
    obtain ⟨i, hx⟩ := Semiterm.mem_fvarList_func.mp hx
    exact ht i x hx
  func_eq _ _ _ _ _ := rfl
  rel_monotone h _ _ _ hR := (World.le_def.mp h).2 hR

variable {T}

lemma val_eq (w v : World T) {n} (bv : Fin n → SyntacticTerm L) (fv : ℕ → SyntacticTerm L)
    (t : Semiterm L ℕ n) : t.val (s := str T v) bv fv = t.val (s := str T w) bv fv := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func f u ih => exact congrArg (Semiterm.func f) (funext ih)

section model

variable [Nonempty (World T)]

@[simp, grind .]
lemma stable (w : (model T).World) {n} (bv : Fin n → SyntacticTerm L)
    (fv : ℕ → SyntacticTerm L) (t : Semiterm L ℕ n) : (model T).Stable w bv fv t :=
  fun v _ ↦ val_eq w v bv fv t

@[simp]
lemma val_fvar (w : (model T).World) (t : SyntacticTerm L) :
    (model T).val w ![] Semiterm.fvar t = t := by
  induction t with
  | bvar x => exact x.elim0
  | fvar x => rfl
  | func f u ih => exact congrArg (Semiterm.func f) (funext ih)

@[grind =]
lemma forces_subst₁ {w : (model T).World} {φ : Semipropositionᵢ L 1} {t : SyntacticTerm L} :
    w ⊩[![t]|Semiterm.fvar] φ ↔
      w ⊩[![]|Semiterm.fvar] (φ/[t]) := by
  have h := Kripke.Structure.Forces.subst₁ (K := model T) (φ := φ) (stable w ![] Semiterm.fvar t)
  rw [val_fvar] at h
  exact h.symm

end model

/-- A set of propositions containing `T` and not deriving `φ` is contained in a world of the
canonical model omitting `φ`. -/
lemma exists_world [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)] {C : Set ℕ}
    (hC : Cᶜ.Infinite) {Γ : Set (Propositionᵢ L)} (hΓ : ∀ ψ ∈ Γ, ∀ x ∈ ψ.freeVariables, x ∈ C)
    (hT : ∀ σ ∈ T, (σ : Propositionᵢ L) ∈ Γ) {φ : Propositionᵢ L}
    (hφ : ∀ x ∈ φ.freeVariables, x ∈ C) (h : ¬LJ.Derivable Γ φ) :
    ∃ w : World T, C ⊆ w.consts ∧ Γ ⊆ w.theory ∧ φ ∉ w.theory := by
  obtain ⟨C', Γ', hCC', hC', hne, hΓΓ', hsat, hφΓ'⟩ := LJ.exists_saturated hC hΓ hφ h
  exact ⟨⟨C', Γ', hne, hC', fun σ hσ ↦ hΓΓ' (hT σ hσ), hsat⟩, hCC', hΓΓ', hφΓ'⟩

/-- A world of the canonical model forces a proposition over its constants if and only if the
proposition belongs to its theory. -/
@[grind =]
theorem truth [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)] [Nonempty (World T)]
    (w : (model T).World) {φ : Propositionᵢ L} (hφ : ∀ x ∈ φ.freeVariables, x ∈ w.consts) :
    w ⊩[![]|Semiterm.fvar] φ ↔ φ ∈ w.theory := by
  induction hn : φ.complexity using Nat.strong_induction_on generalizing φ w with
  | _ n ih =>
    subst hn
    have S := w.saturated
    have inst : ∀ (v : World T) (ψ : Semipropositionᵢ L 1) (t : SyntacticTerm L),
        (∀ x ∈ ψ.freeVariables, x ∈ v.consts) → (∀ x ∈ t.fvarList, x ∈ v.consts) →
        ∀ x ∈ (ψ/[t]).freeVariables, x ∈ v.consts := fun v ψ t hψ ht x hx ↦
      (Multiset.mem_add.mp (Semiformulaᵢ.freeVariables_subst₁ ψ t hx)).elim (hψ x) (ht x)
    cases φ using Semiformulaᵢ.cases' with
    | hRel R u =>
      change Semiformulaᵢ.rel R (fun i ↦ (model T).val w ![] Semiterm.fvar (u i)) ∈ w.theory ↔ _
      rw [show (fun i ↦ (model T).val w ![] Semiterm.fvar (u i)) = u from
        funext fun i ↦ val_fvar w (u i)]
    | hFalsum => exact iff_of_false Kripke.Structure.Forces.falsum S.consistent
    | hAnd ψ₁ ψ₂ =>
      simp only [Semiformulaᵢ.freeVariables_and, Multiset.mem_add, or_imp, forall_and] at hφ
      rw [Kripke.Structure.Forces.and, ih _ (by simp [Nat.lt_add_one_iff]) w hφ.1 rfl,
        ih _ (by simp [Nat.lt_add_one_iff]) w hφ.2 rfl]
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
      rw [Kripke.Structure.Forces.or, ih _ (by simp [Nat.lt_add_one_iff]) w hφ.1 rfl,
        ih _ (by simp [Nat.lt_add_one_iff]) w hφ.2 rfl]
      constructor
      · rintro (h | h)
        · exact S.closed _ hfv (LJ.Derivable.of_mem h).or_intro_left
        · exact S.closed _ hfv (LJ.Derivable.of_mem h).or_intro_right
      · exact S.prime
    | hExs ψ =>
      have hψ : ∀ x ∈ ψ.freeVariables, x ∈ w.consts := hφ
      constructor
      · rintro ⟨t, ht, h⟩
        replace h := (ih _ (by simp) w (inst w ψ t hψ ht) rfl).mp (forces_subst₁.mp h)
        exact S.closed _ hφ (LJ.Derivable.exs_intro t (.of_mem h))
      · intro h
        obtain ⟨c, hc, h⟩ := S.witness h
        have ht : ∀ x ∈ (&c : SyntacticTerm L).fvarList, x ∈ w.consts := by simpa using hc
        exact ⟨&c, ht, forces_subst₁.mpr <|
          (ih _ (by simp) w (inst w ψ _ hψ ht) rfl).mpr h⟩
    | hImp ψ₁ ψ₂ =>
      have hfv := hφ
      simp only [Semiformulaᵢ.freeVariables_imp, Multiset.mem_add, or_imp, forall_and] at hφ
      constructor
      · intro h
        by_contra hn
        have hnd : ¬LJ.Derivable (insert ψ₁ w.theory) ψ₂ :=
          fun hd ↦ hn <| S.closed _ hfv (LJ.Derivable.deduct_iff.mp hd)
        obtain ⟨v, hCv, hΓv, hv⟩ := exists_world w.consts_compl_infinite
          (Γ := insert ψ₁ w.theory)
          (fun θ hθ ↦ hθ.elim (fun e ↦ e ▸ hφ.1) (S.freeVariables_subset θ))
          (fun σ hσ ↦ Set.mem_insert_of_mem _ (w.subset σ hσ)) hφ.2 hnd
        have hvw : v ≤ w := ⟨hCv, fun θ hθ ↦ hΓv (Set.mem_insert_of_mem _ hθ)⟩
        have h₁ := (ih _ (by simp [Nat.lt_add_one_iff]) v (fun x hx ↦ hCv (hφ.1 x hx)) rfl).mpr
          (hΓv (Set.mem_insert _ _))
        exact hv <| (ih _ (by simp [Nat.lt_add_one_iff]) v (fun x hx ↦ hCv (hφ.2 x hx)) rfl).mp
          (h v hvw h₁)
      · intro h v hv h₁
        have hle := World.le_def.mp hv
        replace h₁ :=
          (ih _ (by simp [Nat.lt_add_one_iff]) v (fun x hx ↦ hle.1 (hφ.1 x hx)) rfl).mp h₁
        exact (ih _ (by simp [Nat.lt_add_one_iff]) v (fun x hx ↦ hle.1 (hφ.2 x hx)) rfl).mpr <|
          v.saturated.closed _ (fun x hx ↦ hle.1 (hφ.2 x hx)) <|
            (LJ.Derivable.of_mem (hle.2 h)).mp (.of_mem h₁)
    | hAll ψ =>
      have hψ : ∀ x ∈ ψ.freeVariables, x ∈ w.consts := hφ
      constructor
      · intro h
        by_contra hn
        obtain ⟨c, hc⟩ := w.consts_compl_infinite.nonempty
        have hΓ : ∀ θ ∈ w.theory, c ∉ θ.freeVariables :=
          fun θ hθ hcθ ↦ hc (S.freeVariables_subset θ hθ c hcθ)
        have hnd : ¬LJ.Derivable w.theory (ψ/[&c]) :=
          fun hd ↦ hn <| S.closed _ hφ (.all_of_fresh hΓ (fun h ↦ hc (hψ c h)) hd)
        have hC : (insert c w.consts)ᶜ.Infinite := by
          apply (w.consts_compl_infinite.sdiff (Set.finite_singleton c)).mono
          intro x hx
          simpa [not_or] using And.symm hx
        have ht : ∀ x ∈ (&c : SyntacticTerm L).fvarList, x ∈ insert c w.consts := by simp
        have hψ' : ∀ x ∈ ψ.freeVariables, x ∈ insert c w.consts :=
          fun x hx ↦ .inr (hψ x hx)
        obtain ⟨v, hCv, hΓv, hv⟩ := exists_world hC (Γ := w.theory) (φ := ψ/[&c])
          (fun θ hθ x hx ↦ .inr (S.freeVariables_subset θ hθ x hx)) w.subset
          (fun x hx ↦ (Multiset.mem_add.mp (Semiformulaᵢ.freeVariables_subst₁ ψ _ hx)).elim
            (hψ' x) (ht x)) hnd
        have hvw : v ≤ w := ⟨(Set.subset_insert _ _).trans hCv, hΓv⟩
        have htv : ∀ x ∈ (&c : SyntacticTerm L).fvarList, x ∈ v.consts :=
          fun x hx ↦ hCv (ht x hx)
        exact hv <| (ih _ (by simp) v (inst v ψ _ (fun x hx ↦ hCv (hψ' x hx)) htv) rfl).mp <|
          forces_subst₁.mp (h v hvw _ htv)
      · intro h v hv t ht
        have hle := World.le_def.mp hv
        have hfv := inst v ψ t (fun x hx ↦ hle.1 (hψ x hx)) ht
        exact forces_subst₁.mpr <| (ih _ (by simp) v hfv rfl).mpr <|
          v.saturated.closed _ hfv <| LJ.Derivable.all_elim (.of_mem (hle.2 h)) t

end FFL.FirstOrder.Kripke.Canonical
