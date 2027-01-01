module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.FreeVariables
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Derivability in `LJ` from a set of propositions
-/

namespace FFL.FirstOrder

namespace LJ

variable {L : Language}

/-- `Derivable Γ φ` says that some finite multiset of members of `Γ` derives `φ` in `LJ`. -/
def Derivable (Γ : Set (Propositionᵢ L)) (φ : Propositionᵢ L) : Prop :=
  ∃ Δ : LJ.Sequent L, (∀ ψ ∈ Δ, ψ ∈ Γ) ∧ Nonempty (Δ ⊢ᴸᴶ¹ some φ)

namespace Derivation

variable {Δ Δ' : LJ.Sequent L} {Ξ : LJ.Head L} {φ ψ : Propositionᵢ L}

/-- Weakening and contraction of the antecedent at once. -/
lemma nonempty_of_subset (d : Δ ⊢ᴸᴶ¹ Ξ) (h : Δ ⊆ Δ') : Nonempty (Δ' ⊢ᴸᴶ¹ Ξ) := by
  classical
  exact ⟨d.contra ((Multiset.Traversal.ofList Δ'.toList).cast (by simp)) h⟩

private lemma nonempty_inversion_imply (d : Δ ⊢ᴸᴶ¹ some (φ 🡒 ψ)) :
    Nonempty (Δ + ⦃φ⦄ ⊢ᴸᴶ¹ some ψ) := by
  classical
  obtain ⟨d₁⟩ := d.nonempty_of_subset (Δ' := Δ + ⦃φ⦄) fun _ h ↦ Multiset.mem_add.mpr (.inl h)
  obtain ⟨d₂⟩ := (eta φ).nonempty_of_subset (Δ' := Δ + ⦃φ⦄) fun _ h ↦ Multiset.mem_add.mpr (.inr h)
  exact ⟨d₁.modusPonens d₂⟩

end Derivation

namespace Derivable

variable {Γ Γ' : Set (Propositionᵢ L)} {φ ψ χ : Propositionᵢ L}

lemma mono (h : Derivable Γ φ) (hs : Γ ⊆ Γ') : Derivable Γ' φ :=
  have ⟨Δ, hΔ, d⟩ := h
  ⟨Δ, fun ψ hψ ↦ hs (hΔ ψ hψ), d⟩

@[grind →]
lemma shift (h : Derivable Γ φ) :
    Derivable (Rewriting.shift '' Γ) (Rewriting.shift φ) := by
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := h
  use Δ⁺
  and_intros
  · intro ψ hψ
    obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.mp hψ
    exact ⟨χ, hΔ χ hχ, rfl⟩
  · exact ⟨d.shift⟩

@[grind .]
lemma of_mem (h : φ ∈ Γ) : Derivable Γ φ :=
  ⟨⦃φ⦄, by simpa using h, ⟨Derivation.eta φ⟩⟩

/-- The deduction theorem. -/
lemma deduct (h : Derivable (insert φ Γ) ψ) : Derivable Γ (φ 🡒 ψ) := by
  classical
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := h
  obtain ⟨d'⟩ := d.nonempty_of_subset (Δ' := Δ.filter (· ≠ φ) + ⦃φ⦄) fun θ hθ ↦ by
    by_cases h : θ = φ <;> simp [h, hθ]
  use Δ.filter (· ≠ φ)
  and_intros
  · intro θ hθ
    obtain ⟨hθ, hne⟩ := Multiset.mem_filter.mp hθ
    exact (hΔ θ hθ).resolve_left hne
  · exact ⟨.positiveImply d'⟩

@[grind =]
lemma deduct_iff : Derivable (insert φ Γ) ψ ↔ Derivable Γ (φ 🡒 ψ) := by
  constructor
  · exact deduct
  · rintro ⟨Δ, hΔ, ⟨d⟩⟩
    use Δ + ⦃φ⦄
    and_intros
    · intro θ hθ
      rcases Multiset.mem_add.mp hθ with hθ | hθ
      · exact Set.mem_insert_of_mem _ (hΔ θ hθ)
      · exact Or.inl (by simpa using hθ)
    · exact d.nonempty_inversion_imply

@[grind →]
lemma mp (h₁ : Derivable Γ (φ 🡒 ψ)) (h₂ : Derivable Γ φ) : Derivable Γ ψ := by
  classical
  obtain ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩ := h₁
  obtain ⟨Δ₂, hΔ₂, ⟨d₂⟩⟩ := h₂
  obtain ⟨e₁⟩ := d₁.nonempty_of_subset (Δ' := Δ₁ + Δ₂) fun _ h ↦ Multiset.mem_add.mpr (.inl h)
  obtain ⟨e₂⟩ := d₂.nonempty_of_subset (Δ' := Δ₁ + Δ₂) fun _ h ↦ Multiset.mem_add.mpr (.inr h)
  exact ⟨Δ₁ + Δ₂, fun θ hθ ↦ (Multiset.mem_add.mp hθ).elim (hΔ₁ θ) (hΔ₂ θ), ⟨e₁.modusPonens e₂⟩⟩

lemma cut (h₁ : Derivable Γ φ) (h₂ : Derivable (insert φ Γ) ψ) : Derivable Γ ψ :=
  h₂.deduct.mp h₁

/-- Derivability from a set whose members are all derivable from `Γ` is derivability from `Γ`. -/
lemma trans (h : Derivable Γ' φ) (hΓ' : ∀ ψ ∈ Γ', Derivable Γ ψ) : Derivable Γ φ := by
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := h
  induction Δ using Multiset.induction_on generalizing φ with
  | empty => exact ⟨0, by simp, ⟨d⟩⟩
  | cons ψ Δ ih =>
    have d' : Δ + ⦃ψ⦄ ⊢ᴸᴶ¹ some φ := d.cast (by rw [Multiset.add_atom_eq_cons]) rfl
    exact (ih (fun θ hθ ↦ hΔ θ (Multiset.mem_cons_of_mem hθ)) (.positiveImply d')).mp <|
      hΓ' ψ <| hΔ ψ <| Multiset.mem_cons_self ψ Δ

@[simp, grind =]
lemma and_iff : Derivable Γ (φ ⋏ ψ) ↔ Derivable Γ φ ∧ Derivable Γ ψ := by
  constructor
  · rintro ⟨Δ, hΔ, ⟨d⟩⟩
    exact ⟨⟨Δ, hΔ, ⟨d.andLeft⟩⟩, ⟨Δ, hΔ, ⟨d.andRight⟩⟩⟩
  · rintro ⟨⟨Δ₁, hΔ₁, ⟨d₁⟩⟩, ⟨Δ₂, hΔ₂, ⟨d₂⟩⟩⟩
    obtain ⟨e₁⟩ := d₁.nonempty_of_subset (Δ' := Δ₁ + Δ₂) fun _ h ↦ Multiset.mem_add.mpr (.inl h)
    obtain ⟨e₂⟩ := d₂.nonempty_of_subset (Δ' := Δ₁ + Δ₂) fun _ h ↦ Multiset.mem_add.mpr (.inr h)
    exact ⟨Δ₁ + Δ₂, fun θ hθ ↦ (Multiset.mem_add.mp hθ).elim (hΔ₁ θ) (hΔ₂ θ),
      ⟨.positiveAnd e₁ e₂⟩⟩

lemma or_intro_left (h : Derivable Γ φ) : Derivable Γ (φ ⋎ ψ) :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨.positiveOrLeft d⟩⟩

lemma or_intro_right (h : Derivable Γ ψ) : Derivable Γ (φ ⋎ ψ) :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨.positiveOrRight d⟩⟩

/-- The left rule of disjunction. -/
lemma insert_or (h₁ : Derivable (insert φ Γ) χ) (h₂ : Derivable (insert ψ Γ) χ) :
    Derivable (insert (φ ⋎ ψ) Γ) χ := by
  obtain ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩ := h₁.deduct
  obtain ⟨Δ₂, hΔ₂, ⟨d₂⟩⟩ := h₂.deduct
  obtain ⟨e₁⟩ := d₁.nonempty_of_subset (Δ' := Δ₁ + Δ₂) fun _ h ↦ Multiset.mem_add.mpr (.inl h)
  obtain ⟨e₂⟩ := d₂.nonempty_of_subset (Δ' := Δ₁ + Δ₂) fun _ h ↦ Multiset.mem_add.mpr (.inr h)
  obtain ⟨f₁⟩ := e₁.nonempty_inversion_imply
  obtain ⟨f₂⟩ := e₂.nonempty_inversion_imply
  use Δ₁ + Δ₂ + ⦃φ ⋎ ψ⦄
  and_intros
  · intro θ hθ
    rcases Multiset.mem_add.mp hθ with hθ | hθ
    · exact Set.mem_insert_of_mem _ <| (Multiset.mem_add.mp hθ).elim (hΔ₁ θ) (hΔ₂ θ)
    · exact Or.inl (by simpa using hθ)
  · exact ⟨.negativeOr f₁ f₂⟩

lemma or_elim (h : Derivable Γ (φ ⋎ ψ)) (h₁ : Derivable (insert φ Γ) χ)
    (h₂ : Derivable (insert ψ Γ) χ) : Derivable Γ χ :=
  h.cut (insert_or h₁ h₂)

lemma of_falsum (h : Derivable Γ ⊥) : Derivable Γ φ :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨d.cutOne Derivation.falsum.weakeningRight⟩⟩

lemma exs_intro {φ : Semipropositionᵢ L 1} (t : SyntacticTerm L) (h : Derivable Γ (φ/[t])) :
    Derivable Γ (∃¹ φ) :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨.positiveExists d⟩⟩

lemma all_elim {φ : Semipropositionᵢ L 1} (h : Derivable Γ (∀¹ φ)) (t : SyntacticTerm L) :
    Derivable Γ (φ/[t]) :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨d.specialize t⟩⟩

private lemma map_rewrite_freshen {Δ : LJ.Sequent L} {c : ℕ} (h : ∀ ψ ∈ Δ, c ∉ ψ.freeVariables) :
    Δ.map (Rew.rewrite (Rew.freshen c) ▹ ·) = Δ.map Rewriting.shift :=
  Multiset.map_congr rfl fun ψ hψ ↦ Semiformulaᵢ.rewrite_freshen_eq_shift (h ψ hψ)

/-- Generalization over a constant occurring neither in `Γ` nor in `φ`. -/
lemma all_of_fresh {φ : Semipropositionᵢ L 1} {c : ℕ} (hΓ : ∀ ψ ∈ Γ, c ∉ ψ.freeVariables)
    (hφ : c ∉ φ.freeVariables) (h : Derivable Γ (φ/[&c])) : Derivable Γ (∀¹ φ) := by
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := h
  exact ⟨Δ, hΔ, ⟨.positiveForall <| (d.rewrite (Rew.freshen c)).cast
    (map_rewrite_freshen fun ψ hψ ↦ hΓ ψ (hΔ ψ hψ))
    (congrArg some <| Semiformulaᵢ.rewrite_freshen_subst hφ)⟩⟩

/-- The left rule of the existential quantifier, with a constant occurring neither in `Γ`, `φ` nor
`χ` as eigenvariable. -/
lemma exs_left_of_fresh {φ : Semipropositionᵢ L 1} {c : ℕ} (hΓ : ∀ ψ ∈ Γ, c ∉ ψ.freeVariables)
    (hφ : c ∉ φ.freeVariables) (hχ : c ∉ χ.freeVariables)
    (h : Derivable (insert (φ/[&c]) Γ) χ) : Derivable (insert (∃¹ φ) Γ) χ := by
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := h.deduct
  obtain ⟨d'⟩ := d.nonempty_inversion_imply
  have e : (Δ.map Rewriting.shift) + ⦃Rewriting.free φ⦄ ⊢ᴸᴶ¹ some (Rewriting.shift χ) :=
    (d'.rewrite (Rew.freshen c)).cast
      (by
        rw [Multiset.map_add, map_rewrite_freshen fun ψ hψ ↦ hΓ ψ (hΔ ψ hψ)]
        simp [Semiformulaᵢ.rewrite_freshen_subst hφ])
      (congrArg some <| Semiformulaᵢ.rewrite_freshen_eq_shift hχ)
  use Δ + ⦃∃¹ φ⦄
  and_intros
  · intro θ hθ
    rcases Multiset.mem_add.mp hθ with hθ | hθ
    · exact Set.mem_insert_of_mem _ (hΔ θ hθ)
    · exact Or.inl (by simpa using hθ)
  · exact ⟨.negativeExists (Ξ := some χ) e⟩

/-- A derivable universal closure has all its instances derivable. -/
lemma subst_of_allClosure {k : ℕ} {φ : Semipropositionᵢ L k} (h : Derivable Γ (∀¹* φ))
    (w : Fin k → SyntacticTerm L) : Derivable Γ (φ ⇜ w) := by
  induction k with
  | zero =>
    have : φ ⇜ w = φ := by
      rw [Subsingleton.elim w ![]]
      simp [Rewriting.subst]
    rwa [this]
  | succ k ih =>
    have h' := ih (φ := ∀¹ φ) h fun i ↦ w i.succ
    simp only [Rewriting.subst, Rewriting.app_all] at h'
    have := h'.all_elim (w 0)
    rw [Rewriting.subst, ← TransitiveRewriting.comp_app] at this
    have e : (Rew.subst ![w 0]).comp (Rew.subst fun i ↦ w i.succ).q = Rew.subst w := by
      ext x
      · cases x using Fin.cases <;> simp [Rew.comp_app]
      · simp [Rew.comp_app]
    rwa [e] at this

private lemma exists_map_shift {Δ : LJ.Sequent L} (h : ∀ ψ ∈ Δ, ψ ∈ Rewriting.shift '' Γ) :
    ∃ Δ' : LJ.Sequent L, (∀ ψ ∈ Δ', ψ ∈ Γ) ∧ Δ'⁺ = Δ := by
  choose f hf hfe using h
  use Δ.pmap f fun _ h ↦ h
  and_intros
  · intro ψ hψ
    obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_pmap.mp hψ
    exact hf χ hχ
  · change (Δ.pmap f fun _ h ↦ h).map Rewriting.shift = Δ
    rw [Multiset.map_pmap, Multiset.pmap_congr Δ (g := fun ψ (_ : True) ↦ ψ)
      (H₂ := fun _ _ ↦ trivial) fun ψ _ h _ ↦ hfe ψ h, Multiset.pmap_eq_map, Multiset.map_id']

/-- The right rule of the universal quantifier, with the free variable `&0` as eigenvariable. -/
@[grind →]
lemma all_of_shift {φ : Semipropositionᵢ L 1}
    (h : Derivable (Rewriting.shift '' Γ) (Rewriting.free φ)) : Derivable Γ (∀¹ φ) := by
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := h
  obtain ⟨Δ', hΔ', rfl⟩ := exists_map_shift hΔ
  exact ⟨Δ', hΔ', ⟨.positiveForall d⟩⟩

/-- The left rule of the existential quantifier, with the free variable `&0` as eigenvariable. -/
@[grind →]
lemma exs_left_of_shift {φ : Semipropositionᵢ L 1}
    (h : Derivable (insert (Rewriting.free φ) (Rewriting.shift '' Γ)) (Rewriting.shift χ)) :
    Derivable (insert (∃¹ φ) Γ) χ := by
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := h.deduct
  obtain ⟨d'⟩ := d.nonempty_inversion_imply
  obtain ⟨Δ', hΔ', rfl⟩ := exists_map_shift hΔ
  use Δ' + ⦃∃¹ φ⦄
  and_intros
  · intro θ hθ
    rcases Multiset.mem_add.mp hθ with hθ | hθ
    · exact Set.mem_insert_of_mem _ (hΔ' θ hθ)
    · exact Or.inl (by simpa using hθ)
  · exact ⟨.negativeExists (Ξ := some χ) d'⟩

/-- The right rule of the universal quantifier, from a set of propositions unchanged by the
shift. -/
@[grind →]
lemma all_of_free {φ : Semipropositionᵢ L 1} (hΓ : ∀ ψ ∈ Γ, Rewriting.shift ψ = ψ)
    (h : Derivable Γ (Rewriting.free φ)) : Derivable Γ (∀¹ φ) :=
  all_of_shift <| h.mono fun ψ hψ ↦ ⟨ψ, hψ, hΓ ψ hψ⟩

/-- A universal closure of a formula without free variables is derivable if its instance at
pairwise distinct free variables is, from a set of propositions unchanged by the shift. -/
@[grind →]
lemma allClosure_of_subst_fvar {k : ℕ} {φ : Semisentenceᵢ L k}
    (hΓ : ∀ ψ ∈ Γ, Rewriting.shift ψ = ψ)
    (h : Derivable Γ ((Rewriting.emb φ : Semipropositionᵢ L k) ⇜ fun i ↦ &(i : ℕ))) :
    Derivable Γ (∀¹* (Rewriting.emb φ : Semipropositionᵢ L k)) := by
  induction k with
  | zero =>
    have e : (Rewriting.emb φ : Semipropositionᵢ L 0) ⇜ (fun i : Fin 0 ↦ &(i : ℕ)) =
        Rewriting.emb φ := by
      rw [Subsingleton.elim (fun i : Fin 0 ↦ (&(i : ℕ) : SyntacticTerm L)) ![]]
      simp [Rewriting.subst]
    rwa [e] at h
  | succ k ih =>
    have h' : Derivable Γ ((Rewriting.emb (∀¹ φ) : Semipropositionᵢ L k) ⇜
        fun i ↦ &(i : ℕ)) := by
      simp only [Rewriting.app_all, Rewriting.subst, Rew.q_emb]
      apply all_of_free hΓ
      rwa [Semiformulaᵢ.free_q_subst_fvar_emb]
    simpa [allClosure_succ] using ih h'

/-- A proposition is derivable from its universal closure. -/
lemma of_univCl {φ : Propositionᵢ L} (h : Derivable Γ (φ.univCl : Propositionᵢ L)) :
    Derivable Γ φ := by
  rw [Semiformulaᵢ.emb_univCl] at h
  simpa only [Semiformulaᵢ.subst_fixitr_fvar φ (Nat.le_succ _)] using
    h.subst_of_allClosure fun i ↦ &(i : ℕ)

/-- A derivation from the union of an increasing sequence of sets uses only one of them. -/
lemma exists_of_iUnion {S : ℕ → Set (Propositionᵢ L)} (hS : Monotone S)
    (h : Derivable (Γ ∪ ⋃ n, S n) φ) : ∃ n, Derivable (Γ ∪ S n) φ := by
  obtain ⟨Δ, hΔ, d⟩ := h
  suffices ∃ n, ∀ ψ ∈ Δ, ψ ∈ Γ ∪ S n from this.imp fun n hn ↦ ⟨Δ, hn, d⟩
  clear d
  induction Δ using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons ψ Δ ih =>
    obtain ⟨n, hn⟩ := ih fun θ hθ ↦ hΔ θ (Multiset.mem_cons_of_mem hθ)
    obtain ⟨m, hm⟩ : ∃ m, ψ ∈ Γ ∪ S m := by
      rcases hΔ ψ (Multiset.mem_cons_self ψ Δ) with h | h
      · exact ⟨0, .inl h⟩
      · exact (Set.mem_iUnion.mp h).imp fun _ ↦ .inr
    use max n m
    intro θ hθ
    rcases Multiset.mem_cons.mp hθ with rfl | hθ
    · exact Set.union_subset_union_right _ (hS (le_max_right n m)) hm
    · exact Set.union_subset_union_right _ (hS (le_max_left n m)) (hn θ hθ)

end Derivable

end LJ

variable {L : Language}

/-- A theory proves a sentence if and only if the sentence is derivable in `LJ` from the axioms of
the theory. -/
@[grind =]
lemma Theoryᵢ.provable_iff_derivable {T : Theoryᵢ L} {σ : Sentenceᵢ L} :
    T ⊢ σ ↔ LJ.Derivable (Rewriting.emb '' T) (σ : Propositionᵢ L) := by
  constructor
  · rintro ⟨⟨Γ, hΓ, d⟩⟩
    use Γ.map Rewriting.emb
    and_intros
    · intro ψ hψ
      obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hψ
      exact Set.mem_image_of_mem _ (hΓ τ hτ)
    · exact ⟨d⟩
  · rintro ⟨Δ, hΔ, ⟨d⟩⟩
    obtain ⟨Γ, hΓ, rfl⟩ : ∃ Γ : Multiset (Sentenceᵢ L),
        (∀ τ ∈ Γ, τ ∈ T) ∧ Γ.map Rewriting.emb = Δ := by
      clear d
      induction Δ using Multiset.induction_on with
      | empty => exact ⟨0, by simp, by simp⟩
      | cons ψ Δ ih =>
        obtain ⟨Γ, hΓ, rfl⟩ := ih fun θ hθ ↦ hΔ θ (Multiset.mem_cons_of_mem hθ)
        obtain ⟨τ, hτ, rfl⟩ := hΔ ψ (Multiset.mem_cons_self ψ _)
        exact ⟨τ ::ₘ Γ, by simpa using ⟨hτ, hΓ⟩, by simp⟩
    exact ⟨⟨Γ, hΓ, d⟩⟩

end FFL.FirstOrder
