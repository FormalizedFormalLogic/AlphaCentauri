module

public import AlphaCentauri.FirstOrder.LJ.Derivable

@[expose] public section
/-!
# Derivability in `LJ` from the axioms of a theory
-/

namespace FFL.FirstOrder

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting

variable {L : Language}

/-- `Γ ⊢ᴵ[T] Ξ` says that `LJ` derives the sequent from finitely many axioms of `T`. -/
def Theoryᵢ.Derivable (T : Theoryᵢ L) (Γ : LJ.Sequent L) (Ξ : LJ.Head L) : Prop :=
  ∃ Δ : Multiset (Sentenceᵢ L), (∀ σ ∈ Δ, σ ∈ T) ∧ Nonempty (Δ.map Rewriting.emb + Γ ⊢ᴸᴶ¹ Ξ)

@[inherit_doc]
notation:45 Γ:46 " ⊢ᴵ[" T "] " Ξ:46 => Theoryᵢ.Derivable T Γ Ξ

/-- Embedding the instance of a proposition at closed terms is rewriting its free variables by
these terms. -/
@[simp, grind =]
lemma emb_bind_eq_rewrite (f : ℕ → ClosedSemiterm L 0) (φ : Propositionᵢ L) :
    (Rewriting.emb (Rew.bind ![] f ▹ φ) : Propositionᵢ L) = Rew.rewrite (Rew.emb ∘ f) ▹ φ := by
  unfold Rewriting.emb
  rw [← TransitiveRewriting.comp_app]
  congr 2
  ext x
  · exact x.elim0
  · simp [Rew.comp_app]

namespace Theoryᵢ.Derivable

variable {T U : Theoryᵢ L} {Γ Γ' : LJ.Sequent L} {Ξ : LJ.Head L} {φ ψ χ : Propositionᵢ L}
  {σ : Sentenceᵢ L}

private lemma shifts_map_emb (Δ : Multiset (Sentenceᵢ L)) :
    (Δ.map (Rewriting.emb (ξ := ℕ)))⁺ = Δ.map Rewriting.emb := by
  simp [Rewriting.shifts, Multiset.map_map]

private lemma rewrite_map_emb (f : ℕ → SyntacticTerm L) (Δ : Multiset (Sentenceᵢ L)) :
    (Δ.map (Rewriting.emb (ξ := ℕ))).map (Rew.rewrite f ▹ ·) = Δ.map Rewriting.emb := by
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro σ _
  change Rew.rewrite f ▹ (Rewriting.emb σ : Propositionᵢ L) = Rewriting.emb σ
  unfold Rewriting.emb
  rw [← TransitiveRewriting.comp_app]
  congr 2
  ext x
  · exact x.elim0
  · exact x.elim

/-- Two derivations can be given the same axioms. -/
private lemma merge {Γ₁ Γ₂ : LJ.Sequent L} {Ξ₁ Ξ₂ : LJ.Head L} (h₁ : Γ₁ ⊢ᴵ[T] Ξ₁)
    (h₂ : Γ₂ ⊢ᴵ[T] Ξ₂) : ∃ Δ : Multiset (Sentenceᵢ L), (∀ σ ∈ Δ, σ ∈ T) ∧
      Nonempty (Δ.map Rewriting.emb + Γ₁ ⊢ᴸᴶ¹ Ξ₁) ∧
      Nonempty (Δ.map Rewriting.emb + Γ₂ ⊢ᴸᴶ¹ Ξ₂) := by
  obtain ⟨Δ₁, hΔ₁, ⟨d₁⟩⟩ := h₁
  obtain ⟨Δ₂, hΔ₂, ⟨d₂⟩⟩ := h₂
  use Δ₁ + Δ₂
  and_intros
  · exact fun σ hσ ↦ (Multiset.mem_add.mp hσ).elim (hΔ₁ σ) (hΔ₂ σ)
  · exact d₁.nonempty_of_subset fun _ h ↦ by
      simp only [Multiset.map_add, Multiset.mem_add] at h ⊢
      tauto
  · exact d₂.nonempty_of_subset fun _ h ↦ by
      simp only [Multiset.map_add, Multiset.mem_add] at h ⊢
      tauto

lemma of_lj (d : Γ ⊢ᴸᴶ¹ Ξ) : Γ ⊢ᴵ[T] Ξ := ⟨0, by simp, ⟨d.cast (by simp) rfl⟩⟩

@[grind .]
lemma axm (h : σ ∈ T) : 0 ⊢ᴵ[T] some (σ : Propositionᵢ L) :=
  ⟨⦃σ⦄, by simpa using h, ⟨(LJ.Derivation.eta _).cast (by simp) rfl⟩⟩

lemma mono (hTU : T ⊆ U) (h : Γ ⊢ᴵ[T] Ξ) : Γ ⊢ᴵ[U] Ξ :=
  have ⟨Δ, hΔ, d⟩ := h
  ⟨Δ, fun σ hσ ↦ hTU (hΔ σ hσ), d⟩

/-! ## Structural rules -/

/-- Weakening and contraction of the antecedent at once. -/
lemma of_subset (h : Γ ⊢ᴵ[T] Ξ) (hs : Γ ⊆ Γ') : Γ' ⊢ᴵ[T] Ξ := by
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := h
  exact ⟨Δ, hΔ, d.nonempty_of_subset fun _ h ↦ by
    rcases Multiset.mem_add.mp h with h | h
    · exact Multiset.mem_add.mpr (.inl h)
    · exact Multiset.mem_add.mpr (.inr (hs h))⟩

lemma weaken (h : Γ ⊢ᴵ[T] Ξ) (Δ : LJ.Sequent L) : Γ + Δ ⊢ᴵ[T] Ξ :=
  h.of_subset fun _ h ↦ Multiset.mem_add.mpr (.inl h)

lemma of_empty (h : 0 ⊢ᴵ[T] Ξ) (Γ : LJ.Sequent L) : Γ ⊢ᴵ[T] Ξ := by
  simpa using h.weaken Γ

@[simp, grind .]
lemma assumption (Γ : LJ.Sequent L) (φ : Propositionᵢ L) : Γ + ⦃φ⦄ ⊢ᴵ[T] some φ :=
  (of_lj (LJ.Derivation.eta φ)).of_subset fun _ h ↦ Multiset.mem_add.mpr (.inr h)

@[grind .]
lemma of_mem (h : φ ∈ Γ) : Γ ⊢ᴵ[T] some φ :=
  (of_lj (LJ.Derivation.eta φ)).of_subset fun ψ hψ ↦ by
    obtain rfl : ψ = φ := by simpa using hψ
    exact h

@[grind →]
lemma cut (h : Γ ⊢ᴵ[T] some φ) (h' : Γ + ⦃φ⦄ ⊢ᴵ[T] Ξ) : Γ ⊢ᴵ[T] Ξ := by
  obtain ⟨Δ, hΔ, ⟨d⟩, ⟨e⟩⟩ := merge h h'
  exact ⟨Δ, hΔ, (d.cut (e.cast (add_assoc _ _ _).symm rfl)).nonempty_of_subset fun _ h ↦
    (Multiset.mem_add.mp h).elim id id⟩

@[grind →]
lemma cutOne (h : Γ ⊢ᴵ[T] some φ) (h' : ⦃φ⦄ ⊢ᴵ[T] Ξ) : Γ ⊢ᴵ[T] Ξ :=
  h.cut <| h'.of_subset fun _ h ↦ Multiset.mem_add.mpr (.inr h)

lemma trans_lj (h : Γ ⊢ᴵ[T] some φ) (d : ⦃φ⦄ ⊢ᴸᴶ¹ Ξ) : Γ ⊢ᴵ[T] Ξ := h.cutOne (of_lj d)

/-! ## Logical rules -/

@[grind →]
lemma mp (h : Γ ⊢ᴵ[T] some (φ 🡒 ψ)) (h' : Γ ⊢ᴵ[T] some φ) : Γ ⊢ᴵ[T] some ψ := by
  classical
  obtain ⟨Δ, hΔ, ⟨d⟩, ⟨e⟩⟩ := merge h h'
  exact ⟨Δ, hΔ, ⟨d.modusPonens e⟩⟩

@[grind →]
lemma imply_intro (h : Γ + ⦃φ⦄ ⊢ᴵ[T] some ψ) : Γ ⊢ᴵ[T] some (φ 🡒 ψ) :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨.positiveImply <| d.cast (add_assoc _ _ _).symm rfl⟩⟩

@[grind →]
lemma and_intro (h₁ : Γ ⊢ᴵ[T] some φ) (h₂ : Γ ⊢ᴵ[T] some ψ) : Γ ⊢ᴵ[T] some (φ ⋏ ψ) := by
  obtain ⟨Δ, hΔ, ⟨d⟩, ⟨e⟩⟩ := merge h₁ h₂
  exact ⟨Δ, hΔ, ⟨d.positiveAnd e⟩⟩

@[grind →]
lemma and_left (h : Γ ⊢ᴵ[T] some (φ ⋏ ψ)) : Γ ⊢ᴵ[T] some φ :=
  h.trans_lj (LJ.Derivation.andLeft (LJ.Derivation.eta _))

@[grind →]
lemma and_right (h : Γ ⊢ᴵ[T] some (φ ⋏ ψ)) : Γ ⊢ᴵ[T] some ψ :=
  h.trans_lj (LJ.Derivation.andRight (LJ.Derivation.eta _))

@[grind .]
lemma or_intro_left (h : Γ ⊢ᴵ[T] some φ) : Γ ⊢ᴵ[T] some (φ ⋎ ψ) :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨.positiveOrLeft d⟩⟩

@[grind .]
lemma or_intro_right (h : Γ ⊢ᴵ[T] some ψ) : Γ ⊢ᴵ[T] some (φ ⋎ ψ) :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨.positiveOrRight d⟩⟩

@[grind →]
lemma or_elim (h : Γ ⊢ᴵ[T] some (φ ⋎ ψ)) (h₁ : Γ + ⦃φ⦄ ⊢ᴵ[T] some χ)
    (h₂ : Γ + ⦃ψ⦄ ⊢ᴵ[T] some χ) : Γ ⊢ᴵ[T] some χ := by
  obtain ⟨Δ, hΔ, ⟨d⟩, ⟨e⟩⟩ := merge h₁ h₂
  exact h.cut ⟨Δ, hΔ, ⟨((d.cast (add_assoc _ _ _).symm rfl).negativeOr
    (e.cast (add_assoc _ _ _).symm rfl)).cast (add_assoc _ _ _) rfl⟩⟩

@[grind →]
lemma all_intro {φ : Semipropositionᵢ L 1} (h : Γ⁺ ⊢ᴵ[T] some (free φ)) :
    Γ ⊢ᴵ[T] some (∀¹ φ) :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨.positiveForall <| d.cast (by rw [Rewriting.shifts_add, shifts_map_emb]) rfl⟩⟩

@[grind .]
lemma all_elim {φ : Semipropositionᵢ L 1} (h : Γ ⊢ᴵ[T] some (∀¹ φ)) (t : SyntacticTerm L) :
    Γ ⊢ᴵ[T] some (φ/[t]) :=
  h.trans_lj <| LJ.Derivation.specialize (LJ.Derivation.eta _) t

@[grind →]
lemma exs_intro {φ : Semipropositionᵢ L 1} (t : SyntacticTerm L) (h : Γ ⊢ᴵ[T] some (φ/[t])) :
    Γ ⊢ᴵ[T] some (∃¹ φ) :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨.positiveExists d⟩⟩

/-- The left rule of the existential quantifier. -/
lemma exs_left {φ : Semipropositionᵢ L 1} (h : Γ⁺ + ⦃free φ⦄ ⊢ᴵ[T] LJ.Head.shift Ξ) :
    Γ + ⦃∃¹ φ⦄ ⊢ᴵ[T] Ξ :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  have e : (Δ.map Rewriting.emb + Γ)⁺ + ⦃free φ⦄ ⊢ᴸᴶ¹ LJ.Head.shift Ξ :=
    d.cast (by rw [Rewriting.shifts_add, shifts_map_emb, add_assoc]) rfl
  ⟨Δ, hΔ, ⟨(LJ.Derivation.negativeExists (Ξ := Ξ) e).cast (add_assoc _ _ _) rfl⟩⟩

/-! ## Rewriting -/

@[grind .]
lemma rewrite (f : ℕ → SyntacticTerm L) (h : Γ ⊢ᴵ[T] Ξ) :
    Γ.map (Rew.rewrite f ▹ ·) ⊢ᴵ[T] LJ.Head.rewrite f Ξ :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨(d.rewrite f).cast (by rw [Multiset.map_add, rewrite_map_emb]) rfl⟩⟩

lemma shift (h : Γ ⊢ᴵ[T] Ξ) : Γ⁺ ⊢ᴵ[T] LJ.Head.shift Ξ :=
  have ⟨Δ, hΔ, ⟨d⟩⟩ := h
  ⟨Δ, hΔ, ⟨d.shift.cast (by rw [Rewriting.shifts_add, shifts_map_emb]) rfl⟩⟩

lemma all_free {φ : Semipropositionᵢ L 1} (h : Γ ⊢ᴵ[T] some (∀¹ φ)) :
    Γ⁺ ⊢ᴵ[T] some (free φ) := by
  have h' := h.shift
  rw [LJ.Head.shift_some, Rewriting.app_all, Rew.q_shift] at h'
  rw [← app_subst_fbar_zero_comp_shift_eq_free]
  exact h'.all_elim &0

/-- Derivable propositions may be removed from the antecedent. -/
lemma cut_derivable {Δ : LJ.Sequent L} (hΔ : ∀ ψ ∈ Δ, 0 ⊢ᴵ[T] some ψ) (h : Δ + Γ ⊢ᴵ[T] Ξ) :
    Γ ⊢ᴵ[T] Ξ := by
  induction Δ using Multiset.induction_on generalizing Γ with
  | empty => simpa using h
  | cons ψ Δ ih =>
    apply ((hΔ ψ (by simp)).of_empty Γ).cut
    apply ih fun χ hχ ↦ hΔ χ (Multiset.mem_cons_of_mem hχ)
    exact h.of_subset fun χ hχ ↦ by
      simp only [← Multiset.add_atom_eq_cons, Multiset.mem_add] at hχ ⊢
      tauto

/-! ## Universal quantifiers -/

lemma subst_of_allClosure {k : ℕ} {φ : Semipropositionᵢ L k} (h : Γ ⊢ᴵ[T] some (∀¹* φ))
    (w : Fin k → SyntacticTerm L) : Γ ⊢ᴵ[T] some (φ ⇜ w) := by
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

lemma allItr_iff {k : ℕ} {φ : Semipropositionᵢ L (0 + k)} :
    Γ ⊢ᴵ[T] some (∀¹^[k] φ) ↔
      ∀ (f : ℕ → SyntacticTerm L) (w : Fin (0 + k) → SyntacticTerm L),
        Γ.map (Rew.rewrite f ▹ ·) ⊢ᴵ[T] some (Rew.bind w f ▹ φ) := by
  induction k with
  | zero =>
    have e (f : ℕ → SyntacticTerm L) (w : Fin 0 → SyntacticTerm L) :
        Rew.bind w f = Rew.rewrite f := by
      ext x
      · exact x.elim0
      · simp
    constructor
    · intro h f w
      rw [e]
      exact h.rewrite f
    · intro h
      replace h := h (&·) ![]
      rw [e] at h
      simpa using h
  | succ k ih =>
    rw [allItr_succ, ih]
    constructor
    · intro h f w
      replace h := h f fun i ↦ w i.succ
      rw [Rewriting.app_all] at h
      replace h := h.all_elim (w 0)
      rw [Rewriting.subst, ← TransitiveRewriting.comp_app] at h
      have e : (Rew.subst ![w 0]).comp (Rew.bind (fun i ↦ w i.succ) f).q = Rew.bind w f := by
        ext x
        · cases x using Fin.cases <;> simp [Rew.comp_app]
        · simp [Rew.comp_app]
      exact (congrArg (fun ω : Rew L ℕ (0 + (k + 1)) ℕ 0 ↦
        Γ.map (Rew.rewrite f ▹ ·) ⊢ᴵ[T] some (ω ▹ φ)) e).mp h
    · intro h f w
      rw [Rewriting.app_all]
      apply all_intro
      have e₁ : (Rew.free.comp (Rew.bind w f).q : Rew L ℕ (0 + k + 1) ℕ 0) =
          Rew.bind (&0 :> fun i ↦ Rew.shift (w i)) fun x ↦ Rew.shift (f x) := by
        ext x
        · cases x using Fin.cases <;> simp [Rew.comp_app]
        · simp [Rew.comp_app]
      have e₂ : Rew.shift.comp (Rew.rewrite f) = Rew.rewrite fun x ↦ Rew.shift (f x) := by
        ext x <;> simp [Rew.comp_app]
      replace h : Γ.map (Rew.shift.comp (Rew.rewrite f) ▹ ·) ⊢ᴵ[T]
          some ((Rew.free.comp (Rew.bind w f).q : Rew L ℕ (0 + k + 1) ℕ 0) ▹ φ) := by
        rw [e₁, e₂]
        exact h _ _
      simpa [Rewriting.shifts, TransitiveRewriting.comp_app] using h

/-- The universal closure of a proposition derivable from `T` is derivable from `T`. -/
lemma derivable_allClosure_fixitr (h : 0 ⊢ᴵ[T] some φ) :
    ∀ m, 0 ⊢ᴵ[T] some (∀¹* (Rew.fixitr 0 m ▹ φ))
  |     0 => by simpa
  | m + 1 => by
    rw [LawfulSyntacticRewriting.allClosure_fixitr]
    apply all_intro
    simpa [Rewriting.shifts] using derivable_allClosure_fixitr h m

end Theoryᵢ.Derivable

namespace Theoryᵢ

variable {T : Theoryᵢ L} {Γ : LJ.Sequent L} {φ : Propositionᵢ L} {σ : Sentenceᵢ L}

@[grind =]
lemma derivable_zero_iff : 0 ⊢ᴵ[T] some (σ : Propositionᵢ L) ↔ T ⊢ σ := by
  constructor
  · rintro ⟨Δ, hΔ, ⟨d⟩⟩
    exact ⟨⟨Δ, hΔ, d.cast (by simp) rfl⟩⟩
  · rintro ⟨⟨Δ, hΔ, d⟩⟩
    exact ⟨Δ, hΔ, ⟨d.cast (by simp) rfl⟩⟩

@[grind =]
lemma lj_derivable_image_iff :
    LJ.Derivable (Rewriting.emb '' T) φ ↔ 0 ⊢ᴵ[T] some φ := by
  constructor
  · rintro ⟨Δ, hΔ, ⟨d⟩⟩
    obtain ⟨Θ, hΘ, rfl⟩ : ∃ Θ : Multiset (Sentenceᵢ L),
        (∀ τ ∈ Θ, τ ∈ T) ∧ Θ.map Rewriting.emb = Δ := by
      clear d
      induction Δ using Multiset.induction_on with
      | empty => exact ⟨0, by simp, by simp⟩
      | cons ψ Δ ih =>
        obtain ⟨Θ, hΘ, rfl⟩ := ih fun θ hθ ↦ hΔ θ (Multiset.mem_cons_of_mem hθ)
        obtain ⟨τ, hτ, rfl⟩ := hΔ ψ (Multiset.mem_cons_self ψ _)
        exact ⟨τ ::ₘ Θ, by simpa using ⟨hτ, hΘ⟩, by simp⟩
    exact ⟨Θ, hΘ, ⟨d.cast (by simp) rfl⟩⟩
  · rintro ⟨Δ, hΔ, ⟨d⟩⟩
    use Δ.map Rewriting.emb
    and_intros
    · intro ψ hψ
      obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hψ
      exact Set.mem_image_of_mem _ (hΔ τ hτ)
    · exact ⟨d.cast (by simp) rfl⟩

/-- A theory proves a sentence if and only if the sentence is derivable in `LJ` from the axioms of
the theory. -/
@[grind =]
lemma provable_iff_derivable :
    T ⊢ σ ↔ LJ.Derivable (Rewriting.emb '' T) (σ : Propositionᵢ L) :=
  derivable_zero_iff.symm.trans lj_derivable_image_iff.symm

instance : Entailment.StrongCut (Theoryᵢ L) (Theoryᵢ L) where
  cut hT h := by
    rw [provable_iff_derivable] at h ⊢
    apply h.trans
    rintro _ ⟨σ, hσ, rfl⟩
    exact provable_iff_derivable.mp (hT hσ)

/-- If a sequent is derivable and the instances of its antecedent at closed terms are provable, then
so is the instance of its succedent. -/
@[grind .]
lemma provable_of_derivable (f : ℕ → ClosedSemiterm L 0) (h : Γ ⊢ᴵ[T] some φ)
    (hΓ : ∀ γ ∈ Γ, T ⊢ Rew.bind ![] f ▹ γ) : T ⊢ Rew.bind ![] f ▹ φ := by
  rw [← derivable_zero_iff, emb_bind_eq_rewrite]
  apply Derivable.cut_derivable (Δ := Γ.map (Rew.rewrite (Rew.emb ∘ f) ▹ ·))
  · intro ψ hψ
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hψ
    rw [← emb_bind_eq_rewrite, derivable_zero_iff]
    exact hΓ γ hγ
  · simpa using h.rewrite (Rew.emb ∘ f)

/-- A universal closure of a formula without free variables is derivable from the empty sequent if
its instance at pairwise distinct free variables is. -/
@[grind →]
lemma Derivable.allClosure_of_subst_fvar {k : ℕ} {φ : Semisentenceᵢ L k}
    (h : 0 ⊢ᴵ[T] some ((Rewriting.emb φ : Semipropositionᵢ L k) ⇜ fun i ↦ &(i : ℕ))) :
    0 ⊢ᴵ[T] some (∀¹* (Rewriting.emb φ : Semipropositionᵢ L k)) := by
  rw [← lj_derivable_image_iff] at h ⊢
  apply h.allClosure_of_subst_fvar
  intro ψ hψ
  obtain ⟨σ, _, rfl⟩ := hψ
  simp

@[grind =]
lemma univCl_iff : 0 ⊢ᴵ[T] some (φ.univCl : Propositionᵢ L) ↔ 0 ⊢ᴵ[T] some φ := by
  constructor
  · intro h
    exact lj_derivable_image_iff.mp <| LJ.Derivable.of_univCl <| lj_derivable_image_iff.mpr h
  · intro h
    rw [Semiformulaᵢ.emb_univCl]
    exact Derivable.derivable_allClosure_fixitr h _

/-! ### Rules under universal closures -/

section

variable {n : ℕ} {φ ψ χ : Semisentenceᵢ L n}

lemma provable_allClosure_iff :
    T ⊢ ∀¹* φ ↔
      0 ⊢ᴵ[T] some ((Rewriting.emb φ : Semipropositionᵢ L n) ⇜ fun i : Fin n ↦ &(i : ℕ)) := by
  rw [← derivable_zero_iff, Rewriting.emb_allClosure]
  exact ⟨fun h ↦ h.subst_of_allClosure _, .allClosure_of_subst_fvar⟩

/-- A theory which proves the universal closure of `φ` proves the closure of `φ` under every
assignment of variables and terms to its free variables. -/
lemma provable_allClosure_of_univCl {φ : Propositionᵢ L} (h : T ⊢ φ.univCl)
    (ω : Rew L ℕ 0 Empty n) : T ⊢ ∀¹* (ω ▹ φ) := by
  rw [← derivable_zero_iff, univCl_iff] at h
  rw [provable_allClosure_iff]
  let ω' : Rew L ℕ 0 ℕ 0 := (Rew.subst fun i : Fin n ↦ &(i : ℕ)).comp (Rew.emb.comp ω)
  have e : Rew.rewrite (fun x ↦ ω' &x) = ω' := by
    ext x
    · exact x.elim0
    · simp
  have h' : 0 ⊢ᴵ[T] some (Rew.rewrite (fun x ↦ ω' &x) ▹ φ) := h.rewrite _
  simpa only [e, ω', Rewriting.subst, Rewriting.emb, TransitiveRewriting.comp_app] using h'

lemma provable_allClosure_and_iff : T ⊢ ∀¹* (φ ⋏ ψ) ↔ T ⊢ ∀¹* φ ∧ T ⊢ ∀¹* ψ := by
  simp only [provable_allClosure_iff, Rewriting.subst, LogicalConnective.HomClass.map_and]
  exact ⟨fun h ↦ ⟨h.and_left, h.and_right⟩, fun ⟨h₁, h₂⟩ ↦ h₁.and_intro h₂⟩

@[grind →]
lemma provable_allClosure_imp_trans (h₁ : T ⊢ ∀¹* (φ 🡒 ψ)) (h₂ : T ⊢ ∀¹* (ψ 🡒 χ)) :
    T ⊢ ∀¹* (φ 🡒 χ) := by
  simp only [provable_allClosure_iff, Rewriting.subst, LogicalConnective.HomClass.map_imply]
    at h₁ h₂ ⊢
  exact .imply_intro <| (h₂.of_empty _).mp <| (h₁.of_empty _).mp <| .assumption 0 _

lemma provable_allClosure_subst {m : ℕ} (h : T ⊢ ∀¹* φ) (w : Fin n → ClosedSemiterm L m) :
    T ⊢ ∀¹* (φ ⇜ w) := by
  rw [← derivable_zero_iff, Rewriting.emb_allClosure] at h
  rw [provable_allClosure_iff]
  convert h.subst_of_allClosure fun i ↦ Rew.subst (fun i : Fin m ↦ &(i : ℕ)) (Rew.emb (w i)) using 2
  simp only [Rewriting.subst, Rewriting.emb, ← TransitiveRewriting.comp_app]
  exact congrArg (· ▹ φ) <| Rew.ext _ _ (fun i ↦ by simp [Rew.comp_app]) fun x ↦ x.elim

lemma provable_allClosure_imp_imp_iff : T ⊢ ∀¹* (φ ⋏ ψ 🡒 χ) ↔ T ⊢ ∀¹* (φ 🡒 ψ 🡒 χ) := by
  simp only [provable_allClosure_iff, Rewriting.subst, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and]
  constructor
  · intro h
    apply Derivable.imply_intro
    apply Derivable.imply_intro
    exact (h.of_empty _).mp <| .and_intro (.of_mem (by simp)) (.of_mem (by simp))
  · intro h
    apply Derivable.imply_intro
    apply ((h.of_empty _).mp _).mp _
    · exact (Derivable.assumption _ _).and_left
    · exact (Derivable.assumption _ _).and_right

lemma provable_allClosure_imp_and_iff :
    T ⊢ ∀¹* (φ 🡒 ψ ⋏ χ) ↔ T ⊢ ∀¹* (φ 🡒 ψ) ∧ T ⊢ ∀¹* (φ 🡒 χ) := by
  simp only [provable_allClosure_iff, Rewriting.subst, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and]
  constructor
  · intro h
    have h' := (h.of_empty _).mp (.assumption 0 _)
    exact ⟨h'.and_left.imply_intro, h'.and_right.imply_intro⟩
  · rintro ⟨h₁, h₂⟩
    exact (((h₁.of_empty _).mp (.assumption 0 _)).and_intro
      ((h₂.of_empty _).mp (.assumption 0 _))).imply_intro

lemma provable_allClosure_imp_all_iff {ψ : Semisentenceᵢ L (n + 1)} :
    T ⊢ ∀¹* ((φ ⇜ fun i ↦ #i.succ) 🡒 ψ) ↔ T ⊢ ∀¹* (φ 🡒 ∀¹ ψ) := by
  constructor
  · intro h
    rw [← derivable_zero_iff, Rewriting.emb_allClosure] at h
    replace h := h.subst_of_allClosure (&0 :> fun i ↦ &(i + 1))
    rw [provable_allClosure_iff]
    simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply, Rewriting.app_all] at h ⊢
    apply Derivable.imply_intro
    apply Derivable.all_intro
    convert (h.of_empty _).mp (.of_mem ?_) using 2
    · simp only [← TransitiveRewriting.comp_app]
      congr 2
      ext x
      · cases x using Fin.cases <;> simp [Rew.comp_app]
      · exact x.elim
    · apply Multiset.mem_map.mpr
      use (Rew.subst fun i : Fin n ↦ &(i : ℕ)) ▹ (Rewriting.emb φ : Semipropositionᵢ L n)
      constructor
      · simp
      simp only [Rewriting.shift, ← TransitiveRewriting.comp_app]
      congr 2
      ext x
      · simp [Rew.comp_app]
      · exact x.elim
  · intro h
    rw [← derivable_zero_iff, Rewriting.emb_allClosure] at h
    replace h := h.subst_of_allClosure fun i ↦ &(i + 1)
    rw [provable_allClosure_iff]
    simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply, Rewriting.app_all] at h ⊢
    apply Derivable.imply_intro
    have h₁ := ((h.of_empty _).mp (.assumption 0 _)).all_elim &0
    convert h₁ using 2
    · congr 1
      simp only [← TransitiveRewriting.comp_app]
      congr 2
      ext x
      · simp [Rew.comp_app]
      · exact x.elim
    · simp only [Rewriting.subst, ← TransitiveRewriting.comp_app]
      congr 2
      ext x
      · cases x using Fin.cases <;> simp [Rew.comp_app]
      · exact x.elim

end

end Theoryᵢ

end FFL.FirstOrder
