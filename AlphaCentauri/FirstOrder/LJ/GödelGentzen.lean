module

public import AlphaCentauri.FirstOrder.LJ.ToClassical
public import AlphaCentauri.FirstOrder.Tarski.Intuitionistic
public import Foundation.FirstOrder.LJ.GoedelGentzen
public import Foundation.FirstOrder.LK.Completeness

@[expose] public section
/-! # Gödel–Gentzen negative translation of theories -/

namespace FFL.FirstOrder

universe u

@[simp, grind =]
lemma Semiformula.eval_doubleNegation {L : Language} {M : Type*} [Tarski.Structure L M]
    {ξ : Type*} {n : ℕ} {b : Fin n → M} {f : ξ → M} (φ : Semiformula L ξ n) :
    Semiformulaᵢ.Eval b f φᴺ ↔ Semiformula.Eval b f φ := by
  induction φ using Semiformula.rec' <;> simp [*, Function.comp_def, or_iff_not_imp_left]

@[simp, grind =]
lemma Semiformula.doubleNegation_allClosure {L : Language} {ξ : Type*} {k : ℕ}
    (φ : Semiformula L ξ k) : (∀¹* φ)ᴺ = ∀¹* φᴺ := by
  induction k with
  | zero => simp
  | succ k ih => simp [allClosure_succ, ih]

variable {L : Language} [L.DecidableEq] {T : Theory L} {σ : Sentence L}

open LJ.Derivation

def Theory.Proof.doubleNegation (b : T.Proof σ) : T.doubleNegation.Proof σᴺ where
  axioms := b.axioms.map Semiformula.doubleNegation
  axioms_mem π' h := by
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp h
    exact ⟨π, b.axioms_mem π hπ, rfl⟩
  derivation := by
    have d := LK.Derivation.gödelGentzen b.derivation
    have d : (b.axioms.map Semiformula.doubleNegation).map Rewriting.emb +
        ⦃(∼(Rewriting.emb σ : Proposition L))ᴺ⦄ ⊢ᴸᴶ¹ (⊥ : Propositionᵢ L) :=
      d.cast (by
        simp [LK.Sequent.doubleNegation, Multiset.tilde_def, Multiset.map_map,
          Semiformula.emb_doubleNegation, add_comm])
    exact (cutOne (positiveNeg d) (negDoubleNegation' _).1).cast rfl
      (by simp [Semiformula.emb_doubleNegation])

@[grind →]
lemma Theory.provable_doubleNegation (h : T ⊢ σ) : T.doubleNegation ⊢ σᴺ :=
  let ⟨b⟩ := h; ⟨b.doubleNegation⟩

omit [L.DecidableEq] in
@[grind →]
lemma Theory.provable_of_doubleNegation (h : T.doubleNegation ⊢ σᴺ) : T ⊢ σ := by
  apply Theory.Proof.small_complete
  apply consequence_iff.mpr
  intro M _ _ hT
  obtain ⟨b⟩ := h
  have := LJ.Derivation.sound_tarski b.derivation (fun _ ↦ Classical.arbitrary M) fun φ hφ ↦ by
    obtain ⟨π', hπ', rfl⟩ := Multiset.mem_map.mp hφ
    obtain ⟨π, hπ, rfl⟩ := b.axioms_mem π' hπ'
    simpa [Matrix.empty_eq, models_iff] using models_theory_iff.mp hT π hπ
  simpa [Matrix.empty_eq, models_iff] using this

@[grind =]
theorem Theory.provable_iff_doubleNegation : T ⊢ σ ↔ T.doubleNegation ⊢ σᴺ :=
  ⟨Theory.provable_doubleNegation, Theory.provable_of_doubleNegation⟩

@[grind =]
theorem Theory.unprovable_falsum_iff_doubleNegation : T ⊬ ⊥ ↔ T.doubleNegation ⊬ ⊥ := by
  simpa using (Theory.provable_iff_doubleNegation (T := T) (σ := ⊥)).not

omit [L.DecidableEq] in
/-- A theory proves every theorem of a theory whose axioms it proves. -/
lemma Theoryᵢ.Proof.cut {T U : Theoryᵢ L} {σ : Sentenceᵢ L} (h : ∀ π ∈ U, T ⊢ π) :
    U ⊢ σ → T ⊢ σ := by
  suffices ∀ (Γ Δ : Multiset (Sentenceᵢ L)), (∀ π ∈ Γ, π ∈ U) → (∀ π ∈ Δ, π ∈ T) →
      Nonempty (Δ.map Rewriting.emb + Γ.map Rewriting.emb ⊢ᴸᴶ¹ (σ : Propositionᵢ L)) →
      T ⊢ σ by
    rintro ⟨Γ, hΓ, d⟩
    exact this Γ 0 hΓ (by simp) ⟨d.cast (by simp) rfl⟩
  intro Γ
  induction Γ using Multiset.induction_on with
  | empty => exact fun Δ _ hΔ ⟨d⟩ ↦ ⟨Δ, hΔ, d.cast (by simp) rfl⟩
  | cons π Γ ih =>
    intro Δ hΓ hΔ ⟨d⟩
    obtain ⟨Θ, hΘ, e⟩ := h π (hΓ π (by simp))
    exact ih (Θ + Δ) (fun π' hπ' ↦ hΓ π' (by simp [hπ'])) (by simp_all; grind)
      ⟨(LJ.Derivation.cut (φ := (π : Propositionᵢ L)) (Γ := Θ.map Rewriting.emb)
        (Δ := Δ.map Rewriting.emb + Γ.map Rewriting.emb) e
        (d.cast (by simp [← Multiset.add_atom_eq_cons]; abel) rfl)).cast (by simp; abel) rfl⟩

/-- A theory proves the negative translation of the classical reading of each of its axioms with
coherent antecedents. -/
@[grind →]
lemma Theoryᵢ.provable_doubleNegation_toClassical {U : Theoryᵢ L} {π : Sentenceᵢ L} (hπ : π ∈ U)
    (h : π.HasCoherentAntecedents) : U ⊢ (πᶜ)ᴺ := by
  exact ⟨⦃π⦄, by simpa using hπ,
    (LJ.Derivation.ofHasCoherentAntecedents (Rewriting.emb π) (by simpa using h)).cast
      (by simp) (by simp [Semiformula.emb_doubleNegation])⟩

/-- An intuitionistic theory `U` which proves the negative translation of the classical reading of
each of its axioms, and whose classical reading has the same models as a classical theory `T`,
proves the negative translations of exactly the theorems of `T`. -/
theorem provable_iff_doubleNegation_of_models {L : Language.{u}} [L.DecidableEq] {T : Theory L}
    {U : Theoryᵢ L} {σ : Sentence L} (hU : ∀ π ∈ U, U ⊢ (πᶜ)ᴺ)
    (hT : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M],
      M↓[L] ⊧* T ↔ M ⊧ᵢ* U) :
    T ⊢ σ ↔ U ⊢ σᴺ := by
  constructor
  · intro h
    let T' : Theory L := Semiformulaᵢ.toClassical '' U
    have h' : T' ⊢ σ := by
      apply Theory.Proof.small_complete
      apply consequence_iff.mpr
      intro M _ _ hT'
      have : M↓[L] ⊧* T := (hT M).mpr fun π hπ ↦ by
        simpa [models_iff, Matrix.empty_eq] using models_theory_iff.mp hT' _ ⟨π, hπ, rfl⟩
      simpa [models_iff] using Theory.Proof.sound_proposition h this
    apply Theoryᵢ.Proof.cut _ (Theory.provable_doubleNegation h')
    rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
    exact hU π hπ
  · rintro ⟨b⟩
    apply Theory.Proof.small_complete
    apply consequence_iff.mpr
    intro M _ _ hM
    have hU' := (hT M).mp hM
    have := LJ.Derivation.sound_tarski b.derivation (fun _ ↦ Classical.arbitrary M)
      fun φ hφ ↦ by
        obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hφ
        simpa [Matrix.empty_eq] using hU' π (b.axioms_mem π hπ)
    simpa [Matrix.empty_eq, models_iff] using this

theorem unprovable_falsum_iff_of_models {L : Language.{u}} [L.DecidableEq] {T : Theory L}
    {U : Theoryᵢ L} (hU : ∀ π ∈ U, U ⊢ (πᶜ)ᴺ)
    (hT : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M],
      M↓[L] ⊧* T ↔ M ⊧ᵢ* U) :
    T ⊬ ⊥ ↔ U ⊬ ⊥ := by
  simpa using (provable_iff_doubleNegation_of_models (σ := ⊥) hU hT).not

/-- An intuitionistic theory `U` whose axioms have coherent antecedents, and whose classical
reading has the same models as a classical theory `T`, proves the negative translations of exactly
the theorems of `T`. -/
theorem provable_iff_doubleNegation_of_hasCoherentAntecedents {L : Language.{u}} [L.DecidableEq]
    {T : Theory L} {U : Theoryᵢ L} {σ : Sentence L} (hU : ∀ π ∈ U, π.HasCoherentAntecedents)
    (hT : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M],
      M↓[L] ⊧* T ↔ M ⊧ᵢ* U) :
    T ⊢ σ ↔ U ⊢ σᴺ :=
  provable_iff_doubleNegation_of_models
    (fun π hπ ↦ Theoryᵢ.provable_doubleNegation_toClassical hπ (hU π hπ)) hT

theorem unprovable_falsum_iff_of_hasCoherentAntecedents {L : Language.{u}} [L.DecidableEq]
    {T : Theory L} {U : Theoryᵢ L} (hU : ∀ π ∈ U, π.HasCoherentAntecedents)
    (hT : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M],
      M↓[L] ⊧* T ↔ M ⊧ᵢ* U) :
    T ⊬ ⊥ ↔ U ⊬ ⊥ := by
  simpa using (provable_iff_doubleNegation_of_hasCoherentAntecedents (σ := ⊥) hU hT).not

end FFL.FirstOrder
