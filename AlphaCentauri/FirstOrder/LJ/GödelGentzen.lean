module

public import AlphaCentauri.FirstOrder.LJ.Theory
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
    Semiformula.Eval b f φᴺᶜ ↔ Semiformula.Eval b f φ := by
  induction φ using Semiformula.rec' <;> simp [*, Function.comp_def, or_iff_not_imp_left]

@[simp, grind =]
lemma Semiformula.doubleNegation_allClosure {L : Language} {ξ : Type*} {k : ℕ}
    (φ : Semiformula L ξ k) : (∀¹* φ)ᴺ = ∀¹* φᴺ := by
  induction k with
  | zero => simp
  | succ k ih => simp [allClosure_succ, ih]

variable {L : Language} [L.DecidableEq] {T : Theory L} {T' : Theoryᵢ L} {σ : Sentence L}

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
        simp [LK.Sequent.doubleNegation, Multiset.tilde_def, Multiset.map_map, add_comm])
    exact (cutOne (positiveNeg d) (negDoubleNegation' _).1).cast rfl (by simp)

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
    simpa [Matrix.empty_eq] using models_theory_iff.mp hT π hπ
  simpa [Matrix.empty_eq] using this

@[grind =]
theorem Theory.provable_iff_doubleNegation : T ⊢ σ ↔ T.doubleNegation ⊢ σᴺ :=
  ⟨Theory.provable_doubleNegation, Theory.provable_of_doubleNegation⟩

@[grind =]
theorem Theory.unprovable_falsum_iff_doubleNegation : T ⊬ ⊥ ↔ T.doubleNegation ⊬ ⊥ := by
  simpa using (Theory.provable_iff_doubleNegation (T := T) (σ := ⊥)).not

/-- The negative translation of an implication is interderivable with the implication of the
negative translations. -/
@[grind =]
lemma Theoryᵢ.Derivable.doubleNegation_imply_iff {Γ : LJ.Sequent L} {φ ψ : Proposition L} :
    Γ ⊢ᴵ[T'] some (φ 🡒 ψ)ᴺ ↔ Γ ⊢ᴵ[T'] some (φᴺ 🡒 ψᴺ) := by
  rw [Semiformula.doubleNegation_imply]
  constructor
  · intro h
    apply Derivable.imply_intro
    apply Derivable.trans_lj _ (dneOfNegative (Semiformula.doubleNegation_isNegative ψ))
    apply Derivable.imply_intro
    apply (h.of_subset fun _ h ↦ by simp [h]).mp
    apply Derivable.and_intro _ (.assumption _ _)
    exact (Derivable.of_mem (by simp)).trans_lj (negDoubleNegation' φ).2
  · intro h
    apply Derivable.imply_intro
    have hA : Γ + ⦃∼(∼φ)ᴺ ⋏ ∼ψᴺ⦄ ⊢ᴵ[T'] some (∼(∼φ)ᴺ ⋏ ∼ψᴺ) := .assumption _ _
    exact hA.and_right.mp <| (h.weaken _).mp <| hA.and_left.trans_lj (negDoubleNegation' φ).1

omit [L.DecidableEq] in
@[simp, grind .]
lemma Theoryᵢ.provable_toIntuitionistic_imp_doubleNegation (σ : Sentence L) :
    T' ⊢ σⁱ 🡒 σᴺ := by
  have d := LJ.Derivation.doubleNegationOfToIntuitionistic (Rewriting.emb σ : Proposition L)
  rw [← Semiformula.emb_doubleNegation, Semiformula.toIntuitionistic_emb] at d
  apply derivable_zero_iff.mp
  rw [LogicalConnective.HomClass.map_imply]
  apply Derivable.imply_intro
  exact .of_lj <| d.cast (by simp) rfl

omit [L.DecidableEq] in
/-- A theory proves every theorem of a theory whose axioms it proves. -/
lemma Theoryᵢ.Proof.cut {T U : Theoryᵢ L} {σ : Sentenceᵢ L} (h : ∀ π ∈ U, T ⊢ π) :
    U ⊢ σ → T ⊢ σ := by
  rintro ⟨Δ, hΔ, d⟩
  apply derivable_zero_iff.mp
  apply Derivable.cut_derivable (Δ := Δ.map Rewriting.emb) _ (.of_lj <| d.cast (by simp) rfl)
  simpa [derivable_zero_iff] using fun π hπ ↦ h π (hΔ π hπ)

/-- A theory proves the negative translation of the classical reading of each of its axioms with
coherent antecedents. -/
@[grind →]
lemma Theoryᵢ.provable_doubleNegation_toClassical {U : Theoryᵢ L} {π : Sentenceᵢ L} (hπ : π ∈ U)
    (h : π.HasCoherentAntecedents) : U ⊢ (πᶜ)ᴺ := by
  exact ⟨⦃π⦄, by simpa using hπ,
    (LJ.Derivation.ofHasCoherentAntecedents (Rewriting.emb π) (by simpa using h)).cast
      (by simp) (by simp)⟩

/-- An intuitionistic theory `U` which proves the negative translation of the classical reading of
each of its axioms, and whose classical reading has the same models as a classical theory `T`,
proves the negative translations of exactly the theorems of `T`. -/
theorem provable_iff_doubleNegation_of_models {L : Language.{u}} [L.DecidableEq] {T : Theory L}
    {U : Theoryᵢ L} {σ : Sentence L} (hU : ∀ π ∈ U, U ⊢ (πᶜ)ᴺ)
    (hT : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M],
      M↓[L] ⊧* T ↔ M↓[L] ⊧* U.toClassical) :
    T ⊢ σ ↔ U ⊢ σᴺ := by
  constructor
  · intro h
    have h' : U.toClassical ⊢ σ := by
      apply Theory.Proof.small_complete
      apply consequence_iff.mpr
      intro M _ _ hU'
      simpa using Theory.Proof.sound_proposition h ((hT M).mpr hU')
    apply Theoryᵢ.Proof.cut _ (Theory.provable_doubleNegation h')
    rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
    exact hU π hπ
  · rintro ⟨b⟩
    apply Theory.Proof.small_complete
    apply consequence_iff.mpr
    intro M _ _ hM
    simpa using Theoryᵢ.models_toClassical_of_provable ⟨b⟩ ((hT M).mp hM)

theorem unprovable_falsum_iff_of_models {L : Language.{u}} [L.DecidableEq] {T : Theory L}
    {U : Theoryᵢ L} (hU : ∀ π ∈ U, U ⊢ (πᶜ)ᴺ)
    (hT : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M],
      M↓[L] ⊧* T ↔ M↓[L] ⊧* U.toClassical) :
    T ⊬ ⊥ ↔ U ⊬ ⊥ := by
  simpa using (provable_iff_doubleNegation_of_models (σ := ⊥) hU hT).not

/-- An intuitionistic theory `U` whose axioms have coherent antecedents, and whose classical
reading has the same models as a classical theory `T`, proves the negative translations of exactly
the theorems of `T`. -/
theorem provable_iff_doubleNegation_of_hasCoherentAntecedents {L : Language.{u}} [L.DecidableEq]
    {T : Theory L} {U : Theoryᵢ L} {σ : Sentence L} (hU : ∀ π ∈ U, π.HasCoherentAntecedents)
    (hT : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M],
      M↓[L] ⊧* T ↔ M↓[L] ⊧* U.toClassical) :
    T ⊢ σ ↔ U ⊢ σᴺ :=
  provable_iff_doubleNegation_of_models
    (fun π hπ ↦ Theoryᵢ.provable_doubleNegation_toClassical hπ (hU π hπ)) hT

theorem unprovable_falsum_iff_of_hasCoherentAntecedents {L : Language.{u}} [L.DecidableEq]
    {T : Theory L} {U : Theoryᵢ L} (hU : ∀ π ∈ U, π.HasCoherentAntecedents)
    (hT : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M],
      M↓[L] ⊧* T ↔ M↓[L] ⊧* U.toClassical) :
    T ⊬ ⊥ ↔ U ⊬ ⊥ := by
  simpa using (provable_iff_doubleNegation_of_hasCoherentAntecedents (σ := ⊥) hU hT).not

end FFL.FirstOrder
