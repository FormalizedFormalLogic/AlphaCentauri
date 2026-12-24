module

public import AlphaCentauri.FirstOrder.Arithmetic.Basic
public import AlphaCentauri.FirstOrder.Tarski.Intuitionistic
public import Foundation.FirstOrder.Arithmetic.Schemata

@[expose] public section
/-!
# An intuitionistic sequent calculus with an induction rule

LJ over `ℒₒᵣ` together with a leaf for the axioms of a base
theory `T` and an induction rule for the formulas of a class `D`, and its soundness in the Tarski
structures satisfying `T` and induction for `D`. The pair `𝐋𝐉𝐈[T, D]` is a proof system for
sentences.
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting

/-- The system `InductionCalculus`, given by a base theory and the class of formulas for which the
induction rule is available. -/
structure InductionCalculus where
  /-- The base theory. -/
  theory : ArithmeticTheoryᵢ
  /-- The formulas for which the induction rule is available. -/
  inductionClass : Semiformulaᵢ ℒₒᵣ ℕ 1 → Prop

@[inherit_doc]
notation "𝐋𝐉𝐈[" T ", " D "]" => InductionCalculus.mk T D

namespace InductionCalculus

/-- Derivations in `𝓢`: Foundation's LJ for `ℒₒᵣ`, together with a leaf for
the axioms of its base theory and an induction rule for the formulas of its induction class. -/
inductive Derivation (𝓢 : InductionCalculus) :
    LJ.Sequent ℒₒᵣ → LJ.Head ℒₒᵣ → Type
  | axm {σ : Sentenceᵢ ℒₒᵣ} (h : σ ∈ 𝓢.theory) : Derivation 𝓢 0 (some ↑σ)
  | ind {Γ} (φ : Semiformulaᵢ ℒₒᵣ ℕ 1) (hφ : 𝓢.inductionClass φ) (t) :
      Derivation 𝓢 Γ (some (φ/[‘0’])) →
      Derivation 𝓢 (Γ⁺ + ⦃free φ⦄) (some ((shift φ)/[‘&0 + 1’])) →
      Derivation 𝓢 Γ (some (φ/[t]))
  | identity {k} (R : (ℒₒᵣ).Rel k) (v) : Derivation 𝓢 ⦃rel R v⦄ (some (rel R v))
  | cut {φ Γ Δ Ξ} :
      Derivation 𝓢 Γ (some φ) → Derivation 𝓢 (Δ + ⦃φ⦄) Ξ → Derivation 𝓢 (Γ + Δ) Ξ
  | contraction {Γ Ξ φ} : Derivation 𝓢 (Γ + ⦃φ, φ⦄) Ξ → Derivation 𝓢 (Γ + ⦃φ⦄) Ξ
  | weakening {Γ Ξ φ} : Derivation 𝓢 Γ Ξ → Derivation 𝓢 (Γ + ⦃φ⦄) Ξ
  | weakeningRight {Γ φ} : Derivation 𝓢 Γ none → Derivation 𝓢 Γ (some φ)
  | verum : Derivation 𝓢 0 (some ⊤)
  | falsum : Derivation 𝓢 ⦃⊥⦄ none
  | positiveImply {Γ φ ψ} : Derivation 𝓢 (Γ + ⦃φ⦄) (some ψ) → Derivation 𝓢 Γ (some (φ 🡒 ψ))
  | negativeImply {Γ Δ Ξ φ ψ} :
      Derivation 𝓢 Γ (some φ) → Derivation 𝓢 (Δ + ⦃ψ⦄) Ξ → Derivation 𝓢 (Γ + Δ + ⦃φ 🡒 ψ⦄) Ξ
  | positiveAnd {Γ φ ψ} :
      Derivation 𝓢 Γ (some φ) → Derivation 𝓢 Γ (some ψ) → Derivation 𝓢 Γ (some (φ ⋏ ψ))
  | negativeAnd {Γ Ξ φ ψ} : Derivation 𝓢 (Γ + ⦃φ, ψ⦄) Ξ → Derivation 𝓢 (Γ + ⦃φ ⋏ ψ⦄) Ξ
  | positiveOrLeft {Γ φ ψ} : Derivation 𝓢 Γ (some φ) → Derivation 𝓢 Γ (some (φ ⋎ ψ))
  | positiveOrRight {Γ φ ψ} : Derivation 𝓢 Γ (some ψ) → Derivation 𝓢 Γ (some (φ ⋎ ψ))
  | negativeOr {Γ Ξ φ ψ} :
      Derivation 𝓢 (Γ + ⦃φ⦄) Ξ → Derivation 𝓢 (Γ + ⦃ψ⦄) Ξ → Derivation 𝓢 (Γ + ⦃φ ⋎ ψ⦄) Ξ
  | positiveForall {Γ φ} : Derivation 𝓢 Γ⁺ (some (free φ)) → Derivation 𝓢 Γ (some (∀¹ φ))
  | negativeForall {Γ Ξ φ} {t : Term ℒₒᵣ ℕ} :
      Derivation 𝓢 (Γ + ⦃φ/[t]⦄) Ξ → Derivation 𝓢 (Γ + ⦃∀¹ φ⦄) Ξ
  | positiveExists {Γ φ} {t : Term ℒₒᵣ ℕ} :
      Derivation 𝓢 Γ (some (φ/[t])) → Derivation 𝓢 Γ (some (∃¹ φ))
  | negativeExists {Γ Ξ φ} :
      Derivation 𝓢 (Γ⁺ + ⦃free φ⦄) (LJ.Head.shift Ξ) → Derivation 𝓢 (Γ + ⦃∃¹ φ⦄) Ξ

@[inherit_doc]
notation:45 Γ:46 " ⊢ᴵ[" 𝓢 "]! " Ξ:46 => Derivation 𝓢 Γ Ξ

/-- `Γ ⊢ᴵ[𝓢] Ξ` says that the sequent is derivable in `𝓢`. -/
def Derivable (𝓢 : InductionCalculus) (Γ : LJ.Sequent ℒₒᵣ) (Ξ : LJ.Head ℒₒᵣ) : Prop :=
  Nonempty (Γ ⊢ᴵ[𝓢]! Ξ)

@[inherit_doc]
notation:45 Γ:46 " ⊢ᴵ[" 𝓢 "] " Ξ:46 => Derivable 𝓢 Γ Ξ

instance : Entailment InductionCalculus (Sentenceᵢ ℒₒᵣ) := ⟨fun 𝓢 σ ↦ 0 ⊢ᴵ[𝓢] some ↑σ⟩

/-- `𝓢` proves a sentence if and only if the sentence is derivable from the empty sequent. -/
@[grind =]
lemma provable_iff_derivable {𝓢 : InductionCalculus} {σ : Sentenceᵢ ℒₒᵣ} :
    𝓢 ⊢ σ ↔ 0 ⊢ᴵ[𝓢] some ↑σ :=
  Iff.rfl

namespace Derivation

variable {𝓢 : InductionCalculus} {Γ Δ : LJ.Sequent ℒₒᵣ}
  {Ξ Λ : LJ.Head ℒₒᵣ} {φ : Propositionᵢ ℒₒᵣ}

def cast (d : Γ ⊢ᴵ[𝓢]! Ξ) (seq : Γ = Δ := by abel) (heq : Ξ = Λ := by simp) :
    Δ ⊢ᴵ[𝓢]! Λ := seq ▸ heq ▸ d

/-- Every `LJ` derivation is a derivation in `𝓢`. -/
def ofLJ {Γ Ξ} : (Γ ⊢ᴸᴶ¹ Ξ) → Γ ⊢ᴵ[𝓢]! Ξ
  | .identity R v => identity R v
  | .cut d₁ d₂ => (ofLJ d₁).cut (ofLJ d₂)
  | .contraction d => (ofLJ d).contraction
  | .weakening d => (ofLJ d).weakening
  | .weakeningRight d => (ofLJ d).weakeningRight
  | .verum => verum
  | .falsum => falsum
  | .positiveImply d => (ofLJ d).positiveImply
  | .negativeImply d₁ d₂ => (ofLJ d₁).negativeImply (ofLJ d₂)
  | .positiveAnd d₁ d₂ => (ofLJ d₁).positiveAnd (ofLJ d₂)
  | .negativeAnd d => (ofLJ d).negativeAnd
  | .positiveOrLeft d => (ofLJ d).positiveOrLeft
  | .positiveOrRight d => (ofLJ d).positiveOrRight
  | .negativeOr d₁ d₂ => (ofLJ d₁).negativeOr (ofLJ d₂)
  | .positiveForall d => (ofLJ d).positiveForall
  | .negativeForall d => (ofLJ d).negativeForall
  | .positiveExists d => (ofLJ d).positiveExists
  | .negativeExists d => (ofLJ d).negativeExists

def cutOne (d₁ : Γ ⊢ᴵ[𝓢]! some φ) (d₂ : ⦃φ⦄ ⊢ᴵ[𝓢]! Ξ) : Γ ⊢ᴵ[𝓢]! Ξ :=
  cast (cut (Δ := 0) d₁ (cast d₂ (by simp) rfl)) (by simp) rfl

def negativeNeg (d : Γ ⊢ᴵ[𝓢]! some φ) : Γ + ⦃(∼φ : Propositionᵢ ℒₒᵣ)⦄ ⊢ᴵ[𝓢]! none :=
  cast (negativeImply (Δ := 0) (ψ := ⊥) d (cast falsum (by simp) rfl)) (by simp [neg_def]) rfl

/-! ## Soundness -/

/-- `𝐋𝐉𝐈[T, D]` is sound for the Tarski structures in which the classical readings of the
axioms of `T` are true and induction holds for the formulas of `D`. -/
theorem sound {M : Type*} [Nonempty M] [Tarski.Structure ℒₒᵣ M]
    (hT : M↓[ℒₒᵣ] ⊧* 𝓢.theory.toClassical)
    (hD : ∀ φ, 𝓢.inductionClass φ → M↓[ℒₒᵣ] ⊧ .univCl (succInd φᶜ))
    {Γ Ξ} : (d : Γ ⊢ᴵ[𝓢]! Ξ) → (f : ℕ → M) → (∀ φ ∈ Γ, φᶜ.Eval ![] f) →
      Ξ.elim False (·ᶜ.Eval ![] f)
  | axm h, f, _ => by
      simpa [models_iff, Matrix.empty_eq] using Theoryᵢ.models_toClassical_iff.mp hT _ h
  | ind (Γ := Γ) φ hφ t d₀ d, f, hΓ => by
      have key := by
        simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
          Matrix.constant_eq_singleton] using hD φ hφ
      suffices ∀ x, φᶜ.Eval ![x] f by
        simpa [Matrix.constant_eq_singleton] using this (t.val ![] f)
      apply key f
      · simpa [Matrix.constant_eq_singleton] using sound hT hD d₀ f hΓ
      · intro a ha
        have := sound hT hD d (a :>ₙ f) fun χ hχ ↦ by
          rcases Multiset.mem_add.mp hχ with hχ | hχ
          · rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
            simpa using hΓ ψ hψ
          · obtain rfl : χ = free φ := by simpa using hχ
            simpa [Matrix.empty_eq, Matrix.constant_eq_singleton] using ha
        simpa [Semiterm.val_operator, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton,
          Matrix.empty_eq] using this
  | identity R v, f, hΓ => hΓ _ (by simp)
  | cut dφ d, f, hΓ => by
      obtain ⟨hΓ, hΔ⟩ := Multiset.forall_mem_add.mp hΓ
      exact sound hT hD d f <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa using sound hT hD dφ f hΓ⟩
  | contraction d, f, hΓ =>
      sound hT hD d f (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, and_self] using hΓ)
  | weakening d, f, hΓ => sound hT hD d f fun φ hφ ↦ hΓ φ (Multiset.mem_add.mpr (Or.inl hφ))
  | weakeningRight d, f, hΓ => (sound hT hD d f hΓ).elim
  | verum, _, _ => by simp
  | falsum, _, hΓ => by simpa using hΓ (⊥ : Propositionᵢ ℒₒᵣ) (by simp)
  | positiveImply d, f, hΓ => Semiformula.eval_toClassical_imp.mpr fun hφ ↦
      sound hT hD d f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
  | negativeImply dφ dψ, f, hΓ => by
      obtain ⟨⟨hΓ, hΔ⟩, hi⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      exact sound hT hD dψ f <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa using (Semiformula.eval_toClassical_imp.mp hi) (sound hT hD dφ f hΓ)⟩
  | positiveAnd dφ dψ, f, hΓ => ⟨sound hT hD dφ f hΓ, sound hT hD dψ f hΓ⟩
  | negativeAnd d, f, hΓ =>
      sound hT hD d f (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom,
        Multiset.insert_eq_cons, Multiset.forall_mem_cons, toClassical_and,
        LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, and_assoc] using hΓ)
  | positiveOrLeft d, f, hΓ => Or.inl <| sound hT hD d f hΓ
  | positiveOrRight d, f, hΓ => Or.inr <| sound hT hD d f hΓ
  | negativeOr dφ dψ, f, hΓ => by
      obtain ⟨hΓ, hφ | hψ⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, toClassical_or,
        LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq] using hΓ)
      · exact sound hT hD dφ f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
      · exact sound hT hD dψ f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hψ⟩
  | positiveForall (φ := φ) d, f, hΓ => Semiformula.eval_all.mpr fun x ↦ by
      have := sound hT hD d (x :>ₙ f) fun χ hχ ↦ by
        rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
        simpa using hΓ ψ hψ
      simpa [Matrix.empty_eq] using this
  | negativeForall (t := t) d, f, hΓ => by
      obtain ⟨hΓ, hAll⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, toClassical_all,
        Semiformula.eval_all] using hΓ)
      exact sound hT hD d f <| Multiset.forall_mem_add.mpr ⟨hΓ, by
        simpa [Matrix.constant_eq_singleton] using hAll (t.val ![] f)⟩
  | positiveExists (t := t) d, f, hΓ =>
      Semiformula.eval_ex.mpr ⟨t.val ![] f, by
        simpa [Matrix.constant_eq_singleton] using sound hT hD d f hΓ⟩
  | negativeExists (φ := φ) (Ξ := Ξ) d, f, hΓ => by
      obtain ⟨hΓ, x, hx⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, toClassical_exs,
        Semiformula.eval_ex] using hΓ)
      have hd := sound hT hD d (x :>ₙ f) (fun χ hχ ↦ by
        rcases Multiset.mem_add.mp hχ with hχ | hχ
        · rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
          simpa using hΓ ψ hψ
        · have : χ = free φ := by simpa using hχ
          simpa [this, Matrix.empty_eq] using hx)
      cases Ξ with
      | none => exact hd
      | some ψ => simpa [LJ.Head.shift] using hd

end Derivation

/-- `𝐋𝐉𝐈[T, D]` proves the theorems of `T`. -/
@[grind .]
lemma provable_of_provable {T : ArithmeticTheoryᵢ} {D : Semiformulaᵢ ℒₒᵣ ℕ 1 → Prop}
    {σ : Sentenceᵢ ℒₒᵣ} (h : T ⊢ σ) : 𝐋𝐉𝐈[T, D] ⊢ σ := by
  obtain ⟨Δ, hΔ, d⟩ := h
  suffices ∀ (Δ : Multiset (Sentenceᵢ ℒₒᵣ)) (Ξ), (∀ π ∈ Δ, π ∈ T) →
      Δ.map (emb (ξ := ℕ)) ⊢ᴵ[𝐋𝐉𝐈[T, D]] Ξ → 0 ⊢ᴵ[𝐋𝐉𝐈[T, D]] Ξ from this Δ _ hΔ ⟨.ofLJ d⟩
  intro Δ Ξ
  induction Δ using Multiset.induction_on with
  | empty => exact fun _ h ↦ h
  | cons π Δ ih =>
    intro hΔ ⟨d⟩
    exact ih (fun π' hπ' ↦ hΔ π' (by simp [hπ']))
      ⟨(Derivation.cut (Γ := 0) (Δ := Δ.map emb) (.axm (hΔ π (by simp)))
        (d.cast (by simp [← Multiset.add_atom_eq_cons]) rfl)).cast (by simp) rfl⟩

end InductionCalculus

end FFL.FirstOrder.Arithmetic
