module

public import AlphaCentauri.FirstOrder.LJ.Induction.Basic
public import Foundation.Propositional.Entailment.Int

@[expose] public section
/-!
# Reasoning with the sentences provable in `LJI`

The sentences provable in `𝐋𝐉𝐈[T, D]` form an intuitionistic entailment relation, closed under
instantiation of quantifiers by closed terms.
-/

namespace FFL.FirstOrder.Arithmetic.LJI

open FFL.Entailment LJ.Derivation

variable {𝓢 : LJI} {σ τ : Sentenceᵢ ℒₒᵣ}

lemma provable_of_lj (d : 0 ⊢ᴸᴶ¹ some (σ : Propositionᵢ ℒₒᵣ)) : 𝓢 ⊢ σ := ⟨.ofLJ d⟩

@[grind .]
lemma provable_of_mem (h : σ ∈ 𝓢.theory) : 𝓢 ⊢ σ := ⟨.axm h⟩

@[grind →]
lemma provable_imply_of_derivable
    (h : ⦃(σ : Propositionᵢ ℒₒᵣ)⦄ ⊢ᴵ[𝓢] some (τ : Propositionᵢ ℒₒᵣ)) : 𝓢 ⊢ σ 🡒 τ := by
  obtain ⟨d⟩ := h
  have e : 0 ⊢ᴵ[𝓢]! some ((σ : Propositionᵢ ℒₒᵣ) 🡒 τ) :=
    Derivation.positiveImply (d.cast (by simp) rfl)
  exact ⟨e.cast rfl (by simp)⟩

instance : ModusPonens 𝓢 where
  mdp {σ τ} := fun ⟨d₁⟩ ⟨d₂⟩ ↦
    have h : 0 + ⦃(τ : Propositionᵢ ℒₒᵣ)⦄ ⊢ᴵ[𝓢]! some (τ : Propositionᵢ ℒₒᵣ) :=
      (Derivation.ofLJ (eta (τ : Propositionᵢ ℒₒᵣ))).cast (by simp) rfl
    have e : ⦃(σ : Propositionᵢ ℒₒᵣ) 🡒 τ⦄ ⊢ᴵ[𝓢]! some (τ : Propositionᵢ ℒₒᵣ) :=
      (Derivation.negativeImply (Γ := 0) d₂ h).cast (by simp) rfl
    ⟨(d₁.cast rfl (by simp)).cutOne e⟩

instance : Entailment.Int 𝓢 where
  neg_equiv {σ} := provable_of_lj <| by
    simp only [Axioms.NegEquiv, LogicalConnective.iff, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_bot,
      Semiformulaᵢ.neg_def]
    generalize (σ : Propositionᵢ ℒₒᵣ) = a
    have h : 0 ⊢ᴸᴶ¹ some ((a 🡒 ⊥) 🡒 (a 🡒 ⊥)) :=
      positiveImply ((eta (a 🡒 ⊥)).cast (by simp) rfl)
    exact positiveAnd h h
  verum := provable_of_lj <| LJ.Derivation.verum.cast rfl (by simp)
  implyK {σ τ} := provable_of_lj <| by
    simp only [Axioms.ImplyK, LogicalConnective.HomClass.map_imply]
    generalize (σ : Propositionᵢ ℒₒᵣ) = a, (τ : Propositionᵢ ℒₒᵣ) = b
    have h : 0 + ⦃a⦄ + ⦃b⦄ ⊢ᴸᴶ¹ some a :=
      ((eta a).weakening (φ := b)).cast (by simp)
    exact positiveImply (positiveImply h)
  implyS {σ τ χ} := provable_of_lj <| by
    simp only [Axioms.ImplyS, LogicalConnective.HomClass.map_imply]
    generalize (σ : Propositionᵢ ℒₒᵣ) = a, (τ : Propositionᵢ ℒₒᵣ) = b,
      (χ : Propositionᵢ ℒₒᵣ) = c
    let Γ : LJ.Sequent ℒₒᵣ := 0 + ⦃a 🡒 b 🡒 c⦄ + ⦃a 🡒 b⦄ + ⦃a⦄
    have h₁ : Γ ⊢ᴸᴶ¹ some (a 🡒 b 🡒 c) :=
      (((eta (a 🡒 b 🡒 c)).weakening (φ := a 🡒 b)).weakening (φ := a)).cast (by simp [Γ]) rfl
    have h₂ : Γ ⊢ᴸᴶ¹ some (a 🡒 b) :=
      (((eta (a 🡒 b)).weakening (φ := a 🡒 b 🡒 c)).weakening (φ := a)).cast
        (by simp only [Γ, zero_add]; abel) rfl
    have h₃ : Γ ⊢ᴸᴶ¹ some a :=
      (((eta a).weakening (φ := a 🡒 b 🡒 c)).weakening (φ := a 🡒 b)).cast
        (by simp only [Γ, zero_add]; abel) rfl
    exact positiveImply <| positiveImply <| positiveImply <|
      modusPonens (modusPonens h₁ h₃) (modusPonens h₂ h₃)
  and₁ {σ τ} := provable_of_lj <| by
    simp only [Axioms.AndElim₁, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and]
    generalize (σ : Propositionᵢ ℒₒᵣ) = a, (τ : Propositionᵢ ℒₒᵣ) = b
    have h : 0 + ⦃a ⋏ b⦄ ⊢ᴸᴶ¹ some (a ⋏ b) := (eta (a ⋏ b)).cast (by simp) rfl
    exact positiveImply (andLeft h)
  and₂ {σ τ} := provable_of_lj <| by
    simp only [Axioms.AndElim₂, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and]
    generalize (σ : Propositionᵢ ℒₒᵣ) = a, (τ : Propositionᵢ ℒₒᵣ) = b
    have h : 0 + ⦃a ⋏ b⦄ ⊢ᴸᴶ¹ some (a ⋏ b) := (eta (a ⋏ b)).cast (by simp) rfl
    exact positiveImply (andRight h)
  and₃ {σ τ} := provable_of_lj <| by
    simp only [Axioms.AndInst, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and]
    generalize (σ : Propositionᵢ ℒₒᵣ) = a, (τ : Propositionᵢ ℒₒᵣ) = b
    have h₁ : 0 + ⦃a⦄ + ⦃b⦄ ⊢ᴸᴶ¹ some a := ((eta a).weakening (φ := b)).cast (by simp) rfl
    have h₂ : 0 + ⦃a⦄ + ⦃b⦄ ⊢ᴸᴶ¹ some b :=
      ((eta b).weakening (φ := a)).cast (by simp [add_comm]) rfl
    exact positiveImply (positiveImply (positiveAnd h₁ h₂))
  or₁ {σ τ} := provable_of_lj <| by
    simp only [Axioms.OrInst₁, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_or]
    generalize (σ : Propositionᵢ ℒₒᵣ) = a, (τ : Propositionᵢ ℒₒᵣ) = b
    have h : 0 + ⦃a⦄ ⊢ᴸᴶ¹ some a := (eta a).cast (by simp) rfl
    exact positiveImply (positiveOrLeft h)
  or₂ {σ τ} := provable_of_lj <| by
    simp only [Axioms.OrInst₂, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_or]
    generalize (σ : Propositionᵢ ℒₒᵣ) = a, (τ : Propositionᵢ ℒₒᵣ) = b
    have h : 0 + ⦃b⦄ ⊢ᴸᴶ¹ some b := (eta b).cast (by simp) rfl
    exact positiveImply (positiveOrRight h)
  or₃ {σ τ χ} := provable_of_lj <| by
    simp only [Axioms.OrElim, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_or]
    generalize (σ : Propositionᵢ ℒₒᵣ) = a, (τ : Propositionᵢ ℒₒᵣ) = b,
      (χ : Propositionᵢ ℒₒᵣ) = c
    let Γ : LJ.Sequent ℒₒᵣ := 0 + ⦃a 🡒 c⦄ + ⦃b 🡒 c⦄
    have h₁ : Γ + ⦃a⦄ ⊢ᴸᴶ¹ some c := by
      have i : Γ + ⦃a⦄ ⊢ᴸᴶ¹ some (a 🡒 c) :=
        (((eta (a 🡒 c)).weakening (φ := b 🡒 c)).weakening (φ := a)).cast (by simp [Γ]) rfl
      have j : Γ + ⦃a⦄ ⊢ᴸᴶ¹ some a :=
        (((eta a).weakening (φ := a 🡒 c)).weakening (φ := b 🡒 c)).cast
          (by simp only [Γ, zero_add]; abel) rfl
      exact modusPonens i j
    have h₂ : Γ + ⦃b⦄ ⊢ᴸᴶ¹ some c := by
      have i : Γ + ⦃b⦄ ⊢ᴸᴶ¹ some (b 🡒 c) :=
        (((eta (b 🡒 c)).weakening (φ := a 🡒 c)).weakening (φ := b)).cast
          (by simp only [Γ, zero_add]; abel) rfl
      have j : Γ + ⦃b⦄ ⊢ᴸᴶ¹ some b :=
        (((eta b).weakening (φ := a 🡒 c)).weakening (φ := b 🡒 c)).cast
          (by simp only [Γ, zero_add]; abel) rfl
      exact modusPonens i j
    exact positiveImply <| positiveImply <| positiveImply <| negativeOr h₁ h₂
  efq {σ} := provable_of_lj <| by
    simp only [Axioms.EFQ, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_bot]
    generalize (σ : Propositionᵢ ℒₒᵣ) = a
    have h : 0 + ⦃⊥⦄ ⊢ᴸᴶ¹ some a := LJ.Derivation.falsum.weakeningRight.cast (by simp) rfl
    exact positiveImply h

/-! ## Quantifiers -/

/-- A universal sentence implies each of its instances at closed terms. -/
@[simp, grind .]
lemma provable_all_imply (φ : Semisentenceᵢ ℒₒᵣ 1) (t : ClosedSemiterm ℒₒᵣ 0) :
    𝓢 ⊢ (∀¹ φ) 🡒 φ/[t] := provable_of_lj <| by
  simp only [LogicalConnective.HomClass.map_imply, Rewriting.app_all, Rew.q_emb,
    Rewriting.emb_subst_eq_subst_coe₁]
  apply positiveImply
  exact (negativeForall (Γ := 0) (t := Rew.emb t) ((eta _).cast (by simp) rfl))

/-- Each instance of a formula at a closed term implies its existential closure. -/
@[simp, grind .]
lemma provable_imply_exs (φ : Semisentenceᵢ ℒₒᵣ 1) (t : ClosedSemiterm ℒₒᵣ 0) :
    𝓢 ⊢ φ/[t] 🡒 ∃¹ φ := provable_of_lj <| by
  simp only [LogicalConnective.HomClass.map_imply, Rewriting.app_exs, Rew.q_emb,
    Rewriting.emb_subst_eq_subst_coe₁]
  apply positiveImply
  exact positiveExists (t := Rew.emb t) ((eta _).cast (by simp) rfl)

@[grind .]
lemma provable_subst_of_provable_all {φ : Semisentenceᵢ ℒₒᵣ 1} (h : 𝓢 ⊢ ∀¹ φ)
    (t : ClosedSemiterm ℒₒᵣ 0) : 𝓢 ⊢ φ/[t] := provable_all_imply φ t ⨀ h

@[grind .]
lemma provable_exs_of_provable_subst {φ : Semisentenceᵢ ℒₒᵣ 1} (t : ClosedSemiterm ℒₒᵣ 0)
    (h : 𝓢 ⊢ φ/[t]) : 𝓢 ⊢ ∃¹ φ := provable_imply_exs φ t ⨀ h

/-- The instances of a universal closure at closed terms are provable. -/
@[grind .]
lemma provable_subst_of_provable_allClosure {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k} (h : 𝓢 ⊢ ∀¹* φ)
    (w : Fin k → ClosedSemiterm ℒₒᵣ 0) : 𝓢 ⊢ φ ⇜ w := by
  induction k with
  | zero =>
    have : φ ⇜ w = φ := by
      rw [Subsingleton.elim w ![]]
      simp [Rewriting.subst]
    rwa [this]
  | succ k ih =>
    have h' := ih (φ := ∀¹ φ) h fun i ↦ w i.succ
    simp only [Rewriting.subst, Rewriting.app_all] at h'
    have := provable_subst_of_provable_all h' (w 0)
    rw [Rewriting.subst, ← TransitiveRewriting.comp_app] at this
    have e : (Rew.subst ![w 0]).comp (Rew.subst fun i ↦ w i.succ).q = Rew.subst w := by
      ext x
      · cases x using Fin.cases <;> simp [Rew.comp_app]
      · exact x.elim
    rwa [e] at this

end FFL.FirstOrder.Arithmetic.LJI
