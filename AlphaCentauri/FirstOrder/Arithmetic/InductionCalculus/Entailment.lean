module

public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Basic
public import AlphaCentauri.FirstOrder.LJ.Entailment

@[expose] public section
/-!
# Reasoning with the sentences provable in `InductionCalculus`

The sentences provable in `𝐋𝐉𝐈[T, D]` form an intuitionistic entailment relation, closed under
instantiation of quantifiers by closed terms.
-/

namespace FFL.FirstOrder.Arithmetic.InductionCalculus

open FFL.Entailment LJ.Derivation

variable {𝓢 : InductionCalculus} {σ τ : Sentenceᵢ ℒₒᵣ}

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

instance : Entailment.Int 𝓢 := .ofLJ 𝓢 provable_of_lj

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

end FFL.FirstOrder.Arithmetic.InductionCalculus
