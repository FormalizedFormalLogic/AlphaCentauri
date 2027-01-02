module

public import Foundation.FirstOrder.LK.FiniteModel

/-!
# Axiomatizability

Axiomatizability and finite axiomatizability of theories.
-/

@[expose] public section

namespace FFL.FirstOrder

open _root_.FFL.Entailment

variable {L : Language} {T U : Theory L}

/-- `T` is axiomatized by `U` through sentences satisfying `C`: every member of `U` satisfies `C`,
and `T` proves exactly the theorems of `U`.
- [HP98, Discussion III.2.28] -/
structure AxiomatizableBy (C : Sentence L → Prop) (T U : Theory L) : Prop where
  forall_mem : ∀ σ ∈ U, C σ
  equiv : T ≊ U

/-- `T` is axiomatized by the sentences satisfying `C`: some theory of such sentences proves
exactly the theorems of `T`. The axioms of `T` itself need not satisfy `C`.
- [HP98, Discussion III.2.28] -/
def Axiomatizable (C : Sentence L → Prop) (T : Theory L) : Prop :=
  ∃ U : Theory L, AxiomatizableBy C T U

/-- A theory axiomatized by sentences satisfying `C` is axiomatized by sentences satisfying `C'` if
every sentence of the first kind is logically equivalent to one of the second. -/
lemma Axiomatizable.of_provable_iff {C C' : Sentence L → Prop} (hT : Axiomatizable C T)
    (h : ∀ σ, C σ → ∃ τ, C' τ ∧ (∅ : Theory L) ⊢ σ 🡘 τ) : Axiomatizable C' T := by
  obtain ⟨U, hU, e⟩ := hT
  use {τ | C' τ ∧ T ⊢ τ}, fun _ hτ ↦ hτ.1
  apply Equiv.antisymm_iff.mpr
  constructor
  · apply e.le.trans
    apply WeakerThan.ofAxm!
    intro σ hσ
    obtain ⟨τ, hτ, hστ⟩ := h σ (hU σ hσ)
    have h₁ : T ⊢ σ := e.symm.le.pbl (by_axm hσ)
    have h₂ : T ⊢ σ 🡘 τ := Axiomatized.weakening (Set.empty_subset _) hστ
    have h₃ : {τ | C' τ ∧ T ⊢ τ} ⊢ σ 🡘 τ := Axiomatized.weakening (Set.empty_subset _) hστ
    exact K_right h₃ ⨀ by_axm (Set.mem_ofPred.mpr ⟨hτ, K_left h₂ ⨀ h₁⟩)
  · apply WeakerThan.ofAxm!
    exact fun hτ ↦ hτ.2

/-- `T` is finitely axiomatized by `U`: `U` is finite and proves exactly the theorems of `T`.
- [Lin97, Ch. 4 §1] -/
structure FiniteAxiomatizableBy (T U : Theory L) : Prop where
  finite : U.Finite
  equiv : T ≊ U

/-- A theory is finitely axiomatizable iff a finset of its axioms axiomatizes it.
- [Lin97, Ch. 4 §1]
- [HP98, Theorem I.2.52] -/
lemma finiteAxiomatizable_iff_exists_finset :
    FiniteAxiomatizable T ↔ ∃ F : Finset (Sentence L), ↑F ⊆ T ∧ T ≊ (↑F : Theory L) := by
  constructor
  · intro h
    obtain ⟨F, hsub, hfin, heq⟩ := Theory.finiteAxiomatizable_iff_exists_finite_subset.mp h
    exact ⟨hfin.toFinset, by simpa using hsub, by simpa using heq⟩
  · rintro ⟨F, _, heq⟩
    exact ⟨↑F, F.finite_toSet, heq.symm⟩

/-- The conjunction of a finset of sentences axiomatizes the theory of its members.
- [Lin97, Ch. 4 §1] -/
lemma equiv_singleton_Fconj (F : Finset (Sentence L)) :
    ({F.conj} : Theory L) ≊ (↑F : Theory L) := by
  classical
  apply Equiv.antisymm_iff.mpr
  and_intros <;> apply WeakerThan.ofAxm!
  · rintro σ (rfl : σ = F.conj)
    exact FConj_iff_forall_provable.mpr fun φ hφ ↦ Axiomatized.by_axm hφ
  · intro σ hσ
    exact mdp (left_Fconj_intro (show σ ∈ F by simpa using hσ)) (Axiomatized.by_axm rfl)

/-- A theory is finitely axiomatizable iff a single sentence axiomatizes it.
- [Lin97, Ch. 4 §1]
- [HP98, Theorem I.2.52] -/
lemma finiteAxiomatizable_iff_exists_sentence :
    FiniteAxiomatizable T ↔ ∃ σ : Sentence L, T ≊ ({σ} : Theory L) := by
  constructor
  · intro h
    obtain ⟨F, _, heq⟩ := finiteAxiomatizable_iff_exists_finset.mp h
    exact ⟨F.conj, heq.trans (equiv_singleton_Fconj F).symm⟩
  · rintro ⟨σ, heq⟩
    exact ⟨{σ}, by simp [AdjunctiveSet.Finite], heq.symm⟩

lemma FiniteAxiomatizableBy.finiteAxiomatizable (h : FiniteAxiomatizableBy T U) :
    FiniteAxiomatizable T := ⟨U, h.finite, h.equiv.symm⟩

/-- The single sentence that axiomatizes `T`: the conjunction of the finite theory `U`.
- [Lin97, Ch. 4 §1] -/
noncomputable def FiniteAxiomatizableBy.conj (h : FiniteAxiomatizableBy T U) : Sentence L :=
  h.finite.toFinset.conj

lemma FiniteAxiomatizableBy.equiv_singleton (h : FiniteAxiomatizableBy T U) :
    T ≊ ({h.conj} : Theory L) :=
  h.equiv.trans <| by
    have e : (↑h.finite.toFinset : Theory L) = U := by simp
    exact (e ▸ equiv_singleton_Fconj h.finite.toFinset).symm

/-- A theory fails to be finitely axiomatizable exactly when every finite subtheory of it is
strictly weaker.
- [Lin97, Ch. 4 §1]
- [HP98, Theorem I.2.52] -/
lemma not_finiteAxiomatizable_iff :
    ¬FiniteAxiomatizable T ↔ ∀ F : Theory L, F ⊆ T → F.Finite → F ⪱ T := by
  rw [Theory.finiteAxiomatizable_iff_exists_finite_subset]
  constructor
  · intro h F hsub hfin
    have hle : F ⪯ T := Theory.Proof.weakerThan_of_le hsub
    exact ⟨hle, fun hle' ↦ h ⟨F, hsub, hfin, Equiv.antisymm_iff.mpr ⟨hle', hle⟩⟩⟩
  · rintro h ⟨F, hsub, hfin, heq⟩
    exact (h F hsub hfin).notWT (Equiv.antisymm_iff.mp heq).1

end FFL.FirstOrder
