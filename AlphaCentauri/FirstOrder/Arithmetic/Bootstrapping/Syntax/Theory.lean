module

public import AlphaCentauri.ToMathlib.Computability.Halting
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.CraigTrick
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import Foundation.Meta.ClProver

/-!
# Recursively enumerable families of theories
-/

@[expose] public section

namespace FFL.FirstOrder.Theory

open FFL.Entailment

variable {L : Language}

instance [L.Encodable] [L.Primcodable] [L.LORDefinable] {T : Theory L} [T.RE] : T.theory.RE :=
  ⟨rePred_theory⟩

private lemma provable_iff_exists_list {T : Theory L} {σ : Sentence L} :
    T ⊢ σ ↔ ∃ l : List (Sentence L), (∀ π ∈ l, ∼π ∈ T) ∧ (∅ : Theory L) ⊢ l.foldr (· ⋎ ·) σ := by
  constructor
  · intro h
    obtain ⟨U, hUT, hfin, hσ⟩ := Compact.finite_provable h
    replace hUT : U ⊆ T := hUT
    clear h
    induction U, (Set.adjunctiveSet_finite_iff U).mp hfin using Set.Finite.induction_on
      generalizing σ with
    | empty => exact ⟨[], by simp, hσ⟩
    | @insert π U _ hU ih =>
      obtain ⟨hπ, hUT⟩ := Set.insert_subset_iff.mp hUT
      obtain ⟨l, hl, h⟩ := ih (by simpa using hU) (deduction hσ) hUT
      use l ++ [∼π]
      and_intros
      · simpa [or_imp, forall_and, hπ] using hl
      · simpa [Semiformula.imp_eq] using h
  · rintro ⟨l, hl, h⟩
    replace h : T ⊢ l.foldr (· ⋎ ·) σ := Axiomatized.weakening (Set.empty_subset T) h
    induction l with
    | nil => exact h
    | cons π l ih =>
      simp only [List.forall_mem_cons] at hl
      apply ih hl.2
      have h₁ : T ⊢ ∼π := by_axm hl.1
      have h₂ : T ⊢ π ⋎ l.foldr (· ⋎ ·) σ := h
      cl_prover [h₁, h₂]

/-- The theorems of the members of an r.e. family of theories form an r.e. relation. -/
lemma rePred_provable [L.Encodable] [L.Primcodable] [L.LORDefinable] {ι : Type*} [Primcodable ι]
    {T : ι → Theory L} (hT : REPred fun x : ι × Sentence L ↦ x.2 ∈ T x.1) :
    REPred fun x : ι × Sentence L ↦ T x.1 ⊢ x.2 := by
  have : (∅ : Theory L).RE := ⟨.const False⟩
  have h₁ : REPred fun x : (ι × Sentence L) × List (Sentence L) ↦ ∀ π ∈ x.2, ∼π ∈ T x.1.1 :=
    ((hT.comp <| Computable.fst.pair <| Sentence.computable_neg.comp .snd).forall_mem_list.comp <|
      (Primrec.list_map (f := fun x : (ι × Sentence L) × List (Sentence L) ↦ x.2)
        (g := fun x π ↦ (x.1.1, π)) .snd
        ((Primrec.fst.comp <| Primrec.fst.comp .fst).pair .snd)).to_comp).of_eq <| by simp
  have h₂ : REPred fun x : (ι × Sentence L) × List (Sentence L) ↦
      (∅ : Theory L) ⊢ x.2.foldr (· ⋎ ·) x.1.2 :=
    (rePred_theory (T := (∅ : Theory L))).comp <| Primrec.to_comp <|
      Primrec.list_foldr .snd (Primrec.snd.comp .fst) <|
        (Semiformula.primrec₂_or.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  exact (h₁.and h₂).projection.of_eq fun x ↦
    (provable_iff_exists_list (T := T x.1) (σ := x.2)).symm

end FFL.FirstOrder.Theory
