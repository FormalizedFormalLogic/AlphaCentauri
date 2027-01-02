module

public import AlphaCentauri.FirstOrder.Arithmetic.PA.Induction
public import Foundation.FirstOrder.Arithmetic.HFS.Seq

/-!
# Recursion along a model of `𝗣𝗔` by functions definable with parameters
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Peano

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {F : V → V} {a n s t : V}

private instance : ℒₒᵣ-function₂[V] znth := Defined.to_definable ⟨znth_defined.df⟩

private instance : ℒₒᵣ-function₁[V] lh := Defined.to_definable ⟨lh_defined.df⟩

private instance : ℒₒᵣ-predicate[V] Seq := Defined.to_definable ⟨seq_defined.df⟩

/-- `s` is a sequence whose first `n + 1` values are `a`, `F a`, `F (F a)`, …. -/
private def IsIteration (F : V → V) (a n s : V) : Prop :=
  Seq s ∧ lh s = n + 1 ∧ znth s 0 = a ∧ ∀ i < n, znth s (i + 1) = F (znth s i)

private lemma IsIteration.znth_eq {m : V} (hs : IsIteration F a n s) (ht : IsIteration F a m t)
    (i : V) : i ≤ n → i ≤ m → znth s i = znth t i := by
  induction i using succ_induction with
  | hP => definability
  | zero => simp [hs.2.2.1, ht.2.2.1]
  | succ i ih =>
    intro hn hm
    replace hn : i < n := succ_le_iff_lt.mp hn
    replace hm : i < m := succ_le_iff_lt.mp hm
    rw [hs.2.2.2 i hn, ht.2.2.2 i hm, ih hn.le hm.le]

private lemma IsIteration.exists_succ (hs : IsIteration F a n s) :
    ∃ t, IsIteration F a (n + 1) t := by
  obtain ⟨hs, hlh, h₀, h⟩ := hs
  let b := F (znth s n)
  have h₁ := hs.seqCons b
  have h₂ {i : V} (hi : i ≤ n) : znth (s ⁀' b) i = znth s i :=
    h₁.znth_eq_of_mem <| Seq.subset_seqCons _ _ <| hs.znth <| hlh ▸ lt_succ_iff_le.mpr hi
  have h₃ : znth (s ⁀' b) (n + 1) = b :=
    h₁.znth_eq_of_mem (by simpa [hlh] using Seq.mem_seqCons s b)
  use s ⁀' b, h₁, by simp [hs, hlh], by rw [h₂ zero_le, h₀]
  intro i hi
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
  · rw [h₂ (succ_le_iff_lt.mpr hi), h₂ hi.le, h i hi]
  · rw [h₃, h₂ le_rfl]

/-- A function definable with parameters can be iterated along the model. -/
theorem exists_iterate (hF : ℒₒᵣ-function₁ F) (a : V) :
    ∃ f : V → V, (ℒₒᵣ-function₁ f) ∧ f 0 = a ∧ ∀ n, f (n + 1) = F (f n) := by
  have h (n : V) : ∃ s, IsIteration F a n s := by
    induction n using succ_induction with
    | hP =>
      unfold IsIteration
      definability
    | zero =>
      exact ⟨∅ ⁀' a, seq_empty.seqCons a, by simp,
        (seq_empty.seqCons a).znth_eq_of_mem (by simp), by simp⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      exact hs.exists_succ
  choose s hs using h
  use fun n ↦ znth (s n) n
  and_intros
  · have h₁ : ℒₒᵣ-relation fun z n : V ↦ ∃ s, IsIteration F a n s ∧ z = znth s n := by
      unfold IsIteration
      definability
    apply h₁.of_iff
    intro v
    constructor
    · exact fun h ↦ ⟨_, hs _, h⟩
    · rintro ⟨t, ht, h⟩
      exact h.trans <| ht.znth_eq (hs _) _ le_rfl le_rfl
  · exact (hs 0).2.2.1
  · intro n
    exact ((hs (n + 1)).2.2.2 n (by simp)).trans <|
      congrArg F <| (hs (n + 1)).znth_eq (hs n) n (by simp) le_rfl

end FFL.FirstOrder.Arithmetic.Peano
