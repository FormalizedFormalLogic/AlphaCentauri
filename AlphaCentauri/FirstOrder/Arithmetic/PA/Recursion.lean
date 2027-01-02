module

public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Hierarchy
public import AlphaCentauri.FirstOrder.Arithmetic.PA.Induction
public import Foundation.FirstOrder.Arithmetic.HFS.Seq

/-!
# Comprehension and recursion for definable predicates and functions in models of `𝗣𝗔`
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Peano

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Every initial segment of a definable set is coded. -/
lemma exists_mem_iff {P : V → Prop} (hP : ℒₒᵣ-predicate P) (a : V) :
    ∃ s : V, ∀ x < a, x ∈ s ↔ P x := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨m, hm⟩ := Bounding.Hierarchy.exists_level ℬ[<, ℒₒᵣ] φ
  have : Fact (1 ≤ m + 1) := ⟨by omega⟩
  obtain ⟨s, -, hs⟩ := finset_comprehension (Γ := 𝚺) (m := m + 1) (P := P)
    ((Bounding.definable_of_hierarchy ((hm 𝚺).mono m.le_succ) id).of_iff fun v ↦ (hφ v).symm) a
  exact ⟨s, hs⟩

/-! ## Recursion -/

/-- `y` is the sequence of the first `n + 1` values of the function given by recursion from `a`
by `F`. -/
private def IsRecursionSequence (F : V → V → V) (y a n : V) : Prop :=
  Seq y ∧ lh y = n + 1 ∧ a = znth y 0 ∧ ∀ i < n, znth y (i + 1) = F i (znth y i)

variable {F : V → V → V} {a n m y z : V}

private lemma IsRecursionSequence.znth_eq (hy : IsRecursionSequence F y a n)
    (hz : IsRecursionSequence F z a m) (i : V) : i ≤ n → i ≤ m → znth y i = znth z i := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [← hy.2.2.1, ← hz.2.2.1]
  case succ i ih =>
    intro hn hm
    replace hn : i < n := succ_le_iff_lt.mp hn
    replace hm : i < m := succ_le_iff_lt.mp hm
    rw [hy.2.2.2 i hn, hz.2.2.2 i hm, ih hn.le hm.le]

private lemma IsRecursionSequence.exists_succ (hy : IsRecursionSequence F y a n) :
    ∃ z, IsRecursionSequence F z a (n + 1) := by
  obtain ⟨hy, hlh, h₀, hs⟩ := hy
  let b := F n (znth y n)
  have h₁ := hy.seqCons b
  have h₂ {i : V} (hi : i ≤ n) : znth (y ⁀' b) i = znth y i :=
    h₁.znth_eq_of_mem <| Seq.subset_seqCons _ _ <| hy.znth <| hlh ▸ lt_succ_iff_le.mpr hi
  have h₃ : znth (y ⁀' b) (n + 1) = b :=
    h₁.znth_eq_of_mem (by simpa [hlh] using Seq.mem_seqCons y b)
  use y ⁀' b, h₁, by simp [hy, hlh], by rw [h₂ zero_le, ← h₀]
  intro i hi
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
  · rw [h₂ (succ_le_iff_lt.mpr hi), h₂ hi.le, hs i hi]
  · rw [h₃, h₂ le_rfl]

/-- The formula defining the function given by recursion from `a` by the function that `φ`
defines. -/
noncomputable def recursionDef (φ : ArithmeticSemisentence 3) : ArithmeticSemisentence 3 :=
  “z a n. ∃ y, !seqDef y ∧ !lhDef (n + 1) y ∧ !znthDef a y 0 ∧
    (∀ i < n, ∃ b, !znthDef b y i ∧ ∃ c, !znthDef c y (i + 1) ∧ !φ c i b) ∧ !znthDef z y n”

/-- A definable function can be iterated along the model. -/
theorem exists_recursion {φ : ArithmeticSemisentence 3} [hF : ℒₒᵣ-function₂[V] F via φ] :
    ∃ f : V → V → V, (ℒₒᵣ-function₂[V] f via recursionDef φ) ∧ (∀ a, f a 0 = a) ∧
      ∀ a n, f a (n + 1) = F n (f a n) := by
  have h (n : V) : ∀ a, ∃ y, IsRecursionSequence F y a n := by
    induction n using succ_induction
    · exact Defined.to_definable (φ := “n. ∀ a, ∃ y, !seqDef y ∧ !lhDef (n + 1) y ∧
        !znthDef a y 0 ∧ ∀ i < n, ∃ b, !znthDef b y i ∧ ∃ c, !znthDef c y (i + 1) ∧ !φ c i b”) <|
        .mk fun v ↦ by simp [IsRecursionSequence, eq_comm (b := lh _)]
    case zero =>
      intro a
      exact ⟨∅ ⁀' a, seq_empty.seqCons a, by simp,
        ((seq_empty.seqCons a).znth_eq_of_mem (by simp)).symm, by simp⟩
    case succ n ih =>
      intro a
      obtain ⟨y, hy⟩ := ih a
      exact hy.exists_succ
  choose y hy using h
  use fun a n ↦ znth (y n a) n
  and_intros
  · apply Defined.mk
    intro v
    suffices (∃ y, IsRecursionSequence F y (v 1) (v 2) ∧ v 0 = znth y (v 2)) ↔
        v 0 = znth (y (v 2) (v 1)) (v 2) by
      simpa [recursionDef, IsRecursionSequence, eq_comm (b := lh _), and_assoc] using this
    constructor
    · rintro ⟨z, hz, h⟩
      rw [h, hz.znth_eq (hy _ _) _ le_rfl le_rfl]
    · exact fun h ↦ ⟨_, hy _ _, h⟩
  · exact fun a ↦ (hy 0 a).2.2.1.symm
  · intro a n
    exact ((hy (n + 1) a).2.2.2 n (by simp)).trans <|
      congrArg (F n) <| (hy (n + 1) a).znth_eq (hy n a) n (by simp) le_rfl

end FFL.FirstOrder.Arithmetic.Peano

/-!
## Recursion along a model of `𝗣𝗔` by functions definable with parameters
-/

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
