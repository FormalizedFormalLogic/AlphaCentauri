module

public import AlphaCentauri.FirstOrder.Arithmetic.Definability.RecursiveIn
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Saturation
public import AlphaCentauri.ToMathlib.Computability.ScottSet
public import Mathlib.Data.Set.Finite.List

/-!
# The standard system as a Scott set
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Encodable (encode)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The vector `v` has the entry `1` at the positions belonging to `s`, and `0` at the others. -/
private def IsPrefix (s v : M) : Prop := ∀ i < len v, (i ∈ s ∧ v.[i] = 1) ∨ (i ∉ s ∧ v.[i] = 0)

private instance : 𝚺ᴬ₁-Relation (IsPrefix : M → M → Prop) := by
  unfold IsPrefix
  definability

private lemma isPrefix_encode {f : ℕ → Bool} {s : M} {n : ℕ} (h : ∀ i < n, (i : M) ∈ s ↔ f i) :
    IsPrefix s (encode ((List.range n).map f) : M) := by
  intro i hi
  obtain ⟨i, rfl⟩ := eq_nat_of_lt_nat (hi.trans_eq (len_natCast_encode _))
  replace hi : i < n := by simpa using hi
  rw [nth_natCast_encode _ (by simpa using hi), h i hi]
  cases hfi : f i <;> simp [hfi]

private lemma IsPrefix.eq_encode {f : ℕ → Bool} {s v : M} (hv : IsPrefix s v)
    (h : ∀ i : ℕ, (i : M) ∈ s ↔ f i) {n : ℕ} (hn : len v = n) :
    v = encode ((List.range n).map f) := by
  have h₁ : len v = len (encode ((List.range n).map f) : M) := by simp [hn]
  apply nth_ext h₁
  intro i hi
  have h₂ := hv i hi
  have h₃ := isPrefix_encode (fun i _ ↦ h i) i (h₁ ▸ hi)
  grind

/-- If `t` codes an infinite binary tree, then for some `s` it contains, for every standard `n`, the
vector of length `n` that has the entry `1` exactly at the positions belonging to `s`. -/
private lemma exists_forall_isPrefix [IsNonstandard M] {T : Set (List Bool)}
    (hT : ∀ s ∈ T, ∀ t, t <+: s → t ∈ T) (hT' : T.Infinite) {t : M}
    (ht : ∀ l : List Bool, (encode l : M) ∈ t ↔ l ∈ T) :
    ∃ s : M, ∀ n : ℕ, ∃ v ∈ t, len v = n ∧ IsPrefix s v := by
  obtain ⟨s, hs⟩ := exists_forall_of_mem_standardSystem (M := M) (S := Set.univ) (m := 0)
    (R := fun s n ↦ ∃ v ∈ t, len v = n ∧ IsPrefix s v) (by definability)
    (mem_standardSystem_of_computablePred <| by simp) <| by
      intro F _
      obtain ⟨l, hl, hFl⟩ : ∃ l ∈ T, F.sup id ≤ l.length := by
        by_contra! h
        exact hT' <| (List.finite_length_lt Bool _).subset h
      obtain ⟨s, hs⟩ := mem_standardSystem_of_finite (V := M) (S := {i | l.getD i false}) <|
        (Set.finite_lt_nat l.length).subset <| by
          intro i
          grind
      use s
      intro n hn
      use encode ((List.range n).map fun i ↦ l.getD i false)
      and_intros
      · apply (ht _).mpr
        have h₁ : n ≤ l.length := (Finset.le_sup (f := id) hn).trans hFl
        have h₂ : (List.range n).map (fun i ↦ l.getD i false) = l.take n := by
          apply List.ext_getElem <;> grind
        exact hT l hl _ (h₂ ▸ l.take_prefix n)
      · simp
      · apply isPrefix_encode
        intro i _
        rw [← mem_codedSet, hs]
        simp
  exact ⟨s, fun n ↦ hs n <| Set.mem_univ n⟩

/-- The standard system of a nonstandard model of `𝗣𝗔` is a Scott set.
- [Kay91, Theorem 13.2] -/
theorem isScottSet_standardSystem [IsNonstandard M] : IsScottSet (standardSystem M) where
  nonempty := Set.range_nonempty _
  union_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact setOf_mem_standardSystem (m := 0) (P := fun x : M ↦ x ∈ a ∨ x ∈ b) (by definability)
  compl_mem := by
    rintro _ ⟨a, rfl⟩
    exact setOf_mem_standardSystem (m := 0) (P := fun x : M ↦ x ∉ a) (by definability)
  mem_of_turingReducible := by
    intro A B hA h
    obtain ⟨P, hP, rfl⟩ := mem_standardSystem_iff_exists_definable.mp hA
    obtain ⟨R, hR, hRB⟩ := exists_definable_of_recursiveIn hP (RecursiveIn.iff_nat.mp h)
    apply mem_standardSystem_iff_exists_definable.mpr
    refine ⟨fun x ↦ R x 1, by definability, ?_⟩
    ext n
    have h₁ := hRB n _ (Part.mem_some _) 1
    by_cases hn : n ∈ B <;> simp_all
  exists_path := by
    classical
    intro T hT hT' ⟨t, ht⟩
    replace ht (l : List Bool) : (encode l : M) ∈ t ↔ l ∈ T := by
      rw [← mem_codedSet, ht]
      simp
    obtain ⟨s, hs⟩ := exists_forall_isPrefix hT hT' ht
    let f (i : ℕ) : Bool := decide ((i : M) ∈ s)
    have hf (i : ℕ) : (i : M) ∈ s ↔ f i := by simp [f]
    use f
    and_intros
    · intro n
      obtain ⟨v, hv, hn, hvs⟩ := hs n
      apply (ht _).mp
      rwa [← hvs.eq_encode hf hn]
    · apply Set.mem_of_eq_of_mem _ <| setOf_mem_standardSystem (m := 0) (P := IsPrefix s)
        (by definability)
      ext m
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact isPrefix_encode fun i _ ↦ hf i
      · intro hm
        obtain ⟨n, hn⟩ := eq_nat_of_le_nat (len_le (m : M))
        exact ⟨_, ⟨n, rfl⟩, Nat.cast_injective (R := M) (hm.eq_encode hf hn).symm⟩

end FFL.FirstOrder.Arithmetic
