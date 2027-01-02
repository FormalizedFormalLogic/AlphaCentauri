module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Computability.TuringDegree
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions

/-!
# Scott sets

- [Kay91]
-/

@[expose] public section

/-- A Scott set is a nonempty family of subsets of `ℕ` which is closed under the Boolean operations
and under relative recursion, and in which every infinite binary tree has an infinite path. A binary
tree is a set of lists of booleans closed under prefixes, and an infinite path in it is the set of
the initial segments of an infinite sequence `f`, all of which are in the tree. Both are in the
family through the codes of their elements.
- [Kay91, §13.1] -/
structure IsScottSet (𝒳 : Set (Set ℕ)) : Prop where
  nonempty : 𝒳.Nonempty
  union_mem {A B : Set ℕ} : A ∈ 𝒳 → B ∈ 𝒳 → A ∪ B ∈ 𝒳
  compl_mem {A : Set ℕ} : A ∈ 𝒳 → Aᶜ ∈ 𝒳
  mem_of_turingReducible {A B : Set ℕ} :
    A ∈ 𝒳 → TuringReducible (B.indicator 1 : ℕ → ℕ) (A.indicator 1 : ℕ → ℕ) → B ∈ 𝒳
  exists_path {T : Set (List Bool)} : (∀ s ∈ T, ∀ t, t <+: s → t ∈ T) → T.Infinite →
    Encodable.encode '' T ∈ 𝒳 → ∃ f : ℕ → Bool, (∀ n, (List.range n).map f ∈ T) ∧
      Encodable.encode '' Set.range (fun n ↦ (List.range n).map f) ∈ 𝒳

lemma IsScottSet.inter_mem {𝒳 : Set (Set ℕ)} (h : IsScottSet 𝒳) {A B : Set ℕ} (hA : A ∈ 𝒳)
    (hB : B ∈ 𝒳) : A ∩ B ∈ 𝒳 := by
  rw [← compl_compl (A ∩ B), Set.compl_inter]
  exact h.compl_mem <| h.union_mem (h.compl_mem hA) (h.compl_mem hB)

/-- Every infinite binary tree has an infinite path: a weak form of Kőnig's lemma. -/
lemma exists_forall_range_map_mem {T : Set (List Bool)} (hT : ∀ s ∈ T, ∀ t, t <+: s → t ∈ T)
    (hT' : T.Infinite) : ∃ f : ℕ → Bool, ∀ n, (List.range n).map f ∈ T := by
  let K (n : ℕ) : Set (ℕ → Bool) := {f | (List.range n).map f ∈ T}
  suffices (⋂ n, K n).Nonempty by simpa [K, Set.Nonempty] using this
  have hK (n : ℕ) : IsClosed (K n) := by
    have h : K n = (fun f (i : Fin n) ↦ f i) ⁻¹' {g | List.ofFn g ∈ T} := by
      ext f
      simp [K, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, Function.comp_def]
    rw [h]
    exact (isClosed_discrete _).preimage (by fun_prop)
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ _ _
    (hK 0).isCompact hK
  · intro n f hf
    apply hT _ hf
    rw [List.range_succ, List.map_append]
    exact List.prefix_append _ _
  · intro n
    obtain ⟨s, hs, hn⟩ : ∃ s ∈ T, n ≤ s.length := by
      by_contra! h
      exact hT' <| (List.finite_length_lt Bool _).subset h
    use fun i ↦ s.getD i false
    have h : (List.range n).map (fun i ↦ s.getD i false) = s.take n := by
      apply List.ext_getElem <;> grind
    exact hT s hs _ (h ▸ s.take_prefix n)
