module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import AlphaCentauri.FirstOrder.Tarski.CompleteTheory
public import AlphaCentauri.ToMathlib.Computability.ScottSet

/-!
# Scott sets and completions of theories

A family of sets of natural numbers closed under union and relative recursion is a Scott set as soon
as each consistent theory in it has a complete consistent extension in it.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Encodable FFL.Entailment

/-! ## The theory of the paths in a tree -/

/-- The sentence `i < i`. Without axioms for `<`, these sentences are independent of each other. -/
private noncomputable def atom (i : ℕ) : ArithmeticSentence :=
  (.rel Language.LT.lt ![#0, #0] : ArithmeticSemisentence 1)/[i]

/-- `s` is an initial segment of the sequence of the truth values of the sentences `atom i`. -/
private noncomputable def branch (s : List Bool) : ArithmeticSentence :=
  s.length.rec ⊤ fun i σ ↦ (if s.getD i false then atom i else ∼atom i) ⋏ σ

/-- `branch s` for the code `n` of `s`, and `⊥` if `n` is not a code. -/
private noncomputable def branchOfCode (n : ℕ) : ArithmeticSentence :=
  (decode₂ (List Bool) n).elim ⊥ branch

/-- A valid sentence with a code not less than `n`. As part of an axiom it makes the set of the
codes of the axioms recursive in the tree. -/
private def tag : ℕ → ArithmeticSentence
  | 0 => ⊤
  | n + 1 => ⊤ ⋎ tag n

/-- The sequence of the truth values of the sentences `atom i` is a path in the tree `T`. -/
private noncomputable def pathTheory (T : Set (List Bool)) : ArithmeticTheory :=
  (fun n ↦ tag n ⋏ ∼branchOfCode n) '' (encode '' T)ᶜ

private lemma computable_branch : Computable branch := by
  have h₁ : Computable atom := Sentence.computable₂_subst_numeral.comp (.const _) .id
  have h₂ : Computable fun x : List Bool × ℕ × ArithmeticSentence ↦
      if x.1.getD x.2.1 false then atom x.2.1 else ∼atom x.2.1 :=
    (Computable.cond ((Primrec.list_getD false).to_comp.comp .fst (.comp .fst .snd))
      (h₁.comp <| .comp .fst .snd)
      (Sentence.computable_neg.comp <| h₁.comp <| .comp .fst .snd)).of_eq <| by
        simp [Bool.cond_eq_ite]
  exact Computable.nat_rec .list_length (.const _)
    (Semiformula.primrec₂_and.to_comp.comp h₂ (.comp .snd .snd)).to₂

private lemma computable_branchOfCode : Computable branchOfCode := by
  apply (Computable.option_casesOn Primrec.decode₂.to_comp (.const ⊥)
    (computable_branch.comp .snd).to₂).of_eq
  intro n
  rw [branchOfCode]
  cases decode₂ (List Bool) n <;> rfl

private lemma computable_tag : Computable tag := by
  apply (Computable.nat_rec (g := fun _ ↦ ⊤) (h := fun _ x ↦ ⊤ ⋎ x.2) .id (.const _)
    (Semiformula.primrec₂_or.to_comp.comp (.const _) (.comp .snd .snd)).to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (⊤ ⋎ ·) ih

private lemma le_encode_tag (n : ℕ) : n ≤ encode (tag n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.succ_le_succ
    exact ih.trans <| (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)

private lemma tag_injective : tag.Injective := by
  intro m n h
  induction m generalizing n with
  | zero => cases n <;> simp_all [tag]
  | succ m ih =>
    cases n with
    | zero => simp [tag] at h
    | succ n => exact congrArg (· + 1) <| ih <| by simpa [tag] using h

private lemma turingReducible_pathTheory (T : Set (List Bool)) :
    TuringReducible ((encode '' pathTheory T).indicator 1 : ℕ → ℕ)
      ((encode '' T).indicator 1 : ℕ → ℕ) := by
  rw [pathTheory, Set.image_image]
  apply (TuringReducible.indicator_image _ _ _).trans <| .indicator_compl _
  · exact Computable.encode.comp <| Semiformula.primrec₂_and.to_comp.comp computable_tag <|
      Sentence.computable_neg.comp computable_branchOfCode
  · intro m n h
    replace h := encode_injective h
    exact tag_injective <| by simp_all
  · intro n
    apply (le_encode_tag n).trans
    apply Nat.le_succ_of_le
    exact (Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _)

/-- Any truth values of the sentences `atom i` are possible: read `x < y` as `f x`. -/
private lemma exists_models_atom_iff (f : ℕ → Bool) :
    ∃ N : Tarski.Struc.{0} ℒₒᵣ, ∀ i, N ⊧ atom i ↔ f i := by
  let s : Tarski.Structure ℒₒᵣ ℕ := {
    func := fun _ F ↦ (standardModel ℕ).func F
    rel := fun _ r v ↦ match r with
      | .eq => v 0 = v 1
      | .lt => f (v 0) }
  use s.toStruc
  intro i
  have h {n : ℕ} (t : ArithmeticSemiterm Empty n) (e : Fin n → ℕ) :
      t.val (s := s) e Empty.elim = t.val (s := standardModel ℕ) e Empty.elim := by
    induction t with
    | bvar => rfl
    | fvar x => exact x.elim
    | func F v ih =>
      rw [Semiterm.val_func, Semiterm.val_func]
      exact congrArg ((standardModel ℕ).func F) (funext ih)
  rw [atom, models_iff, Semiformula.Realize, Semiformula.eval_substs, Semiformula.eval_rel]
  have h₁ : (↑i : ArithmeticSemiterm Empty 0).val (s := s) ![] Empty.elim = i :=
    (h _ _).trans (by simp)
  change f _ ↔ _
  simp [h₁]

section

variable {N : Tarski.Struc.{0} ℒₒᵣ} {f : ℕ → Bool}

private lemma models_branch_iff (hf : ∀ i, N ⊧ atom i ↔ f i) {s : List Bool} :
    N ⊧ branch s ↔ s = (List.range s.length).map f := by
  suffices ∀ k, N ⊧ (k.rec ⊤ fun i σ ↦ (if s.getD i false then atom i else ∼atom i) ⋏ σ :
      ArithmeticSentence) ↔ ∀ i < k, s.getD i false = f i by
    apply (this _).trans
    constructor
    · intro h
      apply List.ext_getElem <;> grind
    · intro h i hi
      rw [h]
      simp [hi]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Semantics.And.models_and, ih, Nat.forall_lt_succ_right]
    rw [and_comm]
    apply and_congr_right
    intro _
    cases h : s.getD k false <;> simp [hf]

private lemma models_branchOfCode_iff (hf : ∀ i, N ⊧ atom i ↔ f i) {n : ℕ} :
    N ⊧ branchOfCode n ↔ n ∈ encode '' Set.range fun k ↦ (List.range k).map f := by
  rw [branchOfCode]
  constructor
  · intro h
    obtain hs | ⟨s, hs⟩ := (decode₂ (List Bool) n).eq_none_or_eq_some
    · simp [hs] at h
    · rw [hs] at h
      exact ⟨s, ⟨s.length, ((models_branch_iff hf).mp h).symm⟩, mem_decode₂.mp hs⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [decode₂_encode]
    exact (models_branch_iff hf).mpr (by simp)

private lemma models_pathTheory_iff (hf : ∀ i, N ⊧ atom i ↔ f i) {T : Set (List Bool)} :
    N ⊧* pathTheory T ↔ ∀ n, (List.range n).map f ∈ T := by
  have h₁ (n : ℕ) : N ⊧ tag n := by cases n <;> simp [tag]
  simp only [pathTheory, Semantics.modelsSet_iff, Set.forall_mem_image, Semantics.And.models_and,
    Semantics.Not.models_not, h₁, true_and, models_branchOfCode_iff hf]
  constructor
  · intro h n
    by_contra hn
    exact h (by simpa [encode_injective.mem_set_image] using hn) ⟨_, ⟨n, rfl⟩, rfl⟩
  · rintro h _ hn ⟨_, ⟨k, rfl⟩, rfl⟩
    exact hn <| Set.mem_image_of_mem _ (h k)

end

/-! ## Scott sets -/

section

variable {𝒳 : Set (Set ℕ)} (hne : 𝒳.Nonempty) (hunion : ∀ A ∈ 𝒳, ∀ B ∈ 𝒳, A ∪ B ∈ 𝒳)
  (hrec : ∀ A ∈ 𝒳, ∀ B,
    TuringReducible (B.indicator 1 : ℕ → ℕ) (A.indicator 1 : ℕ → ℕ) → B ∈ 𝒳)

include hne hunion hrec

/-- A nonempty family of sets of natural numbers closed under union and under relative recursion is
a Scott set if every consistent theory of the language of arithmetic in it has a complete consistent
extension in it. A theory is in the family if the set of the codes of its axioms is.
- [Kay91, Exercise 13.2] -/
theorem isScottSet_of_exists_complete_arithmeticTheory
    (h : ∀ T : ArithmeticTheory, encode '' T ∈ 𝒳 → Consistent T → ∃ U : ArithmeticTheory,
      T ⊆ U ∧ Consistent U ∧ Entailment.Complete U ∧ encode '' U ∈ 𝒳) : IsScottSet 𝒳 where
  nonempty := hne
  union_mem := (hunion _ · _)
  compl_mem hA := hrec _ hA _ <| .indicator_compl _
  mem_of_turingReducible := (hrec _ · _)
  exists_path := by
    classical
    intro T hT hT' hT𝒳
    have h₁ : Consistent (pathTheory T) := by
      obtain ⟨f, hf⟩ := exists_forall_range_map_mem hT hT'
      obtain ⟨N, hN⟩ := exists_models_atom_iff f
      exact Theory.consistent_of_satisfiable ⟨N, (models_pathTheory_iff hN).mpr hf⟩
    obtain ⟨U, hTU, hU, _, hU𝒳⟩ := h _ (hrec _ hT𝒳 _ <| turingReducible_pathTheory T) h₁
    obtain ⟨N, hN⟩ := Theory.satisfiable_iff_consistent.{0, 0}.mpr hU
    let f (i : ℕ) : Bool := decide (N ⊧ atom i)
    have hf (i : ℕ) : N ⊧ atom i ↔ f i := by simp [f]
    use f, (models_pathTheory_iff hf).mp <| Semantics.ModelsSet.of_subset hN hTU
    apply hrec _ hU𝒳
    have h₂ : {n | U ⊢ branchOfCode n} = encode '' Set.range fun k ↦ (List.range k).map f :=
      Set.ext fun n ↦ (Theory.provable_iff_models hN).trans (models_branchOfCode_iff hf)
    exact h₂ ▸ Theory.turingReducible_setOf_provable computable_branchOfCode

/-- `isScottSet_of_exists_complete_arithmeticTheory` for the theories of all recursive languages.
- [Kay91, Exercise 13.2] -/
lemma isScottSet_of_exists_complete_extension
    (h : ∀ (L : Language.{0}) [L.Encodable] [L.Primcodable] (T : Theory L), encode '' T ∈ 𝒳 →
      Consistent T → ∃ U : Theory L, T ⊆ U ∧ Consistent U ∧ Entailment.Complete U ∧
        encode '' U ∈ 𝒳) : IsScottSet 𝒳 :=
  isScottSet_of_exists_complete_arithmeticTheory hne hunion hrec (h ℒₒᵣ)

end

end FFL.FirstOrder.Arithmetic
