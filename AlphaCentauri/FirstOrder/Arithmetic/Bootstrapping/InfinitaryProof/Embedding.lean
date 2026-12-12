module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.PreProof
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Measures
public import AlphaCentauri.FirstOrder.Arithmetic.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.OrdinalNotation.StepDownArgument

/-!
# The embedding of finite derivations

The pre-proofs out of which the immediate subproofs of an embedded derivation are built, and the
last rule, the step-down argument and the immediate subproofs of an embedding.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

open OrdinalNotation StepDownArgument InternalMeasures
open Arithmetic (numeral)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PreProof

variable {a b c c' d d' e i j m q t w x A B D M N P X β : V}

open Classical in
/-- The ordinal tag of the immediate subproofs of the embedding of the derivation `d` with cut rank
`c`: the finite ordinal `8 * d` if `c ≤ 1`, and `ω * (2 * d)` otherwise. -/
noncomputable def premiseOrdinal (d c : V) : V :=
  if c ≤ 1 then omegaMulAdd 0 (8 * d) else omegaMulAdd (2 * d) 0

open Classical in
instance premiseOrdinal_definable : 𝚺ᴬ₁-Function₂ (premiseOrdinal : V → V → V) := by
  unfold premiseOrdinal
  apply definableFunction_ite (by definability) (by definability)
  definability

/-! ## The data of an embedding -/

namespace EmbeddingData

/-- The derivation `d` of the data `⟪d, M, e, X, c⟫` of an embedding. -/
noncomputable def embeddedDerivation (D : V) : V := π₁ D

/-- The bound `M` of the data `⟪d, M, e, X, c⟫` of an embedding. -/
noncomputable def bound (D : V) : V := π₁ (π₂ D)

/-- The numerals `e` of the data `⟪d, M, e, X, c⟫` of an embedding. -/
noncomputable def environment (D : V) : V := π₁ (π₂ (π₂ D))

/-- The entries `X` of the data `⟪d, M, e, X, c⟫` of an embedding. -/
noncomputable def hidden (D : V) : V := π₁ (π₂ (π₂ (π₂ D)))

/-- The cut rank `c` of the data `⟪d, M, e, X, c⟫` of an embedding. -/
noncomputable def rank (D : V) : V := π₂ (π₂ (π₂ (π₂ D)))

instance embeddedDerivation_definable : 𝚺ᴬ₁-Function₁ (embeddedDerivation : V → V) := by
  unfold embeddedDerivation
  definability

instance bound_definable : 𝚺ᴬ₁-Function₁ (bound : V → V) := by
  unfold bound
  definability

instance environment_definable : 𝚺ᴬ₁-Function₁ (environment : V → V) := by
  unfold environment
  definability

instance hidden_definable : 𝚺ᴬ₁-Function₁ (hidden : V → V) := by
  unfold hidden
  definability

instance rank_definable : 𝚺ᴬ₁-Function₁ (rank : V → V) := by
  unfold rank
  definability

@[simp] lemma embeddedDerivation_pair (d M e X c : V) : embeddedDerivation ⟪d, M, e, X, c⟫ = d := by
  simp [embeddedDerivation]

@[simp] lemma bound_pair (d M e X c : V) : bound ⟪d, M, e, X, c⟫ = M := by simp [bound]

@[simp] lemma environment_pair (d M e X c : V) : environment ⟪d, M, e, X, c⟫ = e := by
  simp [environment]

@[simp] lemma hidden_pair (d M e X c : V) : hidden ⟪d, M, e, X, c⟫ = X := by simp [hidden]

@[simp] lemma rank_pair (d M e X c : V) : rank ⟪d, M, e, X, c⟫ = c := by simp [rank]

/-- The closed normal form of the formula `p` of the derivation, before hiding. -/
noncomputable def closedFormula (D p : V) : V := nf (fvSubst ℒₒᵣ (environment D) p)

instance closedFormula_definable : 𝚺ᴬ₁-Function₂ (closedFormula : V → V → V) := by
  unfold closedFormula
  definability

/-- The ordinal tag of the immediate subproofs of the embedding with data `D`. -/
noncomputable def premiseLevel (D : V) : V := premiseOrdinal (embeddedDerivation D) (rank D)

instance premiseLevel_definable : 𝚺ᴬ₁-Function₁ (premiseLevel : V → V) := by
  unfold premiseLevel
  definability

/-- The embedding of the derivation `d'` with the bound, the numerals, the entries and the cut
rank of `D`. -/
noncomputable def embedWith (D d' : V) : V :=
  embedding d' (bound D) (environment D) (hidden D) (rank D)

instance embedWith_definable : 𝚺ᴬ₁-Function₂ (embedWith : V → V → V) := by
  unfold embedWith embedding
  definability

end EmbeddingData

open EmbeddingData

/-! ## Raising the ordinal tag -/

/-- The accumulation raising the ordinal tag of `p` to `β`. -/
noncomputable def inflate (β p : V) : V := accumulation 0 (descend (ordinalTag p) β) p

instance inflate_definable : 𝚺ᴬ₁-Function₂ (inflate : V → V → V) := by
  unfold inflate
  definability

@[simp]
lemma ordinalTag_inflate (β p : V) : ordinalTag (inflate β p) = top (descend (ordinalTag p) β) := by
  simp [inflate]

@[simp]
lemma endSequent_inflate (β p : V) : endSequent (inflate β p) = endSequent p := by simp [inflate]

@[simp]
lemma cutRank_inflate (β p : V) : cutRank (inflate β p) = cutRank p := by simp [inflate]

@[simp]
lemma accumulationRank_inflate (β p : V) : accumulationRank (inflate β p) = accumulationRank p := by
  simp [inflate]

/-- Raising a pre-proof with ordinal tag `ω · a + c'` below `ω · b + j` gives the ordinal tag
`ω · b + j`. -/
lemma ordinalTag_inflate_omegaMulAdd (hα : ordinalTag q = omegaMulAdd a c')
    (h : a < b ∨ a = b ∧ c' < j) : ordinalTag (inflate (omegaMulAdd b j) q) = omegaMulAdd b j := by
  have hs := shows_descend (c := c') (j := j) h
  rw [← hα] at hs
  simpa using hs.2.2.2

lemma isProper_inflate (hq : IsProper q) (hα : ordinalTag q = omegaMulAdd a c')
    (h : a < b ∨ a = b ∧ c' < j) (hc : a < b → c' ≤ natBound (endSequent q)) :
    IsProper (inflate (omegaMulAdd b j) q) ∧
      ordinalTag (inflate (omegaMulAdd b j) q) = omegaMulAdd b j := by
  have hs : Shows (descend (ordinalTag q) (omegaMulAdd b j)) (addTerm (ordinalTag q) 0 1)
      (natBound (endSequent q)) (omegaMulAdd b j) := by
    rw [hα, omegaMulAdd_add_one]
    rcases h with (hab | ⟨rfl, hcj⟩)
    · exact (shows_descend (Or.inl hab)).mono (hc hab)
    · exact (shows_descend_of_lt hcj).mono zero_le
  use by
    simp only [inflate, isProper_accumulation, hq, and_true, IsAccumulationCondition,
      endSequent_accumulation_zero]
    rw [hs.2.2.2]
    exact hs
  exact ordinalTag_inflate_omegaMulAdd hα h

lemma premiseOrdinal_of_le (hc : c ≤ 1) (d : V) : premiseOrdinal d c = omegaMulAdd 0 (8 * d) := by
  simp [premiseOrdinal, hc]

lemma premiseOrdinal_of_not_le (hc : ¬c ≤ 1) (d : V) :
    premiseOrdinal d c = omegaMulAdd (2 * d) 0 := by
  simp [premiseOrdinal, hc]

lemma embeddingOrdinal_of_le (hc : c ≤ 1) (d : V) :
    embeddingOrdinal d c = omegaMulAdd 0 (8 * d + 3) := by
  simp [embeddingOrdinal, hc]

lemma embeddingOrdinal_of_not_le (hc : ¬c ≤ 1) (d : V) :
    embeddingOrdinal d c = omegaMulAdd (2 * d + 1) 0 := by
  simp [embeddingOrdinal, hc]

lemma premiseOrdinal_inflate_cases (hd : d' < d) (c : V) :
    (c ≤ 1 ∧ embeddingOrdinal d' c = omegaMulAdd 0 (8 * d' + 3) ∧
        premiseOrdinal d c = omegaMulAdd 0 (8 * d) ∧ 8 * d' + 3 < 8 * d) ∨
      (embeddingOrdinal d' c = omegaMulAdd (2 * d' + 1) 0 ∧
        premiseOrdinal d c = omegaMulAdd (2 * d) 0 ∧ 2 * d' + 1 < 2 * d) := by
  have hd' : d' + 1 ≤ d := lt_iff_succ_le.mp hd
  by_cases hc : c ≤ 1
  · left
    use hc, embeddingOrdinal_of_le hc d', premiseOrdinal_of_le hc d
    calc 8 * d' + 3 < 8 * (d' + 1) := by
          rw [mul_add, mul_one]
          exact (add_lt_add_iff_left _).mpr (by norm_num)
      _ ≤ 8 * d := by gcongr
  · right
    use embeddingOrdinal_of_not_le hc d', premiseOrdinal_of_not_le hc d
    calc 2 * d' + 1 < 2 * (d' + 1) := by
          rw [mul_add, mul_one]
          exact (add_lt_add_iff_left _).mpr one_lt_two
      _ ≤ 2 * d := by gcongr

/-- The embedding of a derivation `d'` below `d`, raised to `premiseOrdinal d c`, has the ordinal
tag `premiseOrdinal d c`. -/
lemma ordinalTag_inflate_embedding (hd : d' < d) (M e X c : V) :
    ordinalTag (inflate (premiseOrdinal d c) (embedding d' M e X c)) = premiseOrdinal d c := by
  rcases premiseOrdinal_inflate_cases hd c with ⟨-, he, hp, hlt⟩ | ⟨he, hp, hlt⟩
  · rw [hp]
    exact ordinalTag_inflate_omegaMulAdd (by rw [ordinalTag_embedding, he]) (Or.inr ⟨rfl, hlt⟩)
  · rw [hp]
    exact ordinalTag_inflate_omegaMulAdd (by rw [ordinalTag_embedding, he]) (Or.inl hlt)

lemma nf_premiseOrdinal (d c : V) : NF (premiseOrdinal d c) := by
  unfold premiseOrdinal
  split_ifs <;> exact nf_omegaMulAdd _ _

lemma one_lt_premiseOrdinal (hd : 0 < d) (c : V) : Lt (oadd 0 1 0) (premiseOrdinal d c) := by
  by_cases hc : c ≤ 1
  · rw [premiseOrdinal_of_le hc]
    apply one_lt_omegaMulAdd (Or.inr _)
    calc (1 : V) < 8 := by norm_num
      _ = 8 * 1 := (mul_one _).symm
      _ ≤ 8 * d := by gcongr; exact pos_iff_one_le.mp hd
  · rw [premiseOrdinal_of_not_le hc]
    exact one_lt_omegaMulAdd (Or.inl (mul_pos two_pos hd).ne')

lemma one_lt_embeddingOrdinal (d c : V) : Lt (oadd 0 1 0) (embeddingOrdinal d c) := by
  by_cases hc : c ≤ 1
  · rw [embeddingOrdinal_of_le hc]
    exact one_lt_omegaMulAdd (Or.inr (lt_of_lt_of_le one_lt_two
      (le_trans (by norm_num : (2 : V) ≤ 3) le_add_self)))
  · rw [embeddingOrdinal_of_not_le hc]
    exact one_lt_omegaMulAdd (Or.inl (by simp))

/-- The proper embedding of a derivation `d'` below `d`, raised to `premiseOrdinal d c`, is proper
with ordinal tag `premiseOrdinal d c`. -/
lemma isProper_inflate_embedding (hd : d' < d) (h : IsProper (embedding d' M e X c)) :
    IsProper (inflate (premiseOrdinal d c) (embedding d' M e X c)) ∧
      ordinalTag (inflate (premiseOrdinal d c) (embedding d' M e X c)) = premiseOrdinal d c := by
  rcases premiseOrdinal_inflate_cases hd c with ⟨-, he, hp, hlt⟩ | ⟨he, hp, hlt⟩
  · rw [hp]
    exact isProper_inflate h (by rw [ordinalTag_embedding, he]) (Or.inr ⟨rfl, hlt⟩)
      (fun h ↦ absurd h (lt_irrefl 0))
  · rw [hp]
    exact isProper_inflate h (by rw [ordinalTag_embedding, he]) (Or.inl hlt) (by simp)

lemma premiseOrdinal_addTerm_cases (hd : 0 < d) (c j : V) :
    addTerm (premiseOrdinal d c) 0 j = omegaMulAdd 0 (8 * d + j) ∨
      addTerm (premiseOrdinal d c) 0 j = omegaMulAdd (2 * d) j ∧ 0 < 2 * d := by
  by_cases hc : c ≤ 1
  · left
    rw [premiseOrdinal_of_le hc, omegaMulAdd_addTerm]
  · right
    rw [premiseOrdinal_of_not_le hc, omegaMulAdd_zero_addTerm]
    exact ⟨rfl, mul_pos two_pos hd⟩

lemma two_mul_add_three_lt_eight_mul (h : t < d) : 2 * t + 3 < 8 * d :=
  calc 2 * t + 3 < 8 * t + 8 :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) zero_le) (by norm_num)
    _ = 8 * (t + 1) := by rw [mul_add, mul_one]
    _ ≤ 8 * d := by gcongr; exact lt_iff_succ_le.mp h

/-- A pre-proof with the finite ordinal tag `c'` below `8 * d`, raised to `premiseOrdinal d c` plus
`j`, has that ordinal tag. -/
lemma ordinalTag_inflate_premiseOrdinal (hα : ordinalTag q = omegaMulAdd 0 c') (hd : 0 < d)
    (hcd : c' < 8 * d) (c j : V) :
    ordinalTag (inflate (addTerm (premiseOrdinal d c) 0 j) q) =
      addTerm (premiseOrdinal d c) 0 j := by
  rcases premiseOrdinal_addTerm_cases hd c j with h | ⟨h, h₀⟩ <;> rw [h]
  · exact ordinalTag_inflate_omegaMulAdd hα (Or.inr ⟨rfl, lt_of_lt_of_le hcd le_self_add⟩)
  · exact ordinalTag_inflate_omegaMulAdd hα (Or.inl h₀)

/-- A proper pre-proof with the finite ordinal tag `c'` below `8 * d` and at most the bound of its
end-sequent, raised to `premiseOrdinal d c` plus `j`, is proper with that ordinal tag. -/
lemma isProper_inflate_premiseOrdinal (hq : IsProper q) (hα : ordinalTag q = omegaMulAdd 0 c')
    (hd : 0 < d) (hcd : c' < 8 * d) (hc : c' ≤ natBound (endSequent q)) (c j : V) :
    IsProper (inflate (addTerm (premiseOrdinal d c) 0 j) q) ∧
      ordinalTag (inflate (addTerm (premiseOrdinal d c) 0 j) q) =
        addTerm (premiseOrdinal d c) 0 j := by
  rcases premiseOrdinal_addTerm_cases hd c j with h | ⟨h, h₀⟩ <;> rw [h]
  · exact isProper_inflate hq hα (Or.inr ⟨rfl, lt_of_lt_of_le hcd le_self_add⟩) (by simp)
  · exact isProper_inflate hq hα (Or.inl h₀) (fun _ ↦ hc)

/-! ## Membership of values of terms in `N` -/

/-- The `i`-th argument of a function term or a relation atom. -/
noncomputable def argument (i t : V) : V := (π₂ (π₂ (π₂ (t - 1)))).[i]

instance argument_definable : 𝚺ᴬ₁-Function₂ (argument : V → V → V) := by
  unfold argument
  definability

lemma argument_lt (ht : t ≠ 0) (i : V) : argument i t < t :=
  lt_of_le_of_lt (le_trans (nth_le _ _) (le_trans (pi₂_le_self _)
    (le_trans (pi₂_le_self _) (pi₂_le_self _)))) (tsub_lt_self (pos_iff_ne_zero.mpr ht) one_pos)

@[simp]
lemma argument_zero_qqAdd (t u : V) : argument 0 (t ^+ u) = t := by
  simp [argument, Arithmetic.qqAdd, qqFunc]

@[simp]
lemma argument_one_qqAdd (t u : V) : argument 1 (t ^+ u) = u := by
  simp [argument, Arithmetic.qqAdd, qqFunc]

@[simp]
lemma argument_zero_qqMul (t u : V) : argument 0 (t ^* u) = t := by
  simp [argument, Arithmetic.qqMul, qqFunc]

@[simp]
lemma argument_one_qqMul (t u : V) : argument 1 (t ^* u) = u := by
  simp [argument, Arithmetic.qqMul, qqFunc]

/-- The value of a term `t` whose free variables are evaluated by the numerals `e`. -/
noncomputable def termValue (e t : V) : V := termVal 0 (termFvSubst ℒₒᵣ e t)

instance termValue_definable : 𝚺ᴬ₁-Function₂ (termValue : V → V → V) := by
  unfold termValue
  definability

lemma termValue_qqAdd {u : V} (he : IsUTermVec ℒₒᵣ (len e) e) (ht : IsUTerm ℒₒᵣ t)
    (hu : IsUTerm ℒₒᵣ u) : termValue e (t ^+ u) = termValue e t + termValue e u := by
  have hv := he.termFvSubstVec (IsUTermVec.mkSeq₂_iff.mpr ⟨ht, hu⟩)
  rw [termFvSubstVec_pair ht hu, IsUTermVec.mkSeq₂_iff] at hv
  rw [termValue, Arithmetic.qqAdd, termFvSubst_func (by simp) (IsUTermVec.mkSeq₂_iff.mpr ⟨ht, hu⟩),
    termFvSubstVec_pair ht hu, ← Arithmetic.qqAdd, termVal_add hv.1 hv.2]
  rfl

lemma termValue_qqMul {u : V} (he : IsUTermVec ℒₒᵣ (len e) e) (ht : IsUTerm ℒₒᵣ t)
    (hu : IsUTerm ℒₒᵣ u) : termValue e (t ^* u) = termValue e t * termValue e u := by
  have hv := he.termFvSubstVec (IsUTermVec.mkSeq₂_iff.mpr ⟨ht, hu⟩)
  rw [termFvSubstVec_pair ht hu, IsUTermVec.mkSeq₂_iff] at hv
  rw [termValue, Arithmetic.qqMul, termFvSubst_func (by simp) (IsUTermVec.mkSeq₂_iff.mpr ⟨ht, hu⟩),
    termFvSubstVec_pair ht hu, ← Arithmetic.qqMul, termVal_mul hv.1 hv.2]
  rfl

/-- The finite ordinal `n`. -/
noncomputable abbrev finiteOrdinal (n : V) : V := omegaMulAdd 0 n

/-- The value of the `i`-th argument of the term `t` for `x = ⟪t, e, M⟫`. -/
noncomputable def argumentValue (x i : V) : V := termValue (π₁ (π₂ x)) (argument i (π₁ x))

instance argumentValue_definable : 𝚺ᴬ₁-Function₂ (argumentValue : V → V → V) := by
  unfold argumentValue
  definability

/-- For `x = ⟪t, e, M⟫`, the cuts of the derivations `a` and `b` of the values of the arguments of
`t` in `N` with the axiom of `N` stating that `w` is in `N`. -/
noncomputable def natMemCuts (x a b w : V) : V :=
  cut 0 (natMem (argumentValue x 1))
    (cut 0 (natMem (argumentValue x 0))
      (axiomLeaf (finiteOrdinal (2 * π₁ x))
        (insert (natNotMem (argumentValue x 0)) (insert (natNotMem (argumentValue x 1))
          {natMem w})))
      (inflate (finiteOrdinal (2 * π₁ x)) a))
    (inflate (finiteOrdinal (2 * π₁ x + 1)) b)

instance natMemCuts_definable : 𝚺ᴬ₁-Function₄ (natMemCuts : V → V → V → V → V) := by
  unfold natMemCuts
  definability

/-- The sum `argument 0 t + argument 1 t` of the arguments of `t`. -/
noncomputable def sumOfArguments (t : V) : V := argument 0 t ^+ argument 1 t

/-- The product `argument 0 t * argument 1 t` of the arguments of `t`. -/
noncomputable def productOfArguments (t : V) : V := argument 0 t ^* argument 1 t

instance sumOfArguments_definable : 𝚺ᴬ₁-Function₁ (sumOfArguments : V → V) := by
  unfold sumOfArguments
  definability

instance productOfArguments_definable : 𝚺ᴬ₁-Function₁ (productOfArguments : V → V) := by
  unfold productOfArguments
  definability

/-- For `x = ⟪t, e, M⟫`, the cuts deriving `termValue e t ∈ N` for a sum `t`. -/
noncomputable def sumCuts (x a b : V) : V :=
  natMemCuts x a b (argumentValue x 0 + argumentValue x 1)

/-- For `x = ⟪t, e, M⟫`, the cuts deriving `termValue e t ∈ N` for a product `t`. -/
noncomputable def productCuts (x a b : V) : V :=
  natMemCuts x a b (argumentValue x 0 * argumentValue x 1)

/-- For `x = ⟪t, e, M⟫`, the axiom `{termValue e t ∈ N, M ∉ N}`. -/
noncomputable def natMemLeaf (x : V) : V :=
  axiomLeaf (finiteOrdinal (2 * π₁ x + 2))
    (insert (natMem (termValue (π₁ (π₂ x)) (π₁ x))) {natNotMem (π₂ (π₂ x))})

instance sumCuts_definable : 𝚺ᴬ₁-Function₃ (sumCuts : V → V → V → V) := by
  unfold sumCuts
  definability

instance productCuts_definable : 𝚺ᴬ₁-Function₃ (productCuts : V → V → V → V) := by
  unfold productCuts
  definability

instance natMemLeaf_definable : 𝚺ᴬ₁-Function₁ (natMemLeaf : V → V) := by
  unfold natMemLeaf
  definability

open Classical in
/-- The value of `natMemDerivation` at `x = ⟪t, e, M⟫`, given its values `a` and `b` at the
arguments of `t`. -/
noncomputable def natMemDerivationStep (x a b : V) : V :=
  if π₁ x = sumOfArguments (π₁ x) then sumCuts x a b
  else if π₁ x = productOfArguments (π₁ x) then productCuts x a b
  else natMemLeaf x

open Classical in
instance natMemDerivationStep_definable :
    𝚺ᴬ₁-Function₃ (natMemDerivationStep : V → V → V → V) := by
  have hs : 𝚫ᴬ₁.Definable fun v : Fin 3 → V ↦ π₁ (v 0) = sumOfArguments (π₁ (v 0)) := by
    definability
  have hp : 𝚫ᴬ₁.Definable fun v : Fin 3 → V ↦ π₁ (v 0) = productOfArguments (π₁ (v 0)) := by
    definability
  have hl : 𝚺ᴬ₁.DefinableFunction fun v : Fin 3 → V ↦ natMemLeaf (v 0) := by definability
  unfold natMemDerivationStep
  exact definableFunction_ite hs sumCuts_definable
    (definableFunction_ite hp productCuts_definable hl)

/-- The position `⟪argument 0 t, w⟫` of the first argument of `t` for `x = ⟪t, w⟫`. -/
noncomputable def firstArgumentPosition (x : V) : V := ⟪argument 0 (π₁ x), π₂ x⟫

/-- The position `⟪argument 1 t, w⟫` of the second argument of `t` for `x = ⟪t, w⟫`. -/
noncomputable def secondArgumentPosition (x : V) : V := ⟪argument 1 (π₁ x), π₂ x⟫

instance firstArgumentPosition_definable :
    𝚺ᴬ₁-Function₁ (firstArgumentPosition : V → V) := by
  unfold firstArgumentPosition
  definability

instance secondArgumentPosition_definable :
    𝚺ᴬ₁-Function₁ (secondArgumentPosition : V → V) := by
  unfold secondArgumentPosition
  definability

/-- The derivation of `{termValue e t ∈ N, M ∉ N}` along the construction of the term `t`, with
the finite ordinal tag `2 * t + 2`. -/
noncomputable def natMemDerivation (e M t : V) : V :=
  CourseOfValues.TreeRec.result firstArgumentPosition secondArgumentPosition natMemDerivationStep
    ⟪t, e, M⟫

instance natMemDerivation_definable : 𝚺ᴬ₁-Function₃ (natMemDerivation : V → V → V → V) := by
  unfold natMemDerivation
  definability

lemma natMemDerivation_eq (h₀ : argument 0 t < t) (h₁ : argument 1 t < t) :
    natMemDerivation e M t =
      natMemDerivationStep ⟪t, e, M⟫ (natMemDerivation e M (argument 0 t))
        (natMemDerivation e M (argument 1 t)) := by
  have := CourseOfValues.TreeRec.result_eq_of_lt (l := firstArgumentPosition)
    (r := secondArgumentPosition) (step := natMemDerivationStep) (x := ⟪t, e, M⟫)
    (by simpa [firstArgumentPosition] using pair_lt_pair_left h₀ _)
    (by simpa [secondArgumentPosition] using pair_lt_pair_left h₁ _)
  simpa [natMemDerivation, firstArgumentPosition, secondArgumentPosition] using this

/-- The cut of a derivation `p` of `w ∈ N` with the axiom `{w ∉ N, (w + 1) ∈ N}`. -/
noncomputable def natSucc (w p : V) : V :=
  cut 0 (natMem w) (axiomLeaf (ordinalTag p) (insert (natNotMem w) {natMem (w + 1)})) p

instance natSucc_definable : 𝚺ᴬ₁-Function₂ (natSucc : V → V → V) := by
  unfold natSucc
  definability

/-! ## False bounded universal formulas -/

/-- The least `m < b` at which the instance of the universal formula `A` is not true. -/
noncomputable def counterexample (A b : V) : V :=
  leastBelow (fun m ↦ ¬BoundedTrue (allInstance A m)) b

instance counterexample_definable : 𝚺ᴬ₁-Function₂ (counterexample : V → V → V) := by
  have : 𝚫ᴬ₁-Relation fun A m : V ↦ ¬BoundedTrue (allInstance A m) := by definability
  exact leastBelow_definable (P := fun A m : V ↦ ¬BoundedTrue (allInstance A m))

/-- The closed normal form of the principal formula `∀ p` of the embedded `d = allIntro s p d'`. -/
noncomputable def universalFormula (D : V) : V := closedFormula D (^∀ pre₂ (embeddedDerivation D))

/-- The bound `u` of the principal formula `∀ x < u, q` of the embedded `d = allIntro s p d'`. -/
noncomputable def universalBoundTerm (D : V) : V :=
  argument 1 (π₁ (sndIdx (pre₂ (embeddedDerivation D))))

/-- The least counterexample to the principal formula `∀ x < u, q` of the embedded
`d = allIntro s p d'` below the value of `u`. -/
noncomputable def universalCounterexample (D : V) : V :=
  counterexample (universalFormula D) (termValue (environment D) (universalBoundTerm D))

instance universalFormula_definable : 𝚺ᴬ₁-Function₁ (universalFormula : V → V) := by
  unfold universalFormula
  definability

instance universalBoundTerm_definable : 𝚺ᴬ₁-Function₁ (universalBoundTerm : V → V) := by
  unfold universalBoundTerm
  definability

instance universalCounterexample_definable :
    𝚺ᴬ₁-Function₁ (universalCounterexample : V → V) := by
  unfold universalCounterexample
  definability

/-- The embedding of `d'` at the numeral `m` for the embedded `d = allIntro s p d'`. -/
noncomputable def universalInstance (D m : V) : V :=
  embedding (last₂ (embeddedDerivation D)) (max (bound D) m) (numeral m ∷ environment D) (hidden D)
    (rank D)

instance universalInstance_definable : 𝚺ᴬ₁-Function₂ (universalInstance : V → V → V) := by
  unfold universalInstance embedding
  definability

/-- The derivation of `m ∈ N` from the value of the bound term of the embedded
`d = allIntro s p d'`, for its least counterexample `m`. -/
noncomputable def counterexampleNatMem (D : V) : V :=
  cut 0 (natMem (termValue (environment D) (universalBoundTerm D)))
    (axiomLeaf (ordinalTag (natMemDerivation (environment D) (bound D) (universalBoundTerm D)))
      (insert (natNotMem (termValue (environment D) (universalBoundTerm D)))
        {natMem (universalCounterexample D)}))
    (natMemDerivation (environment D) (bound D) (universalBoundTerm D))

instance counterexampleNatMem_definable : 𝚺ᴬ₁-Function₁ (counterexampleNatMem : V → V) := by
  unfold counterexampleNatMem
  definability

/-- The immediate subproof of the embedded `d = allIntro s p d'` whose principal formula is
bounded and false: the instance of `d'` at the least counterexample `m`, whose instance of the
principal formula is cut against an axiom and whose `m ∉ N` is cut against `m ∈ N`. -/
noncomputable def boundedUniversalPremise (D : V) : V :=
  cut 0 (natMem (universalCounterexample D))
    (cut 0 (complement (allInstance (universalFormula D) (universalCounterexample D)))
      (inflate (premiseLevel D) (universalInstance D (universalCounterexample D)))
      (axiomLeaf (premiseLevel D)
        {complement (allInstance (universalFormula D) (universalCounterexample D))}))
    (inflate (addTerm (premiseLevel D) 0 1) (counterexampleNatMem D))

instance boundedUniversalPremise_definable :
    𝚺ᴬ₁-Function₁ (boundedUniversalPremise : V → V) := by
  unfold boundedUniversalPremise
  definability

/-! ## Instances of hidden formulas -/

/-- The least `x < b` in `π₁ a` with first component `π₂ a`. -/
noncomputable def entryBelow (a b : V) : V := leastBelow (fun x ↦ x ∈ π₁ a ∧ π₁ x = π₂ a) b

instance entryBelow_definable : 𝚺ᴬ₁-Function₂ (entryBelow : V → V → V) := by
  have : 𝚫ᴬ₁-Relation fun a x : V ↦ x ∈ π₁ a ∧ π₁ x = π₂ a := by definability
  exact leastBelow_definable (P := fun a x : V ↦ x ∈ π₁ a ∧ π₁ x = π₂ a)

/-- The least entry of `X` whose first component is `φ`, or `0` when there is none. -/
noncomputable def entry (X φ : V) : V := entryBelow ⟪X, φ⟫ X

instance entry_definable : 𝚺ᴬ₁-Function₂ (entry : V → V → V) := by
  unfold entry
  definability

/-- The closed normal form of the principal formula `∃ p` of the embedded
`d = exsIntro s p t d'`. -/
noncomputable def existentialFormula (D : V) : V := closedFormula D (^∃ pre₂ (embeddedDerivation D))

/-- The value of the term `t` of the embedded `d = exsIntro s p t d'`. -/
noncomputable def witnessValue (D : V) : V :=
  termValue (environment D) (pre₃ (embeddedDerivation D))

/-- The entry of `X` hiding the principal formula of the embedded `d = exsIntro s p t d'`. -/
noncomputable def hidingEntry (D : V) : V := entry (hidden D) (existentialFormula D)

instance existentialFormula_definable : 𝚺ᴬ₁-Function₁ (existentialFormula : V → V) := by
  unfold existentialFormula
  definability

instance witnessValue_definable : 𝚺ᴬ₁-Function₁ (witnessValue : V → V) := by
  unfold witnessValue
  definability

instance hidingEntry_definable : 𝚺ᴬ₁-Function₁ (hidingEntry : V → V) := by
  unfold hidingEntry
  definability

/-- For the embedded `d = exsIntro s p t d'` whose principal formula `φ` is hidden by the entry
`⟪φ, m, Z, j, v⟫`, the entry `⟪φ', m, Z, j + 1, s⟫` of the instance `φ'` of `φ` at the value `s`
of `t`. -/
noncomputable def instanceEntry (D : V) : V :=
  ⟪allInstance (existentialFormula D) (witnessValue D), π₁ (π₂ (hidingEntry D)),
    π₁ (π₂ (π₂ (hidingEntry D))), π₁ (π₂ (π₂ (π₂ (hidingEntry D)))) + 1, witnessValue D⟫

instance instanceEntry_definable : 𝚺ᴬ₁-Function₁ (instanceEntry : V → V) := by
  unfold instanceEntry
  definability

/-- The immediate subproof of the embedded `d = exsIntro s p t d'` whose principal formula is
hidden by an entry `⟪φ, m, Z, j, v⟫` with `j < m`: the embedding of `d'` hiding also the instance
of `φ`. -/
noncomputable def parameterPremise (D : V) : V :=
  inflate (premiseLevel D)
    (embedding (last₃ (embeddedDerivation D)) (bound D) (environment D)
      (insert (instanceEntry D) (hidden D)) (rank D))

instance parameterPremise_definable : 𝚺ᴬ₁-Function₁ (parameterPremise : V → V) := by
  unfold parameterPremise embedding
  definability

/-! ## The induction chain -/

/-- The embedding of `d'` for the embedded `d = exsIntro s p t d'`. -/
noncomputable def existentialPremise (D : V) : V := embedWith D (last₃ (embeddedDerivation D))

instance existentialPremise_definable : 𝚺ᴬ₁-Function₁ (existentialPremise : V → V) := by
  unfold existentialPremise
  definability

/-- From a pre-proof `P` of `∀ y, C(y)` with `C(y) = K(0) ∧ ((¬K(y) ∨ K(y + 1)) ∧ ¬K(s))`, the
pre-proof of `K(0)`. -/
noncomputable def inductionBase (B P : V) : V :=
  cut 0 (natMem 0) (inversionAnd (allInstance B 0) 0 (inversionAll B 0 P))
    (axiomLeaf (ordinalTag P) {natMem 0})

/-- From a pre-proof `P` of `∀ y, C(y)` with `C(y) = K(0) ∧ ((¬K(y) ∨ K(y + 1)) ∧ ¬K(s))`, the
pre-proof of `¬K(i)` and `K(i + 1)` with `N ∉ N`. -/
noncomputable def inductionStep (B P N i : V) : V :=
  cut 0 (natMem i)
    (inversionOr (π₁ (sndIdx (π₂ (sndIdx (allInstance B i)))))
      (inversionAnd (π₂ (sndIdx (allInstance B i))) 0
        (inversionAnd (allInstance B i) 1 (inversionAll B i P))))
    (axiomLeaf (ordinalTag P) (insert (natMem i) {natNotMem N}))

/-- From a pre-proof `P` of `∀ y, C(y)` with `C(y) = K(0) ∧ ((¬K(y) ∨ K(y + 1)) ∧ ¬K(s))`, the
pre-proof of `¬K(s)`. -/
noncomputable def inductionNegation (B P : V) : V :=
  cut 0 (natMem 0)
    (inversionAnd (π₂ (sndIdx (allInstance B 0))) 1
      (inversionAnd (allInstance B 0) 1 (inversionAll B 0 P)))
    (axiomLeaf (ordinalTag P) {natMem 0})

/-- The formula `K(i)` of `∀ y, C(y)` with `C(y) = K(0) ∧ ((¬K(y) ∨ K(y + 1)) ∧ ¬K(s))`. -/
noncomputable def inductionFormula (B i : V) : V :=
  complement (π₁ (sndIdx (π₁ (sndIdx (π₂ (sndIdx (allInstance B i)))))))

instance inductionBase_definable : 𝚺ᴬ₁-Function₂ (inductionBase : V → V → V) := by
  unfold inductionBase
  definability

instance inductionStep_definable : 𝚺ᴬ₁-Function₄ (inductionStep : V → V → V → V → V) := by
  unfold inductionStep
  definability

instance inductionNegation_definable : 𝚺ᴬ₁-Function₂ (inductionNegation : V → V → V) := by
  unfold inductionNegation
  definability

instance inductionFormula_definable : 𝚺ᴬ₁-Function₂ (inductionFormula : V → V → V) := by
  unfold inductionFormula
  definability

/-- The link at `i` of `inductionChain` with the parameters `w = ⟪c, B, P, N⟫`, given the link `a`
at `i - 1`. -/
noncomputable def inductionLink (i w a : V) : V :=
  cut (π₁ w) (inductionFormula (π₁ (π₂ w)) (i - 1))
    (inflate (addTerm (ordinalTag (π₁ (π₂ (π₂ w)))) 0 (i + 1))
      (inductionStep (π₁ (π₂ w)) (π₁ (π₂ (π₂ w))) (π₂ (π₂ (π₂ w))) (i - 1))) a

instance inductionLink_definable : 𝚺ᴬ₁-Function₃ (inductionLink : V → V → V → V) := by
  unfold inductionLink
  definability

open Classical in
/-- The recursion of `inductionChain`, on `x = ⟪i, w⟫`. -/
noncomputable def inductionChainStep (x a _b : V) : V :=
  if π₁ x = 0 then
    inflate (addTerm (ordinalTag (π₁ (π₂ (π₂ (π₂ x))))) 0 2)
      (inductionBase (π₁ (π₂ (π₂ x))) (π₁ (π₂ (π₂ (π₂ x)))))
  else inductionLink (π₁ x) (π₂ x) a

open Classical in
instance inductionChainStep_definable :
    𝚺ᴬ₁-Function₃ (inductionChainStep : V → V → V → V) := by
  unfold inductionChainStep
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The position `⟪i - 1, w⟫` of the preceding link for `x = ⟪i, w⟫`. -/
noncomputable def precedingLink (x : V) : V := ⟪π₁ x - 1, π₂ x⟫

instance precedingLink_definable : 𝚺ᴬ₁-Function₁ (precedingLink : V → V) := by
  unfold precedingLink
  definability

/-- For `w = ⟪c, B, P, N⟫`, the chain of cuts of rank `c` on `K(0), …, K(i - 1)` deriving `K(i)`
from the pre-proof `P` of `∀ y, C(y)` with `C(y) = K(0) ∧ ((¬K(y) ∨ K(y + 1)) ∧ ¬K(s))`. -/
noncomputable def inductionChain (w i : V) : V :=
  CourseOfValues.TreeRec.result precedingLink precedingLink inductionChainStep ⟪i, w⟫

instance inductionChain_definable : 𝚺ᴬ₁-Function₂ (inductionChain : V → V → V) := by
  unfold inductionChain
  definability

lemma inductionChain_zero (c B P N : V) :
    inductionChain ⟪c, B, P, N⟫ 0 = inflate (addTerm (ordinalTag P) 0 2) (inductionBase B P) := by
  rw [inductionChain, CourseOfValues.TreeRec.result_eq]
  simp [inductionChainStep]

lemma inductionChain_succ (w i : V) :
    inductionChain w (i + 1) = inductionLink (i + 1) w (inductionChain w i) := by
  have hl : precedingLink ⟪i + 1, w⟫ < (⟪i + 1, w⟫ : V) := by
    simpa [precedingLink] using pair_lt_pair_left (lt_add_one i) w
  rw [inductionChain, CourseOfValues.TreeRec.result_eq_of_lt hl hl]
  simp [inductionChainStep, precedingLink, inductionChain]

/-- The closed normal form `∀ y, C(y)` of the instance of the principal formula of the embedded
`d = exsIntro s p t d'` at `t`. -/
noncomputable def inductionMatrix (D : V) : V :=
  closedFormula D (substs1 ℒₒᵣ (pre₃ (embeddedDerivation D)) (pre₂ (embeddedDerivation D)))

instance inductionMatrix_definable : 𝚺ᴬ₁-Function₁ (inductionMatrix : V → V) := by
  unfold inductionMatrix
  definability

/-- The cut of the induction chain up to the value `s` of `t` with `¬K(s)`, for the embedded
`d = exsIntro s p t d'`. -/
noncomputable def inductionConclusion (D : V) : V :=
  cut (rank D) (inductionFormula (inductionMatrix D) (witnessValue D))
    (inflate (addTerm (ordinalTag (existentialPremise D)) 0 (witnessValue D + 2))
      (inductionNegation (inductionMatrix D) (existentialPremise D)))
    (inductionChain
      ⟪rank D, inductionMatrix D, existentialPremise D, witnessValue D + 3⟫
      (witnessValue D))

instance inductionConclusion_definable : 𝚺ᴬ₁-Function₁ (inductionConclusion : V → V) := by
  unfold inductionConclusion
  definability

/-- The derivation of `(s + 3) ∈ N` for the value `s` of `t` of the embedded
`d = exsIntro s p t d'`. -/
noncomputable def witnessNatMem (D : V) : V :=
  natSucc (witnessValue D + 2) (natSucc (witnessValue D + 1) (natSucc (witnessValue D)
    (natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D)))))

instance witnessNatMem_definable : 𝚺ᴬ₁-Function₁ (witnessNatMem : V → V) := by
  unfold witnessNatMem
  definability

/-- The immediate subproof of the embedded `d = exsIntro s p t d'` whose principal formula is
hidden by an entry `⟪φ, m, Z, m, v⟫`: `inductionConclusion`, raised by an accumulation adding
`(s + 3) ∉ N`, and cut against `(s + 3) ∈ N`. -/
noncomputable def inductionPremise (D : V) : V :=
  cut 0 (natMem (witnessValue D + 3))
    (accumulation (witnessValue D + 4)
      (descend (ordinalTag (inductionConclusion D)) (premiseLevel D)) (inductionConclusion D))
    (inflate (premiseLevel D) (witnessNatMem D))

instance inductionPremise_definable : 𝚺ᴬ₁-Function₁ (inductionPremise : V → V) := by
  unfold inductionPremise
  definability

/-- The formula `K` of the principal formula `∃ x, ∀ y, K(0) ∧ ((¬K(y) ∨ K(y + 1)) ∧ ¬K(x))` of the
embedded `d = exsIntro s p t d'`. -/
noncomputable def inductionRuleMatrix (D : V) : V :=
  neg ℒₒᵣ (π₁ (sndIdx (π₁ (sndIdx (π₂ (sndIdx (sndIdx (sndIdx (existentialFormula D)))))))))

instance inductionRuleMatrix_definable : 𝚺ᴬ₁-Function₁ (inductionRuleMatrix : V → V) := by
  unfold inductionRuleMatrix
  definability

/-- The immediate subproof of the embedded `d = exsIntro s p t d'` of cut rank at most `1` whose
principal formula is hidden by an entry `⟪φ, m, Z, m, v⟫`: the induction rule up to the value `s` of
`t` applied to the embedding of `d'`, cut against `s ∈ N`. -/
noncomputable def inductionCut (D : V) : V :=
  cut 0 (natMem (witnessValue D))
    (inflate (premiseLevel D)
      (inductionRule (inductionRuleMatrix D) (witnessValue D) (existentialPremise D)))
    (inflate (premiseLevel D)
      (natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D))))

instance inductionCut_definable : 𝚺ᴬ₁-Function₁ (inductionCut : V → V) := by
  unfold inductionCut
  definability

open EmbeddingData

variable {n p q r : V}

/-! ## The embedding -/

/-- The tag of the last inference of the embedded derivation. -/
noncomputable def lastInference (D : V) : V := tag (embeddedDerivation D)

instance lastInference_definable : 𝚺ᴬ₁-Function₁ (lastInference : V → V) := by
  unfold lastInference
  definability

/-- The ordinal tag of the embedding with data `D`. -/
noncomputable def embeddingTag (D : V) : V := embeddingOrdinal (embeddedDerivation D) (rank D)

instance embeddingTag_definable : 𝚺ᴬ₁-Function₁ (embeddingTag : V → V) := by
  unfold embeddingTag
  definability

open Classical in
/-- The step-down argument from the ordinal tag of the embedding with data `D` to
`premiseLevel D + (i + 1)`. -/
noncomputable def levelStep (i D : V) : V :=
  if rank D ≤ 1 then fundIterate 0 (embeddingTag D) (2 - i) else fund i (embeddingTag D)

open Classical in
instance levelStep_definable : 𝚺ᴬ₁-Function₂ (levelStep : V → V → V) := by
  unfold levelStep
  apply definableFunction_ite (by definability) (by definability)
  definability

lemma shows_levelStep {i : V} (hi : i ≤ 2) (D : V) :
    Shows (levelStep i D) (addTerm (premiseLevel D) 0 (i + 1)) i (embeddingTag D) := by
  unfold levelStep premiseLevel embeddingTag
  by_cases hc : rank D ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), premiseOrdinal_of_le hc,
      embeddingOrdinal_of_le hc, omegaMulAdd_addTerm]
    have e : 8 * embeddedDerivation D + 3 = 8 * embeddedDerivation D + (i + 1) + (2 - i) := by
      rw [add_assoc, add_comm i 1, add_assoc 1, add_tsub_cancel_of_le hi]
      norm_num
    have h := shows_fundIterate (nf_omegaMulAdd 0 (8 * embeddedDerivation D + 3)) 0 (2 - i)
    rw [e, stepDownIterate_omegaMulAdd_add] at h
    rw [e]
    exact h.mono zero_le
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), premiseOrdinal_of_not_le hc,
      embeddingOrdinal_of_not_le hc, omegaMulAdd_zero_addTerm]
    have h := Shows.fund (nf_omegaMulAdd (2 * embeddedDerivation D + 1) 0) i
    rwa [stepDown_omegaMulAdd_zero] at h

/-- The principal formula of the embedded `d = exsIntro s p t d'` is hidden by an entry. -/
def IsHiddenExistential (D : V) : Prop := ∃ x ∈ hidden D, π₁ x = existentialFormula D

instance IsHiddenExistential.definable : 𝚫ᴬ₁-Predicate (IsHiddenExistential : V → Prop) := by
  unfold IsHiddenExistential
  definability

/-- The principal formula of the embedded `d = exsIntro s p t d'` is hidden by an entry
`⟪φ, m, Z, j, v⟫` with `j < m`. -/
def IsParameterExistential (D : V) : Prop :=
  IsHiddenExistential D ∧ π₁ (π₂ (π₂ (π₂ (hidingEntry D)))) < π₁ (π₂ (hidingEntry D))

instance IsParameterExistential.definable :
    𝚫ᴬ₁-Predicate (IsParameterExistential : V → Prop) := by
  unfold IsParameterExistential
  definability

open Classical in
/-- The last rule of the embedding with data `D`.
- [Fre15, Definition 2.10] -/
noncomputable def embeddingRule (D : V) : V :=
  if IsAxiom (embeddingEndSequentOfData D) then RuleTag.axiomLeaf
  else if lastInference D = 2 then
    RuleTag.conjunction
      (closedFormula D (pre₂ (embeddedDerivation D) ^⋏ pre₃ (embeddedDerivation D)))
  else if lastInference D = 3 then
    RuleTag.disjunction
      (closedFormula D (pre₂ (embeddedDerivation D) ^⋎ pre₃ (embeddedDerivation D)))
  else if lastInference D = 4 ∧ ¬IsBounded (^∀ pre₂ (embeddedDerivation D)) then
    RuleTag.universal (universalFormula D)
  else if lastInference D = 5 ∧ ¬IsHiddenExistential D then
    RuleTag.existential (witnessValue D) (existentialFormula D)
  else if 4 ≤ lastInference D ∧ lastInference D ≤ 7 then RuleTag.accumulation 0
  else RuleTag.axiomLeaf

open Classical in
instance embeddingRule_definable : 𝚺ᴬ₁-Function₁ (embeddingRule : V → V) := by
  unfold embeddingRule RuleTag.axiomLeaf
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The step-down argument of the embedding with data `D`.
- [Fre15, Definition 2.10] -/
noncomputable def embeddingStep (D : V) : V :=
  if IsAxiom (embeddingEndSequentOfData D) then identity 0
  else if lastInference D = 4 ∧ IsBounded (^∀ pre₂ (embeddedDerivation D)) then levelStep 2 D
  else if lastInference D = 5 ∧ ¬IsParameterExistential D then levelStep 1 D
  else levelStep 0 D

open Classical in
instance embeddingStep_definable : 𝚺ᴬ₁-Function₁ (embeddingStep : V → V) := by
  unfold embeddingStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The embedding of the derivation `d'` with the data of `D`, raised to the ordinal tag
`ω · (2 * d)`. -/
noncomputable def inflatedPremise (D d' : V) : V := inflate (premiseLevel D) (embedWith D d')

instance inflatedPremise_definable : 𝚺ᴬ₁-Function₂ (inflatedPremise : V → V → V) := by
  unfold inflatedPremise
  definability

/-- The immediate subproof of the embedded `d = shiftRule s d'`. -/
noncomputable def shiftPremise (D : V) : V :=
  inflate (premiseLevel D)
    (embedding (last₁ (embeddedDerivation D)) (bound D) (sndIdx (environment D)) (hidden D)
      (rank D))

instance shiftPremise_definable : 𝚺ᴬ₁-Function₁ (shiftPremise : V → V) := by
  unfold shiftPremise embedding
  definability

open Classical in
/-- The `n`-th immediate subproof of the embedded `d = allIntro s p d'`. -/
noncomputable def universalPremise (D n : V) : V :=
  if IsBounded (^∀ pre₂ (embeddedDerivation D)) then boundedUniversalPremise D
  else inflate (premiseLevel D) (universalInstance D n)

open Classical in
instance universalPremise_definable : 𝚺ᴬ₁-Function₂ (universalPremise : V → V → V) := by
  unfold universalPremise
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The `n`-th immediate subproof of the embedded `d = exsIntro s p t d'`. -/
noncomputable def existentialPremiseAt (D n : V) : V :=
  if IsParameterExistential D then parameterPremise D
  else if IsHiddenExistential D ∧ rank D ≤ 1 then inductionCut D
  else if IsHiddenExistential D then inductionPremise D
  else if n = 1 then inflate (premiseLevel D) (existentialPremise D)
  else inflate (premiseLevel D)
    (natMemDerivation (environment D) (bound D) (pre₃ (embeddedDerivation D)))

open Classical in
instance existentialPremiseAt_definable : 𝚺ᴬ₁-Function₂ (existentialPremiseAt : V → V → V) := by
  unfold existentialPremiseAt
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The `n`-th immediate subproof of the embedding with data `D`.
- [Fre15, Definition 2.10] -/
noncomputable def embeddingPremise (D n : V) : V :=
  if lastInference D = 2 ∧ n = 1 then inflatedPremise D (last₄ (embeddedDerivation D))
  else if lastInference D = 2 then inflatedPremise D (pre₄ (embeddedDerivation D))
  else if lastInference D = 3 then inflatedPremise D (last₃ (embeddedDerivation D))
  else if lastInference D = 4 then universalPremise D n
  else if lastInference D = 5 then existentialPremiseAt D n
  else if lastInference D = 6 then inflatedPremise D (last₁ (embeddedDerivation D))
  else if lastInference D = 7 then shiftPremise D
  else node 1 D 0 0

open Classical in
instance embeddingPremise_definable : 𝚺ᴬ₁-Function₂ (embeddingPremise : V → V → V) := by
  unfold embeddingPremise
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
