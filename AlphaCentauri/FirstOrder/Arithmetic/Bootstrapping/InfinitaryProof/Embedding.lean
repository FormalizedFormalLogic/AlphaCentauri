module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Measures
public import AlphaCentauri.FirstOrder.Arithmetic.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.OrdinalNotation.StepDownArgument
/-!
# The embedding of finite derivations into `Z∞`

The embedding of a cut-free derivation as a pre-proof, and the conditions of local correctness of
pre-proofs.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof

open OrdinalNotation StepDownArgument InternalMeasures
open Arithmetic (numeral)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PreProof

variable {a b c c' d d' e i j m q t w x A B D M N P X β n p r k s α Γ : V}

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

@[simp]
lemma embeddedDerivation_pair (d M e X c : V) : embeddedDerivation ⟪d, M, e, X, c⟫ = d := by
  simp [embeddedDerivation]

@[simp]
lemma bound_pair (d M e X c : V) : bound ⟪d, M, e, X, c⟫ = M := by simp [bound]

@[simp]
lemma environment_pair (d M e X c : V) : environment ⟪d, M, e, X, c⟫ = e := by simp [environment]

@[simp]
lemma hidden_pair (d M e X c : V) : hidden ⟪d, M, e, X, c⟫ = X := by simp [hidden]

@[simp]
lemma rank_pair (d M e X c : V) : rank ⟪d, M, e, X, c⟫ = c := by simp [rank]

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

/-! ## Rule tags of cuts -/

open Classical in
/-- The tag of the cut on `A`, of rank `k` if `A` is an unbounded existential formula and of rank
`0` otherwise. -/
noncomputable def cutRule (k A : V) : V :=
  if (∃ B < A, A = ^∃ B) ∧ ¬IsBounded A then RuleTag.cut k A else RuleTag.cut 0 A

open Classical in
instance cutRule_definable : 𝚺ᴬ₁-Function₂ (cutRule : V → V → V) := by
  unfold cutRule
  apply definableFunction_ite (by definability) (by definability)
  definability

lemma exists_cutRule_eq_cut (k A : V) : ∃ k', cutRule k A = RuleTag.cut k' A := by
  unfold cutRule
  split_ifs
  · use k
  · use 0

lemma cutRank_cutRule_le (k A : V) : RuleTag.cutRank (cutRule k A) ≤ k := by
  unfold cutRule
  split_ifs <;> simp

lemma IsCutFormula.of_cutRule_eq {k' A' : V} (h : IsCutFormula k A)
    (e : cutRule k A = RuleTag.cut k' A') : IsCutFormula k' A' := by
  unfold cutRule at e
  split_ifs at e with hc
  · obtain ⟨rfl, rfl⟩ : k = k' ∧ A = A' := by simpa [RuleTag.cut] using e
    exact h
  obtain ⟨rfl, rfl⟩ : 0 = k' ∧ A = A' := by simpa [RuleTag.cut] using e
  obtain ⟨hs, ⟨i, -, hi⟩ | hn⟩ := h
  · rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · exact ⟨hs, Or.inl ⟨0, le_rfl, hi⟩⟩
    obtain ⟨q, rfl, -⟩ := isSigmaPrenex_succ_iff.mp hi
    have hb : IsBounded (^∃ q) := by
      by_contra hb
      exact hc ⟨⟨q, by simp, rfl⟩, hb⟩
    exact ⟨hs, Or.inl ⟨0, le_rfl, by simpa using hb⟩⟩
  · exact ⟨hs, Or.inr hn⟩

lemma cutRule_eq_cut {k' A' : V} (h : cutRule k A = RuleTag.cut k' A') (hk : 1 ≤ k') :
    k' = k ∧ A' = A ∧ (∃ B < A, A = ^∃ B) ∧ ¬IsBounded A := by
  unfold cutRule at h
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ : k = k' ∧ A = A' := by simpa [RuleTag.cut] using h
    exact ⟨rfl, rfl, hc⟩
  · obtain ⟨rfl, -⟩ : 0 = k' ∧ A = A' := by simpa [RuleTag.cut] using h
    simp at hk

/-- `r` is the tag of the rule introducing the existential formula `A`. -/
def IsExistentialRuleOf (A r : V) : Prop := fstIdx r = 5 ∧ π₂ (sndIdx r) = A

instance IsExistentialRuleOf.definable :
    𝚫ᴬ₁-Relation (IsExistentialRuleOf : V → V → Prop) := by
  unfold IsExistentialRuleOf
  definability

lemma IsExistentialRuleOf.eq (h : IsExistentialRuleOf A r) :
    r = RuleTag.existential (π₁ (sndIdx r)) A := by
  rcases adjoin_cases r with (rfl | ⟨y, v, rfl⟩)
  · simp [IsExistentialRuleOf, fstIdx_zero] at h
  obtain ⟨h₅, hA⟩ := h
  simp only [fstIdx_adjoin, sndIdx_adjoin] at h₅ hA ⊢
  simp [RuleTag.existential, h₅, ← hA]

@[simp]
lemma isExistentialRuleOf_existential : IsExistentialRuleOf A (RuleTag.existential m A) := by
  simp [IsExistentialRuleOf, RuleTag.existential]

/-! ## Last rules -/

open Classical in
/-- The value of `lastRule c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def lastRuleStep (c r s : V) : V :=
  if fstIdx c = 1 then embeddingRule (data c)
  else if fstIdx c = 3 then RuleTag.accumulation 0
  else if fstIdx c = 4 then cutRule (π₁ (data c)) (π₂ (data c))
  else if fstIdx c = 5 ∧ r = RuleTag.universal (π₁ (data c)) then
    RuleTag.accumulation (π₂ (data c))
  else if fstIdx c = 6 ∧ r = RuleTag.conjunction (π₁ (data c)) then
    RuleTag.accumulation (π₂ (data c))
  else if fstIdx c = 7 ∧ r = RuleTag.disjunction (data c) then RuleTag.accumulation 0
  else if 5 ≤ fstIdx c ∧ fstIdx c ≤ 7 then r
  else if fstIdx c = 8 ∧ IsExistentialRuleOf (π₂ (data c)) s then
    cutRule (π₁ (data c) - 1) (complement (allInstance (π₂ (data c)) (π₁ (sndIdx s))))
  else if fstIdx c = 8 then s
  else if (fstIdx c = 9 ∨ fstIdx c = 10) ∧ 1 ≤ RuleTag.cutRank r then RuleTag.accumulation 0
  else if fstIdx c = 9 ∨ fstIdx c = 10 then r
  else if fstIdx c = 11 then RuleTag.induction (π₁ (data c)) (π₂ (data c))
  else RuleTag.axiomLeaf

open Classical in
instance lastRuleStep_definable : 𝚺ᴬ₁-Function₃ (lastRuleStep : V → V → V → V) := by
  unfold lastRuleStep RuleTag.axiomLeaf
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The last rule of a pre-proof.
- [Fre15, Definition 2.10] -/
noncomputable def lastRule : V → V := recursion lastRuleStep

instance lastRule_definable : 𝚺ᴬ₁-Function₁ (lastRule : V → V) := by
  unfold lastRule
  infer_instance

lemma lastRule_node (t D p q : V) :
    lastRule (node t D p q) = lastRuleStep (node t D p q) (lastRule p) (lastRule q) :=
  recursion_eq lastRuleStep t D p q

@[simp]
lemma lastRule_embedding (d M e X c : V) :
    lastRule (embedding d M e X c) = embeddingRule ⟪d, M, e, X, c⟫ := by
  simp [embedding, lastRule_node, lastRuleStep]

@[simp]
lemma lastRule_axiomLeaf (α Γ : V) : lastRule (axiomLeaf α Γ) = RuleTag.axiomLeaf := by
  have h : ¬(5 : V) ≤ 2 := by exact_mod_cast (by decide : ¬(5 : ℕ) ≤ 2)
  simp [axiomLeaf, lastRule_node, lastRuleStep, h]

@[simp]
lemma lastRule_accumulation (m s p : V) :
    lastRule (accumulation m s p) = RuleTag.accumulation 0 := by
  simp [accumulation, lastRule_node, lastRuleStep]

@[simp]
lemma lastRule_cut (k A p q : V) : lastRule (cut k A p q) = cutRule k A := by
  simp [cut, lastRule_node, lastRuleStep]

private lemma tag_facts :
    ¬(7 : V) < 5 ∧ ¬(7 : V) < 6 ∧ (5 : V) ≤ 6 ∧ (5 : V) ≤ 8 ∧ ¬(8 : V) ≤ 7 ∧ (5 : V) ≤ 9 ∧
      ¬(9 : V) ≤ 7 ∧ (5 : V) ≤ 10 ∧ ¬(10 : V) ≤ 7 ∧ (5 : V) ≤ 11 ∧ ¬(11 : V) ≤ 7 := by
  and_intros <;> norm_num

@[simp]
lemma lastRule_inductionRule (Q v p : V) :
    lastRule (inductionRule Q v p) = RuleTag.induction Q v := by
  simp [inductionRule, lastRule_node, lastRuleStep, tag_facts]

lemma lastRule_inversionAll (A m p : V) :
    lastRule (inversionAll A m p) =
      if lastRule p = RuleTag.universal A then RuleTag.accumulation m else lastRule p := by
  split_ifs with h <;> simp [inversionAll, lastRule_node, lastRuleStep, h, tag_facts]

lemma lastRule_inversionAnd (A j p : V) :
    lastRule (inversionAnd A j p) =
      if lastRule p = RuleTag.conjunction A then RuleTag.accumulation j else lastRule p := by
  split_ifs with h <;> simp [inversionAnd, lastRule_node, lastRuleStep, h, tag_facts]

lemma lastRule_inversionOr (A p : V) :
    lastRule (inversionOr A p) =
      if lastRule p = RuleTag.disjunction A then RuleTag.accumulation 0 else lastRule p := by
  split_ifs with h <;> simp [inversionOr, lastRule_node, lastRuleStep, h, tag_facts]

open Classical in
lemma lastRule_reduction (k A p q : V) :
    lastRule (reduction k A p q) =
      if IsExistentialRuleOf A (lastRule q) then
        cutRule (k - 1) (complement (allInstance A (π₁ (sndIdx (lastRule q)))))
      else lastRule q := by
  split_ifs with h <;> simp [reduction, lastRule_node, lastRuleStep, h, tag_facts]

private lemma lastRule_elimination (ht : t = 9 ∨ t = 10) (p : V) :
    lastRule (node t 0 p 0) =
      if 1 ≤ RuleTag.cutRank (lastRule p) then RuleTag.accumulation 0 else lastRule p := by
  rcases ht with (rfl | rfl) <;> split_ifs with h <;>
    simp [lastRule_node, lastRuleStep, h, tag_facts]

lemma lastRule_cutEliminationZero (p : V) :
    lastRule (cutEliminationZero p) =
      if 1 ≤ RuleTag.cutRank (lastRule p) then RuleTag.accumulation 0 else lastRule p :=
  lastRule_elimination (Or.inl rfl) p

lemma lastRule_cutElimination (p : V) :
    lastRule (cutElimination p) =
      if 1 ≤ RuleTag.cutRank (lastRule p) then RuleTag.accumulation 0 else lastRule p :=
  lastRule_elimination (Or.inr rfl) p

/-! ## Step-down arguments -/

open Classical in
/-- The step-down argument `α + s` of the reduction of a pre-proof with ordinal tag `α` against a
pre-proof with step-down argument `s`, or the identity on `0` if it is not well-typed. -/
noncomputable def reductionStep (α s : V) : V :=
  if WellTyped (StepDownArgument.add α s) then StepDownArgument.add α s else identity 0

open Classical in
instance reductionStep_definable : 𝚺ᴬ₁-Function₂ (reductionStep : V → V → V) := by
  unfold reductionStep
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The coefficient `2` of the lifted step-down argument of a cut elimination of `p` whose last
rule is a cut of positive rank, and `1` otherwise. -/
noncomputable def eliminationCoefficient (p : V) : V :=
  if 1 ≤ RuleTag.cutRank (lastRule p) then 2 else 1

open Classical in
/-- The summand `2` of the lifted step-down argument of a cut elimination of `p` whose last rule
introduces an existential formula, and `1` otherwise. -/
noncomputable def eliminationSummand (p : V) : V := if fstIdx (lastRule p) = 5 then 2 else 1

open Classical in
instance eliminationCoefficient_definable :
    𝚺ᴬ₁-Function₁ (eliminationCoefficient : V → V) := by
  unfold eliminationCoefficient
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
instance eliminationSummand_definable : 𝚺ᴬ₁-Function₁ (eliminationSummand : V → V) := by
  unfold eliminationSummand
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The value of `lastStep c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def lastStepStep (c r s : V) : V :=
  if fstIdx c = 1 then embeddingStep (data c)
  else if fstIdx c = 2 then identity (π₁ (data c))
  else if fstIdx c = 3 then π₂ (data c)
  else if fstIdx c = 4 then identity (addTerm (ordinalTag (left c)) 0 1)
  else if 5 ≤ fstIdx c ∧ fstIdx c ≤ 7 then r
  else if fstIdx c = 8 then reductionStep (ordinalTag (left c)) s
  else if fstIdx c = 9 then
    threePowLift (eliminationCoefficient (left c)) (eliminationSummand (left c)) r
  else if fstIdx c = 10 then
    omegaPowLift (eliminationCoefficient (left c)) (eliminationSummand (left c)) r
  else if fstIdx c = 11 then identity (addTerm (ordinalTag (left c)) 0 2)
  else identity 0

open Classical in
instance lastStepStep_definable : 𝚺ᴬ₁-Function₃ (lastStepStep : V → V → V → V) := by
  unfold lastStepStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The step-down argument of a pre-proof.
- [Fre15, Definition 2.10] -/
noncomputable def lastStep : V → V := recursion lastStepStep

instance lastStep_definable : 𝚺ᴬ₁-Function₁ (lastStep : V → V) := by
  unfold lastStep
  infer_instance

lemma lastStep_node (t D p q : V) :
    lastStep (node t D p q) = lastStepStep (node t D p q) (lastStep p) (lastStep q) :=
  recursion_eq lastStepStep t D p q

@[simp]
lemma lastStep_accumulation (m s p : V) : lastStep (accumulation m s p) = s := by
  simp [accumulation, lastStep_node, lastStepStep]

@[simp]
lemma lastStep_cut (k A p q : V) :
    lastStep (cut k A p q) = identity (addTerm (ordinalTag p) 0 1) := by
  simp [cut, lastStep_node, lastStepStep]

@[simp]
lemma lastStep_embedding (d M e X c : V) :
    lastStep (embedding d M e X c) = embeddingStep ⟪d, M, e, X, c⟫ := by
  simp [embedding, lastStep_node, lastStepStep]

@[simp]
lemma lastStep_inversionAll (A m p : V) : lastStep (inversionAll A m p) = lastStep p := by
  simp [inversionAll, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_inversionAnd (A j p : V) : lastStep (inversionAnd A j p) = lastStep p := by
  simp [inversionAnd, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_inversionOr (A p : V) : lastStep (inversionOr A p) = lastStep p := by
  simp [inversionOr, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_reduction (k A p q : V) :
    lastStep (reduction k A p q) = reductionStep (ordinalTag p) (lastStep q) := by
  simp [reduction, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_cutEliminationZero (p : V) :
    lastStep (cutEliminationZero p) =
      threePowLift (eliminationCoefficient p) (eliminationSummand p) (lastStep p) := by
  simp [cutEliminationZero, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_cutElimination (p : V) :
    lastStep (cutElimination p) =
      omegaPowLift (eliminationCoefficient p) (eliminationSummand p) (lastStep p) := by
  simp [cutElimination, lastStep_node, lastStepStep, tag_facts]

@[simp]
lemma lastStep_inductionRule (Q v p : V) :
    lastStep (inductionRule Q v p) = identity (addTerm (ordinalTag p) 0 2) := by
  simp [inductionRule, lastStep_node, lastStepStep, tag_facts]

/-! ## Immediate subproofs -/

/-- For the reduction `c` whose right subterm ends with the rule introducing its cut formula
`∃ x, C(x)` from `C(m)`, the reduction of the left subterm against `P` deriving `C(m)`, raised by
an accumulation. -/
noncomputable def crucialInstancePremise (c P : V) : V :=
  accumulation 0
    (identity (addTerm (meshingSum (ordinalTag (left c)) (ordinalTag P)) 0 1))
    (reduction (π₁ (data c)) (π₂ (data c)) (left c) P)

instance crucialInstancePremise_definable :
    𝚺ᴬ₁-Function₂ (crucialInstancePremise : V → V → V) := by
  unfold crucialInstancePremise
  definability

/-- For the reduction `c` whose right subterm ends with the rule introducing its cut formula
`∃ x, C(x)` from `C(m)`, the inversion at `m` of the left subterm deriving `¬∃ x, C(x)`. -/
noncomputable def crucialInversion (c : V) : V :=
  inversionAll (complement (π₂ (data c))) (π₁ (sndIdx (lastRule (right c)))) (left c)

instance crucialInversion_definable : 𝚺ᴬ₁-Function₁ (crucialInversion : V → V) := by
  unfold crucialInversion
  definability

open Classical in
/-- For the reduction `c` whose right subterm ends with the rule introducing its cut formula
`∃ x, C(x)` from `C(m)`, the cut of `crucialInversion c` deriving `¬C(m)` and `m ∉ N` with the
reduction of the left subterm against `P` deriving `m ∈ N`. -/
noncomputable def crucialInversionPremise (c P : V) : V :=
  if ordinalTag P ≠ 0 ∧
      WellTyped (StepDownArgument.add (ordinalTag (left c)) (toOne (ordinalTag P))) then
    cut 0 (natMem (π₁ (sndIdx (lastRule (right c)))))
      (accumulation 0 (StepDownArgument.add (ordinalTag (left c)) (toOne (ordinalTag P)))
        (crucialInversion c))
      (reduction (π₁ (data c)) (π₂ (data c)) (left c) P)
  else cut 0 (natMem (π₁ (sndIdx (lastRule (right c))))) (crucialInversion c)
      (reduction (π₁ (data c)) (π₂ (data c)) (left c) P)

open Classical in
instance crucialInversionPremise_definable :
    𝚺ᴬ₁-Function₂ (crucialInversionPremise : V → V → V) := by
  unfold crucialInversionPremise
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The `i`-th immediate subproof of the reduction `c`, given the triple `b` of the `0`-th, the
`1`-st and the `i`-th immediate subproofs of its right subterm. -/
noncomputable def reductionPremise (c i b : V) : V :=
  if IsExistentialRuleOf (π₂ (data c)) (lastRule (right c)) ∧ i = 1 then
    crucialInversionPremise c (π₁ b)
  else if IsExistentialRuleOf (π₂ (data c)) (lastRule (right c)) then
    crucialInstancePremise c (π₁ (π₂ b))
  else reduction (π₁ (data c)) (π₂ (data c)) (left c) (π₂ (π₂ b))

open Classical in
instance reductionPremise_definable : 𝚺ᴬ₁-Function₃ (reductionPremise : V → V → V → V) := by
  unfold reductionPremise
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The immediate subproof of the cut elimination `c`, given the triple `a` of the `0`-th, the
`1`-st and the `i`-th immediate subproofs of its subterm: the reduction of the cut eliminations
of the premises of a cut of positive rank, and the cut elimination of the `i`-th immediate
subproof otherwise. -/
noncomputable def eliminationPremise (c a : V) : V :=
  if 1 ≤ RuleTag.cutRank (lastRule (left c)) then
    reduction (π₁ (sndIdx (lastRule (left c)))) (π₂ (sndIdx (lastRule (left c))))
      (node (fstIdx c) 0 (π₁ a) 0) (node (fstIdx c) 0 (π₁ (π₂ a)) 0)
  else node (fstIdx c) 0 (π₂ (π₂ a)) 0

open Classical in
instance eliminationPremise_definable : 𝚺ᴬ₁-Function₂ (eliminationPremise : V → V → V) := by
  unfold eliminationPremise
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The `i`-th immediate subproof of the induction rule with data `D = ⟪Q, v⟫` applied to `P`: the
base for `i = 0`, the step from `i - 1` to `i` for `0 < i ≤ v`, and the negation of the instance at
`v` for `v < i`. -/
noncomputable def inductionRulePremise (D P i : V) : V :=
  if i = 0 then inductionBase (inductionAxiomInstance (π₁ D) (π₂ D)) P
  else if i ≤ π₂ D then inductionStep (inductionAxiomInstance (π₁ D) (π₂ D)) P (π₂ D) (i - 1)
  else inductionNegation (inductionAxiomInstance (π₁ D) (π₂ D)) P

open Classical in
instance inductionRulePremise_definable :
    𝚺ᴬ₁-Function₃ (inductionRulePremise : V → V → V → V) := by
  unfold inductionRulePremise
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

open Classical in
/-- The `i`-th immediate subproof of `c`, given the triples `a` and `b` of the `0`-th, the `1`-st
and the `i`-th immediate subproofs of its immediate subterms. -/
noncomputable def premiseStep (c i a b : V) : V :=
  if lastRule c = RuleTag.axiomLeaf then c
  else if fstIdx c = 1 then embeddingPremise (data c) i
  else if fstIdx c = 3 then left c
  else if fstIdx c = 4 ∧ i = 1 then right c
  else if fstIdx c = 4 then left c
  else if 5 ≤ fstIdx c ∧ fstIdx c ≤ 7 then node (fstIdx c) (data c) (π₂ (π₂ a)) 0
  else if fstIdx c = 8 then reductionPremise c i b
  else if fstIdx c = 9 ∨ fstIdx c = 10 then eliminationPremise c a
  else if fstIdx c = 11 then inductionRulePremise (data c) (left c) i
  else c

open Classical in
instance premiseStep_definable : 𝚺ᴬ₁-Function₄ (premiseStep : V → V → V → V → V) := by
  unfold premiseStep RuleTag.axiomLeaf
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The value of `premisePair c`, given its values `a` and `b` at the immediate subterms. -/
noncomputable def premisePairStep (c a b : V) : V :=
  ⟪premiseStep c 0 ⟪π₁ a, π₂ a, π₁ a⟫ ⟪π₁ b, π₂ b, π₁ b⟫,
    premiseStep c 1 ⟪π₁ a, π₂ a, π₂ a⟫ ⟪π₁ b, π₂ b, π₂ b⟫⟫

instance premisePairStep_definable : 𝚺ᴬ₁-Function₃ (premisePairStep : V → V → V → V) := by
  unfold premisePairStep
  definability

/-- The pair of the `0`-th and the `1`-st immediate subproofs of a pre-proof. -/
noncomputable def premisePair : V → V := recursion premisePairStep

instance premisePair_definable : 𝚺ᴬ₁-Function₁ (premisePair : V → V) := by
  unfold premisePair
  infer_instance

/-- The position `⟪left c, n⟫` for `x = ⟪c, n⟫`. -/
noncomputable def leftPosition (x : V) : V := ⟪left (π₁ x), π₂ x⟫

/-- The position `⟪right c, n⟫` for `x = ⟪c, n⟫`. -/
noncomputable def rightPosition (x : V) : V := ⟪right (π₁ x), π₂ x⟫

instance leftPosition_definable : 𝚺ᴬ₁-Function₁ (leftPosition : V → V) := by
  unfold leftPosition
  definability

instance rightPosition_definable : 𝚺ᴬ₁-Function₁ (rightPosition : V → V) := by
  unfold rightPosition
  definability

/-- The value of `premiseAt` at `x = ⟪c, n⟫`, given its values `a` and `b` at the positions of
the immediate subterms. -/
noncomputable def premiseAtStep (x a b : V) : V :=
  premiseStep (π₁ x) (π₂ x)
    ⟪π₁ (premisePair (left (π₁ x))), π₂ (premisePair (left (π₁ x))), a⟫
    ⟪π₁ (premisePair (right (π₁ x))), π₂ (premisePair (right (π₁ x))), b⟫

instance premiseAtStep_definable : 𝚺ᴬ₁-Function₃ (premiseAtStep : V → V → V → V) := by
  unfold premiseAtStep
  definability

/-- The `n`-th immediate subproof of a pre-proof, computed along its immediate subterms for a
fixed `n`. -/
noncomputable def premiseAt (p n : V) : V :=
  CourseOfValues.TreeRec.result leftPosition rightPosition premiseAtStep ⟪p, n⟫

instance premiseAt_definable : 𝚺ᴬ₁-Function₂ (premiseAt : V → V → V) := by
  unfold premiseAt
  definability

open Classical in
/-- The `n`-th immediate subproof of a pre-proof.
- [Fre15, Definition 2.10] -/
noncomputable def premise (p n : V) : V :=
  if n = 0 then π₁ (premisePair p) else if n = 1 then π₂ (premisePair p) else premiseAt p n

open Classical in
instance premise_definable : 𝚺ᴬ₁-Function₂ (premise : V → V → V) := by
  unfold premise
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

lemma premise_node (t D p q n : V) :
    premise (node t D p q) n =
      premiseStep (node t D p q) n ⟪premise p 0, premise p 1, premise p n⟫
        ⟪premise q 0, premise q 1, premise q n⟫ := by
  rcases eq_or_ne n 0 with (rfl | hn₀)
  · simp [premise, premisePair, recursion_eq, premisePairStep]
  rcases eq_or_ne n 1 with (rfl | hn₁)
  · simp [premise, premisePair, recursion_eq, premisePairStep]
  have hl : leftPosition ⟪node t D p q, n⟫ < (⟪node t D p q, n⟫ : V) := by
    simpa [leftPosition] using pair_lt_pair_left (left_lt (node_ne_zero t D p q)) n
  have hr : rightPosition ⟪node t D p q, n⟫ < (⟪node t D p q, n⟫ : V) := by
    simpa [rightPosition] using pair_lt_pair_left (right_lt (node_ne_zero t D p q)) n
  simp only [premise, hn₀, hn₁, ite_false]
  rw [premiseAt, CourseOfValues.TreeRec.result_eq_of_lt hl hr]
  simp [premiseAtStep, leftPosition, rightPosition, premiseAt]

/-- A pre-proof whose last rule is the axiom rule is its own immediate subproof.
- [Fre15, Lemma 2.11] -/
lemma premise_eq_self (h : lastRule p = RuleTag.axiomLeaf) (n : V) : premise p n = p := by
  have hstep (i a b : V) : premiseStep p i a b = p := by simp [premiseStep, h]
  unfold premise
  split_ifs
  · rw [premisePair, recursion, CourseOfValues.TreeRec.result_eq]
    simp [premisePairStep, hstep]
  · rw [premisePair, recursion, CourseOfValues.TreeRec.result_eq]
    simp [premisePairStep, hstep]
  · rw [premiseAt, CourseOfValues.TreeRec.result_eq]
    simp [premiseAtStep, hstep]

@[simp]
lemma premise_axiomLeaf (α Γ n : V) : premise (axiomLeaf α Γ) n = axiomLeaf α Γ :=
  premise_eq_self (by simp) n

@[simp]
lemma premise_accumulation (m s p n : V) : premise (accumulation m s p) n = p := by
  have hne : lastRule (accumulation m s p) ≠ RuleTag.axiomLeaf := by
    simp [RuleTag.axiomLeaf, RuleTag.accumulation]
  rw [accumulation] at hne ⊢
  rw [premise_node, premiseStep]
  simp [hne]

@[simp]
lemma premise_cut (k A p q n : V) : premise (cut k A p q) n = if n = 1 then q else p := by
  obtain ⟨k', hk'⟩ := exists_cutRule_eq_cut k A
  have hne : lastRule (cut k A p q) ≠ RuleTag.axiomLeaf := by
    simp [hk', RuleTag.axiomLeaf, RuleTag.cut]
  rw [cut] at hne ⊢
  rw [premise_node, premiseStep]
  split_ifs <;> simp_all

lemma premise_embedding (h : embeddingRule ⟪d, M, e, X, c⟫ ≠ RuleTag.axiomLeaf) (n : V) :
    premise (embedding d M e X c) n = embeddingPremise ⟪d, M, e, X, c⟫ n := by
  rw [← lastRule_embedding] at h
  rw [embedding] at h ⊢
  rw [premise_node, premiseStep]
  simp [h]

private lemma premise_inversion (ht : 5 ≤ t ∧ t ≤ 7)
    (hr : lastRule (node t D p 0) = RuleTag.axiomLeaf → lastRule p = RuleTag.axiomLeaf) (n : V) :
    premise (node t D p 0) n = node t D (premise p n) 0 := by
  by_cases h : lastRule (node t D p 0) = RuleTag.axiomLeaf
  · rw [premise_eq_self h, premise_eq_self (hr h)]
  have h₁ : t ≠ 1 := by
    rintro rfl
    norm_num at ht
  have h₃ : t ≠ 3 := by
    rintro rfl
    norm_num at ht
  have h₄ : t ≠ 4 := by
    rintro rfl
    norm_num at ht
  rw [premise_node, premiseStep]
  simp [h, h₁, h₃, h₄, ht]

@[simp]
lemma premise_inversionAll (A m p n : V) :
    premise (inversionAll A m p) n = inversionAll A m (premise p n) := by
  apply premise_inversion (by norm_num)
  intro h
  rw [← inversionAll, lastRule_inversionAll] at h
  split_ifs at h
  · simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h
  · exact h

@[simp]
lemma premise_inversionAnd (A j p n : V) :
    premise (inversionAnd A j p) n = inversionAnd A j (premise p n) := by
  apply premise_inversion (by norm_num)
  intro h
  rw [← inversionAnd, lastRule_inversionAnd] at h
  split_ifs at h
  · simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h
  · exact h

@[simp]
lemma premise_inversionOr (A p n : V) :
    premise (inversionOr A p) n = inversionOr A (premise p n) := by
  apply premise_inversion (by norm_num)
  intro h
  rw [← inversionOr, lastRule_inversionOr] at h
  split_ifs at h
  · simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h
  · exact h

lemma premise_reduction (k A p q n : V) :
    premise (reduction k A p q) n =
      reductionPremise (reduction k A p q) n ⟪premise q 0, premise q 1, premise q n⟫ := by
  by_cases h : lastRule (reduction k A p q) = RuleTag.axiomLeaf
  · have hq : lastRule q = RuleTag.axiomLeaf := by
      rw [lastRule_reduction] at h
      split_ifs at h
      · obtain ⟨k', hk'⟩ := exists_cutRule_eq_cut (k - 1)
          (complement (allInstance A (π₁ (sndIdx (lastRule q)))))
        simp [hk', RuleTag.cut, RuleTag.axiomLeaf] at h
      · exact h
    have hne : ¬IsExistentialRuleOf A (lastRule q) := by
      simp [IsExistentialRuleOf, hq, RuleTag.axiomLeaf]
    rw [premise_eq_self h]
    simp [reductionPremise, reduction, hne, premise_eq_self hq]
  rw [reduction] at h ⊢
  rw [premise_node, premiseStep]
  simp [h, tag_facts]

lemma premise_reduction_of_not (h : ¬IsExistentialRuleOf A (lastRule q)) (n : V) :
    premise (reduction k A p q) n = reduction k A p (premise q n) := by
  rw [premise_reduction]
  simp [reductionPremise, reduction, h]

lemma premise_reduction_one (h : IsExistentialRuleOf A (lastRule q)) :
    premise (reduction k A p q) 1 = crucialInversionPremise (reduction k A p q) (premise q 0) := by
  rw [premise_reduction, reductionPremise]
  simp [reduction, h]

lemma premise_reduction_of_ne_one (h : IsExistentialRuleOf A (lastRule q)) (hn : n ≠ 1) :
    premise (reduction k A p q) n = crucialInstancePremise (reduction k A p q) (premise q 1) := by
  rw [premise_reduction, reductionPremise]
  simp [reduction, h, hn]

private lemma premise_elimination (ht : t = 9 ∨ t = 10) (n : V) :
    premise (node t 0 p 0) n =
      if 1 ≤ RuleTag.cutRank (lastRule p) then
        reduction (π₁ (sndIdx (lastRule p))) (π₂ (sndIdx (lastRule p)))
          (node t 0 (premise p 0) 0) (node t 0 (premise p 1) 0)
      else node t 0 (premise p n) 0 := by
  by_cases h : lastRule (node t 0 p 0) = RuleTag.axiomLeaf
  · have hp : lastRule p = RuleTag.axiomLeaf ∧ ¬1 ≤ RuleTag.cutRank (lastRule p) := by
      rw [lastRule_elimination ht] at h
      split_ifs at h with hc
      · simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h
      · exact ⟨h, hc⟩
    rw [premise_eq_self h, ite_eq_right hp.2, premise_eq_self hp.1]
  rw [premise_node, premiseStep]
  rcases ht with (rfl | rfl) <;> simp [h, tag_facts, eliminationPremise]

lemma premise_cutEliminationZero_of_cut (h : lastRule p = RuleTag.cut k A) (hk : 1 ≤ k)
    (n : V) :
    premise (cutEliminationZero p) n =
      reduction k A (cutEliminationZero (premise p 0)) (cutEliminationZero (premise p 1)) := by
  simp only [cutEliminationZero]
  rw [premise_elimination (Or.inl rfl), h, RuleTag.cutRank_cut, ite_eq_left hk]
  simp [RuleTag.cut]

lemma premise_cutEliminationZero (h : RuleTag.cutRank (lastRule p) = 0) (n : V) :
    premise (cutEliminationZero p) n = cutEliminationZero (premise p n) := by
  simp only [cutEliminationZero]
  rw [premise_elimination (Or.inl rfl), h]
  simp

lemma premise_cutElimination_of_cut (h : lastRule p = RuleTag.cut k A) (hk : 1 ≤ k) (n : V) :
    premise (cutElimination p) n =
      reduction k A (cutElimination (premise p 0)) (cutElimination (premise p 1)) := by
  simp only [cutElimination]
  rw [premise_elimination (Or.inr rfl), h, RuleTag.cutRank_cut, ite_eq_left hk]
  simp [RuleTag.cut]

lemma premise_cutElimination (h : RuleTag.cutRank (lastRule p) = 0) (n : V) :
    premise (cutElimination p) n = cutElimination (premise p n) := by
  simp only [cutElimination]
  rw [premise_elimination (Or.inr rfl), h]
  simp

lemma premise_inductionRule (Q v p n : V) :
    premise (inductionRule Q v p) n = inductionRulePremise ⟪Q, v⟫ p n := by
  have hne : lastRule (inductionRule Q v p) ≠ RuleTag.axiomLeaf := by
    simp [RuleTag.axiomLeaf, RuleTag.induction]
  rw [inductionRule] at hne ⊢
  rw [premise_node, premiseStep]
  simp [hne, tag_facts]

/-! ## Local correctness -/

open Classical in
/-- The base of the step-downs of `p`: `natBound (endSequent p)` if `p` has accumulation rank `0`,
and `threePow (natBound (endSequent p) + 1)` otherwise.
- [Fre15, p. 11] -/
noncomputable def stepBase (p : V) : V :=
  if accumulationRank p = 0 then natBound (endSequent p)
  else threePow (natBound (endSequent p) + 1)

open Classical in
instance stepBase_definable : 𝚺ᴬ₁-Function₁ (stepBase : V → V) := by
  unfold stepBase
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The cut rank of `p` bounds that of its last rule and that of its `n`-th immediate subproof.
- [Fre15, Definition 2.13] -/
def IsCutCorrectAt (p n : V) : Prop :=
  RuleTag.cutRank (lastRule p) ≤ cutRank p ∧ cutRank (premise p n) ≤ cutRank p

/-- The accumulation rank of `p` bounds that of its `n`-th immediate subproof.
- [Fre15, Definition 2.13] -/
def IsAccumulationCorrectAt (p n : V) : Prop := accumulationRank (premise p n) ≤ accumulationRank p

/-- The ordinal tag of `p` is at least `2` if its last rule is the axiom rule, and otherwise the
step-down argument of `p` leads from the ordinal tag of its `n`-th immediate subproof plus `2`,
for a rule introducing an existential formula, or plus `1` to the ordinal tag of `p`, with base at
most `stepBase p`.
- [Fre15, Definition 2.13] -/
def IsStepCorrectAt (p n : V) : Prop :=
  (lastRule p = RuleTag.axiomLeaf → Lt (oadd 0 1 0) (ordinalTag p)) ∧
    (fstIdx (lastRule p) = 5 →
      Shows (lastStep p) (addTerm (ordinalTag (premise p n)) 0 2) (stepBase p) (ordinalTag p)) ∧
    (lastRule p ≠ RuleTag.axiomLeaf → fstIdx (lastRule p) ≠ 5 →
      Shows (lastStep p) (addTerm (ordinalTag (premise p n)) 0 1) (stepBase p) (ordinalTag p))

/-- A last induction rule of `p` up to `v` inducts on a `𝚺ᴬ₁` prenex formula `Q`, has `v` bounded
by the end-sequent of `p`, and the end-sequent of the `n`-th immediate subproof of `p` fits it. -/
def IsInductionCorrectAt (p n : V) : Prop :=
  ∀ Q < lastRule p, ∀ v < lastRule p, lastRule p = RuleTag.induction Q v →
    (ℒₒᵣ).IsSemisentence 1 Q ∧ (∃ i ≤ 1, IsSigmaPrenex i Q) ∧ v ≤ natBound (endSequent p) ∧
    (n = 0 → endSequent (premise p n) ⊆ insert (inductionInstance Q 0) (endSequent p)) ∧
    (0 < n → n ≤ v → endSequent (premise p n) ⊆ insert (complement (inductionInstance Q (n - 1)))
      (insert (inductionInstance Q n) (endSequent p))) ∧
    (v < n → endSequent (premise p n) ⊆ insert (complement (inductionInstance Q v)) (endSequent p))

/-- The end-sequents of `p` and of its immediate subproofs fit the last rule of `p`, a last rule
cutting at rank `k` cuts a cut formula of rank `k`, unbounded and existential if `1 ≤ k`, a last
universal rule introduces an unbounded formula, and a last induction rule up to `v` inducts on a
`𝚺ᴬ₁` prenex formula and has `v` bounded by its end-sequent.
- [Fre15, Definition 2.13] -/
def IsEndCorrectAt (p n : V) : Prop :=
  (lastRule p = RuleTag.axiomLeaf → IsAxiom (endSequent p)) ∧
    (lastRule p = RuleTag.accumulation n → endSequent (premise p n) ⊆ endSequent p) ∧
    (∀ A < lastRule p, lastRule p = RuleTag.disjunction A →
      (∃ A₀ < A, ∃ A₁ < A, A = A₀ ^⋎ A₁) ∧ A ∈ endSequent p ∧
      endSequent (premise p 0) ⊆ insert (π₁ (sndIdx A)) (insert (π₂ (sndIdx A)) (endSequent p))) ∧
    (∀ A < lastRule p, lastRule p = RuleTag.conjunction A →
      (∃ A₀ < A, ∃ A₁ < A, A = A₀ ^⋏ A₁) ∧ A ∈ endSequent p ∧
      endSequent (premise p 0) ⊆ insert (π₁ (sndIdx A)) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert (π₂ (sndIdx A)) (endSequent p)) ∧
    (∀ k < lastRule p, ∀ A < lastRule p, lastRule p = RuleTag.cut k A →
      IsCutFormula k A ∧ (1 ≤ k → (∃ B < A, A = ^∃ B) ∧ ¬IsBounded A) ∧
      endSequent (premise p 0) ⊆ insert (complement A) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert A (endSequent p)) ∧
    (∀ m < lastRule p, ∀ A < lastRule p, lastRule p = RuleTag.existential m A →
      (∃ B < A, A = ^∃ B) ∧ A ∈ endSequent p ∧
      endSequent (premise p 0) ⊆ insert (natMem m) (endSequent p) ∧
      endSequent (premise p 1) ⊆ insert (allInstance A m) (endSequent p)) ∧
    (∀ A < lastRule p, lastRule p = RuleTag.universal A →
      (∃ B < A, A = ^∀ B) ∧ ¬IsBounded A ∧ A ∈ endSequent p ∧
      endSequent (premise p n) ⊆ insert (natNotMem n) (insert (allInstance A n) (endSequent p))) ∧
    IsInductionCorrectAt p n

/-- The local correctness of `p` at its `n`-th immediate subproof.
- [Fre15, Definition 2.13] -/
def IsLocallyCorrectAt (p n : V) : Prop :=
  IsCutCorrectAt p n ∧ IsAccumulationCorrectAt p n ∧ IsStepCorrectAt p n ∧ IsEndCorrectAt p n

/-- `p` is locally correct at each of its immediate subproofs.
- [Fre15, Definition 2.13] -/
def IsLocallyCorrect (p : V) : Prop := ∀ n, IsLocallyCorrectAt p n

instance IsCutCorrectAt.definable : 𝚫ᴬ₁-Relation (IsCutCorrectAt : V → V → Prop) := by
  unfold IsCutCorrectAt
  definability

instance IsAccumulationCorrectAt.definable :
    𝚫ᴬ₁-Relation (IsAccumulationCorrectAt : V → V → Prop) := by
  unfold IsAccumulationCorrectAt
  definability

instance IsStepCorrectAt.definable : 𝚫ᴬ₁-Relation (IsStepCorrectAt : V → V → Prop) := by
  unfold IsStepCorrectAt Shows WellTyped RuleTag.axiomLeaf
  definability

instance IsInductionCorrectAt.definable :
    𝚫ᴬ₁-Relation (IsInductionCorrectAt : V → V → Prop) := by
  unfold IsInductionCorrectAt
  definability

instance IsEndCorrectAt.definable : 𝚫ᴬ₁-Relation (IsEndCorrectAt : V → V → Prop) := by
  unfold IsEndCorrectAt RuleTag.axiomLeaf
  definability

instance IsLocallyCorrectAt.definable : 𝚫ᴬ₁-Relation (IsLocallyCorrectAt : V → V → Prop) := by
  unfold IsLocallyCorrectAt
  definability

instance IsLocallyCorrect.definable : 𝚷ᴬ₁-Predicate (IsLocallyCorrect : V → Prop) := by
  unfold IsLocallyCorrect
  definability

/-! ## Local correctness of axioms, accumulations and cuts -/

lemma natBound_le_stepBase (p : V) : natBound (endSequent p) ≤ stepBase p := by
  unfold stepBase
  split_ifs
  · rfl
  · exact le_of_lt (lt_of_le_of_lt le_self_add (lt_threePow _))

/-- A pre-proof whose last rule is the axiom rule is locally correct when its end-sequent is an
axiom and its ordinal tag is at least `2`. -/
lemma isLocallyCorrectAt_of_lastRule_eq_axiomLeaf (h : lastRule p = RuleTag.axiomLeaf)
    (hΓ : IsAxiom (endSequent p)) (hα : Lt (oadd 0 1 0) (ordinalTag p)) (n : V) :
    IsLocallyCorrectAt p n := by
  have hp := premise_eq_self h n
  simp [IsLocallyCorrectAt, IsCutCorrectAt, IsAccumulationCorrectAt, IsStepCorrectAt,
    IsEndCorrectAt, IsInductionCorrectAt, h, hp, hΓ, hα, RuleTag.cutRank_of_ne,
    RuleTag.axiomLeaf, RuleTag.accumulation, RuleTag.disjunction, RuleTag.conjunction, RuleTag.cut,
    RuleTag.existential, RuleTag.universal, RuleTag.induction]

lemma isLocallyCorrectAt_axiomLeaf (h : IsProper (axiomLeaf α Γ)) (n : V) :
    IsLocallyCorrectAt (axiomLeaf α Γ) n := by
  obtain ⟨-, hΓ, -, hα⟩ := isProper_axiomLeaf.mp h
  exact isLocallyCorrectAt_of_lastRule_eq_axiomLeaf (by simp) (by simpa using hΓ)
    (by simpa using hα) n

lemma isLocallyCorrectAt_accumulation (h : IsProper (accumulation m s p)) (n : V) :
    IsLocallyCorrectAt (accumulation m s p) n := by
  have hs := (isProper_accumulation.mp h).1
  simp [IsLocallyCorrectAt, IsCutCorrectAt, IsAccumulationCorrectAt, IsStepCorrectAt,
    IsEndCorrectAt, IsInductionCorrectAt, RuleTag.cutRank_of_ne, RuleTag.axiomLeaf,
    RuleTag.accumulation, RuleTag.disjunction, RuleTag.conjunction, RuleTag.cut,
    RuleTag.existential, RuleTag.universal, RuleTag.induction, hs.mono (natBound_le_stepBase _),
    endSequent_subset_accumulation]

lemma isStepCorrectAt_of_shows (h₀ : lastRule p ≠ RuleTag.axiomLeaf)
    (h₅ : fstIdx (lastRule p) ≠ 5)
    (h : Shows (lastStep p) (addTerm (ordinalTag (premise p n)) 0 1) (stepBase p) (ordinalTag p)) :
    IsStepCorrectAt p n := by
  unfold IsStepCorrectAt
  and_intros
  · intro h'
    exact absurd h' h₀
  · intro h'
    exact absurd h' h₅
  · intro _ _
    exact h

lemma isStepCorrectAt_of_shows_existential (h₅ : fstIdx (lastRule p) = 5)
    (h : Shows (lastStep p) (addTerm (ordinalTag (premise p n)) 0 2) (stepBase p) (ordinalTag p)) :
    IsStepCorrectAt p n := by
  unfold IsStepCorrectAt
  and_intros
  · intro h'
    simp [h', RuleTag.axiomLeaf] at h₅
  · intro _
    exact h
  · intro _ h'
    exact absurd h₅ h'

lemma isEndCorrectAt_of_lastRule_eq_cut (h : lastRule p = RuleTag.cut k A)
    (hA : IsCutFormula k A) (hk : 1 ≤ k → (∃ B < A, A = ^∃ B) ∧ ¬IsBounded A)
    (h₀ : endSequent (premise p 0) ⊆ insert (complement A) (endSequent p))
    (h₁ : endSequent (premise p 1) ⊆ insert A (endSequent p)) (n : V) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  all_goals first
    | (intro h'; simp [RuleTag.cut, RuleTag.axiomLeaf, RuleTag.accumulation] at h')
    | (intro _ _ h'; simp [RuleTag.cut, RuleTag.disjunction, RuleTag.conjunction,
        RuleTag.universal] at h')
    | (intro k' _ A' _ h'
       obtain ⟨rfl, rfl⟩ : k = k' ∧ A = A' := by simpa [RuleTag.cut] using h'
       exact ⟨hA, hk, h₀, h₁⟩)
    | (intro _ _ _ _ h'; simp [RuleTag.cut, RuleTag.existential, RuleTag.induction] at h')

lemma isEndCorrectAt_of_lastRule_eq_conjunction {B C : V}
    (h : lastRule p = RuleTag.conjunction (B ^⋏ C)) (hA : B ^⋏ C ∈ endSequent p)
    (h₀ : endSequent (premise p 0) ⊆ insert B (endSequent p))
    (h₁ : endSequent (premise p 1) ⊆ insert C (endSequent p)) (n : V) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.conjunction, RuleTag.axiomLeaf] at h'
  · intro h'
    simp [RuleTag.conjunction, RuleTag.accumulation] at h'
  · intro _ _ h'
    simp [RuleTag.conjunction, RuleTag.disjunction] at h'
  · intro A' _ h'
    obtain rfl : B ^⋏ C = A' := by simpa [RuleTag.conjunction] using h'
    exact ⟨⟨B, lt_K!_left _ _, C, lt_K!_right _ _, rfl⟩, by
      simpa [qqAnd, sndIdx] using ⟨hA, h₀, h₁⟩⟩
  · intro _ _ _ _ h'
    simp [RuleTag.conjunction, RuleTag.cut] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.conjunction, RuleTag.existential] at h'
  · intro _ _ h'
    simp [RuleTag.conjunction, RuleTag.universal] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.conjunction, RuleTag.induction] at h'

lemma isEndCorrectAt_of_lastRule_eq_disjunction {B C : V}
    (h : lastRule p = RuleTag.disjunction (B ^⋎ C)) (hA : B ^⋎ C ∈ endSequent p)
    (h₀ : endSequent (premise p 0) ⊆ insert B (insert C (endSequent p))) (n : V) :
    IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.disjunction, RuleTag.axiomLeaf] at h'
  · intro h'
    simp [RuleTag.disjunction, RuleTag.accumulation] at h'
  · intro A' _ h'
    obtain rfl : B ^⋎ C = A' := by simpa [RuleTag.disjunction] using h'
    exact ⟨⟨B, lt_or_left _ _, C, lt_or_right _ _, rfl⟩, by simpa [qqOr, sndIdx] using ⟨hA, h₀⟩⟩
  · intro _ _ h'
    simp [RuleTag.disjunction, RuleTag.conjunction] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.disjunction, RuleTag.cut] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.disjunction, RuleTag.existential] at h'
  · intro _ _ h'
    simp [RuleTag.disjunction, RuleTag.universal] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.disjunction, RuleTag.induction] at h'

lemma isEndCorrectAt_of_lastRule_eq_accumulation (h : lastRule p = RuleTag.accumulation m)
    (h₀ : endSequent (premise p m) ⊆ endSequent p) (n : V) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.accumulation, RuleTag.axiomLeaf] at h'
  · intro h'
    obtain rfl : n = m := by simpa [RuleTag.accumulation, eq_comm] using h'
    exact h₀
  · intro _ _ h'
    simp [RuleTag.accumulation, RuleTag.disjunction] at h'
  · intro _ _ h'
    simp [RuleTag.accumulation, RuleTag.conjunction] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.accumulation, RuleTag.cut] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.accumulation, RuleTag.existential] at h'
  · intro _ _ h'
    simp [RuleTag.accumulation, RuleTag.universal] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.accumulation, RuleTag.induction] at h'

lemma isEndCorrectAt_of_lastRule_eq_universal (h : lastRule p = RuleTag.universal A)
    (hB : ∃ B < A, A = ^∀ B) (hb : ¬IsBounded A) (hA : A ∈ endSequent p)
    (h₁ : endSequent (premise p n) ⊆
      insert (natNotMem n) (insert (allInstance A n) (endSequent p))) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.universal, RuleTag.axiomLeaf] at h'
  · intro h'
    simp [RuleTag.universal, RuleTag.accumulation] at h'
  · intro _ _ h'
    simp [RuleTag.universal, RuleTag.disjunction] at h'
  · intro _ _ h'
    simp [RuleTag.universal, RuleTag.conjunction] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.universal, RuleTag.cut] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.universal, RuleTag.existential] at h'
  · intro A' _ h'
    obtain rfl : A = A' := by simpa [RuleTag.universal] using h'
    exact ⟨hB, hb, hA, h₁⟩
  · intro _ _ _ _ h'
    simp [RuleTag.universal, RuleTag.induction] at h'

lemma isEndCorrectAt_of_lastRule_eq_existential (h : lastRule p = RuleTag.existential m A)
    (hB : ∃ B < A, A = ^∃ B) (hA : A ∈ endSequent p)
    (h₀ : endSequent (premise p 0) ⊆ insert (natMem m) (endSequent p))
    (h₁ : endSequent (premise p 1) ⊆ insert (allInstance A m) (endSequent p)) (n : V) :
    IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.existential, RuleTag.axiomLeaf] at h'
  · intro h'
    simp [RuleTag.existential, RuleTag.accumulation] at h'
  · intro _ _ h'
    simp [RuleTag.existential, RuleTag.disjunction] at h'
  · intro _ _ h'
    simp [RuleTag.existential, RuleTag.conjunction] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.existential, RuleTag.cut] at h'
  · intro m' _ A' _ h'
    obtain ⟨rfl, rfl⟩ : m = m' ∧ A = A' := by simpa [RuleTag.existential] using h'
    exact ⟨hB, hA, h₀, h₁⟩
  · intro _ _ h'
    simp [RuleTag.existential, RuleTag.universal] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.existential, RuleTag.induction] at h'

lemma isEndCorrectAt_of_lastRule_eq_induction {Q v : V} (h : lastRule p = RuleTag.induction Q v)
    (hQ : (ℒₒᵣ).IsSemisentence 1 Q) (hQk : ∃ i ≤ 1, IsSigmaPrenex i Q)
    (hv : v ≤ natBound (endSequent p))
    (h₀ : n = 0 → endSequent (premise p n) ⊆ insert (inductionInstance Q 0) (endSequent p))
    (h₁ : 0 < n → n ≤ v → endSequent (premise p n) ⊆
      insert (complement (inductionInstance Q (n - 1)))
        (insert (inductionInstance Q n) (endSequent p)))
    (h₂ : v < n → endSequent (premise p n) ⊆
      insert (complement (inductionInstance Q v)) (endSequent p)) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [h]
  and_intros
  · intro h'
    simp [RuleTag.induction, RuleTag.axiomLeaf] at h'
  · intro h'
    simp [RuleTag.induction, RuleTag.accumulation] at h'
  · intro _ _ h'
    simp [RuleTag.induction, RuleTag.disjunction] at h'
  · intro _ _ h'
    simp [RuleTag.induction, RuleTag.conjunction] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.induction, RuleTag.cut] at h'
  · intro _ _ _ _ h'
    simp [RuleTag.induction, RuleTag.existential] at h'
  · intro _ _ h'
    simp [RuleTag.induction, RuleTag.universal] at h'
  · intro Q' _ v' _ h'
    obtain ⟨rfl, rfl⟩ : Q = Q' ∧ v = v' := by simpa [RuleTag.induction] using h'
    exact ⟨hQ, hQk, hv, h₀, h₁, h₂⟩

lemma isLocallyCorrectAt_cut (h : IsProper (cut k A p q)) (n : V) :
    IsLocallyCorrectAt (cut k A p q) n := by
  obtain ⟨hA, hpq, hp, -⟩ := isProper_cut.mp h
  obtain ⟨k', hk'⟩ := exists_cutRule_eq_cut k A
  have hrank : k' ≤ k := by simpa [hk'] using cutRank_cutRule_le k A
  have hsub₀ : endSequent p ⊆ insert (complement A) (endSequent (cut k A p q)) := by
    intro x hx
    rcases eq_or_ne x (complement A) with (rfl | hne)
    · simp
    · simp [hx, hne, mem_bitRemove_iff]
  have hsub₁ : endSequent q ⊆ insert A (endSequent (cut k A p q)) := by
    intro x hx
    rcases eq_or_ne x A with (rfl | hne)
    · simp
    · simp [hx, hne, mem_bitRemove_iff]
  have hid := (shows_identity (nf_addTerm_zero hp.nf_ordinalTag 1)).mono
    (zero_le (a := stepBase (cut k A p q)))
  have hstep : Shows (lastStep (cut k A p q)) (addTerm (ordinalTag (premise (cut k A p q) n)) 0 1)
      (stepBase (cut k A p q)) (ordinalTag (cut k A p q)) := by
    rcases eq_or_ne n 1 with (rfl | hn)
    · simpa [← hpq] using hid
    · simpa [hn] using hid
  have hcut : IsCutCorrectAt (cut k A p q) n := by
    rcases eq_or_ne n 1 with (rfl | hn) <;> simp [IsCutCorrectAt, *]
  have hacc : IsAccumulationCorrectAt (cut k A p q) n := by
    rcases eq_or_ne n 1 with (rfl | hn) <;> simp [IsAccumulationCorrectAt, *]
  exact ⟨hcut, hacc,
    isStepCorrectAt_of_shows (by simp [hk', RuleTag.axiomLeaf, RuleTag.cut]) (by simp [hk']) hstep,
    isEndCorrectAt_of_lastRule_eq_cut (k := k') (A := A) (by simp [hk']) (hA.of_cutRule_eq hk')
      (fun h₁ ↦ (cutRule_eq_cut hk' h₁).2.2) (by simpa using hsub₀)
      (by simpa using hsub₁) n⟩

/-! ## Transferring local correctness -/

lemma stepBase_mono (ha : accumulationRank q ≤ accumulationRank p)
    (h : natBound (endSequent q) ≤ natBound (endSequent p)) : stepBase q ≤ stepBase p := by
  unfold stepBase
  split_ifs with hq hp hp
  · exact h
  · exact h.trans (le_of_lt (lt_of_le_of_lt le_self_add (lt_threePow _)))
  · exact absurd (le_antisymm (hp ▸ ha) zero_le) hq
  · exact threePow_le_threePow (by gcongr)

lemma IsStepCorrectAt.of_eq (h : IsStepCorrectAt q n)
    (h₀ : lastRule p = RuleTag.axiomLeaf ↔ lastRule q = RuleTag.axiomLeaf)
    (h₅ : fstIdx (lastRule p) = 5 ↔ fstIdx (lastRule q) = 5) (hs : lastStep p = lastStep q)
    (hα : ordinalTag p = ordinalTag q) (hπ : ordinalTag (premise p n) = ordinalTag (premise q n))
    (hb : stepBase q ≤ stepBase p) : IsStepCorrectAt p n := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [IsStepCorrectAt, h₀, h₅, hs, hα, hπ]
  and_intros
  · exact h₁
  · intro h
    exact (h₂ h).mono hb
  · intro h h'
    exact (h₃ (mt h₀.mpr h) (mt h₅.mpr h')).mono hb

/-- The ordinal tags of the immediate subproofs of a pre-proof at which it is step-correct agree.
- [Fre15, Lemma 2.14] -/
lemma IsStepCorrectAt.ordinalTag_premise_eq (hn : IsStepCorrectAt p n) (hm : IsStepCorrectAt p m)
    (hNn : NF (ordinalTag (premise p n))) (hNm : NF (ordinalTag (premise p m))) :
    ordinalTag (premise p n) = ordinalTag (premise p m) := by
  by_cases h₀ : lastRule p = RuleTag.axiomLeaf
  · rw [premise_eq_self h₀, premise_eq_self h₀]
  by_cases h₅ : fstIdx (lastRule p) = 5
  · exact addTerm_zero_injective hNn hNm ((hn.2.1 h₅).2.1.symm.trans (hm.2.1 h₅).2.1)
  · exact addTerm_zero_injective hNn hNm ((hn.2.2 h₀ h₅).2.1.symm.trans (hm.2.2 h₀ h₅).2.1)

lemma IsStepCorrectAt.ordinalTag_premise_le (h : IsStepCorrectAt p n)
    (hN : NF (ordinalTag (premise p n))) :
    ordinalTag (premise p n) = ordinalTag p ∨ Lt (ordinalTag (premise p n)) (ordinalTag p) := by
  by_cases h₀ : lastRule p = RuleTag.axiomLeaf
  · rw [premise_eq_self h₀]
    exact Or.inl rfl
  right
  obtain ⟨d, hd, hs⟩ : ∃ d ≠ 0,
      Shows (lastStep p) (addTerm (ordinalTag (premise p n)) 0 d) (stepBase p) (ordinalTag p) := by
    by_cases h₅ : fstIdx (lastRule p) = 5
    · exact ⟨2, two_ne_zero, h.2.1 h₅⟩
    · exact ⟨1, one_ne_zero, h.2.2 h₀ h₅⟩
  rcases hs.eq_or_lt with (e | e)
  · rw [← e]
    exact lt_addTerm_zero hN hd
  · exact (lt_addTerm_zero hN hd).trans e

/-- End-correctness passes from `q` to `p` with the same last rule when the end-sequents of `p`
and its immediate subproofs drop at most the formula `A`, which the last rule does not
introduce. -/
lemma IsEndCorrectAt.of_subset_insert (h : IsEndCorrectAt q n) (hr : lastRule p = lastRule q)
    (hE : endSequent q ⊆ insert A (endSequent p))
    (hP : ∀ i, ∀ x ∈ endSequent (premise p i),
      x ∈ endSequent p ∨ x ∈ endSequent (premise q i) ∧ x ≠ A)
    (hA : lastRule q ≠ RuleTag.disjunction A ∧ lastRule q ≠ RuleTag.conjunction A ∧
      (∀ m, lastRule q ≠ RuleTag.existential m A) ∧ lastRule q ≠ RuleTag.universal A)
    (hax : IsAxiom (endSequent q) → IsAxiom (endSequent p))
    (hb : natBound (endSequent q) ≤ natBound (endSequent p)) : IsEndCorrectAt p n := by
  have hmem {x : V} (hx : x ∈ endSequent q) (hxA : x ≠ A) : x ∈ endSequent p := by
    simpa [hxA] using hE hx
  have hlift (i : V) (P : V → Prop)
      (hS : ∀ x ∈ endSequent (premise q i), P x ∨ x ∈ endSequent q) :
      ∀ x ∈ endSequent (premise p i), P x ∨ x ∈ endSequent p := by
    intro x hx
    rcases hP i x hx with (hx | ⟨hx, hxA⟩)
    · exact Or.inr hx
    · rcases hS x hx with (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (hmem hx hxA)
  obtain ⟨hA₁, hA₂, hA₃, hA₄⟩ := hA
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  unfold IsEndCorrectAt IsInductionCorrectAt
  rw [hr]
  and_intros
  · intro h
    exact hax (h₁ h)
  · intro h x hx
    have := hlift n (fun _ ↦ False) (by
      intro y hy
      simpa using h₂ h hy) x hx
    simpa using this
  · intro B hB h
    obtain ⟨hs, hBm, hsub⟩ := h₃ B hB h
    have hBA : B ≠ A := by
      rintro rfl
      exact hA₁ h
    use hs, hmem hBm hBA
    intro x hx
    have := hlift 0 (fun x ↦ x = π₁ (sndIdx B) ∨ x = π₂ (sndIdx B)) (by
      intro y hy
      simpa [or_assoc] using hsub hy) x hx
    simpa [or_assoc] using this
  · intro B hB h
    obtain ⟨hs, hBm, hsub₀, hsub₁⟩ := h₄ B hB h
    have hBA : B ≠ A := by
      rintro rfl
      exact hA₂ h
    use hs, hmem hBm hBA
    constructor
    · intro x hx
      have := hlift 0 (fun x ↦ x = π₁ (sndIdx B)) (by
        intro y hy
        simpa using hsub₀ hy) x hx
      simpa using this
    · intro x hx
      have := hlift 1 (fun x ↦ x = π₂ (sndIdx B)) (by
        intro y hy
        simpa using hsub₁ hy) x hx
      simpa using this
  · intro k hk B hB h
    obtain ⟨hc, hk, hsub₀, hsub₁⟩ := h₅ k hk B hB h
    use hc, hk
    constructor
    · intro x hx
      have := hlift 0 (fun x ↦ x = complement B) (by
        intro y hy
        simpa using hsub₀ hy) x hx
      simpa using this
    · intro x hx
      have := hlift 1 (fun x ↦ x = B) (by
        intro y hy
        simpa using hsub₁ hy) x hx
      simpa using this
  · intro m hm B hB h
    obtain ⟨hs, hBm, hsub₀, hsub₁⟩ := h₆ m hm B hB h
    have hBA : B ≠ A := by
      rintro rfl
      exact hA₃ m h
    use hs, hmem hBm hBA
    constructor
    · intro x hx
      have := hlift 0 (fun x ↦ x = natMem m) (by
        intro y hy
        simpa using hsub₀ hy) x hx
      simpa using this
    · intro x hx
      have := hlift 1 (fun x ↦ x = allInstance B m) (by
        intro y hy
        simpa using hsub₁ hy) x hx
      simpa using this
  · intro B hB h
    obtain ⟨hs, hb, hBm, hsub⟩ := h₇ B hB h
    have hBA : B ≠ A := by
      rintro rfl
      exact hA₄ h
    use hs, hb, hmem hBm hBA
    intro x hx
    have := hlift n (fun x ↦ x = natNotMem n ∨ x = allInstance B n) (by
      intro y hy
      simpa [or_assoc] using hsub hy) x hx
    simpa [or_assoc] using this
  · intro Q hQ v hv h
    obtain ⟨hQs, hQk, hvb, hsub₀, hsub₁, hsub₂⟩ := h₈ Q hQ v hv h
    use hQs, hQk, hvb.trans hb
    and_intros
    · intro hn x hx
      have := hlift n (fun x ↦ x = inductionInstance Q 0) (by
        intro y hy
        simpa using hsub₀ hn hy) x hx
      simpa using this
    · intro hn hnv x hx
      have := hlift n (fun x ↦ x = complement (inductionInstance Q (n - 1)) ∨
          x = inductionInstance Q n) (by
        intro y hy
        simpa [or_assoc] using hsub₁ hn hnv hy) x hx
      simpa [or_assoc] using this
    · intro hn x hx
      have := hlift n (fun x ↦ x = complement (inductionInstance Q v)) (by
        intro y hy
        simpa using hsub₂ hn hy) x hx
      simpa using this

lemma IsEndCorrectAt.of_eq (h : IsEndCorrectAt q n) (hr : lastRule p = lastRule q)
    (hE : endSequent p = endSequent q)
    (hP : ∀ i, endSequent (premise p i) = endSequent (premise q i)) : IsEndCorrectAt p n := by
  unfold IsEndCorrectAt IsInductionCorrectAt at h ⊢
  simpa only [hr, hE, hP] using h

end PreProof

end FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof
