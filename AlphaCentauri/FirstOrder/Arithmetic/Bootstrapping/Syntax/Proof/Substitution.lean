module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Induction.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import Foundation.Meta.ClProver

/-!
# Free-variable substitution on internal derivations
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)

open PeanoMinus ISigma0 ISigma1

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section Measures

namespace InternalMeasures

/-- The rule tag stored in a proof-rule constructor code, i.e. the first component of `sndIdx d`. -/
noncomputable def tag (d : V) : V := π₁ (sndIdx d)

/-- The tail of a proof-rule constructor code after its rule tag, with the outermost pairing layer
stripped off: the sole stored child of a unary rule (`wkRule`, `shiftRule`). -/
noncomputable def last₁ (d : V) : V := π₂ (sndIdx d)

/-- As `last₁`, with a further pairing layer stripped off: the stored child of `allIntro`. -/
noncomputable def last₂ (d : V) : V := π₂ (π₂ (sndIdx d))

/-- As `last₂`, with a further pairing layer stripped off: the stored child of `orIntro` and
`exsIntro`, and the second child `d₂` of `cutRule`. -/
noncomputable def last₃ (d : V) : V := π₂ (π₂ (π₂ (sndIdx d)))

/-- As `last₃`, with a further pairing layer stripped off: the second child `dq` of `andIntro`. -/
noncomputable def last₄ (d : V) : V := π₂ (π₂ (π₂ (π₂ (sndIdx d))))

/-- The first component of the middle pair stored by `cutRule`, i.e. its cut formula `p`. -/
noncomputable def pre₂ (d : V) : V := π₁ (π₂ (sndIdx d))

/-- The first component of the last pair stored by `cutRule`, i.e. its first child `d₁`. -/
noncomputable def pre₃ (d : V) : V := π₁ (π₂ (π₂ (sndIdx d)))

/-- The first component of the last pair stored by `andIntro`, i.e. its first child `dp`. -/
noncomputable def pre₄ (d : V) : V := π₁ (π₂ (π₂ (π₂ (sndIdx d))))

/-- The `𝚺ᴬ₁` graph of `tag`. -/
def tagGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “t d. ∃ r, !sndIdxDef r d ∧ !pi₁Def t r”

/-- The `𝚺ᴬ₁` graph of `last₁`. -/
def last₁Graph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “a d. ∃ r, !sndIdxDef r d ∧ !pi₂Def a r”

/-- The `𝚺ᴬ₁` graph of `last₂`. -/
def last₂Graph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “a d. ∃ r, !sndIdxDef r d ∧ ∃ q, !pi₂Def q r ∧ !pi₂Def a q”

/-- The `𝚺ᴬ₁` graph of `last₃`. -/
def last₃Graph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “a d. ∃ r, !sndIdxDef r d ∧ ∃ q, !pi₂Def q r ∧
    ∃ q', !pi₂Def q' q ∧ !pi₂Def a q'”

/-- The `𝚺ᴬ₁` graph of `last₄`. -/
def last₄Graph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “a d. ∃ r, !sndIdxDef r d ∧ ∃ q, !pi₂Def q r ∧
    ∃ q', !pi₂Def q' q ∧ ∃ q'', !pi₂Def q'' q' ∧ !pi₂Def a q''”

/-- The `𝚺ᴬ₁` graph of `pre₂`. -/
def pre₂Graph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “a d. ∃ r, !sndIdxDef r d ∧ ∃ q, !pi₂Def q r ∧ !pi₁Def a q”

/-- The `𝚺ᴬ₁` graph of `pre₃`. -/
def pre₃Graph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “a d. ∃ r, !sndIdxDef r d ∧ ∃ q, !pi₂Def q r ∧
    ∃ q', !pi₂Def q' q ∧ !pi₁Def a q'”

/-- The `𝚺ᴬ₁` graph of `pre₄`. -/
def pre₄Graph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “a d. ∃ r, !sndIdxDef r d ∧ ∃ q, !pi₂Def q r ∧
    ∃ q', !pi₂Def q' q ∧ ∃ q'', !pi₂Def q'' q' ∧ !pi₁Def a q''”

instance tag_def : 𝚺ᴬ₁-Function₁[V] tag via tagGraph := .mk fun v ↦ by
  simp [tagGraph, tag]

instance last₁_def : 𝚺ᴬ₁-Function₁[V] last₁ via last₁Graph := .mk fun v ↦ by
  simp [last₁Graph, last₁]

instance last₂_def : 𝚺ᴬ₁-Function₁[V] last₂ via last₂Graph := .mk fun v ↦ by
  simp [last₂Graph, last₂]

instance last₃_def : 𝚺ᴬ₁-Function₁[V] last₃ via last₃Graph := .mk fun v ↦ by
  simp [last₃Graph, last₃]

instance last₄_def : 𝚺ᴬ₁-Function₁[V] last₄ via last₄Graph := .mk fun v ↦ by
  simp [last₄Graph, last₄]

instance pre₂_def : 𝚺ᴬ₁-Function₁[V] pre₂ via pre₂Graph := .mk fun v ↦ by
  simp [pre₂Graph, pre₂]

instance pre₃_def : 𝚺ᴬ₁-Function₁[V] pre₃ via pre₃Graph := .mk fun v ↦ by
  simp [pre₃Graph, pre₃]

instance pre₄_def : 𝚺ᴬ₁-Function₁[V] pre₄ via pre₄Graph := .mk fun v ↦ by
  simp [pre₄Graph, pre₄]

instance tag_definable : 𝚺ᴬ₁-Function₁[V] tag := tag_def.to_definable

instance last₁_definable : 𝚺ᴬ₁-Function₁[V] last₁ := last₁_def.to_definable

instance last₂_definable : 𝚺ᴬ₁-Function₁[V] last₂ := last₂_def.to_definable

instance last₃_definable : 𝚺ᴬ₁-Function₁[V] last₃ := last₃_def.to_definable

instance last₄_definable : 𝚺ᴬ₁-Function₁[V] last₄ := last₄_def.to_definable

instance pre₂_definable : 𝚺ᴬ₁-Function₁[V] pre₂ := pre₂_def.to_definable

instance pre₃_definable : 𝚺ᴬ₁-Function₁[V] pre₃ := pre₃_def.to_definable

instance pre₄_definable : 𝚺ᴬ₁-Function₁[V] pre₄ := pre₄_def.to_definable

@[simp]
lemma tag_axL (s p : V) : tag (axL s p) = 0 := by
  simp [axL, tag, sndIdx]

@[simp]
lemma last₁_axL (s p : V) : last₁ (axL s p) = p := by
  simp [axL, last₁, sndIdx]

@[simp]
lemma tag_verumIntro (s : V) : tag (verumIntro s) = 1 := by
  simp [verumIntro, tag, sndIdx]

@[simp]
lemma tag_andIntro (s p q dp dq : V) : tag (andIntro s p q dp dq) = 2 := by
  simp [andIntro, tag, sndIdx]

@[simp]
lemma pre₂_andIntro (s p q dp dq : V) : pre₂ (andIntro s p q dp dq) = p := by
  simp [andIntro, pre₂, sndIdx]

@[simp]
lemma pre₃_andIntro (s p q dp dq : V) : pre₃ (andIntro s p q dp dq) = q := by
  simp [andIntro, pre₃, sndIdx]

@[simp]
lemma pre₄_andIntro (s p q dp dq : V) : pre₄ (andIntro s p q dp dq) = dp := by
  simp [andIntro, pre₄, sndIdx]

@[simp]
lemma last₄_andIntro (s p q dp dq : V) : last₄ (andIntro s p q dp dq) = dq := by
  simp [andIntro, last₄, sndIdx]

@[simp]
lemma tag_orIntro (s p q d : V) : tag (orIntro s p q d) = 3 := by
  simp [orIntro, tag, sndIdx]

@[simp]
lemma pre₂_orIntro (s p q d : V) : pre₂ (orIntro s p q d) = p := by
  simp [orIntro, pre₂, sndIdx]

@[simp]
lemma pre₃_orIntro (s p q d : V) : pre₃ (orIntro s p q d) = q := by
  simp [orIntro, pre₃, sndIdx]

@[simp]
lemma last₃_orIntro (s p q d : V) : last₃ (orIntro s p q d) = d := by
  simp [orIntro, last₃, sndIdx]

@[simp]
lemma tag_allIntro (s p d : V) : tag (allIntro s p d) = 4 := by
  simp [allIntro, tag, sndIdx]

@[simp]
lemma pre₂_allIntro (s p d : V) : pre₂ (allIntro s p d) = p := by
  simp [allIntro, pre₂, sndIdx]

@[simp]
lemma last₂_allIntro (s p d : V) : last₂ (allIntro s p d) = d := by
  simp [allIntro, last₂, sndIdx]

@[simp]
lemma tag_exsIntro (s p t d : V) : tag (exsIntro s p t d) = 5 := by
  simp [exsIntro, tag, sndIdx]

@[simp]
lemma pre₂_exsIntro (s p t d : V) : pre₂ (exsIntro s p t d) = p := by
  simp [exsIntro, pre₂, sndIdx]

@[simp]
lemma pre₃_exsIntro (s p t d : V) : pre₃ (exsIntro s p t d) = t := by
  simp [exsIntro, pre₃, sndIdx]

@[simp]
lemma last₃_exsIntro (s p t d : V) : last₃ (exsIntro s p t d) = d := by
  simp [exsIntro, last₃, sndIdx]

@[simp]
lemma tag_wkRule (s d : V) : tag (wkRule s d) = 6 := by
  simp [wkRule, tag, sndIdx]

@[simp]
lemma last₁_wkRule (s d : V) : last₁ (wkRule s d) = d := by
  simp [wkRule, last₁, sndIdx]

@[simp]
lemma tag_shiftRule (s d : V) : tag (shiftRule s d) = 7 := by
  simp [shiftRule, tag, sndIdx]

@[simp]
lemma last₁_shiftRule (s d : V) : last₁ (shiftRule s d) = d := by
  simp [shiftRule, last₁, sndIdx]

@[simp]
lemma tag_cutRule (s p d₁ d₂ : V) : tag (cutRule s p d₁ d₂) = 8 := by
  simp [cutRule, tag, sndIdx]

@[simp]
lemma pre₂_cutRule (s p d₁ d₂ : V) : pre₂ (cutRule s p d₁ d₂) = p := by
  simp [cutRule, pre₂, sndIdx]

@[simp]
lemma pre₃_cutRule (s p d₁ d₂ : V) : pre₃ (cutRule s p d₁ d₂) = d₁ := by
  simp [cutRule, pre₃, sndIdx]

@[simp]
lemma last₃_cutRule (s p d₁ d₂ : V) : last₃ (cutRule s p d₁ d₂) = d₂ := by
  simp [cutRule, last₃, sndIdx]

lemma two_mul_add_three_le {d : V} (h : 2 ≤ tag d) : 2 * π₂ (sndIdx d) + 3 ≤ d := by
  have hd : d ≠ 0 := by
    rintro rfl
    have : tag (0 : V) = 0 := by simpa [tag, sndIdx_zero] using pi₁_le_self (0 : V)
    simp [this] at h
  calc 2 * π₂ (sndIdx d) + 3 = 2 * π₂ (sndIdx d) + 2 + 1 := by grind
    _ ≤ sndIdx d + 1 := by
      gcongr
      simpa [tag] using two_mul_add_two_le_pair h (π₂ (sndIdx d))
    _ ≤ d := lt_iff_succ_le.mp (sndIdx_lt hd)

lemma two_mul_pre₂_add_three_le {d : V} (h : 2 ≤ tag d) : 2 * pre₂ d + 3 ≤ d :=
  le_trans (by gcongr; exact pi₁_le_self _) (two_mul_add_three_le h)

variable (L : Language) [L.Encodable] [L.LORDefinable]

/-- The next cut rank in the primitive-recursive history of an internal proof code, computed from
the history `ih` of the cut ranks of all smaller codes: a cut node contributes one more than the
complexity of its cut formula, every other node only passes on the ranks of its children.

- [Bus98, Ch. I §2.4] -/
noncomputable def nodeCutRank (d ih : V) : V :=
  if tag d = 2 then max (znth ih (pre₄ d)) (znth ih (last₄ d))
  else if tag d = 3 then znth ih (last₃ d)
  else if tag d = 4 then znth ih (last₂ d)
  else if tag d = 5 then znth ih (last₃ d)
  else if tag d = 6 then znth ih (last₁ d)
  else if tag d = 7 then znth ih (last₁ d)
  else if tag d = 8 then
    max (max (znth ih (pre₃ d)) (znth ih (last₃ d))) (formulaComplexity L (pre₂ d) + 1)
  else 0

/-- The `𝚺ᴬ₁` graph of `nodeCutRank`. -/
noncomputable def nodeCutRankGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “r d ih. (∃ t, !tagGraph t d ∧ t = 2 ∧ ∃ p, !pre₄Graph p d ∧ ∃ q, !last₄Graph q d ∧
      ∃ rp, !znthDef rp ih p ∧ ∃ rq, !znthDef rq ih q ∧ !max.dfn r rp rq) ∨
    (∃ t, !tagGraph t d ∧ t = 3 ∧ ∃ p, !last₃Graph p d ∧ !znthDef r ih p) ∨
    (∃ t, !tagGraph t d ∧ t = 4 ∧ ∃ p, !last₂Graph p d ∧ !znthDef r ih p) ∨
    (∃ t, !tagGraph t d ∧ t = 5 ∧ ∃ p, !last₃Graph p d ∧ !znthDef r ih p) ∨
    (∃ t, !tagGraph t d ∧ t = 6 ∧ ∃ p, !last₁Graph p d ∧ !znthDef r ih p) ∨
    (∃ t, !tagGraph t d ∧ t = 7 ∧ ∃ p, !last₁Graph p d ∧ !znthDef r ih p) ∨
    (∃ t, !tagGraph t d ∧ t = 8 ∧ ∃ p, !pre₃Graph p d ∧ ∃ q, !last₃Graph q d ∧
      ∃ rp, !znthDef rp ih p ∧ ∃ rq, !znthDef rq ih q ∧ ∃ m, !max.dfn m rp rq ∧
      ∃ c, !pre₂Graph c d ∧ ∃ k, !(formulaComplexityGraph L) k c ∧ !max.dfn r m (k + 1)) ∨
    (∃ t, !tagGraph t d ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 8 ∧ r = 0)”

instance nodeCutRank_def :
    𝚺ᴬ₁-Function₂[V] nodeCutRank L via nodeCutRankGraph L := .mk fun v ↦ by
  simp [nodeCutRankGraph, nodeCutRank, (formulaComplexity.defined (L := L) (V := V)).iff]
  split_ifs <;> simp_all [numeral_eq_natCast]

/-- The primitive-recursion blueprint for `cutRankSeq`: it grows a sequence of cut ranks, one entry
per code, by appending `nodeCutRank` computed from the entries seen so far. -/
noncomputable def cutRankBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “s. !seqConsDef s 0 0”
  succ := .mkSigma “y ih k. ∃ r, !(nodeCutRankGraph L) r (k + 1) ih ∧ !seqConsDef y ih r”

/-- The primitive-recursive construction underlying `cutRankSeq`. -/
noncomputable def cutRankConstruction : PR.Construction V (cutRankBlueprint L) where
  zero _ := 0 ⁀' 0
  succ _ k ih := ih ⁀' nodeCutRank L (k + 1) ih
  zero_defined := .mk fun v ↦ by simp [cutRankBlueprint]
  succ_defined := .mk fun v ↦ by simp [cutRankBlueprint, (nodeCutRank_def (L := L) (V := V)).iff]

/-- The primitive-recursive history of cut ranks through the internal code `d`. -/
noncomputable def cutRankSeq (d : V) : V := (cutRankConstruction L).result ![] d

/-- The `𝚺ᴬ₁` graph of `cutRankSeq`. -/
noncomputable def cutRankSeqGraph : 𝚺ᴬ₁.Semisentence 2 := (cutRankBlueprint L).resultDef

/-- The primitive-recursive cut rank assigned to an internal proof code: one more than the greatest
complexity of a formula cut on in `d`, and `0` when `d` cuts on nothing.

- [Bus98, Ch. I §2.4] -/
noncomputable def cutRank (d : V) : V := znth (cutRankSeq L d) d

/-- The `𝚺ᴬ₁` graph of `cutRank`. -/
noncomputable def cutRankGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “r d. ∃ s, !(cutRankBlueprint L).resultDef s d ∧ !znthDef r s d”

variable {L}

@[simp]
lemma cutRankSeq_zero : cutRankSeq L (0 : V) = 0 ⁀' 0 := by
  simp [cutRankSeq, cutRankConstruction]

@[simp]
lemma cutRankSeq_succ (d : V) :
    cutRankSeq L (d + 1) = cutRankSeq L d ⁀' nodeCutRank L (d + 1) (cutRankSeq L d) := by
  rw [cutRankSeq, (cutRankConstruction L).result_succ]
  rfl

instance cutRankSeq_def : 𝚺ᴬ₁-Function₁[V] cutRankSeq L via cutRankSeqGraph L := .mk fun v ↦ by
  have h := (cutRankConstruction L).result_defined_iff (V := V) v
  simpa [cutRankSeqGraph, cutRankSeq, cutRankBlueprint,
    Subsingleton.elim (fun x : Fin 0 ↦ v x.succ.succ) ![],
    Subsingleton.elim (fun _ : Fin 0 ↦ v 1) ![]] using h

instance cutRankSeq_definable : 𝚺ᴬ₁-Function₁[V] cutRankSeq L := cutRankSeq_def.to_definable

instance cutRank_def : 𝚺ᴬ₁-Function₁[V] cutRank L via cutRankGraph L := .mk fun v ↦ by
  have h (s d : V) : (cutRankBlueprint L).resultDef.val.Evalb ![s, d] ↔ s = cutRankSeq L d := by
    simpa [cutRankSeq, cutRankBlueprint, Subsingleton.elim (fun _ : Fin 0 ↦ d) ![]] using
      ((cutRankConstruction L).result_defined_iff (![s, d] : Fin 2 → V) :
        (cutRankBlueprint L).resultDef.val.Evalb ![s, d] ↔
          s = (cutRankConstruction L).result (fun _ : Fin 0 ↦ d) d)
  simp [cutRankGraph, cutRank, h]

instance cutRank_definable : 𝚺ᴬ₁-Function₁[V] cutRank L := cutRank_def.to_definable

private lemma seq_zero : Seq (0 : V) := by simpa [emptyset_def] using (seq_empty : Seq (∅ : V))

private lemma lh_zero : lh (0 : V) = 0 := by
  simpa [emptyset_def] using (lh_empty : lh (∅ : V) = 0)

private lemma cutRankSeq_seq (d : V) : Seq (cutRankSeq L d) := by
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using seq_zero.seqCons 0
  case succ d ih => simpa using ih.seqCons _

private lemma lh_cutRankSeq (d : V) : lh (cutRankSeq L d) = d + 1 := by
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => rw [cutRankSeq_zero, seq_zero.lh_seqCons 0, lh_zero]
  case succ d ih => rw [cutRankSeq_succ, (cutRankSeq_seq (L := L) d).lh_seqCons _, ih]

private lemma znth_seqCons_of_lt {s z x : V} (H : Seq s) (hx : x < lh s) :
    znth (s ⁀' z) x = znth s x :=
  (H.seqCons z).znth_eq_of_mem (Seq.subset_seqCons s z (H.znth hx))

/-- Every entry of `cutRankSeq d` at an index `x ≤ d` agrees with `cutRank x`: extending the
history further never changes the cut rank already recorded for a smaller code. -/
private lemma znth_cutRankSeq_of_le {x d : V} (h : x ≤ d) :
    znth (cutRankSeq L d) x = cutRank L x := by
  induction d using ISigma1.sigma1_succ_induction generalizing x
  · definability
  case zero =>
    rcases nonpos_iff_eq_zero.mp h with rfl
    rfl
  case succ d ih =>
    rcases le_iff_lt_or_eq.mp h with hlt | rfl
    · have hxd : x ≤ d := lt_succ_iff_le.mp hlt
      rw [cutRankSeq_succ, znth_seqCons_of_lt (cutRankSeq_seq (L := L) d)
        (by rw [lh_cutRankSeq]; exact lt_succ_iff_le.mpr hxd)]
      exact ih hxd
    · rfl

/-- The cut rank of a code built as the successor of `c` unfolds one primitive-recursion step: it
is `nodeCutRank` applied to the history of cut ranks up to `c`. -/
private lemma cutRank_succ (c : V) :
    cutRank L (c + 1) = nodeCutRank L (c + 1) (cutRankSeq L c) := by
  have hmem : ⟪c + 1, nodeCutRank L (c + 1) (cutRankSeq L c)⟫ ∈ cutRankSeq L (c + 1) := by
    rw [cutRankSeq_succ, ← lh_cutRankSeq (L := L) c]
    exact lh_mem_seqCons (cutRankSeq L c) _
  simpa [cutRank] using (cutRankSeq_seq (L := L) (c + 1)).znth_eq_of_mem hmem

private lemma cutRank_eq_of_succ {c d : V} (h : c + 1 = d) :
    cutRank L d = nodeCutRank L d (cutRankSeq L c) :=
  h ▸ cutRank_succ c

@[simp]
lemma cutRank_axL (s p : V) : cutRank L (axL s p) = 0 := by
  simp [axL, cutRank_succ, nodeCutRank, tag, sndIdx]

@[simp]
lemma cutRank_verumIntro (s : V) : cutRank L (verumIntro s) = 0 := by
  simp [verumIntro, cutRank_succ, nodeCutRank, tag, sndIdx]

@[simp]
lemma cutRank_axm (s p : V) : cutRank L (axm s p) = 0 := by
  simp [axm, cutRank_succ, nodeCutRank, tag, sndIdx]

@[simp]
lemma cutRank_andIntro (s p q dp dq : V) :
    cutRank L (andIntro s p q dp dq) = max (cutRank L dp) (cutRank L dq) := by
  have hp : dp ≤ ⟪s, 2, p, q, dp, dq⟫ := lt_succ_iff_le.mp (dp_lt_andIntro s p q dp dq)
  have hq : dq ≤ ⟪s, 2, p, q, dp, dq⟫ := lt_succ_iff_le.mp (dq_lt_andIntro s p q dp dq)
  rw [cutRank_eq_of_succ (c := ⟪s, 2, p, q, dp, dq⟫) (d := andIntro s p q dp dq) rfl]
  simp [nodeCutRank, znth_cutRankSeq_of_le hp, znth_cutRankSeq_of_le hq]

@[simp]
lemma cutRank_orIntro (s p q d : V) : cutRank L (orIntro s p q d) = cutRank L d := by
  have hd : d ≤ ⟪s, 3, p, q, d⟫ := lt_succ_iff_le.mp (d_lt_orIntro s p q d)
  rw [cutRank_eq_of_succ (c := ⟪s, 3, p, q, d⟫) (d := orIntro s p q d) rfl]
  simp [nodeCutRank, znth_cutRankSeq_of_le hd]

@[simp]
lemma cutRank_allIntro (s p d : V) : cutRank L (allIntro s p d) = cutRank L d := by
  have hd : d ≤ ⟪s, 4, p, d⟫ := lt_succ_iff_le.mp (s_lt_allIntro s p d)
  rw [cutRank_eq_of_succ (c := ⟪s, 4, p, d⟫) (d := allIntro s p d) rfl]
  simp [nodeCutRank, znth_cutRankSeq_of_le hd]

@[simp]
lemma cutRank_exsIntro (s p t d : V) : cutRank L (exsIntro s p t d) = cutRank L d := by
  have hd : d ≤ ⟪s, 5, p, t, d⟫ := lt_succ_iff_le.mp (d_lt_exsIntro s p t d)
  rw [cutRank_eq_of_succ (c := ⟪s, 5, p, t, d⟫) (d := exsIntro s p t d) rfl]
  simp [nodeCutRank, znth_cutRankSeq_of_le hd]

@[simp]
lemma cutRank_wkRule (s d : V) : cutRank L (wkRule s d) = cutRank L d := by
  have hd : d ≤ ⟪s, 6, d⟫ := lt_succ_iff_le.mp (d_lt_wkRule s d)
  rw [cutRank_eq_of_succ (c := ⟪s, 6, d⟫) (d := wkRule s d) rfl]
  simp [nodeCutRank, znth_cutRankSeq_of_le hd]

@[simp]
lemma cutRank_shiftRule (s d : V) : cutRank L (shiftRule s d) = cutRank L d := by
  have hd : d ≤ ⟪s, 7, d⟫ := lt_succ_iff_le.mp (d_lt_shiftRule s d)
  rw [cutRank_eq_of_succ (c := ⟪s, 7, d⟫) (d := shiftRule s d) rfl]
  simp [nodeCutRank, znth_cutRankSeq_of_le hd]

@[simp]
lemma cutRank_cutRule (s p d₁ d₂ : V) :
    cutRank L (cutRule s p d₁ d₂) =
      max (max (cutRank L d₁) (cutRank L d₂)) (formulaComplexity L p + 1) := by
  have h₁ : d₁ ≤ ⟪s, 8, p, d₁, d₂⟫ := lt_succ_iff_le.mp (d₁_lt_cutRule s p d₁ d₂)
  have h₂ : d₂ ≤ ⟪s, 8, p, d₁, d₂⟫ := lt_succ_iff_le.mp (d₂_lt_cutRule s p d₁ d₂)
  rw [cutRank_eq_of_succ (c := ⟪s, 8, p, d₁, d₂⟫) (d := cutRule s p d₁ d₂) rfl]
  simp [nodeCutRank, znth_cutRankSeq_of_le h₁, znth_cutRankSeq_of_le h₂]

end InternalMeasures

end Measures

open InternalMeasures

variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Δ₁]

section RankedDerivation

/-- A cut-free derivation cuts on nothing, so its cut rank is `0`.
- [Bus98, Ch. I §2.4] -/
lemma CutFreeDerivation.cutRank_eq_zero {d : V} (h : CutFreeDerivation T d) :
    cutRank L d = 0 := by
  induction h using CutFreeDerivation.induction1 𝚺 with
  | definable => definability
  | hAxL => simp
  | hVerumIntro => simp
  | hAnd s _ p q dp dq _ _ _ ihp ihq => simp [ihp, ihq]
  | hOr s _ p q d _ _ ih => simp [ih]
  | hAll s _ p d _ _ ih => simp [ih]
  | hExs s _ p t d _ _ _ ih => simp [ih]
  | hWk s _ d _ _ ih => simp [ih]
  | hShift s _ d h _ ih => subst h; simp [ih]
  | hRoot => simp

variable (T) in
/-- `RankedDerivation T r d`: `d` codes a derivation of `T` whose cut formulas all have complexity
below `r`.
- [Bus98, Ch. I §2.4] -/
def RankedDerivation (r d : V) : Prop := Derivation T d ∧ cutRank L d ≤ r

variable (T) in
/-- `RankedDerivationOf T r d s`: `d` codes a derivation of `T` of cut rank at most `r` whose
end-sequent is `s`. -/
def RankedDerivationOf (r d s : V) : Prop := fstIdx d = s ∧ RankedDerivation T r d

variable (T) in
/-- `RankedDerivable T r s`: the sequent `s` has a derivation over `T` of cut rank at most `r`. -/
def RankedDerivable (r s : V) : Prop := ∃ d, RankedDerivationOf T r d s

section definability

variable {Γ : SigmaPiDelta} {m : ℕ}

instance RankedDerivation.definable : 𝚫ᴬ₁-Relation (RankedDerivation T : V → V → Prop) := by
  unfold RankedDerivation
  definability

instance RankedDerivation.definable' : Γᴬ_[m + 1]-Relation (RankedDerivation T : V → V → Prop) :=
  RankedDerivation.definable.of_deltaOne

instance RankedDerivationOf.definable :
    𝚫ᴬ₁-Relation₃ (RankedDerivationOf T : V → V → V → Prop) := by
  unfold RankedDerivationOf
  definability

instance RankedDerivationOf.definable' :
    Γᴬ_[m + 1]-Relation₃ (RankedDerivationOf T : V → V → V → Prop) :=
  RankedDerivationOf.definable.of_deltaOne

instance RankedDerivable.definable : 𝚺ᴬ₁-Relation (RankedDerivable T : V → V → Prop) := by
  unfold RankedDerivable
  definability

instance RankedDerivable.definable' : 𝚺ᴬ_[0 + 1]-Relation (RankedDerivable T : V → V → Prop) :=
  RankedDerivable.definable

end definability

variable {r r' d s : V}

namespace RankedDerivation

lemma isFormulaSet (h : RankedDerivation T r d) : IsFormulaSet L (fstIdx d) := h.1.isFormulaSet

lemma of_le (h : RankedDerivation T r d) (hr : r ≤ r') : RankedDerivation T r' d :=
  ⟨h.1, le_trans h.2 hr⟩

/-- `RankedDerivation T r d` unfolds one step: `d` is a rule application whose immediate
subderivations again have cut rank at most `r`, and a cut is on a formula of complexity below
`r`. -/
lemma case (h : RankedDerivation T r d) :
    IsFormulaSet L (fstIdx d) ∧
    ( (∃ s p, d = axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
      (∃ s, d = verumIntro s ∧ ^⊤ ∈ s) ∨
      (∃ s p q dp dq, d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
        RankedDerivationOf T r dp (insert p s) ∧ RankedDerivationOf T r dq (insert q s)) ∨
      (∃ s p q dpq, d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧
        RankedDerivationOf T r dpq (insert p (insert q s))) ∨
      (∃ s p dp, d = allIntro s p dp ∧ ^∀ p ∈ s ∧
        RankedDerivationOf T r dp (insert (free L p) (setShift L s))) ∨
      (∃ s p t dp, d = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
        RankedDerivationOf T r dp (insert (substs1 L t p) s)) ∨
      (∃ s d', d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ RankedDerivation T r d') ∨
      (∃ s d', d = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ RankedDerivation T r d') ∨
      (∃ s p d₁ d₂, d = cutRule s p d₁ d₂ ∧ formulaComplexity L p < r ∧
        RankedDerivationOf T r d₁ (insert p s) ∧ RankedDerivationOf T r d₂ (insert (neg L p) s)) ∨
      (∃ s p, d = axm s p ∧ p ∈ s ∧ p ∈ T.Δ₁Class) ) := by
  obtain ⟨hd, hr⟩ := h
  apply And.intro hd.isFormulaSet
  rcases hd.case.2 with (h | h | ⟨s, p, q, dp, dq, rfl, hpq, hdp, hdq⟩ |
    ⟨s, p, q, d₀, rfl, hpq, hd₀⟩ | ⟨s, p, d₀, rfl, hp, hd₀⟩ | ⟨s, p, t, d₀, rfl, hp, ht, hd₀⟩ |
    ⟨s, d₀, rfl, hsub, hd₀⟩ | ⟨s, d₀, rfl, hsh, hd₀⟩ | ⟨s, p, d₁, d₂, rfl, hd₁, hd₂⟩ | h)
  · disj 1; exact h
  · disj 2; exact h
  · rw [cutRank_andIntro, max_le_iff] at hr
    disj 3
    exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hdp.1, hdp.2, hr.1⟩, ⟨hdq.1, hdq.2, hr.2⟩⟩
  · rw [cutRank_orIntro] at hr
    disj 4; exact ⟨s, p, q, d₀, rfl, hpq, ⟨hd₀.1, hd₀.2, hr⟩⟩
  · rw [cutRank_allIntro] at hr
    disj 5; exact ⟨s, p, d₀, rfl, hp, ⟨hd₀.1, hd₀.2, hr⟩⟩
  · rw [cutRank_exsIntro] at hr
    disj 6; exact ⟨s, p, t, d₀, rfl, hp, ht, ⟨hd₀.1, hd₀.2, hr⟩⟩
  · rw [cutRank_wkRule] at hr
    disj 7; exact ⟨s, d₀, rfl, hsub, hd₀, hr⟩
  · rw [cutRank_shiftRule] at hr
    disj 8; exact ⟨s, d₀, rfl, hsh, hd₀, hr⟩
  · simp only [cutRank_cutRule, max_le_iff] at hr
    disj 9
    exact ⟨s, p, d₁, d₂, rfl, succ_le_iff_lt.mp hr.2, ⟨hd₁.1, hd₁.2, hr.1.1⟩,
      ⟨hd₂.1, hd₂.2, hr.1.2⟩⟩
  · disj 10; exact h

lemma of_cutFreeDerivation (h : CutFreeDerivation T d) : RankedDerivation T 0 d :=
  ⟨h.toDerivation, by rw [h.cutRank_eq_zero]⟩

/-- A derivation of cut rank `0` is cut-free. -/
lemma toCutFreeDerivation (h : RankedDerivation T 0 d) : CutFreeDerivation T d := by
  obtain ⟨hd, hr⟩ := h
  revert hr
  induction hd using Derivation.induction1' 𝚺 with
  | definable => definability
  | hAxL s hs p hp hn =>
    intro _
    exact CutFreeDerivation.axL hs hp hn
  | hVerumIntro s hs hv =>
    intro _
    exact CutFreeDerivation.verumIntro hs hv
  | hAnd s _ p q dp dq hpq hdp hdq ihp ihq =>
    intro hr
    rw [cutRank_andIntro, max_le_iff] at hr
    exact CutFreeDerivation.andIntro hpq ⟨hdp.1, ihp hr.1⟩ ⟨hdq.1, ihq hr.2⟩
  | hOr s _ p q d hpq hd ih =>
    intro hr
    rw [cutRank_orIntro] at hr
    exact CutFreeDerivation.orIntro hpq ⟨hd.1, ih hr⟩
  | hAll s _ p d hp hd ih =>
    intro hr
    rw [cutRank_allIntro] at hr
    exact CutFreeDerivation.allIntro hp ⟨hd.1, ih hr⟩
  | hExs s _ p t d hp ht hd ih =>
    intro hr
    rw [cutRank_exsIntro] at hr
    exact CutFreeDerivation.exsIntro hp ht ⟨hd.1, ih hr⟩
  | hWk s hs d hsd _ ih =>
    intro hr
    rw [cutRank_wkRule] at hr
    exact CutFreeDerivation.wkRule hs hsd ⟨rfl, ih hr⟩
  | hShift _ _ d h _ ih =>
    subst h
    intro hr
    rw [cutRank_shiftRule] at hr
    exact CutFreeDerivation.shiftRule ⟨rfl, ih hr⟩
  | hCut s _ p d₁ d₂ _ _ _ _ =>
    intro hr
    simp at hr
  | hRoot s hs p hp hT =>
    intro _
    exact CutFreeDerivation.axm hs hp hT

end RankedDerivation

lemma RankedDerivationOf.isFormulaSet (h : RankedDerivationOf T r d s) : IsFormulaSet L s :=
  h.1 ▸ h.2.isFormulaSet

namespace RankedDerivable

lemma isFormulaSet (h : RankedDerivable T r s) : IsFormulaSet L s := by
  obtain ⟨d, hd⟩ := h
  exact hd.isFormulaSet

lemma of_le (h : RankedDerivable T r s) (hr : r ≤ r') : RankedDerivable T r' s := by
  obtain ⟨d, hd, hd'⟩ := h
  exact ⟨d, hd, hd'.of_le hr⟩

lemma toDerivable (h : RankedDerivable T r s) : Derivable T s := by
  obtain ⟨d, hd, hd'⟩ := h
  exact ⟨d, hd, hd'.1⟩

lemma em (hs : IsFormulaSet L s) (p : V) (h : p ∈ s) (hn : neg L p ∈ s) : RankedDerivable T r s :=
  ⟨_, by simp, Derivation.axL hs h hn, by simp⟩

lemma verum (hs : IsFormulaSet L s) (h : ^⊤ ∈ s) : RankedDerivable T r s :=
  ⟨_, by simp, Derivation.verumIntro hs h, by simp⟩

lemma and_m {p q : V} (h : p ^⋏ q ∈ s) (hp : RankedDerivable T r (insert p s))
    (hq : RankedDerivable T r (insert q s)) : RankedDerivable T r s := by
  obtain ⟨dp, hdp, hdp'⟩ := hp
  obtain ⟨dq, hdq, hdq'⟩ := hq
  exact ⟨_, by simp, Derivation.andIntro h ⟨hdp, hdp'.1⟩ ⟨hdq, hdq'.1⟩,
    by simp [hdp'.2, hdq'.2]⟩

lemma or_m {p q : V} (h : p ^⋎ q ∈ s) (hpq : RankedDerivable T r (insert p (insert q s))) :
    RankedDerivable T r s := by
  obtain ⟨d, hd, hd'⟩ := hpq
  exact ⟨_, by simp, Derivation.orIntro h ⟨hd, hd'.1⟩, by simp [hd'.2]⟩

lemma all_m {p : V} (h : ^∀ p ∈ s) (hp : RankedDerivable T r (insert (free L p) (setShift L s))) :
    RankedDerivable T r s := by
  obtain ⟨d, hd, hd'⟩ := hp
  exact ⟨_, by simp, Derivation.allIntro h ⟨hd, hd'.1⟩, by simp [hd'.2]⟩

lemma ex_m {p t : V} (h : ^∃ p ∈ s) (ht : IsTerm L t)
    (hp : RankedDerivable T r (insert (substs1 L t p) s)) : RankedDerivable T r s := by
  obtain ⟨d, hd, hd'⟩ := hp
  exact ⟨_, by simp, Derivation.exsIntro h ht ⟨hd, hd'.1⟩, by simp [hd'.2]⟩

lemma wk {s' : V} (hs : IsFormulaSet L s) (h : s' ⊆ s) (hd : RankedDerivable T r s') :
    RankedDerivable T r s := by
  obtain ⟨d, rfl, hd'⟩ := hd
  exact ⟨_, by simp, Derivation.wkRule hs h ⟨rfl, hd'.1⟩, by simp [hd'.2]⟩

lemma shift_m (hd : RankedDerivable T r s) : RankedDerivable T r (setShift L s) := by
  obtain ⟨d, rfl, hd'⟩ := hd
  exact ⟨_, by simp, Derivation.shiftRule ⟨rfl, hd'.1⟩, by simp [hd'.2]⟩

/-- A cut on a formula of complexity below `r` keeps the cut rank at most `r`. -/
lemma cut {p : V} (hp : formulaComplexity L p < r) (hd₁ : RankedDerivable T r (insert p s))
    (hd₂ : RankedDerivable T r (insert (neg L p) s)) : RankedDerivable T r s := by
  obtain ⟨d₁, hd₁, hd₁'⟩ := hd₁
  obtain ⟨d₂, hd₂, hd₂'⟩ := hd₂
  have hs : IsFormulaSet L s :=
    (IsFormulaSet.insert_iff.mp (hd₁ ▸ hd₁'.isFormulaSet)).2
  exact ⟨_, by simp, Derivation.cutRule ⟨hd₁, hd₁'.1⟩ ⟨hd₂, hd₂'.1⟩,
    by simp [hd₁'.2, hd₂'.2, succ_le_iff_lt.mpr hp]⟩

lemma iff_cutFreeDerivable : RankedDerivable T 0 s ↔ CutFreeDerivable T s :=
  ⟨fun ⟨d, hd, hd'⟩ ↦ ⟨d, hd, hd'.toCutFreeDerivation⟩,
    fun ⟨d, hd, hd'⟩ ↦ ⟨d, hd, .of_cutFreeDerivation hd'⟩⟩

end RankedDerivable

end RankedDerivation

section FvSubst

variable {Γ : SigmaPiDelta} {m : ℕ}

namespace TermFvSubst

/-- Recursion blueprint for `termFvSubst`: a bound-variable code is left unchanged, a
free-variable code is replaced by the entry of `w` at its index when that index is within `w`'s
length (and left unchanged otherwise), and a function application code keeps its head symbol and
recurses into the vector of arguments. -/
def blueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma “y z w. !qqBvarDef y z”
  fvar := .mkSigma
    “y x w. (∃ k, !lenDef k w ∧ x < k ∧ !nthDef y w x) ∨
      (∃ k, !lenDef k w ∧ ¬x < k ∧ !qqFvarDef y x)”
  func := .mkSigma “y k f v v' w. !qqFuncDef y k f v'”

/-- The realization of `TermFvSubst.blueprint` as a `Language.TermRec.Construction`, together
with the `𝚺ᴬ₁`-definability witness for each clause. -/
noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar (_ z) := ^#z
  fvar (param x) := if x < len (param 0) then (param 0).[x] else ^&x
  func (_ k f _ v') := ^func k f v'
  bvar_defined := .mk fun v ↦ by simp [blueprint]
  fvar_defined := .mk fun v ↦ by
    by_cases h : v 1 < len (v 2)
    · simp [blueprint, h]
    · simp [blueprint, h, not_lt.mp h]
  func_defined := .mk fun v ↦ by simp [blueprint]

end TermFvSubst

open TermFvSubst

variable (L)

/-- `termFvSubst L w t`: the coded `L`-term obtained from `t` by substituting the free variables
below the length of `w` with the corresponding entries of `w`, leaving bound variables and
out-of-range free variables unchanged. -/
noncomputable def termFvSubst (w t : V) : V := construction.result L ![w] t

/-- `termFvSubstVec L k w v`: `termFvSubst L w` applied entrywise to the coded `k`-vector `v`. -/
noncomputable def termFvSubstVec (k w v : V) : V := construction.resultVec L ![w] k v

/-- The `𝚺ᴬ₁` graph of `termFvSubst`; argument order `(y, w, t)`, `y = termFvSubst L w t`. -/
noncomputable def termFvSubstGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (blueprint.result L).rew <| Rew.subst ![#0, #2, #1]

/-- The `𝚺ᴬ₁` graph of `termFvSubstVec`; argument order `(y, w, k, v)`. -/
noncomputable def termFvSubstVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (blueprint.resultVec L).rew <| Rew.subst ![#0, #1, #3, #2]

variable {L}

/-- Substitution of free variables leaves a coded bound variable unchanged. -/
@[simp]
lemma termFvSubst_bvar (w z : V) : termFvSubst L w ^#z = ^#z := by
  simp [termFvSubst, construction]

/-- Substitution of free variables reads off the entry of `w` at index `x` when `x` is within
`w`'s length, and leaves `x` unchanged otherwise. -/
@[simp]
lemma termFvSubst_fvar (w x : V) : termFvSubst L w ^&x = if x < len w then w.[x] else ^&x := by
  simp [termFvSubst, construction]

/-- Substitution of free variables commutes with a coded function application, keeping its
function symbol and recursing into the argument vector. -/
@[simp]
lemma termFvSubst_func {w k f v : V} (hf : L.IsFunc k f)
    (hv : IsUTermVec L k v) :
    termFvSubst L w (^func k f v) = ^func k f (termFvSubstVec L k w v) := by
  simp [termFvSubst, construction, hf, hv]
  rfl

instance termFvSubst.defined : 𝚺ᴬ₁-Function₂ termFvSubst (V := V) L via termFvSubstGraph L :=
  .mk fun v ↦ by
    simpa [termFvSubstGraph, termFvSubst, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons'] using construction.result_defined.defined ![v 0, v 2, v 1]

instance termFvSubst.definable : 𝚺ᴬ₁-Function₂ termFvSubst (V := V) L :=
  termFvSubst.defined.to_definable

instance termFvSubst.definable' : Γᴬ_[m + 1]-Function₂ termFvSubst (V := V) L :=
  termFvSubst.definable.of_sigmaOne

instance termFvSubstVec.defined :
    𝚺ᴬ₁-Function₃ termFvSubstVec (V := V) L via termFvSubstVecGraph L := .mk fun v ↦ by
  simpa [termFvSubstVecGraph, termFvSubstVec, Matrix.constant_eq_singleton,
    Matrix.comp_vecCons'] using construction.resultVec_defined.defined ![v 0, v 1, v 3, v 2]

instance termFvSubstVec.definable : 𝚺ᴬ₁-Function₃ termFvSubstVec (V := V) L :=
  termFvSubstVec.defined.to_definable

instance termFvSubstVec.definable' : Γᴬ_[m + 1]-Function₃ termFvSubstVec (V := V) L :=
  termFvSubstVec.definable.of_sigmaOne

/-- Free-variable substitution on a coded term vector preserves its coded length. -/
@[simp]
lemma len_termFvSubstVec {k w v : V} (hv : IsUTermVec L k v) :
    len (termFvSubstVec L k w v) = k := construction.resultVec_lh L _ hv

/-- The `i`-th entry of a free-variable-substituted term vector is the substitution applied to
the `i`-th entry of the original. -/
@[simp]
lemma nth_termFvSubstVec {k w v i : V} (hv : IsUTermVec L k v) (hi : i < k) :
    (termFvSubstVec L k w v).[i] = termFvSubst L w v.[i] :=
  construction.nth_resultVec L _ hv hi

/-- Free-variable substitution on the empty coded vector is the empty vector. -/
@[simp]
lemma termFvSubstVec_nil (w : V) : termFvSubstVec L 0 w 0 = 0 :=
  construction.resultVec_nil L _

/-- Free-variable substitution on a coded vector distributes over prepending an entry. -/
lemma termFvSubstVec_cons {k w t v : V} (ht : IsUTerm L t) (hv : IsUTermVec L k v) :
    termFvSubstVec L (k + 1) w (t ∷ v) =
      termFvSubst L w t ∷ termFvSubstVec L k w v :=
  construction.resultVec_cons L ![w] hv ht

/-- Free-variable substitution by a vector of `n`-ary semiterms preserves being an `n`-ary
semiterm. -/
@[simp]
lemma IsSemiterm.termFvSubst {n w t : V} (hw : IsSemitermVec L (len w) n w)
    (ht : IsSemiterm L n t) : IsSemiterm L n (termFvSubst L w t) := by
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z hz =>
    simp [hz]
  | fvar x =>
    by_cases hx : x < len w
    · simpa [hx] using hw.nth hx
    · simp [hx]
  | func k f v hf hv ih =>
    rw [termFvSubst_func hf hv.isUTerm]
    exact IsSemiterm.func.mpr ⟨hf, IsSemitermVec.iff.mpr
      ⟨by simp [hv.isUTerm], fun i hi ↦ by rw [nth_termFvSubstVec hv.isUTerm hi]; exact ih i hi⟩⟩

/-- Free-variable substitution by a vector of `n`-ary semiterms preserves being an `n`-ary
semiterm vector. -/
@[simp]
lemma IsSemitermVec.termFvSubstVec {k n w v : V} (hw : IsSemitermVec L (len w) n w)
    (hv : IsSemitermVec L k n v) : IsSemitermVec L k n (termFvSubstVec L k w v) :=
  IsSemitermVec.iff.mpr ⟨by simp [hv.isUTerm], fun i hi ↦ by
    rw [nth_termFvSubstVec hv.isUTerm hi]
    exact (hv.nth hi).termFvSubst hw⟩

/-- A semiterm vector bounded by `n` free variables is also bounded by any larger `m`. -/
lemma IsSemitermVec.weaken {k n m v : V} (hv : IsSemitermVec L k n v) (hnm : n ≤ m) :
    IsSemitermVec L k m v :=
  ⟨hv.isUTerm, fun {_i} hi ↦ le_trans (hv.bv hi) hnm⟩

/-- A semiterm vector bounded by `n` free variables is also bounded by `n + 1`. -/
lemma IsSemitermVec.succ {k n v : V} (hv : IsSemitermVec L k n v) :
    IsSemitermVec L k (n + 1) v := hv.weaken (by simp)

/-- Free-variable substitution by a well-formed term vector preserves being a well-formed term
vector. -/
lemma IsUTermVec.termFvSubstVec {k w v : V} (hw : IsUTermVec L (len w) w)
    (hv : IsUTermVec L k v) : IsUTermVec L k (termFvSubstVec L k w v) := by
  exact (hw.isSemitermVec.weaken (le_max_left _ _)).termFvSubstVec
    (hv.isSemitermVec.weaken (le_max_right _ _)) |>.isUTerm

/-- A semiformula bounded by `n` free variables is also bounded by any larger `m`. -/
lemma IsSemiformula.weaken {n m p : V} (hp : IsSemiformula L n p) (hnm : n ≤ m) :
    IsSemiformula L m p := ⟨hp.isUFormula, le_trans hp.bv_le hnm⟩

namespace FvSubst

/-- Recursion blueprint for `fvSubst`: atomic (non-)relations substitute their argument vector via
`termFvSubstVec` and keep their relation symbol, the propositional connectives and quantifiers
pass through unchanged, and the substitution vector `w` is left untouched when crossing a
quantifier. -/
noncomputable def blueprint (L : Language) [L.Encodable] [L.LORDefinable] :
    UformulaRec1.Blueprint where
  rel := .mkSigma
    “y w k R v. ∃ v', !(termFvSubstVecGraph L) v' k w v ∧ !qqRelDef y k R v'”
  nrel := .mkSigma
    “y w k R v. ∃ v', !(termFvSubstVecGraph L) v' k w v ∧ !qqNRelDef y k R v'”
  verum := .mkSigma “y w. !qqVerumDef y”
  falsum := .mkSigma “y w. !qqFalsumDef y”
  and := .mkSigma “y w p q p' q'. !qqAndDef y p' q'”
  or := .mkSigma “y w p q p' q'. !qqOrDef y p' q'”
  all := .mkSigma “y w p ys. ∃ p', !nthDef p' ys 0 ∧ !qqAllDef y p'”
  exs := .mkSigma “y w p ys. ∃ p', !nthDef p' ys 0 ∧ !qqExsDef y p'”

/-- The realization of `FvSubst.blueprint` as a `UformulaRec1.Construction`, together with the
`𝚺ᴬ₁`-definability witness for each clause. -/
noncomputable def construction (L : Language) [L.Encodable] [L.LORDefinable] :
    UformulaRec1.Construction V (blueprint L) where
  rel w := fun k R v ↦ ^rel k R (termFvSubstVec L k w v)
  nrel w := fun k R v ↦ ^nrel k R (termFvSubstVec L k w v)
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ := fun _ _ p q ↦ p ^⋏ q
  or _ := fun _ _ p q ↦ p ^⋎ q
  all _ := fun _ ys ↦ ^∀ ys.[0]
  exs _ := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end FvSubst

open FvSubst

variable (L)

/-- `fvSubst L w p`: the coded `L`-formula obtained from `p` by substituting the free variables
below the length of `w` with the corresponding entries of `w` throughout, leaving bound variables
and out-of-range free variables unchanged. -/
noncomputable def fvSubst (w p : V) : V := (FvSubst.construction L).result L w p

/-- The `𝚺ᴬ₁` graph of `fvSubst`; argument order `(y, w, p)`, `y = fvSubst L w p`. -/
noncomputable def fvSubstGraph : 𝚺ᴬ₁.Semisentence 3 := (blueprint L).result L

variable {L}

instance fvSubst.defined : 𝚺ᴬ₁-Function₂[V] fvSubst L via fvSubstGraph L :=
  (FvSubst.construction L).result_defined

instance fvSubst.definable : 𝚺ᴬ₁-Function₂[V] fvSubst L := fvSubst.defined.to_definable

instance fvSubst.definable' : Γᴬ_[m + 1]-Function₂[V] fvSubst L :=
  fvSubst.definable.of_sigmaOne

/-- Substitution of free variables commutes with a coded relation atom, substituting its argument
vector and keeping the relation symbol. -/
@[simp]
lemma fvSubst_rel {w k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    fvSubst L w (^relk R v) = ^relk R (termFvSubstVec L k w v) := by
  simp [fvSubst, hR, hv, FvSubst.construction]

/-- Substitution of free variables commutes with a coded negated relation atom, substituting its
argument vector and keeping the relation symbol. -/
@[simp]
lemma fvSubst_nrel {w k R v : V} (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    fvSubst L w (^nrelk R v) = ^nrelk R (termFvSubstVec L k w v) := by
  simp [fvSubst, hR, hv, FvSubst.construction]

/-- Substitution of free variables leaves the coded `⊤` unchanged. -/
@[simp]
lemma fvSubst_verum (w : V) : fvSubst L w ^⊤ = ^⊤ := by
  simp [fvSubst, FvSubst.construction]

/-- Substitution of free variables leaves the coded `⊥` unchanged. -/
@[simp]
lemma fvSubst_falsum (w : V) : fvSubst L w ^⊥ = ^⊥ := by
  simp [fvSubst, FvSubst.construction]

/-- Substitution of free variables commutes with coded conjunction. -/
@[simp]
lemma fvSubst_and {w p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    fvSubst L w (p ^⋏ q) = fvSubst L w p ^⋏ fvSubst L w q := by
  simp [fvSubst, hp, hq, FvSubst.construction]

/-- Substitution of free variables commutes with coded disjunction. -/
@[simp]
lemma fvSubst_or {w p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    fvSubst L w (p ^⋎ q) = fvSubst L w p ^⋎ fvSubst L w q := by
  simp [fvSubst, hp, hq, FvSubst.construction]

/-- Substitution of free variables commutes with the coded universal quantifier. -/
@[simp]
lemma fvSubst_all {w p : V} (hp : IsUFormula L p) : fvSubst L w (^∀ p) = ^∀ (fvSubst L w p) := by
  simp [fvSubst, hp, FvSubst.construction]

/-- Substitution of free variables commutes with the coded existential quantifier. -/
@[simp]
lemma fvSubst_exs {w p : V} (hp : IsUFormula L p) : fvSubst L w (^∃ p) = ^∃ (fvSubst L w p) := by
  simp [fvSubst, hp, FvSubst.construction]

/-- Free-variable substitution by a vector of `n`-ary semiterms preserves being an `n`-ary
semiformula. -/
@[simp]
lemma IsSemiformula.fvSubst {n w p : V} (hw : IsSemitermVec L (len w) n w)
    (hp : IsSemiformula L n p) : IsSemiformula L n (fvSubst L w p) := by
  revert w hw
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R v hR hv =>
    intro w hw
    simp [hR, hv.isUTerm, hw.termFvSubstVec hv]
  | nrel n k R v hR hv =>
    intro w hw
    simp [hR, hv.isUTerm, hw.termFvSubstVec hv]
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    intro w hw
    simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  | or n p q hp hq ihp ihq =>
    intro w hw
    simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  | all n p hp ihp =>
    intro w hw
    simp [hp.isUFormula, ihp (w := w) hw.succ]
  | exs n p hp ihp =>
    intro w hw
    simp [hp.isUFormula, ihp (w := w) hw.succ]

/-- Substitution of free variables commutes with coded negation. -/
lemma fvSubst_neg {n w p : V} (hw : IsSemitermVec L (len w) n w)
    (hp : IsSemiformula L n p) : fvSubst L w (neg L p) = neg L (fvSubst L w p) := by
  revert w
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R v hR hv =>
    intro w hw
    have htv : IsUTermVec L k (termFvSubstVec L k w v) :=
      (hw.termFvSubstVec hv).isUTerm
    rw [neg_rel hR hv.isUTerm, fvSubst_nrel hR hv.isUTerm, fvSubst_rel hR hv.isUTerm,
      neg_rel hR htv]
  | nrel n k R v hR hv =>
    intro w hw
    have htv : IsUTermVec L k (termFvSubstVec L k w v) :=
      (hw.termFvSubstVec hv).isUTerm
    rw [neg_nrel hR hv.isUTerm, fvSubst_rel hR hv.isUTerm, fvSubst_nrel hR hv.isUTerm,
      neg_nrel hR htv]
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    intro w hw
    rw [neg_and hp.isUFormula hq.isUFormula,
      fvSubst_or hp.isUFormula.neg hq.isUFormula.neg,
      ihp (w := w) hw, ihq (w := w) hw,
      fvSubst_and hp.isUFormula hq.isUFormula,
      neg_and (hp.fvSubst hw).isUFormula (hq.fvSubst hw).isUFormula]
  | or n p q hp hq ihp ihq =>
    intro w hw
    rw [neg_or hp.isUFormula hq.isUFormula,
      fvSubst_and hp.isUFormula.neg hq.isUFormula.neg,
      ihp (w := w) hw, ihq (w := w) hw,
      fvSubst_or hp.isUFormula hq.isUFormula,
      neg_or (hp.fvSubst hw).isUFormula (hq.fvSubst hw).isUFormula]
  | all n p hp ihp =>
    intro w hw
    rw [neg_all hp.isUFormula,
      fvSubst_exs hp.isUFormula.neg,
      ihp (w := w) hw.succ,
      fvSubst_all hp.isUFormula,
      neg_all (hp.fvSubst hw.succ).isUFormula]
  | exs n p hp ihp =>
    intro w hw
    rw [neg_ex hp.isUFormula,
      fvSubst_all hp.isUFormula.neg,
      ihp (w := w) hw.succ,
      fvSubst_exs hp.isUFormula,
      neg_ex (hp.fvSubst hw.succ).isUFormula]

@[simp]
lemma formulaComplexity_fvSubst {n w p : V} (hw : IsSemitermVec L (len w) n w)
    (hp : IsSemiformula L n p) : formulaComplexity L (fvSubst L w p) = formulaComplexity L p := by
  revert w
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R v hR hv =>
    intro w hw
    simp [hR, hv.isUTerm, (hw.termFvSubstVec hv).isUTerm]
  | nrel n k R v hR hv =>
    intro w hw
    simp [hR, hv.isUTerm, (hw.termFvSubstVec hv).isUTerm]
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    intro w hw
    simp [hp.isUFormula, hq.isUFormula, (hp.fvSubst hw).isUFormula, (hq.fvSubst hw).isUFormula,
      ihp hw, ihq hw]
  | or n p q hp hq ihp ihq =>
    intro w hw
    simp [hp.isUFormula, hq.isUFormula, (hp.fvSubst hw).isUFormula, (hq.fvSubst hw).isUFormula,
      ihp hw, ihq hw]
  | all n p hp ihp =>
    intro w hw
    simp [hp.isUFormula, (hp.fvSubst hw.succ).isUFormula, ihp hw.succ]
  | exs n p hp ihp =>
    intro w hw
    simp [hp.isUFormula, (hp.fvSubst hw.succ).isUFormula, ihp hw.succ]

/-- The external-variable shift after free-variable substitution equals free-variable substitution
by the shifted substitution vector with a fresh variable `&0` prepended, applied after the shift. -/
lemma termShift_termFvSubst {n w t : V}
    (hw : IsSemitermVec L (len w) n w) (ht : IsSemiterm L n t) :
    termShift L (termFvSubst L w t) =
      termFvSubst L (^&0 ∷ termShiftVec L (len w) w) (termShift L t) := by
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z _ =>
    simp
  | fvar x =>
    by_cases hx : x < len w
    · simp [termFvSubst_fvar, termShift_fvar, hx,
        len_termShiftVec hw.isUTerm, nth_termShiftVec hw.isUTerm hx]
    · simp [termFvSubst_fvar, termShift_fvar, hx, len_termShiftVec hw.isUTerm]
  | func k f v hf hv ih =>
    rw [termFvSubst_func hf hv.isUTerm,
      termShift_func hf (hw.termFvSubstVec hv).isUTerm,
      termShift_func hf hv.isUTerm,
      termFvSubst_func hf hv.termShiftVec.isUTerm]
    apply congrArg (qqFunc k f)
    apply nth_ext' k (by rw [len_termShiftVec (hw.termFvSubstVec hv).isUTerm])
      (by rw [len_termFvSubstVec hv.termShiftVec.isUTerm])
    intro i hi
    rw [nth_termShiftVec (hw.termFvSubstVec hv).isUTerm hi,
      nth_termFvSubstVec hv.termShiftVec.isUTerm hi,
      nth_termShiftVec hv.isUTerm hi,
      nth_termFvSubstVec hv.isUTerm hi]
    exact ih i hi

/-- The external-variable shift after free-variable substitution equals free-variable substitution,
by the shifted substitution vector with a fresh variable `&0` prepended, applied after the shift. -/
lemma shift_fvSubst {n w p : V} (hw : IsSemitermVec L (len w) n w)
    (hp : IsSemiformula L n p) :
    shift L (fvSubst L w p) =
      fvSubst L (^&0 ∷ termShiftVec L (len w) w) (shift L p) := by
  revert w
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R v hR hv =>
    intro w hw
    rw [fvSubst_rel hR hv.isUTerm,
      shift_rel hR (hw.termFvSubstVec hv).isUTerm,
      shift_rel hR hv.isUTerm,
      fvSubst_rel hR hv.termShiftVec.isUTerm]
    apply congrArg (qqRel k R)
    apply nth_ext' k
      (by rw [len_termShiftVec (hw.termFvSubstVec hv).isUTerm])
      (by rw [len_termFvSubstVec hv.termShiftVec.isUTerm])
    intro i hi
    rw [nth_termShiftVec (hw.termFvSubstVec hv).isUTerm hi,
      nth_termFvSubstVec hv.termShiftVec.isUTerm hi,
      nth_termShiftVec hv.isUTerm hi,
      nth_termFvSubstVec hv.isUTerm hi]
    exact termShift_termFvSubst hw (hv.nth hi)
  | nrel n k R v hR hv =>
    intro w hw
    rw [fvSubst_nrel hR hv.isUTerm,
      shift_nrel hR (hw.termFvSubstVec hv).isUTerm,
      shift_nrel hR hv.isUTerm,
      fvSubst_nrel hR hv.termShiftVec.isUTerm]
    apply congrArg (qqNRel k R)
    apply nth_ext' k
      (by rw [len_termShiftVec (hw.termFvSubstVec hv).isUTerm])
      (by rw [len_termFvSubstVec hv.termShiftVec.isUTerm])
    intro i hi
    rw [nth_termShiftVec (hw.termFvSubstVec hv).isUTerm hi,
      nth_termFvSubstVec hv.termShiftVec.isUTerm hi,
      nth_termShiftVec hv.isUTerm hi,
      nth_termFvSubstVec hv.isUTerm hi]
    exact termShift_termFvSubst hw (hv.nth hi)
  | verum => simp
  | falsum => simp
  | and n p q hp hq ihp ihq =>
    intro w hw
    rw [fvSubst_and hp.isUFormula hq.isUFormula,
      shift_and (hp.fvSubst hw).isUFormula (hq.fvSubst hw).isUFormula,
      shift_and hp.isUFormula hq.isUFormula,
      fvSubst_and hp.shift.isUFormula hq.shift.isUFormula,
      ihp hw, ihq hw]
  | or n p q hp hq ihp ihq =>
    intro w hw
    rw [fvSubst_or hp.isUFormula hq.isUFormula,
      shift_or (hp.fvSubst hw).isUFormula (hq.fvSubst hw).isUFormula,
      shift_or hp.isUFormula hq.isUFormula,
      fvSubst_or hp.shift.isUFormula hq.shift.isUFormula,
      ihp hw, ihq hw]
  | all n p hp ihp =>
    intro w hw
    rw [fvSubst_all hp.isUFormula,
      shift_all (hp.fvSubst hw.succ).isUFormula,
      shift_all hp.isUFormula,
      fvSubst_all hp.shift.isUFormula,
      ihp hw.succ]
  | exs n p hp ihp =>
    intro w hw
    rw [fvSubst_exs hp.isUFormula,
      shift_exs (hp.fvSubst hw.succ).isUFormula,
      shift_exs hp.isUFormula,
      fvSubst_exs hp.shift.isUFormula,
      ihp hw.succ]

/-- For a substitution vector of closed terms, free-variable substitution commutes with the
bound-variable shift. -/
lemma termFvSubst_termBShift_closed {n w t : V}
    (hw : IsSemitermVec L (len w) 0 w) (ht : IsSemiterm L n t) :
    termFvSubst L w (termBShift L t) = termBShift L (termFvSubst L w t) := by
  have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z _ =>
    simp
  | fvar x =>
    by_cases hx : x < len w
    · rw [termBShift_fvar, termFvSubst_fvar, ite_eq_left hx]
      exact (termBShift_zero (hw.nth hx)).symm
    · simp [termFvSubst_fvar, termBShift_fvar, hx]
  | func k f ts hf hts ih =>
    rw [termBShift_func hf hts.isUTerm,
      termFvSubst_func hf hts.termBShiftVec.isUTerm,
      termFvSubst_func hf hts.isUTerm,
      termBShift_func hf (hw'.termFvSubstVec hts).isUTerm]
    apply congrArg (qqFunc k f)
    apply nth_ext' k
      (by rw [len_termFvSubstVec hts.termBShiftVec.isUTerm])
      (by rw [len_termBShiftVec (hw'.termFvSubstVec hts).isUTerm])
    intro i hi
    rw [nth_termFvSubstVec hts.termBShiftVec.isUTerm hi,
      nth_termBShiftVec (hw'.termFvSubstVec hts).isUTerm hi,
      nth_termFvSubstVec hts.isUTerm hi,
      nth_termBShiftVec hts.isUTerm hi]
    exact ih i hi

/-- For a substitution vector of closed terms, free-variable substitution commutes with
bound-variable substitution, substituting the entries of the bound-variable substitution vector as
well. -/
lemma termFvSubst_termSubst {n m w v t : V}
    (hw : IsSemitermVec L (len w) 0 w) (hv : IsSemitermVec L n m v)
    (ht : IsSemiterm L n t) :
    termFvSubst L w (termSubst L v t) =
      termSubst L (termFvSubstVec L n w v) (termFvSubst L w t) := by
  have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z hz =>
    rw [termSubst_bvar, termFvSubst_bvar, termSubst_bvar,
      nth_termFvSubstVec hv.isUTerm hz]
  | fvar x =>
    by_cases hx : x < len w
    · rw [termFvSubst_fvar, termSubst_fvar, termFvSubst_fvar, ite_eq_left hx]
      exact (termSubst_zero (v := termFvSubstVec L n w v) (hw.nth hx)).symm
    · simp [termFvSubst_fvar, termSubst_fvar, hx]
  | func k f ts hf hts ih =>
    rw [termSubst_func hf hts.isUTerm,
      termFvSubst_func hf (hv.termSubstVec hts).isUTerm,
      termFvSubst_func hf hts.isUTerm,
      termSubst_func hf (hw'.termFvSubstVec hts).isUTerm]
    apply congrArg (qqFunc k f)
    apply nth_ext' k
      (by rw [len_termFvSubstVec (hv.termSubstVec hts).isUTerm])
      (by rw [len_termSubstVec (hw'.termFvSubstVec hts).isUTerm])
    intro i hi
    rw [nth_termFvSubstVec (hv.termSubstVec hts).isUTerm hi,
      nth_termSubstVec (hw'.termFvSubstVec hts).isUTerm hi,
      nth_termFvSubstVec hts.isUTerm hi,
      nth_termSubstVec hts.isUTerm hi]
    exact ih i hi

/-- For a substitution vector of closed terms, free-variable substitution commutes with prefixing
the bound variable `#0` used to enter a quantifier (`qVec`). -/
lemma termFvSubstVec_qVec_closed {n m w v : V}
    (hw : IsSemitermVec L (len w) 0 w) (hv : IsSemitermVec L n m v) :
    termFvSubstVec L (n + 1) w (qVec L v) =
      qVec L (termFvSubstVec L n w v) := by
  apply nth_ext' (len v + 1)
    (by simpa [← hv.lh] using (len_termFvSubstVec hv.qVec.isUTerm))
    (by simp [qVec, len_termFvSubstVec hv.isUTerm,
      len_termBShiftVec (hw.isUTerm.termFvSubstVec hv.isUTerm), hv.lh])
  intro i hi
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · rw [qVec, hv.lh, termFvSubstVec_cons (by simp) hv.termBShiftVec.isUTerm]
    simp [qVec]
  · have hi' : i < len v := by simpa using hi
    have hi'' : i < n := by simpa [hv.lh] using hi'
    rw [qVec, hv.lh, termFvSubstVec_cons (by simp) hv.termBShiftVec.isUTerm, qVec,
      nth_adjoin_succ, nth_adjoin_succ, len_termFvSubstVec hv.isUTerm,
      nth_termFvSubstVec hv.termBShiftVec.isUTerm hi'',
      nth_termBShiftVec hv.isUTerm hi'',
      nth_termBShiftVec (hw.isUTerm.termFvSubstVec hv.isUTerm) hi'',
      nth_termFvSubstVec hv.isUTerm hi'']
    exact termFvSubst_termBShift_closed hw (hv.nth hi'')

lemma fvSubst_sigmaOne (w : V) : 𝚺ᴬ₁-Function₁ (fvSubst L w) := by definability

/-- `fvSubstImage w s`: the coded set obtained by applying `fvSubst L w` to every formula code in
the coded set `s`. -/
noncomputable def fvSubstImage (w s : V) : V := by
  letI := fvSubst_sigmaOne (L := L) w
  exact hfsImage (fvSubst L w) s

/-- A formula code belongs to `fvSubstImage w s` iff it is `fvSubst L w q` for some formula code
`q ∈ s`. -/
@[simp]
lemma mem_fvSubstImage_iff {w s p : V} :
    p ∈ fvSubstImage (L := L) w s ↔ ∃ q ∈ s, p = fvSubst L w q := by
  let _ := fvSubst_sigmaOne (L := L) w
  exact mem_hfsImage_iff

lemma fvSubst_mem_fvSubstImage {w q s : V} (h : q ∈ s) :
    fvSubst L w q ∈ fvSubstImage (L := L) w s :=
  mem_fvSubstImage_iff.mpr ⟨q, h, rfl⟩

@[simp]
lemma fvSubstImage_empty (w : V) : fvSubstImage (L := L) w ∅ = ∅ := by
  let _ := fvSubst_sigmaOne (L := L) w
  exact hfsImage_empty

@[simp]
lemma fvSubstImage_insert (w p s : V) :
    fvSubstImage (L := L) w (insert p s) =
      insert (fvSubst L w p) (fvSubstImage (L := L) w s) := by
  let _ := fvSubst_sigmaOne (L := L) w
  exact mem_hfsImage_insert

@[simp]
lemma fvSubstImage_union (w s₁ s₂ : V) :
    fvSubstImage (L := L) w (s₁ ∪ s₂) =
      fvSubstImage (L := L) w s₁ ∪ fvSubstImage (L := L) w s₂ := by
  let _ := fvSubst_sigmaOne (L := L) w
  exact mem_hfsImage_union

variable (L) in
/-- The `𝚺ᴬ₁` graph of `fvSubstImage`; argument order `(t, w, s)`, `t = fvSubstImage w s`. -/
noncomputable def fvSubstImageGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “t w s. (∀ y ∈' t, ∃ x ∈' s, !(fvSubstGraph L) y w x) ∧
    (∀ x ∈' s, ∃ y, !(fvSubstGraph L) y w x ∧ y ∈ t)”

private lemma fvSubstImage_graph (t w s : V) :
    t = fvSubstImage (L := L) w s ↔
      (∀ y ∈ t, ∃ x ∈ s, y = fvSubst L w x) ∧ (∀ x ∈ s, fvSubst L w x ∈ t) := by
  constructor
  · rintro rfl
    simp only [mem_fvSubstImage_iff, forall_exists_index, and_imp]
    exact ⟨by grind, fun x hx ↦ ⟨x, hx, rfl⟩⟩
  · rintro ⟨h₁, h₂⟩
    apply mem_ext
    intro y
    grind [mem_fvSubstImage_iff]

instance fvSubstImage.defined :
    𝚺ᴬ₁-Function₂[V] fvSubstImage (L := L) via fvSubstImageGraph L :=
  .mk fun v ↦ by simp [fvSubstImageGraph, fvSubstImage_graph]

instance fvSubstImage.definable : 𝚺ᴬ₁-Function₂[V] fvSubstImage (L := L) :=
  fvSubstImage.defined.to_definable

instance fvSubstImage.definable' : Γᴬ_[m + 1]-Function₂[V] fvSubstImage (L := L) :=
  fvSubstImage.definable.of_sigmaOne

/-- Free-variable substitution by a vector of closed terms carries a coded formula set to a coded
formula set. -/
lemma formulaSet_fvSubstImage {w s : V} (hw : IsSemitermVec L (len w) 0 w)
    (hs : IsFormulaSet L s) : IsFormulaSet L (fvSubstImage (L := L) w s) := by
  intro p hp
  rcases mem_fvSubstImage_iff.mp hp with ⟨q, hq, rfl⟩
  exact IsSemiformula.fvSubst hw (hs q hq)

/-- For a substitution vector of closed terms, free-variable substitution commutes with
bound-variable substitution at the formula level, substituting the entries of the bound-variable
substitution vector as well. -/
lemma fvSubst_subst {n m w v p : V}
    (hw : IsSemitermVec L (len w) 0 w) (hv : IsSemitermVec L n m v)
    (hp : IsSemiformula L n p) :
    fvSubst L w (subst L v p) =
      subst L (termFvSubstVec L n w v) (fvSubst L w p) := by
  revert m w v
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R ts hR hts =>
    intro m w v hw hv
    have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
    rw [substs_rel hR hts.isUTerm,
      fvSubst_rel hR (hv.termSubstVec hts).isUTerm,
      fvSubst_rel hR hts.isUTerm,
      substs_rel hR (hw'.termFvSubstVec hts).isUTerm]
    apply congrArg (qqRel k R)
    apply nth_ext' k
      (by rw [len_termFvSubstVec (hv.termSubstVec hts).isUTerm])
      (by rw [len_termSubstVec (hw'.termFvSubstVec hts).isUTerm])
    intro i hi
    rw [nth_termFvSubstVec (hv.termSubstVec hts).isUTerm hi,
      nth_termSubstVec (hw'.termFvSubstVec hts).isUTerm hi,
      nth_termFvSubstVec hts.isUTerm hi,
      nth_termSubstVec hts.isUTerm hi]
    exact termFvSubst_termSubst hw hv (hts.nth hi)
  | nrel n k R ts hR hts =>
    intro m w v hw hv
    have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
    rw [substs_nrel hR hts.isUTerm,
      fvSubst_nrel hR (hv.termSubstVec hts).isUTerm,
      fvSubst_nrel hR hts.isUTerm,
      substs_nrel hR (hw'.termFvSubstVec hts).isUTerm]
    apply congrArg (qqNRel k R)
    apply nth_ext' k
      (by rw [len_termFvSubstVec (hv.termSubstVec hts).isUTerm])
      (by rw [len_termSubstVec (hw'.termFvSubstVec hts).isUTerm])
    intro i hi
    rw [nth_termFvSubstVec (hv.termSubstVec hts).isUTerm hi,
      nth_termSubstVec (hw'.termFvSubstVec hts).isUTerm hi,
      nth_termFvSubstVec hts.isUTerm hi,
      nth_termSubstVec hts.isUTerm hi]
    exact termFvSubst_termSubst hw hv (hts.nth hi)
  | verum =>
    intros
    simp
  | falsum =>
    intros
    simp
  | and n p q hp hq ihp ihq =>
    intro m w v hw hv
    have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
    rw [substs_and hp.isUFormula hq.isUFormula,
      fvSubst_and (hp.subst hv).isUFormula (hq.subst hv).isUFormula,
      fvSubst_and hp.isUFormula hq.isUFormula,
      substs_and (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula,
      ihp hw hv, ihq hw hv]
  | or n p q hp hq ihp ihq =>
    intro m w v hw hv
    have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
    rw [substs_or hp.isUFormula hq.isUFormula,
      fvSubst_or (hp.subst hv).isUFormula (hq.subst hv).isUFormula,
      fvSubst_or hp.isUFormula hq.isUFormula,
      substs_or (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula,
      ihp hw hv, ihq hw hv]
  | all n p hp ihp =>
    intro m w v hw hv
    have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
    rw [substs_all hp.isUFormula,
      fvSubst_all (hp.subst hv.qVec).isUFormula,
      fvSubst_all hp.isUFormula,
      substs_all (hp.fvSubst hw'.succ).isUFormula,
      ihp hw hv.qVec, termFvSubstVec_qVec_closed hw hv]
  | exs n p hp ihp =>
    intro m w v hw hv
    have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
    rw [substs_ex hp.isUFormula,
      fvSubst_exs (hp.subst hv.qVec).isUFormula,
      fvSubst_exs hp.isUFormula,
      substs_ex (hp.fvSubst hw'.succ).isUFormula,
      ihp hw hv.qVec, termFvSubstVec_qVec_closed hw hv]

/-- For a substitution vector of closed terms, free-variable substitution commutes with
single-variable substitution, substituting the term being substituted as well. -/
lemma fvSubst_substs1 {n w t p : V}
    (hw : IsSemitermVec L (len w) 0 w) (ht : IsSemiterm L n t)
    (hp : IsSemiformula L 1 p) :
    fvSubst L w (substs1 L t p) =
      substs1 L (termFvSubst L w t) (fvSubst L w p) := by
  have hv : IsSemitermVec L 1 n ?[t] := by simp [ht]
  rw [show substs1 L t p = subst L ?[t] p by rfl,
    fvSubst_subst hw hv hp]
  unfold substs1
  have hvec : termFvSubstVec L 1 w (t ∷ 0) = termFvSubst L w t ∷ 0 := by
    simpa using (termFvSubstVec_cons (L := L) (k := 0) (w := w) (t := t) (v := 0)
      ht.isUTerm (by simp))
  rw [hvec]

/-- The shift of a vector of closed terms with `&0` prepended is a vector of closed terms. -/
lemma IsSemitermVec.fvar_cons_termShiftVec {w : V} (hw : IsSemitermVec L (len w) 0 w) :
    IsSemitermVec L (len (^&0 ∷ Bootstrapping.termShiftVec L (len w) w)) 0
      (^&0 ∷ Bootstrapping.termShiftVec L (len w) w) := by
  simp [hw.isUTerm, hw.termShiftVec]

/-- For a substitution vector of closed terms, the free instance after free-variable substitution
equals free-variable substitution, by the shifted substitution vector with `&0` prepended, applied
to the free instance. -/
lemma free_fvSubst {w p : V} (hw : IsSemitermVec L (len w) 0 w) (hp : IsSemiformula L 1 p) :
    free L (fvSubst L w p) = fvSubst L (^&0 ∷ termShiftVec L (len w) w) (free L p) := by
  rw [free, free, fvSubst_substs1 hw.fvar_cons_termShiftVec (by simp : IsSemiterm L 0 (^&0 : V))
      hp.shift,
    ← shift_fvSubst (hw.weaken (by simp)) hp]
  simp

/-- For a substitution vector of closed terms, the external-variable shift of a substituted coded
formula set equals the image of the shifted set under the shifted substitution vector with `&0`
prepended. -/
lemma setShift_fvSubstImage {w s : V} (hw : IsSemitermVec L (len w) 0 w)
    (hs : IsFormulaSet L s) :
    setShift L (fvSubstImage (L := L) w s) =
      fvSubstImage (L := L) (^&0 ∷ termShiftVec L (len w) w) (setShift L s) := by
  apply mem_ext
  intro x
  simp only [mem_fvSubstImage_iff, mem_setShift_iff]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, shift_fvSubst hw (hs q hq)⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (shift_fvSubst hw (hs q hq)).symm⟩

lemma termFvSubstVec_bvarVec (w s n : V) : termFvSubstVec L n w (bvarVec s n) = bvarVec s n := by
  have h₁ : IsUTermVec L n (bvarVec s n) :=
    (IsSemitermVec.bvarVec (L := L) (n := s + n) le_rfl).isUTerm
  apply nth_ext' n (by rw [len_termFvSubstVec h₁]) (by simp)
  intro i hi
  rw [nth_termFvSubstVec h₁ hi, nth_bvarVec _ _ _ hi, termFvSubst_bvar]

lemma termFvSubstVec_bvar_cons (w i s n : V) :
    termFvSubstVec L (n + 1) w (^#i ∷ bvarVec s n) = ^#i ∷ bvarVec s n := by
  have h₁ : IsUTermVec L n (bvarVec s n) :=
    (IsSemitermVec.bvarVec (L := L) (n := s + n) le_rfl).isUTerm
  rw [termFvSubstVec_cons (show IsUTerm L ^#i by simp) h₁, termFvSubst_bvar,
    termFvSubstVec_bvarVec]

lemma termFvSubstVec_pair {w s t : V} (hs : IsUTerm L s) (ht : IsUTerm L t) :
    termFvSubstVec L 2 w (?[s, t] : V) = ?[termFvSubst L w s, termFvSubst L w t] := by
  have h₁ : IsUTermVec L (0 + 1) (?[t] : V) := (IsUTermVec.empty (V := V) (L := L)).adjoin ht
  rw [show (2 : V) = 0 + 1 + 1 by simp [one_add_one_eq_two], termFvSubstVec_cons hs h₁,
    termFvSubstVec_cons ht (IsUTermVec.empty (V := V) (L := L)),
    termFvSubstVec_nil]

lemma fvSubst_imp {w n p q : V} (hw : IsSemitermVec L (len w) n w) (hp : IsSemiformula L n p)
    (hq : IsSemiformula L n q) :
    fvSubst L w (imp L p q) = imp L (fvSubst L w p) (fvSubst L w q) := by
  unfold imp
  rw [fvSubst_or hp.isUFormula.neg hq.isUFormula, fvSubst_neg hw hp]

lemma fvSubst_qqAlls {w p : V} (hp : IsUFormula L p) (k : V) :
    fvSubst L w (qqAlls p k) = qqAlls (fvSubst L w p) k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    rw [qqAlls_succ, fvSubst_all (isUFormula_qqAlls.mpr hp), ih, qqAlls_succ]

/-! ## Inverting substitution of free variables -/

lemma exists_eq_termBShift_of_termFvSubst_eq {w n t u : V} (ht : IsSemiterm L (n + 1) t)
    (hu : IsUTerm L u) (h : termFvSubst L w t = termBShift L u) :
    ∃ t', IsUTerm L t' ∧ t = termBShift L t' := by
  have hρ : IsSemitermVec L (n + 1) n (^&0 ∷ bvarVec 0 n) :=
    IsSemitermVec.cons_iff.mpr ⟨by simp, IsSemitermVec.bvarVec (by simp)⟩
  suffices ∀ t, IsSemiterm L (n + 1) t → ∀ u, IsUTerm L u → termFvSubst L w t = termBShift L u →
      t = termBShift L (termSubst L (^&0 ∷ bvarVec 0 n) t) from
    ⟨_, (hρ.termSubst ht).isUTerm, this t ht u hu h⟩
  apply IsSemiterm.induction 𝚷 (P := fun t ↦ ∀ u, IsUTerm L u →
    termFvSubst L w t = termBShift L u → t = termBShift L (termSubst L (^&0 ∷ bvarVec 0 n) t))
    (by definability)
  · intro z hz u hu h
    rcases zero_or_succ z with rfl | ⟨z, rfl⟩
    · rw [termFvSubst_bvar] at h
      exact absurd h.symm (termBShift_ne_bvar_zero hu)
    · replace hz : z < n := by simpa using hz
      simp [nth_bvarVec 0 n z hz]
  · intro x u _ _
    simp
  · intro k f v hf hv ih u hu h
    rw [termFvSubst_func hf hv.isUTerm] at h
    have hρv := hρ.termSubstVec hv
    rcases hu.case with (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k', f', v', hf', hv', rfl⟩)
    · rw [termBShift_bvar] at h
      simp [qqFunc, qqBvar] at h
    · rw [termBShift_fvar] at h
      simp [qqFunc, qqFvar] at h
    rw [termBShift_func hf' hv', qqFunc_inj] at h
    obtain ⟨rfl, rfl, hvv⟩ := h
    rw [termSubst_func hf hv.isUTerm, termBShift_func hf hρv.isUTerm, qqFunc_inj]
    and_intros
    · rfl
    · rfl
    apply nth_ext' k hv.lh (by simp [hρv.isUTerm])
    intro i hi
    rw [nth_termBShiftVec hρv.isUTerm hi, nth_termSubstVec hv.isUTerm hi]
    apply ih i hi v'.[i] (hv'.nth hi)
    simpa [nth_termFvSubstVec hv.isUTerm hi, nth_termBShiftVec hv' hi] using
      congrArg (·.[i]) hvv

local macro "cases_fvSubst " hp:term : tactic =>
  `(tactic|
    (rcases ($hp).case with
        (⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp_all;
      all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]))

lemma exists_eq_or_of_fvSubst_eq {w p q₁ q₂ : V} (hp : IsUFormula L p)
    (h : fvSubst L w p = q₁ ^⋎ q₂) :
    ∃ p₁ p₂, p = p₁ ^⋎ p₂ ∧ fvSubst L w p₁ = q₁ ∧ fvSubst L w p₂ = q₂ := by
  cases_fvSubst hp

lemma exists_eq_and_of_fvSubst_eq {w p q₁ q₂ : V} (hp : IsUFormula L p)
    (h : fvSubst L w p = q₁ ^⋏ q₂) :
    ∃ p₁ p₂, p = p₁ ^⋏ p₂ ∧ fvSubst L w p₁ = q₁ ∧ fvSubst L w p₂ = q₂ := by
  cases_fvSubst hp

lemma exists_eq_rel_of_fvSubst_eq {w p k R v : V} (hp : IsUFormula L p)
    (h : fvSubst L w p = ^rel k R v) :
    ∃ v', IsUTermVec L k v' ∧ p = ^rel k R v' ∧ termFvSubstVec L k w v' = v := by
  rcases hp.case with (⟨k', R', v', hR, hv, rfl⟩ | ⟨k', R', v', hR, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩)
  case inl =>
    rw [fvSubst_rel hR hv, qqRel_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    use v'
  all_goals simp_all
  all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]

lemma exists_eq_nrel_of_fvSubst_eq {w p k R v : V} (hp : IsUFormula L p)
    (h : fvSubst L w p = ^nrel k R v) :
    ∃ v', IsUTermVec L k v' ∧ p = ^nrel k R v' ∧ termFvSubstVec L k w v' = v := by
  rcases hp.case with (⟨k', R', v', hR, hv, rfl⟩ | ⟨k', R', v', hR, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩)
  case inr.inl =>
    rw [fvSubst_nrel hR hv, qqNRel_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    use v'
  all_goals simp_all
  all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]

end FvSubst

/-! ## Substitution in derivations -/

section ShiftSubstitution

variable {u w : V}

/-- A substitution vector reaching past `u` and sending `^&x` to `^&(x + 1)` below `u` acts on
the terms coded by a number at most `u` as the shift of free variables. -/
lemma termFvSubst_eq_termShift (hu : u < len w) (hw : ∀ x < u, w.[x] = ^&(x + 1))
    {n t : V} (ht : IsSemiterm L n t) (h : t ≤ u) : termFvSubst L w t = termShift L t := by
  revert h
  induction ht using IsSemiterm.induction' 𝚷 with
  | definable => definability
  | bvar z _ => intro _; simp
  | fvar x =>
    intro hx
    have hxu : x < u := lt_of_lt_of_le (by simp) hx
    rw [termFvSubst_fvar, ite_eq_left (lt_trans hxu hu), hw x hxu, termShift_fvar]
  | func k f v hf hv ih =>
    intro hle
    rw [termFvSubst_func hf hv.isUTerm, termShift_func hf hv.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hv.isUTerm]) (by simp [hv.isUTerm])
    intro i hi
    rw [nth_termFvSubstVec hv.isUTerm hi, nth_termShiftVec hv.isUTerm hi]
    exact ih i hi
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hv.lh]; exact hi)) hle)

/-- A substitution vector reaching past `u` and sending `^&x` to `^&(x + 1)` below `u` acts on
the formulas coded by a number at most `u` as the shift of free variables. -/
lemma fvSubst_eq_shift (hu : u < len w) (hw : ∀ x < u, w.[x] = ^&(x + 1))
    {n p : V} (hp : IsSemiformula L n p) (h : p ≤ u) : fvSubst L w p = shift L p := by
  revert h
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R v hR hv =>
    intro hle
    rw [fvSubst_rel hR hv.isUTerm, shift_rel hR hv.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hv.isUTerm]) (by simp [hv.isUTerm])
    intro i hi
    rw [nth_termFvSubstVec hv.isUTerm hi, nth_termShiftVec hv.isUTerm hi]
    exact termFvSubst_eq_termShift hu hw (hv.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hv.lh]; exact hi)) hle)
  | nrel n k R v hR hv =>
    intro hle
    rw [fvSubst_nrel hR hv.isUTerm, shift_nrel hR hv.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hv.isUTerm]) (by simp [hv.isUTerm])
    intro i hi
    rw [nth_termFvSubstVec hv.isUTerm hi, nth_termShiftVec hv.isUTerm hi]
    exact termFvSubst_eq_termShift hu hw (hv.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hv.lh]; exact hi)) hle)
  | verum n => intro _; simp
  | falsum n => intro _; simp
  | and n p q hp hq ihp ihq =>
    intro hle
    rw [fvSubst_and hp.isUFormula hq.isUFormula, shift_and hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | or n p q hp hq ihp ihq =>
    intro hle
    rw [fvSubst_or hp.isUFormula hq.isUFormula, shift_or hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | all n p hp ih =>
    intro hle
    rw [fvSubst_all hp.isUFormula, shift_all hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | exs n p hp ih =>
    intro hle
    rw [fvSubst_exs hp.isUFormula, shift_exs hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]

/-- A substitution vector reaching past `u` and sending `^&x` to `^&(x + 1)` below `u` acts on
a coded formula set bounded by `u` as `setShift`. -/
lemma fvSubstImage_eq_setShift (hu : u < len w) (hw : ∀ x < u, w.[x] = ^&(x + 1))
    {s : V} (hs : IsFormulaSet L s) (h : s ≤ u) :
    fvSubstImage (L := L) w s = setShift L s := by
  apply mem_ext
  intro x
  rw [mem_fvSubstImage_iff, mem_setShift_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, fvSubst_eq_shift hu hw (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) h)⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq,
      (fvSubst_eq_shift hu hw (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) h)).symm⟩

end ShiftSubstitution

section ShiftComposition

variable {u w v : V}

/-- If `v` sends `^&x` to the image of `^&(x + 1)` under `w` for every `x < u`, then substituting
by `w` after the shift of free variables is substituting by `v`, on the terms coded by a number
at most `u`. -/
lemma termFvSubst_termShift (hv : ∀ x < u, x < len v ∧ v.[x] = termFvSubst L w ^&(x + 1))
    {n t : V} (ht : IsSemiterm L n t) (h : t ≤ u) :
    termFvSubst L w (termShift L t) = termFvSubst L v t := by
  revert h
  induction ht using IsSemiterm.induction' 𝚷 with
  | definable => definability
  | bvar z _ => intro _; simp
  | fvar x =>
    intro hx
    have hxu : x < u := lt_of_lt_of_le (by simp) hx
    rw [termShift_fvar, termFvSubst_fvar v, ite_eq_left (hv x hxu).1, (hv x hxu).2]
  | func k f ts hf hts ih =>
    intro hle
    rw [termShift_func hf hts.isUTerm, termFvSubst_func hf hts.termShiftVec.isUTerm,
      termFvSubst_func hf hts.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm])
    intro i hi
    rw [nth_termFvSubstVec hts.termShiftVec.isUTerm hi, nth_termShiftVec hts.isUTerm hi,
      nth_termFvSubstVec hts.isUTerm hi]
    exact ih i hi
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hts.lh]; exact hi)) hle)

/-- If `v` sends `^&x` to the image of `^&(x + 1)` under `w` for every `x < u`, then substituting
by `w` after the shift of free variables is substituting by `v`, on the formulas coded by a number
at most `u`. -/
lemma fvSubst_shift (hv : ∀ x < u, x < len v ∧ v.[x] = termFvSubst L w ^&(x + 1))
    {n p : V} (hp : IsSemiformula L n p) (h : p ≤ u) :
    fvSubst L w (shift L p) = fvSubst L v p := by
  revert h
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R ts hR hts =>
    intro hle
    rw [shift_rel hR hts.isUTerm, fvSubst_rel hR hts.termShiftVec.isUTerm,
      fvSubst_rel hR hts.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm])
    intro i hi
    rw [nth_termFvSubstVec hts.termShiftVec.isUTerm hi, nth_termShiftVec hts.isUTerm hi,
      nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_termShift hv (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  | nrel n k R ts hR hts =>
    intro hle
    rw [shift_nrel hR hts.isUTerm, fvSubst_nrel hR hts.termShiftVec.isUTerm,
      fvSubst_nrel hR hts.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm])
    intro i hi
    rw [nth_termFvSubstVec hts.termShiftVec.isUTerm hi, nth_termShiftVec hts.isUTerm hi,
      nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_termShift hv (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  | verum n => intro _; simp
  | falsum n => intro _; simp
  | and n p q hp hq ihp ihq =>
    intro hle
    rw [shift_and hp.isUFormula hq.isUFormula,
      fvSubst_and hp.shift.isUFormula hq.shift.isUFormula, fvSubst_and hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | or n p q hp hq ihp ihq =>
    intro hle
    rw [shift_or hp.isUFormula hq.isUFormula,
      fvSubst_or hp.shift.isUFormula hq.shift.isUFormula, fvSubst_or hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | all n p hp ih =>
    intro hle
    rw [shift_all hp.isUFormula, fvSubst_all hp.shift.isUFormula, fvSubst_all hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | exs n p hp ih =>
    intro hle
    rw [shift_exs hp.isUFormula, fvSubst_exs hp.shift.isUFormula, fvSubst_exs hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]

/-- If `v` sends `^&x` to the image of `^&(x + 1)` under `w` for every `x < u`, then the image
under `w` of the shift of a coded formula set bounded by `u` is its image under `v`. -/
lemma fvSubstImage_setShift (hv : ∀ x < u, x < len v ∧ v.[x] = termFvSubst L w ^&(x + 1))
    {s : V} (hs : IsFormulaSet L s) (h : s ≤ u) :
    fvSubstImage (L := L) w (setShift L s) = fvSubstImage (L := L) v s := by
  apply mem_ext
  intro x
  simp only [mem_fvSubstImage_iff, mem_setShift_iff]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, fvSubst_shift hv (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) h)⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩,
      (fvSubst_shift hv (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) h)).symm⟩

/-- A substitution vector sending `^&x` to itself for every `x < u` fixes the terms coded by a
number at most `u`. -/
lemma termFvSubst_eq_self (hv : ∀ x < u, x < len v ∧ v.[x] = ^&x)
    {n t : V} (ht : IsSemiterm L n t) (h : t ≤ u) : termFvSubst L v t = t := by
  revert h
  induction ht using IsSemiterm.induction' 𝚷 with
  | definable => definability
  | bvar z _ => intro _; simp
  | fvar x =>
    intro hx
    have hxu : x < u := lt_of_lt_of_le (by simp) hx
    rw [termFvSubst_fvar, ite_eq_left (hv x hxu).1, (hv x hxu).2]
  | func k f ts hf hts ih =>
    intro hle
    rw [termFvSubst_func hf hts.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hts.isUTerm]) hts.lh
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi]
    exact ih i hi
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hts.lh]; exact hi)) hle)

/-- A substitution vector sending `^&x` to itself for every `x < u` fixes the formulas coded by a
number at most `u`. -/
lemma fvSubst_eq_self (hv : ∀ x < u, x < len v ∧ v.[x] = ^&x)
    {n p : V} (hp : IsSemiformula L n p) (h : p ≤ u) : fvSubst L v p = p := by
  revert h
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R ts hR hts =>
    intro hle
    rw [fvSubst_rel hR hts.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hts.isUTerm]) hts.lh
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_eq_self hv (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  | nrel n k R ts hR hts =>
    intro hle
    rw [fvSubst_nrel hR hts.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hts.isUTerm]) hts.lh
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_eq_self hv (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  | verum n => intro _; simp
  | falsum n => intro _; simp
  | and n p q hp hq ihp ihq =>
    intro hle
    rw [fvSubst_and hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | or n p q hp hq ihp ihq =>
    intro hle
    rw [fvSubst_or hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | all n p hp ih =>
    intro hle
    rw [fvSubst_all hp.isUFormula, ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | exs n p hp ih =>
    intro hle
    rw [fvSubst_exs hp.isUFormula, ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]

/-- A substitution vector sending `^&x` to itself for every `x < u` fixes a coded formula set
bounded by `u`. -/
lemma fvSubstImage_eq_self (hv : ∀ x < u, x < len v ∧ v.[x] = ^&x)
    {s : V} (hs : IsFormulaSet L s) (h : s ≤ u) : fvSubstImage (L := L) v s = s := by
  apply mem_ext
  intro x
  have key : ∀ q ∈ s, fvSubst L v q = q := fun q hq ↦
    fvSubst_eq_self hv (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) h)
  grind [mem_fvSubstImage_iff]

/-- If `v` sends the entry of `w` at `x` back to `^&x` for every `x < u`, then substituting by `w`
and then by `v` fixes the terms coded by a number at most `u`. -/
lemma termFvSubst_termFvSubst_eq_self (hw : IsSemitermVec L (len w) 0 w)
    (h : ∀ x < u, x < len w ∧ termFvSubst L v w.[x] = ^&x)
    {n t : V} (ht : IsSemiterm L n t) (htu : t ≤ u) :
    termFvSubst L v (termFvSubst L w t) = t := by
  revert htu
  induction ht using IsSemiterm.induction' 𝚷 with
  | definable => definability
  | bvar z _ => intro _; simp
  | fvar x =>
    intro hx
    have hxu : x < u := lt_of_lt_of_le (by simp) hx
    rw [termFvSubst_fvar w, ite_eq_left (h x hxu).1, (h x hxu).2]
  | func k f ts hf hts ih =>
    intro hle
    have hts' : IsUTermVec L k (termFvSubstVec L k w ts) :=
      hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [termFvSubst_func hf hts.isUTerm, termFvSubst_func hf hts']
    congr 1
    apply nth_ext' k (by simp [hts']) hts.lh
    intro i hi
    rw [nth_termFvSubstVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact ih i hi
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hts.lh]; exact hi)) hle)

/-- If `v` sends the entry of `w` at `x` back to `^&x` for every `x < u`, then substituting by `w`
and then by `v` fixes the formulas coded by a number at most `u`. -/
lemma fvSubst_fvSubst_eq_self (hw : IsSemitermVec L (len w) 0 w)
    (h : ∀ x < u, x < len w ∧ termFvSubst L v w.[x] = ^&x)
    {n p : V} (hp : IsSemiformula L n p) (hpu : p ≤ u) :
    fvSubst L v (fvSubst L w p) = p := by
  revert hpu
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R ts hR hts =>
    intro hle
    have hts' : IsUTermVec L k (termFvSubstVec L k w ts) :=
      hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_rel hR hts.isUTerm, fvSubst_rel hR hts']
    congr 1
    apply nth_ext' k (by simp [hts']) hts.lh
    intro i hi
    rw [nth_termFvSubstVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_termFvSubst_eq_self hw h (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  | nrel n k R ts hR hts =>
    intro hle
    have hts' : IsUTermVec L k (termFvSubstVec L k w ts) :=
      hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_nrel hR hts.isUTerm, fvSubst_nrel hR hts']
    congr 1
    apply nth_ext' k (by simp [hts']) hts.lh
    intro i hi
    rw [nth_termFvSubstVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact termFvSubst_termFvSubst_eq_self hw h (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  | verum n => intro _; simp
  | falsum n => intro _; simp
  | and n p q hp hq ihp ihq =>
    intro hle
    have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
    rw [fvSubst_and hp.isUFormula hq.isUFormula,
      fvSubst_and (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | or n p q hp hq ihp ihq =>
    intro hle
    have hw' : IsSemitermVec L (len w) n w := hw.weaken (by simp)
    rw [fvSubst_or hp.isUFormula hq.isUFormula,
      fvSubst_or (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | all n p hp ih =>
    intro hle
    rw [fvSubst_all hp.isUFormula, fvSubst_all (hp.fvSubst (hw.weaken (by simp))).isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  | exs n p hp ih =>
    intro hle
    rw [fvSubst_exs hp.isUFormula, fvSubst_exs (hp.fvSubst (hw.weaken (by simp))).isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]

/-- If `v` sends the entry of `w` at `x` back to `^&x` for every `x < u`, then the image under `v`
of the image under `w` of a coded formula set bounded by `u` is the set itself. -/
lemma fvSubstImage_fvSubstImage_eq_self (hw : IsSemitermVec L (len w) 0 w)
    (h : ∀ x < u, x < len w ∧ termFvSubst L v w.[x] = ^&x)
    {s : V} (hs : IsFormulaSet L s) (hsu : s ≤ u) :
    fvSubstImage (L := L) v (fvSubstImage (L := L) w s) = s := by
  apply mem_ext
  intro x
  have key : ∀ q ∈ s, fvSubst L v (fvSubst L w q) = q := fun q hq ↦
    fvSubst_fvSubst_eq_self hw h (hs q hq) (le_of_lt <| lt_of_lt_of_le (lt_of_mem hq) hsu)
  grind [mem_fvSubstImage_iff]

end ShiftComposition

section congr

variable {n r t u w w' : V}

/-- Substituting by `w'` agrees with substituting by `w` on a term coded by a number at most `u`
whose substitution by `w` is closed, if it does so at each `^&x` with `x < u` sent by `w` to a
closed term. -/
lemma termFvSubst_eq_of_termShift_eq (hw : IsUTermVec L (len w) w)
    (h : ∀ x < u, termShift L (termFvSubst L w ^&x) = termFvSubst L w ^&x →
      termFvSubst L w' ^&x = termFvSubst L w ^&x)
    {n t : V} (ht : IsSemiterm L n t) (htu : t ≤ u)
    (hc : termShift L (termFvSubst L w t) = termFvSubst L w t) :
    termFvSubst L w' t = termFvSubst L w t := by
  revert htu hc
  apply IsSemiterm.induction 𝚷 (P := fun t ↦ t ≤ u →
      termShift L (termFvSubst L w t) = termFvSubst L w t → termFvSubst L w' t = termFvSubst L w t)
    ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z _ _
    simp
  · intro x hx hc
    exact h x (lt_of_lt_of_le (by simp) hx) hc
  · intro k f ts hf hts ih hle hc
    have hts' := hw.termFvSubstVec hts.isUTerm
    rw [termFvSubst_func hf hts.isUTerm, termShift_func hf hts'] at hc
    have h' := (qqFunc_inj.mp hc).2.2
    rw [termFvSubst_func hf hts.isUTerm, termFvSubst_func hf hts.isUTerm]
    apply congrArg _ (nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi, nth_termFvSubstVec hts.isUTerm hi]
    apply ih i hi (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hts.lh]; exact hi)) hle)
    simpa [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi] using congrArg (·.[i]) h'

/-- Substituting by `w'` agrees with substituting by `w` on a formula coded by a number at most `u`
whose substitution by `w` has no free variables, if it does so at each `^&x` with `x < u` sent by
`w` to a closed term. -/
lemma fvSubst_eq_of_shift_eq (hw : IsSemitermVec L (len w) 0 w)
    (h : ∀ x < u, termShift L (termFvSubst L w ^&x) = termFvSubst L w ^&x →
      termFvSubst L w' ^&x = termFvSubst L w ^&x)
    {n p : V} (hp : IsSemiformula L n p) (hpu : p ≤ u)
    (hc : shift L (fvSubst L w p) = fvSubst L w p) : fvSubst L w' p = fvSubst L w p := by
  revert hpu hc
  apply IsSemiformula.pi1_structural_induction (P := fun _ p ↦ p ≤ u →
      shift L (fvSubst L w p) = fvSubst L w p → fvSubst L w' p = fvSubst L w p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R ts hR hts hle hc
    have hts' := hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_rel hR hts.isUTerm, shift_rel hR hts'] at hc
    have h' := (qqRel_inj _ _ _ _ _ _).mp hc |>.2.2
    rw [fvSubst_rel hR hts.isUTerm, fvSubst_rel hR hts.isUTerm]
    apply congrArg _ (nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi, nth_termFvSubstVec hts.isUTerm hi]
    apply termFvSubst_eq_of_termShift_eq hw.isUTerm h (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hts.lh]; exact hi)) hle)
    simpa [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi] using congrArg (·.[i]) h'
  · intro n k R ts hR hts hle hc
    have hts' := hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_nrel hR hts.isUTerm, shift_nrel hR hts'] at hc
    have h' := (qqNRel_inj _ _ _ _ _ _).mp hc |>.2.2
    rw [fvSubst_nrel hR hts.isUTerm, fvSubst_nrel hR hts.isUTerm]
    apply congrArg _ (nth_ext' k (by simp [hts.isUTerm]) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi, nth_termFvSubstVec hts.isUTerm hi]
    apply termFvSubst_eq_of_termShift_eq hw.isUTerm h (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hts.lh]; exact hi)) hle)
    simpa [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi] using congrArg (·.[i]) h'
  · intro n _ _
    simp
  · intro n _ _
    simp
  · intro n p q hp hq ihp ihq hle hc
    have hw' := hw.weaken (zero_le (a := n))
    rw [fvSubst_and hp.isUFormula hq.isUFormula,
      shift_and (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula] at hc
    obtain ⟨h₁, h₂⟩ : shift L (fvSubst L w p) = fvSubst L w p ∧
        shift L (fvSubst L w q) = fvSubst L w q := by simpa using hc
    rw [fvSubst_and hp.isUFormula hq.isUFormula, fvSubst_and hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle) h₁,
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle) h₂]
  · intro n p q hp hq ihp ihq hle hc
    have hw' := hw.weaken (zero_le (a := n))
    rw [fvSubst_or hp.isUFormula hq.isUFormula,
      shift_or (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula] at hc
    obtain ⟨h₁, h₂⟩ : shift L (fvSubst L w p) = fvSubst L w p ∧
        shift L (fvSubst L w q) = fvSubst L w q := by simpa using hc
    rw [fvSubst_or hp.isUFormula hq.isUFormula, fvSubst_or hp.isUFormula hq.isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle) h₁,
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle) h₂]
  · intro n p hp ih hle hc
    have hw' := hw.weaken (zero_le (a := n + 1))
    rw [fvSubst_all hp.isUFormula, shift_all (hp.fvSubst hw').isUFormula] at hc
    rw [fvSubst_all hp.isUFormula, fvSubst_all hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle) (by simpa using hc)]
  · intro n p hp ih hle hc
    have hw' := hw.weaken (zero_le (a := n + 1))
    rw [fvSubst_exs hp.isUFormula, shift_exs (hp.fvSubst hw').isUFormula] at hc
    rw [fvSubst_exs hp.isUFormula, fvSubst_exs hp.isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle) (by simpa using hc)]

lemma exists_vec_termFvSubst_fvar_succ (w u : V) :
    ∃ v, len v = u ∧ ∀ x < u, v.[x] = termFvSubst L w ^&(x + 1) := by
  obtain ⟨v, hvl, hv⟩ := sigmaOne_skolem_vec
    (R := fun x y : V ↦ (x + 1 < len w ∧ y = w.[x + 1]) ∨ (len w ≤ x + 1 ∧ y = ^&(x + 1)))
    (by definability) (l := u) (by
      intro x _
      rcases lt_or_ge (x + 1) (len w) with h | h
      · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨h, rfl⟩⟩)
  use v, hvl
  intro x hx
  rcases hv x hx with ⟨h, e⟩ | ⟨h, e⟩
  · simp [termFvSubst_fvar, h, e]
  · simp [termFvSubst_fvar, not_lt.mpr h, e]

lemma IsSemitermVec.termFvSubst_fvar_succ (hw : IsSemitermVec L (len w) 0 w) {v u : V}
    (hvl : len v = u) (hv : ∀ x < u, v.[x] = termFvSubst L w ^&(x + 1)) :
    IsSemitermVec L (len v) 0 v := by
  apply IsSemitermVec.iff.mpr ⟨rfl, ?_⟩
  intro x hx
  rw [hv x (by rwa [← hvl]), termFvSubst_fvar]
  split_ifs with h
  · exact hw.nth h
  · simp

/-- Substituting `t ∷ w` after the shift of free variables is substituting `w`, on a formula whose
substitution by `w` has no free variables. -/
lemma fvSubst_adjoin_shift (hw : IsSemitermVec L (len w) 0 w) (hr : IsSemiformula L n r)
    (hs : L.IsSemisentence n (fvSubst L w r)) : fvSubst L (t ∷ w) (shift L r) = fvSubst L w r := by
  obtain ⟨v, hvl, hv⟩ := exists_vec_termFvSubst_fvar_succ (L := L) (t ∷ w) r
  rw [fvSubst_shift (u := r) (v := v) (fun x hx ↦ ⟨by rwa [hvl], hv x hx⟩) hr le_rfl]
  apply fvSubst_eq_of_shift_eq hw ?_ hr le_rfl hs.shift_eq
  intro x hx hc
  rw [termFvSubst_fvar w] at hc ⊢
  split_ifs at hc ⊢ with h
  · have hxv : x < len v := by rwa [hvl]
    simp [termFvSubst_fvar, hxv, hv x hx, h]
  · simp at hc

/-- Substituting the tail of `w` is substituting `w` after the shift of free variables, on a
formula whose substitution in this way has no free variables. -/
lemma fvSubst_sndIdx (hw : IsSemitermVec L (len w) 0 w) (hr : IsSemiformula L n r)
    (hs : L.IsSemisentence n (fvSubst L w (shift L r))) :
    fvSubst L (sndIdx w) r = fvSubst L w (shift L r) := by
  obtain ⟨v, hvl, hv⟩ := exists_vec_termFvSubst_fvar_succ (L := L) w r
  rw [fvSubst_shift (u := r) (v := v) (fun x hx ↦ ⟨by rwa [hvl], hv x hx⟩) hr le_rfl] at hs ⊢
  apply fvSubst_eq_of_shift_eq (hw.termFvSubst_fvar_succ hvl hv) ?_ hr le_rfl hs.shift_eq
  intro x hx hc
  have hxv : x < len v := by rwa [hvl]
  simp only [termFvSubst_fvar v, hxv, ite_true, hv x hx, termFvSubst_fvar w] at hc ⊢
  split_ifs at hc ⊢ with h
  · rcases nil_or_adjoin w with rfl | ⟨y, w', rfl⟩
    · simp at h
    · have h' : x < len w' := by simpa using h
      simp [termFvSubst_fvar, h']
  · simp at hc

/-- Substituting closed terms `w` in a term coded by a number at most `len w` gives a closed
term. -/
lemma termShift_termFvSubst_of_le (hw : IsUTermVec L (len w) w)
    (hc : ∀ i < len w, termShift L w.[i] = w.[i]) (ht : IsSemiterm L n t) (htw : t ≤ len w) :
    termShift L (termFvSubst L w t) = termFvSubst L w t := by
  revert htw
  apply IsSemiterm.induction 𝚷
    (P := fun t ↦ t ≤ len w → termShift L (termFvSubst L w t) = termFvSubst L w t) ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z _ _
    simp
  · intro x hx
    have hxw : x < len w := lt_of_lt_of_le (by simp) hx
    simp [termFvSubst_fvar, hxw, hc x hxw]
  · intro k f ts hf hts ih hle
    have hts' := hw.termFvSubstVec hts.isUTerm
    rw [termFvSubst_func hf hts.isUTerm, termShift_func hf hts']
    apply congrArg _ (nth_ext' k (by simp [hts']) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact ih i hi (le_of_lt <| lt_of_lt_of_le (nth_lt_qqFunc_of_lt (by rw [hts.lh]; exact hi)) hle)

/-- Substituting closed terms `w` in a semiformula coded by a number at most `len w` gives a
semisentence. -/
lemma isSemisentence_fvSubst_of_le (hw : IsSemitermVec L (len w) 0 w)
    (hc : ∀ i < len w, termShift L w.[i] = w.[i]) {p : V} (hp : IsSemiformula L n p)
    (hpw : p ≤ len w) : L.IsSemisentence n (fvSubst L w p) := by
  apply Language.IsSemisentence.of_shift_eq (hp.fvSubst (hw.weaken (zero_le (a := n))))
  revert hpw
  apply IsSemiformula.pi1_structural_induction
    (P := fun _ p ↦ p ≤ len w → shift L (fvSubst L w p) = fvSubst L w p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R ts hR hts hle
    have hts' := hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_rel hR hts.isUTerm, shift_rel hR hts']
    apply congrArg _ (nth_ext' k (by simp [hts']) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact termShift_termFvSubst_of_le hw.isUTerm hc (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  · intro n k R ts hR hts hle
    have hts' := hw.isUTerm.termFvSubstVec hts.isUTerm
    rw [fvSubst_nrel hR hts.isUTerm, shift_nrel hR hts']
    apply congrArg _ (nth_ext' k (by simp [hts']) (by simp [hts.isUTerm]) ?_)
    intro i hi
    rw [nth_termShiftVec hts' hi, nth_termFvSubstVec hts.isUTerm hi]
    exact termShift_termFvSubst_of_le hw.isUTerm hc (hts.nth hi)
      (le_of_lt <| lt_of_lt_of_le (nth_lt_qqNRel_of_lt (by rw [hts.lh]; exact hi)) hle)
  · intro n _
    simp
  · intro n _
    simp
  · intro n p q hp hq ihp ihq hle
    have hw' := hw.weaken (zero_le (a := n))
    rw [fvSubst_and hp.isUFormula hq.isUFormula,
      shift_and (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p q hp hq ihp ihq hle
    have hw' := hw.weaken (zero_le (a := n))
    rw [fvSubst_or hp.isUFormula hq.isUFormula,
      shift_or (hp.fvSubst hw').isUFormula (hq.fvSubst hw').isUFormula,
      ihp (le_of_lt <| lt_of_lt_of_le (by simp) hle),
      ihq (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    have hw' := hw.weaken (zero_le (a := n + 1))
    rw [fvSubst_all hp.isUFormula, shift_all (hp.fvSubst hw').isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]
  · intro n p hp ih hle
    have hw' := hw.weaken (zero_le (a := n + 1))
    rw [fvSubst_exs hp.isUFormula, shift_exs (hp.fvSubst hw').isUFormula,
      ih (le_of_lt <| lt_of_lt_of_le (by simp) hle)]

end congr

/-- A coded closed term is fixed by every free-variable substitution. -/
lemma _root_.FFL.FirstOrder.Language.IsClosedSemiterm.termFvSubst_eq_self {w n t : V}
    (ht : L.IsClosedSemiterm n t) : termFvSubst L w t = t := by
  have h := ht.termShift_eq
  have hs := ht.isSemiterm
  clear ht
  revert h
  induction hs using IsSemiterm.induction' 𝚷 with
  | definable => definability
  | bvar z _ => intro _; simp
  | fvar x =>
    intro h
    simp at h
  | func k f ts hf hts ih =>
    intro h
    rw [termShift_func hf hts.isUTerm] at h
    have h' := (qqFunc_inj.mp h).2.2
    rw [termFvSubst_func hf hts.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hts.isUTerm]) hts.lh
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi]
    apply ih i hi
    simpa [nth_termShiftVec hts.isUTerm hi] using congrArg (·.[i]) h'

/-- A coded sentence is fixed by every free-variable substitution. -/
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.fvSubst_eq_self {w n p : V}
    (hp : L.IsSemisentence n p) : fvSubst L w p = p := by
  have h := hp.shift_eq
  have hs := hp.isSemiformula
  clear hp
  revert h
  induction hs using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel n k R ts hR hts =>
    intro h
    rw [shift_rel hR hts.isUTerm] at h
    have h' := (qqRel_inj _ _ _ _ _ _).mp h |>.2.2
    rw [fvSubst_rel hR hts.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hts.isUTerm]) hts.lh
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi]
    apply Language.IsClosedSemiterm.termFvSubst_eq_self
    apply Language.IsClosedSemiterm.of_termShift_eq (hts.nth hi)
    simpa [nth_termShiftVec hts.isUTerm hi] using congrArg (·.[i]) h'
  | nrel n k R ts hR hts =>
    intro h
    rw [shift_nrel hR hts.isUTerm] at h
    have h' := (qqNRel_inj _ _ _ _ _ _).mp h |>.2.2
    rw [fvSubst_nrel hR hts.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hts.isUTerm]) hts.lh
    intro i hi
    rw [nth_termFvSubstVec hts.isUTerm hi]
    apply Language.IsClosedSemiterm.termFvSubst_eq_self
    apply Language.IsClosedSemiterm.of_termShift_eq (hts.nth hi)
    simpa [nth_termShiftVec hts.isUTerm hi] using congrArg (·.[i]) h'
  | verum n => intro _; simp
  | falsum n => intro _; simp
  | and n p q hp hq ihp ihq =>
    intro h
    rw [shift_and hp.isUFormula hq.isUFormula] at h
    obtain ⟨h₁, h₂⟩ : shift L p = p ∧ shift L q = q := by simpa using h
    rw [fvSubst_and hp.isUFormula hq.isUFormula, ihp h₁, ihq h₂]
  | or n p q hp hq ihp ihq =>
    intro h
    rw [shift_or hp.isUFormula hq.isUFormula] at h
    obtain ⟨h₁, h₂⟩ : shift L p = p ∧ shift L q = q := by simpa using h
    rw [fvSubst_or hp.isUFormula hq.isUFormula, ihp h₁, ihq h₂]
  | all n p hp ih =>
    intro h
    rw [shift_all hp.isUFormula] at h
    rw [fvSubst_all hp.isUFormula, ih (by simpa using h)]
  | exs n p hp ih =>
    intro h
    rw [shift_exs hp.isUFormula] at h
    rw [fvSubst_exs hp.isUFormula, ih (by simpa using h)]

variable (L) in
/-- A predicate on sequents is closed under the rules of the one-sided calculus other than the
cut rule and the shift rule. -/
structure SequentRules (D : V → Prop) : Prop where
  em {s : V} : IsFormulaSet L s → ∀ p, p ∈ s → neg L p ∈ s → D s
  verum {s : V} : IsFormulaSet L s → ^⊤ ∈ s → D s
  and_m {s p q : V} : p ^⋏ q ∈ s → D (insert p s) → D (insert q s) → D s
  or_m {s p q : V} : p ^⋎ q ∈ s → D (insert p (insert q s)) → D s
  all_m {s p : V} : ^∀ p ∈ s → D (insert (free L p) (setShift L s)) → D s
  ex_m {s p t : V} : ^∃ p ∈ s → IsTerm L t → D (insert (substs1 L t p) s) → D s
  wk {s s' : V} : IsFormulaSet L s → s' ⊆ s → D s' → D s

variable (T) in
lemma Derivable.sequentRules : SequentRules L (Derivable (V := V) T) :=
  ⟨Derivable.em, Derivable.verum, Derivable.and_m, Derivable.or_m, Derivable.all_m,
    Derivable.ex_m, Derivable.wk⟩

lemma RankedDerivable.sequentRules {r : V} : SequentRules L (RankedDerivable (V := V) T r) :=
  ⟨RankedDerivable.em, RankedDerivable.verum, RankedDerivable.and_m, RankedDerivable.or_m,
    RankedDerivable.all_m, RankedDerivable.ex_m, RankedDerivable.wk⟩

namespace SequentRules

variable {D : V → Prop} (R : SequentRules L D) {w s : V}

include R

lemma image_axL {p : V} (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s)
    (hp : p ∈ s) (hnp : neg L p ∈ s) : D (fvSubstImage (L := L) w s) :=
  R.em (formulaSet_fvSubstImage hw hsF) _ (fvSubst_mem_fvSubstImage hp)
    (by rw [← fvSubst_neg hw (hsF p hp)]; exact fvSubst_mem_fvSubstImage hnp)

lemma image_verum (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hv : ^⊤ ∈ s) :
    D (fvSubstImage (L := L) w s) :=
  R.verum (formulaSet_fvSubstImage hw hsF) (by simpa using fvSubst_mem_fvSubstImage (L := L) hv)

lemma image_and {p q : V} (hsF : IsFormulaSet L s) (hpq : p ^⋏ q ∈ s)
    (hp : D (fvSubstImage (L := L) w (insert p s)))
    (hq : D (fvSubstImage (L := L) w (insert q s))) : D (fvSubstImage (L := L) w s) := by
  have hpqF : IsFormula L p ∧ IsFormula L q := by simpa using hsF _ hpq
  rw [fvSubstImage_insert] at hp hq
  have h := fvSubst_mem_fvSubstImage (L := L) (w := w) hpq
  rw [fvSubst_and hpqF.1.isUFormula hpqF.2.isUFormula] at h
  exact R.and_m h hp hq

lemma image_or {p q : V} (hsF : IsFormulaSet L s) (hpq : p ^⋎ q ∈ s)
    (h : D (fvSubstImage (L := L) w (insert p (insert q s)))) : D (fvSubstImage (L := L) w s) := by
  have hpqF : IsFormula L p ∧ IsFormula L q := by simpa using hsF _ hpq
  rw [fvSubstImage_insert, fvSubstImage_insert] at h
  have h' := fvSubst_mem_fvSubstImage (L := L) (w := w) hpq
  rw [fvSubst_or hpqF.1.isUFormula hpqF.2.isUFormula] at h'
  exact R.or_m h' h

lemma image_all {p : V} (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s)
    (hp : ^∀ p ∈ s)
    (h : D (fvSubstImage (L := L) (^&0 ∷ termShiftVec L (len w) w)
      (insert (free L p) (setShift L s)))) : D (fvSubstImage (L := L) w s) := by
  have hpF : IsSemiformula L 1 p := by simpa using hsF _ hp
  rw [fvSubstImage_insert, ← free_fvSubst hw hpF, ← setShift_fvSubstImage hw hsF] at h
  have h' := fvSubst_mem_fvSubstImage (L := L) (w := w) hp
  rw [fvSubst_all hpF.isUFormula] at h'
  exact R.all_m h' h

lemma image_exs {p t : V} (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s)
    (hp : ^∃ p ∈ s) (ht : IsTerm L t) (h : D (fvSubstImage (L := L) w (insert (substs1 L t p) s))) :
    D (fvSubstImage (L := L) w s) := by
  have hpF : IsSemiformula L 1 p := by simpa using hsF _ hp
  rw [fvSubstImage_insert, fvSubst_substs1 hw ht hpF] at h
  have h' := fvSubst_mem_fvSubstImage (L := L) (w := w) hp
  rw [fvSubst_exs hpF.isUFormula] at h'
  exact R.ex_m h' (ht.termFvSubst hw) h

lemma image_wk {s' : V} (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s)
    (hsub : s' ⊆ s) (h : D (fvSubstImage (L := L) w s')) : D (fvSubstImage (L := L) w s) :=
  R.wk (formulaSet_fvSubstImage hw hsF) (fun x hx ↦ by
    obtain ⟨q, hq, rfl⟩ := mem_fvSubstImage_iff.mp hx
    exact fvSubst_mem_fvSubstImage (hsub hq)) h

end SequentRules

section Rewriting

variable {w s : V}

/-- The bound on the substitution vectors needed for the premises of a derivation code: the vector
itself, its shift with `&0` prepended, and the vector `x ↦ termFvSubst w ^&(x + 1)` of length
`d`. -/
private noncomputable def rewriteBound (d w : V) : V :=
  w + (^&0 ∷ termShiftVec L (len w) w) +
    termFvSubstVec L d w (termShiftVec L d (fvarVec d))

private instance : 𝚺ᴬ₁-Function₂ (rewriteBound (L := L) : V → V → V) := by
  unfold rewriteBound
  definability

private lemma le_rewriteBound_self (d w : V) : w ≤ rewriteBound (L := L) d w :=
  le_trans le_self_add le_self_add

variable (T) in
private def RewritesBelow (d w : V) : Prop :=
  ∀ d₀ < d, ∀ w' ≤ rewriteBound (L := L) d w, Derivation T d₀ → IsSemitermVec L (len w') 0 w' →
    RankedDerivable T (cutRank L d₀) (fvSubstImage (L := L) w' (fstIdx d₀))

/-- The rewritten premise of a node, of the cut rank of the node. -/
private lemma RewritesBelow.premise {d d₀ w' : V} (ih : RewritesBelow T d w) (hd₀ : d₀ < d)
    (hw' : w' ≤ rewriteBound (L := L) d w) (h : Derivation T d₀)
    (hw : IsSemitermVec L (len w') 0 w') (hr : cutRank L d₀ ≤ cutRank L d := by simp) :
    RankedDerivable T (cutRank L d) (fvSubstImage (L := L) w' (fstIdx d₀)) :=
  (ih d₀ hd₀ w' hw' h hw).of_le hr

private lemma rewrite_and {p q dp dq : V} (ih : RewritesBelow T (andIntro s p q dp dq) w)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hpq : p ^⋏ q ∈ s)
    (hdp : DerivationOf T dp (insert p s)) (hdq : DerivationOf T dq (insert q s)) :
    RankedDerivable T (cutRank L (andIntro s p q dp dq)) (fvSubstImage (L := L) w s) := by
  have hep := ih.premise (dp_lt_andIntro _ _ _ _ _) (le_rewriteBound_self _ w) hdp.2 hw
  have heq := ih.premise (dq_lt_andIntro _ _ _ _ _) (le_rewriteBound_self _ w) hdq.2 hw
  rw [hdp.1] at hep
  rw [hdq.1] at heq
  exact RankedDerivable.sequentRules.image_and hsF hpq hep heq

private lemma rewrite_or {p q d₀ : V} (ih : RewritesBelow T (orIntro s p q d₀) w)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hpq : p ^⋎ q ∈ s)
    (hd₀ : DerivationOf T d₀ (insert p (insert q s))) :
    RankedDerivable T (cutRank L (orIntro s p q d₀)) (fvSubstImage (L := L) w s) := by
  have he := ih.premise (d_lt_orIntro _ _ _ _) (le_rewriteBound_self _ w) hd₀.2 hw
  rw [hd₀.1] at he
  exact RankedDerivable.sequentRules.image_or hsF hpq he

private lemma rewrite_all {p d₀ : V} (ih : RewritesBelow T (allIntro s p d₀) w)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hp : ^∀ p ∈ s)
    (hd₀ : DerivationOf T d₀ (insert (free L p) (setShift L s))) :
    RankedDerivable T (cutRank L (allIntro s p d₀)) (fvSubstImage (L := L) w s) := by
  have he := ih.premise (s_lt_allIntro _ _ _) (le_trans le_add_self le_self_add) hd₀.2
    hw.fvar_cons_termShiftVec
  rw [hd₀.1] at he
  exact RankedDerivable.sequentRules.image_all hw hsF hp he

private lemma rewrite_exs {p t d₀ : V} (ih : RewritesBelow T (exsIntro s p t d₀) w)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hp : ^∃ p ∈ s) (ht : IsTerm L t)
    (hd₀ : DerivationOf T d₀ (insert (substs1 L t p) s)) :
    RankedDerivable T (cutRank L (exsIntro s p t d₀)) (fvSubstImage (L := L) w s) := by
  have he := ih.premise (d_lt_exsIntro _ _ _ _) (le_rewriteBound_self _ w) hd₀.2 hw
  rw [hd₀.1] at he
  exact RankedDerivable.sequentRules.image_exs hw hsF hp ht he

private lemma rewrite_wk {d₀ : V} (ih : RewritesBelow T (wkRule s d₀) w)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hsub : fstIdx d₀ ⊆ s)
    (hd₀ : Derivation T d₀) :
    RankedDerivable T (cutRank L (wkRule s d₀)) (fvSubstImage (L := L) w s) :=
  RankedDerivable.sequentRules.image_wk hw hsF hsub
    (ih.premise (d_lt_wkRule _ _) (le_rewriteBound_self _ w) hd₀ hw)

private lemma rewrite_shift {d₀ : V}
    (ih : RewritesBelow T (shiftRule (setShift L (fstIdx d₀)) d₀) w)
    (hw : IsSemitermVec L (len w) 0 w) (hd₀ : Derivation T d₀) :
    RankedDerivable T (cutRank L (shiftRule (setShift L (fstIdx d₀)) d₀))
      (fvSubstImage (L := L) w (setShift L (fstIdx d₀))) := by
  set d := shiftRule (setShift L (fstIdx d₀)) d₀
  have hfv : IsSemitermVec L d 0 (termShiftVec L d (fvarVec d)) :=
    (isSemitermVec_fvarVec d 0).termShiftVec
  have hvl : len (termFvSubstVec L d w (termShiftVec L d (fvarVec d))) = d :=
    len_termFvSubstVec hfv.isUTerm
  have hvc : IsSemitermVec L (len (termFvSubstVec L d w (termShiftVec L d (fvarVec d)))) 0
      (termFvSubstVec L d w (termShiftVec L d (fvarVec d))) := by
    rw [hvl]
    exact hw.termFvSubstVec hfv
  have he := ih.premise (d_lt_shiftRule _ _) le_add_self hd₀ hvc (by simp [d])
  rwa [← fvSubstImage_setShift ?_ hd₀.isFormulaSet (fstIdx_le_self d₀)] at he
  intro x hx
  have hxd : x < d := lt_trans hx (d_lt_shiftRule _ _)
  apply And.intro (by rwa [hvl])
  rw [nth_termFvSubstVec hfv.isUTerm hxd, nth_termShiftVec (isSemitermVec_fvarVec d 0).isUTerm hxd,
    nth_fvarVec d x hxd, termShift_fvar, termFvSubst_fvar]

private lemma rewrite_cut {p d₁ d₂ : V} (ih : RewritesBelow T (cutRule s p d₁ d₂) w)
    (hw : IsSemitermVec L (len w) 0 w) (h₁ : DerivationOf T d₁ (insert p s))
    (h₂ : DerivationOf T d₂ (insert (neg L p) s)) :
    RankedDerivable T (cutRank L (cutRule s p d₁ d₂)) (fvSubstImage (L := L) w s) := by
  have hpF : IsFormula L p := (IsFormulaSet.insert_iff.mp h₁.isFormulaSet).1
  have he₁ := ih.premise (d₁_lt_cutRule _ _ _ _) (le_rewriteBound_self _ w) h₁.2 hw
  have he₂ := ih.premise (d₂_lt_cutRule _ _ _ _) (le_rewriteBound_self _ w) h₂.2 hw
  rw [h₁.1, fvSubstImage_insert] at he₁
  rw [h₂.1, fvSubstImage_insert, fvSubst_neg hw hpF] at he₂
  exact .cut (by rw [formulaComplexity_fvSubst hw hpF]; simp) he₁ he₂

private lemma rewrite_axm {p : V} (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    (hw : IsSemitermVec L (len w) 0 w) (hsF : IsFormulaSet L s) (hp : p ∈ s)
    (hpT : p ∈ T.Δ₁Class) :
    RankedDerivable T (cutRank L (axm s p)) (fvSubstImage (L := L) w s) := by
  have h : fvSubst L w p = p :=
    (hT p hpT).fvSubst_eq_self
  exact ⟨axm _ p, by simp, Derivation.axm (formulaSet_fvSubstImage hw hsF)
    (h ▸ fvSubst_mem_fvSubstImage hp) hpT, by simp⟩

private lemma rewrite_aux (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p) :
    ∀ d w : V, Derivation T d → IsSemitermVec L (len w) 0 w →
      RankedDerivable T (cutRank L d) (fvSubstImage (L := L) w (fstIdx d)) := by
  intro d w
  induction d, w using bounded_all_sigma1_order_induction'' (V := V)
      (f := rewriteBound (L := L)) inferInstance with
  | definable => definability
  | ind d w ih =>
    intro hd hw
    have hsF := hd.isFormulaSet
    rcases hd.case.2 with (⟨s, p, rfl, hp, hnp⟩ | ⟨s, rfl, hv⟩ |
      ⟨s, p, q, dp, dq, rfl, hpq, hdp, hdq⟩ | ⟨s, p, q, d₀, rfl, hpq, hd₀⟩ |
      ⟨s, p, d₀, rfl, hp, hd₀⟩ | ⟨s, p, t, d₀, rfl, hp, ht, hd₀⟩ |
      ⟨s, d₀, rfl, hsub, hd₀⟩ | ⟨s, d₀, rfl, rfl, hd₀⟩ | ⟨s, p, d₁, d₂, rfl, h₁, h₂⟩ |
      ⟨s, p, rfl, hp, hpT⟩)
    · rw [fstIdx_axL] at hsF ⊢
      exact RankedDerivable.sequentRules.image_axL hw hsF hp hnp
    · rw [fstIdx_verumIntro] at hsF ⊢
      exact RankedDerivable.sequentRules.image_verum hw hsF hv
    · rw [fstIdx_andIntro] at hsF ⊢
      exact rewrite_and ih hw hsF hpq hdp hdq
    · rw [fstIdx_orIntro] at hsF ⊢
      exact rewrite_or ih hw hsF hpq hd₀
    · rw [fstIdx_allIntro] at hsF ⊢
      exact rewrite_all ih hw hsF hp hd₀
    · rw [fstIdx_exsIntro] at hsF ⊢
      exact rewrite_exs ih hw hsF hp ht hd₀
    · rw [fstIdx_wkRule] at hsF ⊢
      exact rewrite_wk ih hw hsF hsub hd₀
    · rw [fstIdx_shiftRule]
      exact rewrite_shift ih hw hd₀
    · rw [fstIdx_cutRule] at hsF ⊢
      exact rewrite_cut ih hw h₁ h₂
    · rw [fstIdx_axm] at hsF ⊢
      exact rewrite_axm hT hw hsF hp hpT

end Rewriting

/-- Derivability of cut rank at most `r` is closed under free-variable substitution by a vector of
terms without bound variables, provided the axioms of the theory are free of free variables.
- [HP98, Theorem I.4.9] -/
lemma RankedDerivable.rewrite (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {r w s : V} (hw : IsSemitermVec L (len w) 0 w) (h : RankedDerivable T r s) :
    RankedDerivable T r (fvSubstImage (L := L) w s) := by
  obtain ⟨d, rfl, hd⟩ := h
  exact (rewrite_aux hT d w hd.1 hw).of_le hd.2

/-- Internal derivability is closed under free-variable substitution by a vector of terms
without bound variables, provided the axioms of the theory are free of free variables.
- [HP98, Theorem I.4.9] -/
theorem Derivable.rewrite (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p) {w s : V}
    (hw : IsSemitermVec L (len w) 0 w) (h : Derivable T s) :
    Derivable T (fvSubstImage (L := L) w s) := by
  obtain ⟨d, rfl, hd⟩ := h
  exact (rewrite_aux hT d w hd hw).toDerivable


lemma freshVec_exists_aux (u : V) : ∀ j, ∀ m ≤ u, j + m = u →
    ∃ w : V, len w = j + 1 ∧ (∀ x < j, w.[x] = ^&(m + x + 1)) ∧ w.[j] = ^&0 := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro m _ _; exact ⟨?[^&0], by simp, by simp, by simp⟩
  case succ j ih =>
    intro m _ hjm
    have hjm' : j + (m + 1) = u := by
      rw [← hjm, add_assoc, add_comm (1 : V) m]
    have hm : m + 1 ≤ u := by rw [← hjm']; simp
    obtain ⟨w, hlen, hlt, hlast⟩ := ih (m + 1) hm hjm'
    use ^&(m + 1) ∷ w
    and_intros
    · simp [hlen]
    · intro x hx
      rcases zero_or_succ x with (rfl | ⟨x, rfl⟩)
      · simp
      · rw [nth_adjoin_succ, hlt x (by simpa using hx)]
        congr 2
        rw [add_assoc, add_comm (1 : V) x]
    · simp [hlast]

lemma freshVec_existsUnique (u : V) :
    ∃! w : V, len w = u + 1 ∧ (∀ x < u, w.[x] = ^&(x + 1)) ∧ w.[u] = ^&0 := by
  obtain ⟨w, hlen, hlt, hlast⟩ := freshVec_exists_aux u u 0 (by simp) (by simp)
  use w
  and_intros
  · exact hlen
  · simpa using hlt
  · exact hlast
  rintro v ⟨hlen', hlt', hlast'⟩
  apply nth_ext' (u + 1) hlen' hlen
  intro i hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with (h | rfl)
  · rw [hlt' i h]
    simpa using (hlt i h).symm
  · rw [hlast', hlast]

/-- `freshVec u` is the term vector of length `u + 1` whose entry at `x < u` is `^&(x + 1)` and
whose entry at `u` is `^&0`. -/
noncomputable def freshVec (u : V) : V := Classical.choose! (freshVec_existsUnique u)

@[simp]
lemma len_freshVec (u : V) : len (freshVec u : V) = u + 1 :=
  (Classical.choose!_spec (freshVec_existsUnique u)).1

lemma nth_freshVec_of_lt {u x : V} (h : x < u) : (freshVec u : V).[x] = ^&(x + 1) :=
  (Classical.choose!_spec (freshVec_existsUnique u)).2.1 x h

@[simp]
lemma nth_freshVec_self (u : V) : (freshVec u : V).[u] = ^&0 :=
  (Classical.choose!_spec (freshVec_existsUnique u)).2.2

lemma isSemitermVec_freshVec (u : V) :
    IsSemitermVec L (len (freshVec u : V)) 0 (freshVec u) :=
  IsSemitermVec.iff.mpr ⟨rfl, fun i hi ↦ by
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp (by simpa using hi)) with (h | rfl)
    · simp [nth_freshVec_of_lt h]
    · simp⟩

/-- `freshVecInverse u` is the term vector `^&u, ^&0, …, ^&(u - 1)`. -/
noncomputable def freshVecInverse (u : V) : V := ^&u ∷ fvarVec u

/-- `freshVecInverse u` is a vector of closed terms, and it and `freshVec u` undo each other on the
free variables below `u`. -/
lemma freshVecInverse_spec (u : V) :
    IsSemitermVec L (len (freshVecInverse u)) 0 (freshVecInverse u) ∧
    (∀ x < u, x < len (freshVec u : V) ∧
      termFvSubst L (freshVecInverse u) (freshVec u : V).[x] = ^&x) ∧
    (∀ x < u, x < len (freshVecInverse u) ∧
      termFvSubst L (freshVec u) (freshVecInverse u).[x] = ^&x) := by
  unfold freshVecInverse
  and_intros
  · simp [isSemitermVec_fvarVec]
  · intro x hx
    exact ⟨lt_trans hx (by simp), by simp [nth_freshVec_of_lt hx, hx, nth_fvarVec u x hx]⟩
  · intro x hx
    rcases zero_or_succ x with rfl | ⟨x, rfl⟩
    · simp
    · have hx' : x < u := lt_trans (by simp) hx
      have hx₁ : x < u + 1 := lt_trans hx' (by simp)
      exact ⟨by simp [hx'], by simp [nth_fvarVec u x hx', hx₁, nth_freshVec_of_lt hx']⟩

instance freshVecInverse.definable : 𝚺ᴬ₁-Function₁ (freshVecInverse : V → V) := by
  unfold freshVecInverse
  definability

/-- The internal `∀`-introduction rule with an arbitrary free variable as eigenvariable: `w`
carries the sequent to its shift and sends `^&u` to `^&0`. -/
lemma Derivable.all_of_free (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {w u p s : V}
    (hw : IsSemitermVec L (len w) 0 w) (hu : u < len w) (hwu : w.[u] = ^&0)
    (hws : fvSubstImage (L := L) w s = setShift L s)
    (hwp : fvSubst L w p = Bootstrapping.shift L p)
    (hp : IsSemiformula L 1 p) (h : Derivable T (insert (substs1 L ^&u p) s)) :
    Derivable T (insert (^∀ p) s) := by
  have h : Derivable T (fvSubstImage (L := L) w (insert (substs1 L ^&u p) s)) :=
    Derivable.rewrite hT hw h
  rw [fvSubstImage_insert, hws,
    fvSubst_substs1 hw (show IsSemiterm L 0 ^&u from by simp) hp,
    hwp, termFvSubst_fvar, ite_eq_left hu, hwu] at h
  exact Derivable.all hp h

/-- The internal `∃`-elimination rule with an arbitrary free variable as eigenvariable: `w`
carries the sequent to its shift and sends `^&u` to `^&0`.
- [HP98, Theorem I.4.9] -/
lemma Derivable.neg_exs_of_free (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {w u p s : V}
    (hw : IsSemitermVec L (len w) 0 w) (hu : u < len w) (hwu : w.[u] = ^&0)
    (hws : fvSubstImage (L := L) w s = setShift L s)
    (hwp : fvSubst L w p = Bootstrapping.shift L p)
    (hp : IsSemiformula L 1 p) (h : Derivable T (insert (neg L (substs1 L ^&u p)) s)) :
    Derivable T (insert (neg L (^∃ p)) s) := by
  have e : substs1 L ^&u (neg L p) = neg L (substs1 L ^&u p) :=
    substs_neg hp (show IsSemitermVec L 1 0 ?[^&u] from by simp)
  rw [neg_ex hp.isUFormula]
  apply Derivable.all_of_free hT hw hu hwu hws _ hp.neg
  · rwa [e]
  · rw [fvSubst_neg (hw.weaken (by simp)) hp, hwp, shift_neg hp]

/-- The internal `∀`-introduction rule with the free variable `^&u` as eigenvariable, where `u`
bounds the codes of the sequent and of the quantified formula. -/
lemma Derivable.all_of_fresh (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {u p s : V} (hsu : s ≤ u) (hpu : p ≤ u) (hp : IsSemiformula L 1 p)
    (h : Derivable T (insert (substs1 L ^&u p) s)) : Derivable T (insert (^∀ p) s) :=
  Derivable.all_of_free hT (isSemitermVec_freshVec u) (by simp) (by simp)
    (fvSubstImage_eq_setShift (by simp) (fun _ hx ↦ nth_freshVec_of_lt hx)
      (IsFormulaSet.insert_iff.mp h.isFormulaSet).2 hsu)
    (fvSubst_eq_shift (by simp) (fun _ hx ↦ nth_freshVec_of_lt hx) hp hpu) hp h

/-- The internal `∃`-elimination rule with the free variable `^&u` as eigenvariable, where `u`
bounds the codes of the sequent and of the quantified formula.
- [HP98, Theorem I.4.9] -/
lemma Derivable.neg_exs_of_fresh (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {u p s : V} (hsu : s ≤ u) (hpu : p ≤ u)
    (hp : IsSemiformula L 1 p) (h : Derivable T (insert (neg L (substs1 L ^&u p)) s)) :
    Derivable T (insert (neg L (^∃ p)) s) :=
  Derivable.neg_exs_of_free hT (isSemitermVec_freshVec u) (by simp) (by simp)
    (fvSubstImage_eq_setShift (by simp) (fun _ hx ↦ nth_freshVec_of_lt hx)
      (IsFormulaSet.insert_iff.mp h.isFormulaSet).2 hsu)
    (fvSubst_eq_shift (by simp) (fun _ hx ↦ nth_freshVec_of_lt hx) hp hpu) hp h

/-! ## Conjunctions of existential hypotheses -/

/-- If `T` proves `⋀ᵢ ψᵢ(uᵢ) 🡒 Y` for every assignment `u` of free variables, and each `∃¹ ψᵢ` is
derivable under `s`, then `Y` is derivable under `s`.
- [HP98, Theorem I.4.9] -/
lemma Derivable.conj_exs_elim
    (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p) {k : ℕ}
    (ψ : Fin k → Semiformula V L 1) (Y : Formula V L) {s : V} (hs : IsFormulaSet L s)
    (hY : ∀ u : Fin k → V, T.internalize V ⊢
      Matrix.conj (fun i ↦ (ψ i).subst ![Semiterm.fvar (u i)]) 🡒 Y)
    (h : ∀ i, Derivable T (insert (∃¹ ψ i).val s)) :
    Derivable T (insert Y.val s) := by
  induction k generalizing Y with
  | zero =>
    have h₁ : T.internalize V ⊢ ⊤ 🡒 Y := hY fun i ↦ i.elim0
    exact Derivable.of_tprovable hs (by cl_prover [h₁])
  | succ k ih =>
    obtain ⟨u₀, hsu, hpu⟩ : ∃ u₀ : V, insert Y.val s ≤ u₀ ∧ (ψ 0).val ≤ u₀ :=
      ⟨(ψ 0).val + insert Y.val s, le_add_self, le_self_add⟩
    have e : ∀ f : Fin (k + 1) → Formula V L,
        Matrix.conj f = f 0 ⋏ Matrix.conj (fun i ↦ f i.succ) := fun _ ↦ rfl
    have hY' : ∀ u : Fin k → V, T.internalize V ⊢
        Matrix.conj (fun i ↦ (ψ i.succ).subst ![Semiterm.fvar (u i)]) 🡒
          (ψ 0).subst ![Semiterm.fvar u₀] 🡒 Y := by
      intro u
      have h₀ := hY (Fin.cons u₀ u)
      rw [e] at h₀
      simp only [Fin.cons_zero, Fin.cons_succ] at h₀
      cl_prover [h₀]
    have h₁ : Derivable T (insert (((ψ 0).subst ![Semiterm.fvar u₀]) 🡒 Y).val s) :=
      ih (fun i ↦ ψ i.succ) _ hY' (fun i ↦ h i.succ)
    have h₂ : Derivable T (insert (neg L (substs1 L ^&u₀ (ψ 0).val)) (insert Y.val s)) := by
      have h₂' := Derivable.insert_neg_of_imp h₁
      rwa [Semiformula.val_neg, Semiformula.val_subst_fvar] at h₂'
    have h₃ : Derivable T (insert (neg L (^∃ (ψ 0).val)) (insert Y.val s)) :=
      Derivable.neg_exs_of_fresh hT hsu hpu (by simp) h₂
    have hF : IsFormulaSet L (insert (∃¹ ψ 0).val (insert Y.val s)) := by
      simp [hs]
    have h₄ : Derivable T (insert (∃¹ ψ 0).val (insert Y.val s)) :=
      Derivable.wk hF (by intro x; grind [mem_bitInsert_iff]) (h 0)
    exact Derivable.cut (∃¹ ψ 0).val h₄ h₃

/-! ## Negated instances over a bounded index set -/

lemma fvSubst_freshVec_neg_substs1_qqFvar {d i j : V} (hd : L.IsSemisentence 1 d) (hij : i < j) :
    fvSubst L (freshVec j) (neg L (substs1 L (^&i) d)) = neg L (substs1 L (^&(i + 1)) d) := by
  have hw : IsSemitermVec L (len (freshVec j : V)) 0 (freshVec j) := isSemitermVec_freshVec j
  have ht : IsSemiterm L 0 (^&i) := by simp
  have hil : i < len (freshVec j : V) := by
    rw [len_freshVec]
    exact lt_trans hij (by simp)
  rw [fvSubst_neg hw (IsSemiformula.substs1 ht hd.isSemiformula),
    fvSubst_substs1 hw ht hd.isSemiformula, termFvSubst_fvar, ite_eq_left hil,
    nth_freshVec_of_lt hij, hd.fvSubst_eq_self]

variable (L) in
/-- `negDomSet L d m` is the coded set of the negations of the instances `substs1 L (^&i) d`
for `i < m`. -/
noncomputable def negDomSet (d m : V) : V := by
  letI : 𝚺ᴬ₁-Function₁ (fun i : V ↦ neg L (substs1 L (^&i) d)) := by definability
  exact hfsImage (fun i : V ↦ neg L (substs1 L (^&i) d)) (under m)

@[simp]
lemma mem_negDomSet_iff {d m x : V} :
    x ∈ negDomSet L d m ↔ ∃ i < m, x = neg L (substs1 L (^&i) d) := by
  let _ : 𝚺ᴬ₁-Function₁ (fun i : V ↦ neg L (substs1 L (^&i) d)) := by definability
  change x ∈ hfsImage (fun i : V ↦ neg L (substs1 L (^&i) d)) (under m) ↔ _
  rw [mem_hfsImage_iff]
  simp only [mem_under_iff]

variable (L) in
/-- The `𝚺ᴬ₁` graph of `negDomSet`; argument order `(t, d, m)`, `t = negDomSet d m`. -/
noncomputable def negDomSetGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y d m. (∀ z ∈' y, ∃ i < m, ∃ fi, !qqFvarDef fi i ∧ ∃ s, !(substs1Graph L) s fi d ∧
      !(negGraph L) z s) ∧
    (∀ i < m, ∃ fi, !qqFvarDef fi i ∧ ∃ s, !(substs1Graph L) s fi d ∧ ∃ z, !(negGraph L) z s ∧
      z ∈ y)”

private lemma negDomSet_graph (t d m : V) :
    t = negDomSet L d m ↔ (∀ z ∈ t, ∃ i < m, z = neg L (substs1 L (^&i) d)) ∧
      (∀ i < m, neg L (substs1 L (^&i) d) ∈ t) := by
  constructor
  · rintro rfl
    simp only [mem_negDomSet_iff, forall_exists_index, and_imp]
    exact ⟨by grind, fun i hi ↦ ⟨i, hi, rfl⟩⟩
  · rintro ⟨h₁, h₂⟩
    apply mem_ext
    intro z
    grind [mem_negDomSet_iff]

instance negDomSet.defined : 𝚺ᴬ₁-Function₂[V] negDomSet L via negDomSetGraph L :=
  .mk fun v ↦ by simp [negDomSetGraph, negDomSet_graph]

instance negDomSet.definable : 𝚺ᴬ₁-Function₂[V] negDomSet L :=
  negDomSet.defined.to_definable

instance negDomSet.definable' {Γ : SigmaPiDelta} {m : ℕ} : Γᴬ_[m + 1]-Function₂[V] negDomSet L :=
  negDomSet.definable.of_sigmaOne

@[simp]
lemma negDomSet_zero (d : V) : negDomSet L d 0 = ∅ := by
  apply mem_ext
  intro x
  simp

lemma negDomSet_succ (d m : V) :
    negDomSet L d (m + 1) = insert (neg L (substs1 L (^&m) d)) (negDomSet L d m) := by
  apply mem_ext
  intro x
  grind [mem_negDomSet_iff, mem_bitInsert_iff, lt_succ_iff_le, le_iff_lt_or_eq]

lemma negDomSet_mono {d m m' : V} (h : m ≤ m') : negDomSet L d m ⊆ negDomSet L d m' := by
  intro x
  grind [mem_negDomSet_iff]

lemma IsFormulaSet.negDomSet {d : V} (hd : IsSemiformula L 1 d) (m : V) :
    IsFormulaSet L (negDomSet L d m) := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_negDomSet_iff.mp hp
  exact (IsSemiformula.substs1 (n := 0) (by simp) hd).neg

lemma negDomSet_succ_eq_insert_setShift {d : V} (hd : L.IsSemisentence 1 d) (m : V) :
    negDomSet L d (m + 1) = insert (neg L (substs1 L (^&0) d)) (setShift L (negDomSet L d m)) := by
  apply mem_ext
  intro x
  have := fun j : V ↦ shift_neg_substs1_qqFvar (j := j) hd
  simp only [mem_negDomSet_iff, mem_bitInsert_iff, mem_setShift_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases zero_or_succ i with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, ⟨j, by simpa using hi, rfl⟩, (this j).symm⟩
  · rintro (rfl | ⟨y, ⟨j, hj, rfl⟩, rfl⟩)
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨j + 1, by simpa using hj, this j⟩

lemma fvSubstImage_freshVec_negDomSet {d : V} (hd : L.IsSemisentence 1 d) (j : V) :
    fvSubstImage (L := L) (freshVec j) (negDomSet L d j) = setShift L (negDomSet L d j) := by
  apply mem_ext
  intro x
  have := fun i : V ↦ shift_neg_substs1_qqFvar (j := i) hd
  simp only [mem_fvSubstImage_iff, mem_negDomSet_iff, mem_setShift_iff]
  constructor <;> rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩ <;>
    exact ⟨_, ⟨i, hi, rfl⟩, by rw [fvSubst_freshVec_neg_substs1_qqFvar hd hi, this]⟩

lemma fvSubst_freshVec_shift {n q u j : V} (hq : IsSemiformula L n q) (hqu : q ≤ u)
    (huj : u < j) :
    fvSubst L (freshVec j) (shift L q) = shift L (shift L q) := by
  have hfu : IsSemitermVec L (len (freshVec u : V)) 0 (freshVec u) := isSemitermVec_freshVec u
  have hfu' : IsSemitermVec L (u + 1) 0 (freshVec u) := by simpa using hfu
  let v : V := termShiftVec L (u + 1) (freshVec u)
  have hvlen : len v = u + 1 := by simp [v, hfu'.isUTerm]
  have hvx : ∀ x < u, v.[x] = ^&(x + 1 + 1) := by
    intro x hx
    simp [v, nth_termShiftVec hfu'.isUTerm (lt_trans hx (by simp)), nth_freshVec_of_lt hx]
  have h1 : fvSubst L (freshVec j) (shift L q) = fvSubst L v q := by
    apply fvSubst_shift (u := u) _ hq hqu
    intro x hx
    have hx1 : x + 1 < j := lt_of_le_of_lt (succ_le_iff_lt.mpr hx) huj
    have hxl1 : x + 1 < len (freshVec j : V) := by rw [len_freshVec]; exact lt_trans hx1 (by simp)
    apply And.intro (by rw [hvlen]; exact lt_trans hx (by simp))
    rw [hvx x hx, termFvSubst_fvar, ite_eq_left hxl1, nth_freshVec_of_lt hx1]
  have h2 : shift L q = fvSubst L (freshVec u) q :=
    (fvSubst_eq_shift (by simp) (fun _ hx ↦ nth_freshVec_of_lt hx) hq hqu).symm
  rw [h1, h2, shift_fvSubst (hfu.weaken (by simp)) hq]
  symm
  apply fvSubst_shift (u := u) _ hq hqu
  intro x hx
  have hxl : x < len (freshVec u : V) := by rw [len_freshVec]; exact lt_trans hx (by simp)
  have hxl' : x + 1 < len (^&0 ∷ termShiftVec L (len (freshVec u : V)) (freshVec u) : V) := by
    rw [len_adjoin, len_termShiftVec hfu.isUTerm]; simpa using hxl
  apply And.intro (by rw [hvlen]; exact lt_trans hx (by simp))
  rw [hvx x hx, termFvSubst_fvar, ite_eq_left hxl',
    nth_adjoin_succ, nth_termShiftVec hfu.isUTerm hxl, nth_freshVec_of_lt hx, termShift_fvar]

lemma fvSubst_freshVec_free {p u j : V} (hp : IsSemiformula L 1 p) (hpu : p ≤ u) (huj : u < j) :
    fvSubst L (freshVec j) (free L p) = shift L (free L p) := by
  have hj : (0 : V) < j := lt_of_le_of_lt zero_le huj
  rw [free, substs1, fvSubst_subst (n := 1) (m := 0) (isSemitermVec_freshVec j) (by simp) hp.shift,
    fvSubst_freshVec_shift hp hpu huj, shift_substs (m := 0) hp.shift (by simp)]
  congr 1
  apply nth_ext' 1 (by simp) (by simp)
  intro i hi
  rcases (show i = 0 by simpa using hi)
  simpa [termFvSubst_fvar, hj] using nth_freshVec_of_lt hj

/-- If `Δ` has a fresh eigenvariable at every `j` in `[m, m')`, then the derivability of `Δ`
together with the negated instances `negDomSet L d m'` yields that together with
`negDomSet L d m`, provided `d` is provable as an existential formula. -/
lemma Derivable.elim_negDomSet (hT : ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p)
    {d : V} (hd : L.IsSemisentence 1 d) (hne : Provable T (^∃ d)) {Δ m m' : V}
    (hΔ : IsFormulaSet L Δ) (hm : m ≤ m')
    (hfresh : ∀ j, m ≤ j → j < m' →
      fvSubstImage (L := L) (freshVec j) Δ = Bootstrapping.setShift L Δ)
    (h : Derivable T (Δ ∪ negDomSet L d m')) : Derivable T (Δ ∪ negDomSet L d m) := by
  have key : ∀ i, ∀ j, j ≤ m' → m ≤ j → j + i = m' → Derivable T (Δ ∪ negDomSet L d j) := by
    intro i
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero =>
      intro j _ _ hj
      rw [add_zero] at hj
      rw [hj]
      exact h
    case succ i ih =>
      intro j hjm' hmj hj
      have h₁ : j < m' := by rw [← hj]; simp
      have h₂ : j + 1 ≤ m' := by rw [← hj]; simp
      have h₃ : j + 1 + i = m' := by rw [← hj, add_assoc, add_comm 1 i]
      have h₄ : Derivable T (Δ ∪ negDomSet L d (j + 1)) :=
        ih (j + 1) h₂ (le_trans hmj (by simp)) h₃
      rw [negDomSet_succ] at h₄
      have h₅ : Derivable T (insert (neg L (substs1 L (^&j) d)) (Δ ∪ negDomSet L d j)) :=
        Derivable.ofSetEq (fun x ↦ by grind [mem_cup_iff, mem_bitInsert_iff]) h₄
      have h₆ : fvSubstImage (L := L) (freshVec j) (Δ ∪ negDomSet L d j) =
          setShift L (Δ ∪ negDomSet L d j) := by
        rw [fvSubstImage_union, hfresh j hmj h₁, fvSubstImage_freshVec_negDomSet hd,
          mem_setShift_union]
      have h₇ : fvSubst L (freshVec j) d = Bootstrapping.shift L d := by
        rw [hd.shift_eq]
        exact hd.fvSubst_eq_self
      have h₈ : Derivable T (insert (neg L (^∃ d)) (Δ ∪ negDomSet L d j)) :=
        Derivable.neg_exs_of_free hT (isSemitermVec_freshVec j) (by simp) (by simp) h₆ h₇
          hd.isSemiformula h₅
      have h₉ : IsFormulaSet L (insert (^∃ d) (Δ ∪ negDomSet L d j)) :=
        IsFormulaSet.insert_iff.mpr ⟨(IsFormulaSet.insert_iff.mp hne.toDerivable.isFormulaSet).1,
          IsFormulaSet.union.mpr ⟨hΔ, IsFormulaSet.negDomSet hd.isSemiformula j⟩⟩
      have h₁₀ : Derivable T (insert (^∃ d) (Δ ∪ negDomSet L d j)) :=
        Derivable.wk h₉ (by intro x hx; simp_all) hne.toDerivable
      exact Derivable.cut (^∃ d) h₁₀ h₈
  exact key (m' - m) m hm (le_refl m) (add_tsub_cancel_of_le hm)

end FFL.FirstOrder.Arithmetic.Bootstrapping
