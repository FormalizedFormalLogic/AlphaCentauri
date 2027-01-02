module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Assignment
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Depth

/-!
# Evaluation of coded terms and decomposition of coded intuitionistic formulas

An assignment is the code `⟪b, f⟫` of a vector `b` for the bound variables and a vector `f` for the
free variables. Variables beyond the end of the vectors have the value `0`.

A formula is built by `⋏` and `⋎` from blocks: atomic formulas, `⊥`, implications and quantified
formulas.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open Arithmetic (qqEQ qqLT isRel_iff_LOR)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {b c d e f k m n p q s t u v w x y : V} {Γ : Polarity} {i : ℕ}

/-! ## Assignments -/

/-- The assignment `e` with `x` added for the variable bound by the outermost quantifier. -/
noncomputable def consBound (x e : V) : V := ⟪x ∷ π₁ e, π₂ e⟫

/-- The assignment `e` with `x` added for the first free variable, the other free variables being
shifted. -/
noncomputable def consFree (x e : V) : V := ⟪π₁ e, x ∷ π₂ e⟫

section

@[simp, grind =]
lemma pi₁_consBound (x e : V) : π₁ (consBound x e) = x ∷ π₁ e := by simp [consBound]

@[simp, grind =] lemma pi₂_consBound (x e : V) : π₂ (consBound x e) = π₂ e := by simp [consBound]

@[simp, grind =] lemma pi₁_consFree (x e : V) : π₁ (consFree x e) = π₁ e := by simp [consFree]

@[simp, grind =] lemma pi₂_consFree (x e : V) : π₂ (consFree x e) = x ∷ π₂ e := by simp [consFree]

def _root_.FFL.FirstOrder.Arithmetic.consBoundDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y x e. ∃ b, !pi₁Def b e ∧ ∃ f, !pi₂Def f e ∧ ∃ b', !adjoinDef b' x b ∧ !pairDef y b' f”

instance consBound.defined : 𝚺ᴬ₁-Function₂ (consBound : V → V → V) via consBoundDef :=
  .mk fun v ↦ by simp [consBoundDef, consBound]

instance consBound.definable : 𝚺ᴬ₁-Function₂ (consBound : V → V → V) :=
  consBound.defined.to_definable

def _root_.FFL.FirstOrder.Arithmetic.consFreeDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y x e. ∃ b, !pi₁Def b e ∧ ∃ f, !pi₂Def f e ∧ ∃ f', !adjoinDef f' x f ∧ !pairDef y b f'”

instance consFree.defined : 𝚺ᴬ₁-Function₂ (consFree : V → V → V) via consFreeDef :=
  .mk fun v ↦ by simp [consFreeDef, consFree]

instance consFree.definable : 𝚺ᴬ₁-Function₂ (consFree : V → V → V) :=
  consFree.defined.to_definable

end

/-! ## Evaluation of terms -/

/-- The value of the coded term `t` under the assignment `e`. -/
noncomputable def evalTerm (e t : V) : V := termVal (π₁ e) (termFvAssign (π₂ e) t)

noncomputable def _root_.FFL.FirstOrder.Arithmetic.evalTermDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y e t. ∃ b, !pi₁Def b e ∧ ∃ f, !pi₂Def f e ∧ ∃ t', !termFvAssignGraph t' f t ∧
    !termValGraph y b t'”

instance evalTerm.defined : 𝚺ᴬ₁-Function₂ (evalTerm : V → V → V) via evalTermDef :=
  .mk fun v ↦ by
    simp [evalTermDef, evalTerm, (termVal.defined (V := V)).df, (termFvAssign.defined (V := V)).df]

instance evalTerm.definable : 𝚺ᴬ₁-Function₂ (evalTerm : V → V → V) :=
  evalTerm.defined.to_definable

instance evalTerm.definable' : Γᴬ_[i + 1]-Function₂ (evalTerm : V → V → V) :=
  evalTerm.definable.of_sigmaOne

@[simp, grind =]
lemma evalTerm_bvar (e z : V) : evalTerm e ^#z = (π₁ e).[z] := by simp [evalTerm]

@[simp, grind =]
lemma evalTerm_fvar (e x : V) : evalTerm e ^&x = (π₂ e).[x] := by simp [evalTerm]

@[simp, grind =]
lemma evalTerm_zero (e : V) : evalTerm e Arithmetic.zero = 0 := by
  rw [evalTerm, ← Arithmetic.numeral_zero, termFvAssign_numeral, termVal_numeral]

@[simp, grind =]
lemma evalTerm_one (e : V) : evalTerm e Arithmetic.one = 1 := by
  rw [evalTerm, ← Arithmetic.numeral_one, termFvAssign_numeral, termVal_numeral]

@[simp, grind =]
lemma evalTerm_add (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    evalTerm e (t ^+ u) = evalTerm e t + evalTerm e u := by
  rw [evalTerm, Arithmetic.qqAdd, termFvAssign_func (by simp) (by simp [ht, hu]),
    termFvAssignVec_cons₂ ht hu, ← Arithmetic.qqAdd, termVal_add
      ht.isSemiterm.termFvAssign.isUTerm hu.isSemiterm.termFvAssign.isUTerm]
  rfl

lemma evalTerm_func_congr {e' v' : V} (hf : (ℒₒᵣ).IsFunc k f) (hv : IsUTermVec ℒₒᵣ k v)
    (hv' : IsUTermVec ℒₒᵣ k v') (h : ∀ i < k, evalTerm e v.[i] = evalTerm e' v'.[i]) :
    evalTerm e (^func k f v) = evalTerm e' (^func k f v') := by
  rw [evalTerm, evalTerm, termFvAssign_func hf hv, termFvAssign_func hf hv']
  apply termVal_func_congr hf hv.termFvAssignVec hv'.termFvAssignVec
  intro i hi
  rw [nth_termFvAssignVec hv hi, nth_termFvAssignVec hv' hi]
  exact h i hi

@[simp, grind =]
lemma evalTerm_termBShift (ht : IsUTerm ℒₒᵣ t) (x e : V) :
    evalTerm (consBound x e) (termBShift ℒₒᵣ t) = evalTerm e t := by
  simp [evalTerm, termFvAssign_termBShift ht,
    termVal_termBShift ht.isSemiterm.termFvAssign.isUTerm]

lemma evalTerm_termShift_of_sndIdx {e' : V} (ht : IsUTerm ℒₒᵣ t) (hb : π₁ e = π₁ e')
    (hf : π₂ e = sndIdx (π₂ e')) : evalTerm e' (termShift ℒₒᵣ t) = evalTerm e t := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp [hb]
  | fvar x => simp [hf, nth_succ]
  | func k f v hk hv ih =>
    rw [termShift_func hk hv]
    apply evalTerm_func_congr hk hv.termShiftVec hv
    intro i hi
    rw [nth_termShiftVec hv hi, ih i hi]

@[simp, grind =]
lemma evalTerm_termShift (ht : IsUTerm ℒₒᵣ t) (x e : V) :
    evalTerm (consFree x e) (termShift ℒₒᵣ t) = evalTerm e t :=
  evalTerm_termShift_of_sndIdx ht (by simp) (by simp)

/-- The value of a term after a substitution is its value under an assignment giving to the bound
variables the values of the substituted terms. If the term has no free variables, the values of the
free variables are arbitrary. -/
lemma evalTerm_termSubst {e' : V} (hw : IsSemitermVec ℒₒᵣ n m w) (ht : IsSemiterm ℒₒᵣ n t)
    (hf : π₂ e' = π₂ e ∨ termShift ℒₒᵣ t = t) (hb : ∀ i < n, (π₁ e').[i] = evalTerm e w.[i]) :
    evalTerm e (termSubst ℒₒᵣ w t) = evalTerm e' t := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz => simp [hb z hz]
  | fvar x =>
    have hf : π₂ e' = π₂ e := by simpa using hf
    simp [hf]
  | func k f v hk hv ih =>
    rw [termSubst_func hk hv.isUTerm]
    apply evalTerm_func_congr hk (hw.termSubstVec hv).isUTerm hv.isUTerm
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi]
    apply ih i hi
    apply hf.imp_right
    intro h
    rw [termShift_func hk hv.isUTerm, qqFunc_inj] at h
    exact (termShiftVec_eq_self_iff_forall hv.isUTerm).mp h.2.2 i hi

/-- The assignment of `v` to the bound variables and of `0` to the free ones. -/
noncomputable def assignmentOf {k : ℕ} (v : Fin k → V) : V := ⟪matrixToVec v, 0⟫

@[simp, grind =]
lemma pi₁_assignmentOf {k : ℕ} (v : Fin k → V) : π₁ (assignmentOf v) = matrixToVec v := by
  simp [assignmentOf]

@[simp, grind =]
lemma pi₂_assignmentOf {k : ℕ} (v : Fin k → V) : π₂ (assignmentOf v) = 0 := by
  simp [assignmentOf]

@[simp, grind =]
lemma consBound_assignmentOf {k : ℕ} (x : V) (v : Fin k → V) :
    consBound x (assignmentOf v) = assignmentOf (x :> v) := by
  simp [consBound, assignmentOf]

lemma evalTerm_quote {k : ℕ} (v : Fin k → V) (t : ClosedSemiterm ℒₒᵣ k) :
    evalTerm (assignmentOf v) ⌜t⌝ = t.valb v := by
  have h : termShift ℒₒᵣ (⌜t⌝ : V) = ⌜t⌝ := by
    have h := Semiterm.typed_quote_shift (V := V) (Rew.emb t : SyntacticSemiterm ℒₒᵣ k)
    rw [← Rew.comp_app, Rew.shift_comp_emb] at h
    exact (congrArg Semiterm.val h).symm
  have h : (ℒₒᵣ).IsClosedSemiterm (k : V) ⌜t⌝ :=
    .of_termShift_eq (by simp [Semiterm.empty_quote_eq]) h
  rw [evalTerm, termFvAssign_eq_self h, pi₁_assignmentOf, termVal_quote]

noncomputable def _root_.FFL.FirstOrder.Arithmetic.assignmentOfDef (k : ℕ) :
    𝚺ᴬ₁.Semisentence (k + 1) := .mkSigma
  “e. ∃ b, !lenDef ↑k b ∧ (⋀ i, !nthDef #(i : Fin k).succ.succ b ↑i.val) ∧ !pairDef e b 0”

instance assignmentOf.defined {k : ℕ} : 𝚺ᴬ₁.DefinedFunction
    (assignmentOf : (Fin k → V) → V) (assignmentOfDef k) := .mk fun v ↦ by
  suffices (∃ b, ↑k = len b ∧ (∀ i : Fin k, v i.succ = b.[↑↑i]) ∧ v 0 = ⟪b, 0⟫) ↔
      v 0 = assignmentOf (v ·.succ) by simpa [assignmentOfDef]
  constructor
  · rintro ⟨b, hb, h, e⟩
    have : matrixToVec (v ·.succ) = b := by
      apply nth_ext' (k : V) (by simp) hb.symm
      intro i hi
      obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
      simp [h]
    rw [e, assignmentOf, this]
  · intro h
    exact ⟨matrixToVec (v ·.succ), by simp, by simp, h⟩

/-! ## Decomposition into blocks -/

/-- The formulas of `ℒₒᵣ`, with its two relation symbols. -/
lemma isUFormulaᵢ_oring_iff : IsUFormulaᵢ ℒₒᵣ p ↔
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ p = t ^= u) ∨
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ p = t ^< u) ∨
    p = ^⊥ ∨
    (∃ q r, IsUFormulaᵢ ℒₒᵣ q ∧ IsUFormulaᵢ ℒₒᵣ r ∧ p = q ^⋏ r) ∨
    (∃ q r, IsUFormulaᵢ ℒₒᵣ q ∧ IsUFormulaᵢ ℒₒᵣ r ∧ p = q ^⋎ r) ∨
    (∃ q r, IsUFormulaᵢ ℒₒᵣ q ∧ IsUFormulaᵢ ℒₒᵣ r ∧ p = q ^🡒 r) ∨
    (∃ q, IsUFormulaᵢ ℒₒᵣ q ∧ p = ^∀ q) ∨
    ∃ q, IsUFormulaᵢ ℒₒᵣ q ∧ p = ^∃ q := by
  rw [IsUFormulaᵢ.case_iff]
  constructor
  · rintro (⟨k, R, v, hR, hv, rfl⟩ | h)
    · rcases isRel_iff_LOR.mp hR with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      all_goals
        obtain ⟨t, u, ht, hu, rfl⟩ := IsUTermVec.two_iff.mp hv
      · exact .inl ⟨t, u, ht, hu, rfl⟩
      · exact .inr <| .inl ⟨t, u, ht, hu, rfl⟩
    · exact .inr <| .inr h
  · rintro (⟨t, u, ht, hu, rfl⟩ | ⟨t, u, ht, hu, rfl⟩ | h)
    · exact .inl ⟨2, _, _, by simp, by simp [ht, hu], rfl⟩
    · exact .inl ⟨2, _, _, by simp, by simp [ht, hu], rfl⟩
    · exact .inr h

@[simp, grind =]
lemma isUFormulaᵢ_qqEQ : IsUFormulaᵢ ℒₒᵣ (t ^= u) ↔ IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u := by
  simp [qqEQ]

@[simp, grind =]
lemma isUFormulaᵢ_qqLT : IsUFormulaᵢ ℒₒᵣ (t ^< u) ↔ IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u := by
  simp [qqLT]

@[simp, grind =]
lemma qqEQ_inj : t ^= u = v ^= w ↔ t = v ∧ u = w := by simp [qqEQ]

@[simp, grind =]
lemma qqLT_inj : t ^< u = v ^< w ↔ t = v ∧ u = w := by simp [qqLT]

@[simp, grind .]
lemma qqEQ_ne_qqLT (t u v w : V) : t ^= u ≠ v ^< w := by
  simp [qqEQ, qqLT, Arithmetic.eqIndex_ne_ltIndex]

/-- `p` is not a conjunction or a disjunction. -/
def IsBlockᵢ (p : V) : Prop := (∀ q r, p ≠ q ^⋏ r) ∧ ∀ q r, p ≠ q ^⋎ r

/-- `c` is a set of blocks from which `p` follows by the rules for `⋏` and `⋎` alone. The set `s`
contains `p` and, with each of its elements which is not a block, enough immediate subformulas. -/
def BlockCoverᵢ (c p : V) : Prop :=
  ∃ s : V, p ∈ s ∧ ∀ q ∈ s, (IsBlockᵢ q ∧ q ∈ c) ∨ (∃ q₁ q₂, q = q₁ ^⋏ q₂ ∧ q₁ ∈ s ∧ q₂ ∈ s) ∨
    ∃ q₁ q₂, q = q₁ ^⋎ q₂ ∧ (q₁ ∈ s ∨ q₂ ∈ s)

section

@[simp, grind .]
lemma IsBlockᵢ.rel (k r v : V) : IsBlockᵢ (^rel k r v) := by simp [IsBlockᵢ, qqRel, qqAnd, qqOr]

@[simp, grind .]
lemma IsBlockᵢ.falsum : IsBlockᵢ (^⊥ : V) := by simp [IsBlockᵢ, qqFalsum, qqAnd, qqOr]

@[simp, grind .]
lemma IsBlockᵢ.imp (p q : V) : IsBlockᵢ (p ^🡒 q) := by simp [IsBlockᵢ, qqImp, qqAnd, qqOr]

@[simp, grind .]
lemma IsBlockᵢ.all (p : V) : IsBlockᵢ (^∀ p) := by simp [IsBlockᵢ, qqAll, qqAnd, qqOr]

@[simp, grind .]
lemma IsBlockᵢ.exs (p : V) : IsBlockᵢ (^∃ p) := by simp [IsBlockᵢ, qqExs, qqAnd, qqOr]

@[simp, grind .]
lemma IsBlockᵢ.not_and (p q : V) : ¬IsBlockᵢ (p ^⋏ q) := fun h ↦ h.1 _ _ rfl

@[simp, grind .]
lemma IsBlockᵢ.not_or (p q : V) : ¬IsBlockᵢ (p ^⋎ q) := fun h ↦ h.2 _ _ rfl

@[simp, grind .]
lemma qqAnd_ne_qqOr (p q r s : V) : p ^⋏ q ≠ r ^⋎ s := by simp [qqAnd, qqOr]

def _root_.FFL.FirstOrder.Arithmetic.isBlockᵢ : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. ∀ q < p, ∀ r < p, (∃ s, !qqAndDef s q r ∧ p ≠ s) ∧ ∃ s, !qqOrDef s q r ∧ p ≠ s”

instance IsBlockᵢ.defined : 𝚺ᴬ₁-Predicate (IsBlockᵢ : V → Prop) via isBlockᵢ := .mk fun v ↦ by
  suffices (∀ q < v 0, ∀ r < v 0, v 0 ≠ q ^⋏ r ∧ v 0 ≠ q ^⋎ r) ↔ IsBlockᵢ (v 0) by
    simpa [isBlockᵢ]
  constructor
  · intro h
    constructor
    · intro q r e
      exact (h q (by simp [e]) r (by simp [e])).1 e
    · intro q r e
      exact (h q (by simp [e]) r (by simp [e])).2 e
  · intro h q _ r _
    exact ⟨h.1 q r, h.2 q r⟩

def _root_.FFL.FirstOrder.Arithmetic.blockCoverᵢ : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “c p. ∃ s, p ∈ s ∧ ∀ q ∈' s, (!isBlockᵢ q ∧ q ∈ c) ∨
    (∃ q₁ q₂, !qqAndDef q q₁ q₂ ∧ q₁ ∈ s ∧ q₂ ∈ s) ∨
    ∃ q₁ q₂, !qqOrDef q q₁ q₂ ∧ (q₁ ∈ s ∨ q₂ ∈ s)”

instance BlockCoverᵢ.defined : 𝚺ᴬ₁-Relation (BlockCoverᵢ : V → V → Prop) via blockCoverᵢ :=
  .mk fun v ↦ by simp [blockCoverᵢ, BlockCoverᵢ]

end

namespace BlockCoverᵢ

lemma mono (h : c ⊆ d) : BlockCoverᵢ c p → BlockCoverᵢ d p := by
  rintro ⟨s, hp, hs⟩
  use s, hp
  intro q hq
  exact (hs q hq).imp (fun h' ↦ ⟨h'.1, h h'.2⟩) id

lemma iff_mem_of_isBlockᵢ (hp : IsBlockᵢ p) : BlockCoverᵢ c p ↔ p ∈ c := by
  constructor
  · rintro ⟨s, hps, hs⟩
    rcases hs p hps with h | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact h.2
    · simp at hp
    · simp at hp
  · intro h
    exact ⟨{p}, by simp, by simp [hp, h]⟩

@[simp, grind =]
lemma and_iff : BlockCoverᵢ c (p ^⋏ q) ↔ BlockCoverᵢ c p ∧ BlockCoverᵢ c q := by
  constructor
  · rintro ⟨s, hpq, hs⟩
    rcases hs _ hpq with h | ⟨_, _, e, h₁, h₂⟩ | ⟨_, _, e, _⟩
    · simp at h
    · obtain ⟨rfl, rfl⟩ := (qqAnd_inj _ _ _ _).mp e
      exact ⟨⟨s, h₁, hs⟩, ⟨s, h₂, hs⟩⟩
    · simp at e
  · rintro ⟨⟨s, hp, hs⟩, ⟨t, hq, ht⟩⟩
    use insert (p ^⋏ q) (s ∪ t), by simp
    intro r hr
    simp only [mem_bitInsert_iff, mem_cup_iff] at hr ⊢
    rcases hr with rfl | hr | hr
    · exact .inr <| .inl ⟨p, q, rfl, by simp [hp], by simp [hq]⟩
    · have := hs r hr
      grind
    · have := ht r hr
      grind

@[simp, grind =]
lemma or_iff : BlockCoverᵢ c (p ^⋎ q) ↔ BlockCoverᵢ c p ∨ BlockCoverᵢ c q := by
  constructor
  · rintro ⟨s, hpq, hs⟩
    rcases hs _ hpq with h | ⟨_, _, e, _⟩ | ⟨_, _, e, h⟩
    · simp at h
    · exact (qqAnd_ne_qqOr _ _ _ _ e.symm).elim
    · obtain ⟨rfl, rfl⟩ := (qqOr_inj _ _ _ _).mp e
      exact h.imp (⟨s, ·, hs⟩) (⟨s, ·, hs⟩)
  · rintro (⟨s, hp, hs⟩ | ⟨s, hp, hs⟩)
    all_goals
      use insert (p ^⋎ q) s, by simp
      intro r hr
      simp only [mem_bitInsert_iff] at hr ⊢
      rcases hr with rfl | hr
      · exact .inr <| .inr ⟨p, q, rfl, by simp [hp]⟩
      · have := hs r hr
        grind

end BlockCoverᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
