module

public import AlphaCentauri.FirstOrder.Arithmetic.FastGrowing
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.OrdinalNotation.StepDownArgument

/-!
# Recursion equations and monotonicity of the fast-growing hierarchy in models of `𝗜𝚺₁`

The recursion equations of `F_α` and its iterates, and their monotonicity in the argument and
along step-downs.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Recursion equations -/

namespace OrdinalNotation

variable {s r e x y α k : V}

namespace FastGrowing

lemma le_pi₂_step (c : V) : π₂ c ≤ π₂ (step c) := by
  unfold step stepAdjoin
  split_ifs <;> simp

/-- The step from a top entry with a positive count. -/
lemma step_cases (α k r x : V) :
    (α = 0 ∧ step ⟪⟪α, k + 1⟫ ∷ r, x⟫ = ⟪⟪α, k⟫ ∷ r, x + 1⟫) ∨
    (α ≠ 0 ∧ π₁ (fundamentalSequence x α) = 1 ∧
      step ⟪⟪α, k + 1⟫ ∷ r, x⟫ = ⟪⟪stepDown x α, x⟫ ∷ ⟪α, k⟫ ∷ r, x⟫) ∨
    (α ≠ 0 ∧ π₁ (fundamentalSequence x α) = 2 ∧
      step ⟪⟪α, k + 1⟫ ∷ r, x⟫ = ⟪⟪stepDown x α, 1⟫ ∷ ⟪α, k⟫ ∷ r, x⟫) := by
  rcases eq_or_ne α 0 with (rfl | hα)
  · exact Or.inl ⟨rfl, step_of_zero (fundamentalSequence_zero x)⟩
  rcases pi₁_fundamentalSequence_of_ne_zero (x := x) hα with (h | h)
  · exact Or.inr <| Or.inl ⟨hα, h, step_of_succ (fundamentalSequence_eq_stepDown h)⟩
  · exact Or.inr <| Or.inr ⟨hα, h, step_of_limit (fundamentalSequence_eq_stepDown h)⟩

/-- `Computes s x y` states that the machine started from the stack `s` and the argument `x`
ends with `y`. -/
def Computes (s x y : V) : Prop := Reaches ⟪s, x⟫ ⟪0, y⟫

instance computes_definable : 𝚺ᴬ₁-Relation₃ (Computes : V → V → V → Prop) := by
  unfold Computes Reaches
  definability

lemma Computes.le (h : Computes s x y) : x ≤ y := by
  obtain ⟨n, hn⟩ := h
  have key (m : V) : x ≤ π₂ (run ⟪s, x⟫ m) := by
    induction m using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ m ih => exact le_trans ih (by simpa using le_pi₂_step (run ⟪s, x⟫ m))
  simpa [hn] using key n

@[simp]
lemma computes_nil_iff : Computes 0 x y ↔ y = x := by
  constructor
  · rintro ⟨n, hn⟩
    rw [run_nil] at hn
    exact (pair_ext_iff.mp hn).2.symm
  · rintro rfl
    exact Reaches.refl _

lemma computes_iff_step : Computes s x y ↔ Computes (π₁ (step ⟪s, x⟫)) (π₂ (step ⟪s, x⟫)) y := by
  unfold Computes
  rw [pair_unpair]
  constructor
  · rintro ⟨n, hn⟩
    rcases zero_or_succ n with (rfl | ⟨n, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp (run_zero ⟪s, x⟫ ▸ hn)
      simpa using Reaches.refl (⟪0, x⟫ : V)
    · use n
      rw [← run_one, ← run_add, add_comm, hn]
  · exact Reaches.of_step

@[simp]
lemma computes_adjoin_zero_iff : Computes (⟪α, 0⟫ ∷ r) x y ↔ Computes r x y := by
  rw [computes_iff_step, step_adjoin_zero]
  simp

/-- The frame property of the machine: the computation from `e ∷ r` first runs the one from
`?[e]` to its end. -/
lemma computes_adjoin_iff : Computes (e ∷ r) x y ↔ ∃ z, Computes ?[e] x z ∧ Computes r z y := by
  have hstep {s : V} (hs : s ≠ 0) (x : V) :
      step ⟪vecAppend s r, x⟫ = ⟪vecAppend (π₁ (step ⟪s, x⟫)) r, π₂ (step ⟪s, x⟫)⟫ := by
    obtain ⟨f, v, rfl⟩ := (nil_or_adjoin s).resolve_left hs
    have h (f v x : V) : step ⟪f ∷ v, x⟫ = stepAdjoin x (π₁ f) (π₂ f) v := by simp [step]
    rw [vecAppend_adjoin, h, h]
    unfold stepAdjoin
    split_ifs <;> simp
  have hrun (i : V) : (∀ j < i, π₁ run ⟪?[e], x⟫ j ≠ 0) →
      run ⟪e ∷ r, x⟫ i = ⟪vecAppend (π₁ (run ⟪?[e], x⟫ i)) r, π₂ (run ⟪?[e], x⟫ i)⟫ := by
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ i ih =>
      intro h
      rw [run_succ, ih (fun j hj ↦ h j (lt_trans hj (by simp))), run_succ, hstep (h i (by simp)),
        pair_unpair]
  have hP : 𝚺ᴬ₁-Predicate fun j : V ↦ π₁ (run ⟪?[e], x⟫ j) = 0 := by definability
  constructor
  · rintro ⟨N, hN⟩
    have hex : ∃ j, π₁ (run ⟪?[e], x⟫ j) = 0 := by
      by_contra hne
      push Not at hne
      have := hrun N (fun j _ ↦ hne j)
      rw [hN] at this
      exact hne N (vecAppend_eq_zero_iff.mp (pair_ext_iff.mp this).1.symm).1
    obtain ⟨n, hn, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hP hex.choose_spec
    have hrn := hrun n hmin
    rw [hn, vecAppend_nil] at hrn
    use π₂ (run ⟪?[e], x⟫ n)
    constructor
    · use n
      nth_rw 1 [← pair_unpair (run ⟪?[e], x⟫ n), hn]
    · have hnN : n ≤ N := by
        by_contra hlt
        have := hrun N (fun j hj ↦ hmin j (lt_trans hj (not_le.mp hlt)))
        rw [hN] at this
        exact hmin N (not_le.mp hlt) (vecAppend_eq_zero_iff.mp (pair_ext_iff.mp this).1.symm).1
      obtain ⟨m, rfl⟩ := exists_add_of_le hnN
      use m
      rw [← hrn, ← run_add, hN]
  · rintro ⟨z, ⟨N, hN⟩, hzy⟩
    obtain ⟨n, hn, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hP (x := N) (by simp [hN])
    have hrn : run ⟪?[e], x⟫ n = ⟪0, z⟫ := by
      have h' : run ⟪?[e], x⟫ n = ⟪0, π₂ (run ⟪?[e], x⟫ n)⟫ := by
        nth_rw 1 [← pair_unpair (run ⟪?[e], x⟫ n), hn]
      rw [h', Reaches.nil_unique ⟨n, h'⟩ ⟨N, hN⟩]
    have hrn' := hrun n hmin
    rw [hrn, pi₁_pair, pi₂_pair, vecAppend_nil] at hrn'
    exact Reaches.trans ⟨n, hrn'⟩ hzy

lemma computes_zero_succ_iff : Computes (⟪0, k + 1⟫ ∷ r) x y ↔ Computes (⟪0, k⟫ ∷ r) (x + 1) y := by
  rw [computes_iff_step, step_of_zero (fundamentalSequence_zero x)]
  simp

lemma computes_succ_iff (h : π₁ fundamentalSequence x α = 1) :
    Computes (⟪α, k + 1⟫ ∷ r) x y ↔ Computes (⟪stepDown x α, x⟫ ∷ ⟪α, k⟫ ∷ r) x y := by
  rw [computes_iff_step, step_of_succ (fundamentalSequence_eq_stepDown h)]
  simp

lemma computes_limit_iff (h : π₁ fundamentalSequence x α = 2) :
    Computes (⟪α, k + 1⟫ ∷ r) x y ↔ Computes (⟪stepDown x α, 1⟫ ∷ ⟪α, k⟫ ∷ r) x y := by
  rw [computes_iff_step, step_of_limit (fundamentalSequence_eq_stepDown h)]
  simp

lemma computes_push_iff : Computes (e ∷ ⟪α, 0⟫ ∷ 0) x y ↔ Computes ?[e] x y := by
  simp [computes_adjoin_iff (r := (⟪α, 0⟫ ∷ 0 : V))]

end FastGrowing

open FastGrowing

/-- `FastGrowingIterate α k x y` states `F_α^[k] x = y`, as the run of the machine
`FastGrowing.step` from the stack `?[⟪α, k⟫]` and the argument `x`.
- [Som95, §5.2] -/
def FastGrowingIterate (α k x y : V) : Prop := Computes ?[⟪α, k⟫] x y

instance fastGrowingIterate_definable :
    𝚺ᴬ₁-Relation₄ (FastGrowingIterate : V → V → V → V → Prop) := by
  unfold FastGrowingIterate
  definability

@[simp]
lemma fastGrowingIterate_zero_iff : FastGrowingIterate α 0 x y ↔ y = x := by
  simp [FastGrowingIterate]

lemma fastGrowing_iff_computes : FastGrowing α x y ↔ Computes (⟪α, 0 + 1⟫ ∷ 0) x y := by
  rw [zero_add]
  exact Iff.rfl

/-- `F_0 x = x + 1`.
- [Som95, Theorem 5.3] -/
lemma fastGrowing_zero_iff : FastGrowing (0 : V) x y ↔ y = x + 1 := by
  rw [fastGrowing_iff_computes, computes_zero_succ_iff, computes_adjoin_zero_iff,
    computes_nil_iff]

/-- `F_α x = F_(stepDown x α)^[x] x` at a successor `α`.
- [Som95, Theorem 5.3] -/
lemma fastGrowing_iff_of_succ (h : π₁ fundamentalSequence x α = 1) :
    FastGrowing α x y ↔ FastGrowingIterate (stepDown x α) x x y := by
  rw [fastGrowing_iff_computes, computes_succ_iff h, computes_push_iff]
  exact Iff.rfl

/-- `F_α x = F_(stepDown x α) x` at a limit `α`.
- [Som95, Theorem 5.3] -/
lemma fastGrowing_iff_of_limit (h : π₁ fundamentalSequence x α = 2) :
    FastGrowing α x y ↔ FastGrowing (stepDown x α) x y := by
  rw [fastGrowing_iff_computes, computes_limit_iff h, computes_push_iff]
  exact Iff.rfl

/-- `F_α^[k + 1] x = F_α^[k] (F_α x)`.
- [Som95, Theorem 5.3] -/
lemma fastGrowingIterate_succ_iff :
    FastGrowingIterate α (k + 1) x y ↔ ∃ z, FastGrowing α x z ∧ FastGrowingIterate α k z y := by
  unfold FastGrowingIterate
  rcases step_cases α k 0 x with (⟨rfl, -⟩ | ⟨-, h₁, -⟩ | ⟨-, h₂, -⟩)
  · simp [computes_zero_succ_iff, fastGrowing_zero_iff]
  · simp [computes_succ_iff h₁, fastGrowing_iff_of_succ h₁,
      computes_adjoin_iff (r := (⟪α, k⟫ ∷ 0 : V)), FastGrowingIterate]
  · simp [computes_limit_iff h₂, fastGrowing_iff_of_limit h₂,
      computes_adjoin_iff (r := (⟪α, k⟫ ∷ 0 : V))]
    rfl

/-- `x < F_α^[k] x` for `0 < k` and `0 < x`.
- [Som95, Proposition 5.4] -/
lemma FastGrowingIterate.lt (h : FastGrowingIterate α k x y) (hk : k ≠ 0) (hx : x ≠ 0) : x < y := by
  have key (i : V) : x < π₂ (run ⟪?[⟪α, k⟫], x⟫ i) ∨ (π₁ run ⟪?[⟪α, k⟫], x⟫ i ≠ 0 ∧
      π₂ (fstIdx (π₁ (run ⟪?[⟪α, k⟫], x⟫ i))) ≠ 0 ∧ π₂ (run ⟪?[⟪α, k⟫], x⟫ i) = x) := by
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp [hk]
    case succ i ih =>
      rcases ih with (ih | ⟨hs, hk, hxi⟩)
      · left
        exact lt_of_lt_of_le ih (by simpa using le_pi₂_step (run ⟪?[⟪α, k⟫], x⟫ i))
      obtain ⟨f, v, hfv⟩ := (nil_or_adjoin _).resolve_left hs
      obtain ⟨j, hj⟩ := (zero_or_succ (π₂ f)).resolve_left (by simpa [hfv] using hk)
      have hrun : run ⟪?[⟪α, k⟫], x⟫ i = ⟪⟪π₁ f, j + 1⟫ ∷ v, x⟫ := calc
        _ = ⟪π₁ (run ⟪?[⟪α, k⟫], x⟫ i), π₂ (run ⟪?[⟪α, k⟫], x⟫ i)⟫ := (pair_unpair _).symm
        _ = ⟪f ∷ v, x⟫ := by rw [hfv, hxi]
        _ = ⟪⟪π₁ f, j + 1⟫ ∷ v, x⟫ := by rw [← hj, pair_unpair]
      rw [run_succ, hrun]
      rcases step_cases (π₁ f) j v x with (⟨-, e₁⟩ | ⟨-, -, e₁⟩ | ⟨-, -, e₁⟩) <;> rw [e₁]
      · left
        simp
      · right
        simp [hx]
      · right
        simp
  obtain ⟨N, hN⟩ := h
  rcases key N with (h | ⟨h, -⟩)
  · simpa [hN] using h
  · simp [hN] at h

/-- `x < F_α x` for `0 < x`.
- [Som95, Proposition 5.4] -/
lemma FastGrowing.lt (h : FastGrowing α x y) (hx : x ≠ 0) : x < y :=
  FastGrowingIterate.lt h one_ne_zero hx

lemma FastGrowingIterate.le (h : FastGrowingIterate α k x y) : x ≤ y := Computes.le h

lemma FastGrowing.le (h : FastGrowing α x y) : x ≤ y := Computes.le h

/-! ## Monotonicity -/

variable {t f c d n X Y K β β' k' : V}

namespace FastGrowing

section embeds

/-- The stack entry `e` is matched by `f`: the same normal form with a count at least as large. -/
def EntryLE (e f : V) : Prop := π₁ e = π₁ f ∧ π₂ e ≤ π₂ f ∧ NF (π₁ e)

open Classical in
/-- The value of `embedsIndicator` at `s` and `t`, given its values `r₁` at their tails and `r₂`
at `s` and the tail of `t`. -/
noncomputable def embedsAux (s t r₁ r₂ : V) : V :=
  if s = 0 then 1 else if t = 0 then 0
  else if (EntryLE (fstIdx s) (fstIdx t) ∧ r₁ = 1) ∨ r₂ = 1 then 1 else 0

def _root_.FFL.FirstOrder.Arithmetic.embedsAuxDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y s t r₁ r₂. (s = 0 ∧ y = 1) ∨ (s ≠ 0 ∧ t = 0 ∧ y = 0) ∨
    (s ≠ 0 ∧ t ≠ 0 ∧ ∃ e, !fstIdxDef e s ∧ ∃ f, !fstIdxDef f t ∧ ∃ α, !pi₁Def α e ∧
      ∃ α', !pi₁Def α' f ∧ ∃ k, !pi₂Def k e ∧ ∃ k', !pi₂Def k' f ∧
      ∃ i, !normalFormIndicatorDef i α ∧
      ((((α = α' ∧ k ≤ k' ∧ i = 1 ∧ r₁ = 1) ∨ r₂ = 1) ∧ y = 1) ∨
        (¬((α = α' ∧ k ≤ k' ∧ i = 1 ∧ r₁ = 1) ∨ r₂ = 1) ∧ y = 0)))”

instance embedsAux_defined : 𝚺ᴬ₁-Function₄ (embedsAux : V → V → V → V → V) via embedsAuxDef :=
  .mk fun v ↦ by
    unfold embedsAuxDef embedsAux EntryLE NF
    by_cases hs : v 1 = 0
    · simp [hs]
    by_cases ht : v 2 = 0
    · simp [hs, ht]
    by_cases h : (π₁ (fstIdx (v 1)) = π₁ (fstIdx (v 2)) ∧ π₂ (fstIdx (v 1)) ≤ π₂ (fstIdx (v 2)) ∧
        normalFormIndicator (π₁ (fstIdx (v 1))) = 1 ∧ v 3 = 1) ∨ v 4 = 1
    · simp [hs, ht, normalFormIndicator_defined.iff, and_assoc] at h ⊢
      grind
    · simp [hs, ht, normalFormIndicator_defined.iff, and_assoc] at h ⊢
      grind

def embedsBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T p. ∃ s, !pi₁Def s p ∧ ∃ t, !pi₂Def t p ∧ ∃ s', !sndIdxDef s' s ∧
    ∃ t', !sndIdxDef t' t ∧ ∃ q₁, !pairDef q₁ s' t' ∧ ∃ r₁, !znthDef r₁ T q₁ ∧
    ∃ q₂, !pairDef q₂ s t' ∧ ∃ r₂, !znthDef r₂ T q₂ ∧ !embedsAuxDef y s t r₁ r₂”

noncomputable def embedsConstruction : CourseOfValues.Construction V embedsBlueprint where
  val _ p T := embedsAux (π₁ p) (π₂ p) (znth T ⟪sndIdx (π₁ p), sndIdx (π₂ p)⟫)
    (znth T ⟪π₁ p, sndIdx (π₂ p)⟫)
  val_defined := .mk fun w ↦ by simp [embedsBlueprint]

/-- `1` if the stack `s` embeds into `t`, `0` otherwise. -/
noncomputable def embedsIndicator (s t : V) : V := embedsConstruction.result ![] ⟪s, t⟫

lemma embedsIndicator_eq (s t : V) : embedsIndicator s t =
    embedsAux s t (embedsIndicator (sndIdx s) (sndIdx t)) (embedsIndicator s (sndIdx t)) := by
  let C : CourseOfValues.Construction V embedsBlueprint := embedsConstruction
  change C.result ![] ⟪s, t⟫ =
    embedsAux s t (C.result ![] ⟪sndIdx s, sndIdx t⟫) (C.result ![] ⟪s, sndIdx t⟫)
  rw [C.result_eq]
  change embedsAux (π₁ ⟪s, t⟫) (π₂ ⟪s, t⟫) (znth (C.table ![] ⟪s, t⟫)
    ⟪sndIdx (π₁ ⟪s, t⟫), sndIdx (π₂ ⟪s, t⟫)⟫) (znth (C.table ![] ⟪s, t⟫)
      ⟪π₁ ⟪s, t⟫, sndIdx (π₂ ⟪s, t⟫)⟫) = _
  simp only [pi₁_pair, pi₂_pair]
  by_cases hs : s = 0
  · simp [embedsAux, hs]
  by_cases ht : t = 0
  · simp [embedsAux, hs, ht]
  obtain ⟨e, s', rfl⟩ := (nil_or_adjoin s).resolve_left hs
  obtain ⟨f, t', rfl⟩ := (nil_or_adjoin t).resolve_left ht
  rw [C.znth_table (pair_lt_pair (by simp) (by simp)),
    C.znth_table (pair_lt_pair_right _ (by simp))]

def _root_.FFL.FirstOrder.Arithmetic.embedsIndicatorDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y s t. ∃ p, !pairDef p s t ∧ !embedsBlueprint.resultDef y p”

instance embedsIndicator_defined :
    𝚺ᴬ₁-Function₂ (embedsIndicator : V → V → V) via embedsIndicatorDef := .mk fun v ↦ by
  simp [embedsIndicatorDef, embedsIndicator, embedsConstruction.result_defined.iff,
    Matrix.empty_eq]

instance embedsIndicator_definable : 𝚺ᴬ₁-Function₂ (embedsIndicator : V → V → V) :=
  embedsIndicator_defined.to_definable

/-- The stack `s` embeds into `t`: the entries of `s` go, in order, to entries of `t` matching
them in the sense of `EntryLE`. -/
def Embeds (s t : V) : Prop := embedsIndicator s t = 1

instance embeds_definable : 𝚺ᴬ₁-Relation (Embeds : V → V → Prop) := by
  unfold Embeds
  definability

@[simp]
lemma embeds_zero_left (t : V) : Embeds 0 t := by
  simp [Embeds, embedsIndicator_eq 0 t, embedsAux]

@[simp]
lemma embeds_zero_right_iff : Embeds s 0 ↔ s = 0 := by
  by_cases hs : s = 0
  · simp [hs]
  · simp [Embeds, embedsIndicator_eq s 0, embedsAux, hs]

lemma embeds_adjoin_iff :
    Embeds (e ∷ s) (f ∷ t) ↔ (EntryLE e f ∧ Embeds s t) ∨ Embeds (e ∷ s) t := by
  unfold Embeds
  rw [embedsIndicator_eq]
  by_cases h : (EntryLE e f ∧ embedsIndicator s t = 1) ∨ embedsIndicator (e ∷ s) t = 1 <;>
    simp [embedsAux, h]

lemma Embeds.adjoin_right (h : Embeds s t) (f : V) : Embeds s (f ∷ t) := by
  rcases nil_or_adjoin s with (rfl | ⟨e, s, rfl⟩)
  · simp
  · exact embeds_adjoin_iff.mpr <| Or.inr h

lemma Embeds.adjoin (he : EntryLE e f) (h : Embeds s t) : Embeds (e ∷ s) (f ∷ t) :=
  embeds_adjoin_iff.mpr <| Or.inl ⟨he, h⟩

lemma entryLE_pair (hk : k ≤ k') (hα : NF α) : EntryLE ⟪α, k⟫ ⟪α, k'⟫ := by
  simpa [EntryLE] using ⟨hk, hα⟩

lemma Embeds.step_right (h : Embeds s t) (f y : V) : Embeds s (π₁ (step ⟪f ∷ t, y⟫)) := by
  rw [← pair_unpair f]
  rcases zero_or_succ (π₂ f) with (hk | ⟨k, hk⟩)
  · simpa [hk] using h
  rw [hk]
  rcases step_cases (π₁ f) k t y with (⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩) <;> rw [e, pi₁_pair]
  · exact h.adjoin_right _
  · exact (h.adjoin_right _).adjoin_right _
  · exact (h.adjoin_right _).adjoin_right _

end embeds

section dominates

/-- The configuration `c` of the machine is dominated by `d`: the argument of `c` is at most that
of `d`, and either the stack of `c` embeds into that of `d`, or the top entries `⟪β, 1⟫` of `c`
and `⟪β', k⟫` of `d` are such that `β'` steps down to `β` at the argument of `d`, and the rest of
the stack of `c` embeds into the rest of that of `d`. -/
def Dominates (c d : V) : Prop :=
  π₂ c ≤ π₂ d ∧ (Embeds (π₁ c) (π₁ d) ∨
    ∃ β s β' k t, π₁ c = ⟪β, 1⟫ ∷ s ∧ π₁ d = ⟪β', k⟫ ∷ t ∧ 1 ≤ k ∧ 1 ≤ π₂ d ∧ NF β ∧
      β ≠ β' ∧ StepsDown (π₂ d) β' β ∧ Embeds s t)

instance dominates_definable : 𝚺ᴬ₁-Relation (Dominates : V → V → Prop) := by
  unfold Dominates
  definability

lemma dominates_of_embeds (hxy : x ≤ y) (h : Embeds s t) : Dominates ⟪s, x⟫ ⟪t, y⟫ := by
  simp only [Dominates, pi₁_pair, pi₂_pair]
  exact ⟨hxy, Or.inl h⟩

lemma dominates_of_stepsDown (hxy : x ≤ y) (hk : 1 ≤ k) (hy : 1 ≤ y) (hβ : NF β)
    (hne : β ≠ β') (hsd : StepsDown y β' β) (h : Embeds s t) :
    Dominates ⟪⟪β, 1⟫ ∷ s, x⟫ ⟪⟪β', k⟫ ∷ t, y⟫ := by
  simp only [Dominates, pi₁_pair, pi₂_pair]
  apply And.intro hxy
  right
  use β, s, β', k, t

lemma dominates_step_of_stepsDown (hxy : x ≤ y) (hk : 1 ≤ k) (hy : 1 ≤ y) (hβ : NF β)
    (hne : β ≠ β') (hsd : StepsDown y β' β) (h : Embeds s t) :
    Dominates ⟪⟪β, 1⟫ ∷ s, x⟫ (step ⟪⟪β', k⟫ ∷ t, y⟫) := by
  have hβ'₀ := hsd.ne_zero hne.symm
  have hsd' := hsd.stepDown hne.symm
  obtain ⟨k, rfl⟩ := (zero_or_succ k).resolve_left (by rintro rfl; simp at hk)
  have key (j : V) (hj : 1 ≤ j) :
      Dominates ⟪⟪β, 1⟫ ∷ s, x⟫ ⟪⟪stepDown y β', j⟫ ∷ ⟪β', k⟫ ∷ t, y⟫ := by
    by_cases hδ : stepDown y β' = β
    · rw [hδ]
      exact dominates_of_embeds hxy <| Embeds.adjoin (entryLE_pair hj hβ) (h.adjoin_right _)
    · exact dominates_of_stepsDown hxy hj hy hβ (Ne.symm hδ) hsd' (h.adjoin_right _)
  rcases step_cases β' k t y with (⟨h₀, -⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩)
  · exact absurd h₀ hβ'₀
  · rw [e]
    exact key y hy
  · rw [e]
    exact key 1 le_rfl

lemma dominates_step_of_entryLE {kL kR : V} (hxy : x ≤ y) (hkk : kL ≤ kR) (hα : NF α)
    (h : Embeds s t) : Dominates (step ⟪⟪α, kL⟫ ∷ s, x⟫) (step ⟪⟪α, kR⟫ ∷ t, y⟫) := by
  rcases zero_or_succ kL with (rfl | ⟨k, rfl⟩)
  · rw [step_adjoin_zero, ← pair_unpair (step ⟪⟪α, kR⟫ ∷ t, y⟫)]
    exact dominates_of_embeds (le_trans hxy (by simpa using le_pi₂_step ⟪⟪α, kR⟫ ∷ t, y⟫))
      (h.step_right _ y)
  obtain ⟨k', rfl⟩ := (zero_or_succ kR).resolve_left (by rintro rfl; simp at hkk)
  have hrest : Embeds (⟪α, k⟫ ∷ s) (⟪α, k'⟫ ∷ t) :=
    Embeds.adjoin (entryLE_pair (by simpa using hkk) hα) h
  rcases step_cases α k s x with (⟨rfl, e₁⟩ | ⟨hα₀, h₁, e₁⟩ | ⟨hα₀, h₂, e₁⟩)
  · rw [e₁, step_of_zero (fundamentalSequence_zero y)]
    exact dominates_of_embeds (by simpa using hxy) hrest
  · have hd : NF (stepDown x α) := (hα.stepDown hα₀ x).1
    have h₁' : π₁ fundamentalSequence y α = 1 := by rw [pi₁_fundamentalSequence_eq y x, h₁]
    rw [e₁, step_of_succ (fundamentalSequence_eq_stepDown h₁'), stepDown_of_succ h₁ y]
    exact dominates_of_embeds hxy <| Embeds.adjoin (entryLE_pair hxy hd) hrest
  · have hd : NF (stepDown x α) := (hα.stepDown hα₀ x).1
    have h₂' : π₁ fundamentalSequence y α = 2 := by rw [pi₁_fundamentalSequence_eq y x, h₂]
    rw [e₁, step_of_limit (fundamentalSequence_eq_stepDown h₂')]
    by_cases hab : stepDown x α = stepDown y α
    · rw [← hab]
      exact dominates_of_embeds hxy <| Embeds.adjoin (entryLE_pair le_rfl hd) hrest
    · have hy : 1 ≤ y := by
        rcases eq_or_ne y 0 with (rfl | hy)
        · obtain rfl : x = 0 := by simpa using hxy
          exact absurd rfl hab
        · exact pos_iff_one_le.mp (pos_iff_ne_zero.mpr hy)
      have hsd := (stepsDown_stepDown_of_le hα hxy).stepDown (hα.stepDown hα₀ x).2.ne.symm
      exact dominates_of_stepsDown hxy le_rfl hy hd hab hsd hrest

lemma dominates_step (h : Dominates ⟪s, x⟫ ⟪t, y⟫) (ht : t ≠ 0) :
    Dominates ⟪s, x⟫ (step ⟪t, y⟫) ∨ Dominates (step ⟪s, x⟫) (step ⟪t, y⟫) := by
  simp only [Dominates, pi₁_pair, pi₂_pair] at h
  obtain ⟨hxy, h | ⟨β, s, β', k, t, rfl, rfl, hk, hy, hβ, hne, hsd, he⟩⟩ := h
  · obtain ⟨f, t, rfl⟩ := (nil_or_adjoin t).resolve_left ht
    have hy' : x ≤ π₂ (step ⟪f ∷ t, y⟫) := le_trans hxy (by simpa using le_pi₂_step ⟪f ∷ t, y⟫)
    rcases nil_or_adjoin s with (rfl | ⟨e, s, rfl⟩)
    · left
      rw [← pair_unpair (step ⟪f ∷ t, y⟫)]
      exact dominates_of_embeds hy' (embeds_zero_left _)
    rcases embeds_adjoin_iff.mp h with (⟨⟨hα, hkk, hnf⟩, h⟩ | h)
    · right
      rw [← pair_unpair e, ← pair_unpair f, ← hα]
      exact dominates_step_of_entryLE hxy hkk hnf h
    · left
      rw [← pair_unpair (step ⟪f ∷ t, y⟫)]
      exact dominates_of_embeds hy' (h.step_right f y)
  · left
    exact dominates_step_of_stepsDown hxy hk hy hβ hne hsd he

/-- If `c` is dominated by `d` and `d` ends with `Y`, then `c` ends with some value at most `Y`. -/
lemma Dominates.reaches (h : Dominates c d) (hd : Reaches d ⟪0, Y⟫) :
    ∃ X ≤ Y, Reaches c ⟪0, X⟫ := by
  have key (N : V) : ∃ m ≤ N, Dominates (run c m) (run d N) := by
    induction N using ISigma1.sigma1_succ_induction
    · definability
    case zero =>
      use 0
      simpa using h
    case succ N ih =>
      obtain ⟨m, hm, hd⟩ := ih
      rw [← pair_unpair (run c m), ← pair_unpair (run d N)] at hd
      by_cases ht : π₁ (run d N) = 0
      · use m
        constructor
        · exact le_trans hm (by simp)
        · rw [run_succ, ← pair_unpair (run d N), ht, step_nil, ← pair_unpair (run c m), ← ht]
          exact hd
      · rcases dominates_step hd ht with (h' | h')
        · use m
          constructor
          · exact le_trans hm (by simp)
          · rw [run_succ, ← pair_unpair (run d N), ← pair_unpair (run c m)]
            exact h'
        · use m + 1
          constructor
          · simpa using hm
          · rw [run_succ, run_succ, ← pair_unpair (run d N), ← pair_unpair (run c m)]
            exact h'
  obtain ⟨N, hN⟩ := hd
  obtain ⟨m, -, hm⟩ := key N
  rw [hN] at hm
  simp only [Dominates, pi₂_pair, pi₁_pair] at hm
  obtain ⟨hXY, h₀ | ⟨β, s, β', k, t, -, h₀, -⟩⟩ := hm
  · use π₂ (run c m)
    and_intros
    · exact hXY
    · use m
      have e := pair_unpair (run c m)
      rw [embeds_zero_right_iff.mp h₀] at e
      exact e.symm
  · simp at h₀

end dominates

end FastGrowing

open FastGrowing

lemma FastGrowingIterate.mono (hα : NF α) (hxy : x ≤ y) (hk : k ≤ k')
    (h : FastGrowingIterate α k' y Y) : ∃ X ≤ Y, FastGrowingIterate α k x X := by
  have hd : Dominates ⟪⟪α, k⟫ ∷ 0, x⟫ ⟪⟪α, k'⟫ ∷ 0, y⟫ :=
    dominates_of_embeds hxy <| Embeds.adjoin (entryLE_pair hk hα) (embeds_zero_left 0)
  exact hd.reaches h

/-- `F_α` is monotone.
- [Fre15, Lemma 3.8] -/
lemma FastGrowing.mono (hα : NF α) (hxy : x ≤ y) (h : FastGrowing α y Y) :
    ∃ X ≤ Y, FastGrowing α x X :=
  FastGrowingIterate.mono hα hxy le_rfl h

/-- `F_α n` bounds `F_β n` when `α` steps down to `β` at `n`.
- [Fre15, Lemma 3.8] -/
lemma FastGrowing.of_stepsDown (hβ : NF β) (hn : n ≠ 0) (hsd : StepsDown n α β)
    (h : FastGrowing α n Y) : ∃ Z ≤ Y, FastGrowing β n Z := by
  by_cases hab : β = α
  · subst hab
    use Y
  · have hn' : 1 ≤ n := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hn)
    exact (dominates_of_stepsDown le_rfl le_rfl hn' hβ hab hsd (embeds_zero_left 0)).reaches h

/-- If `F_α` is total then so is `F_β` for every normal form `β < α`.
- [Som95, Proposition 5.4] -/
lemma FastGrowing.total_of_lt (hα : NF α) (hβ : NF β) (h : Lt β α)
    (htot : ∀ x, ∃ y, FastGrowing α x y) (x : V) : ∃ y, FastGrowing β x y := by
  obtain ⟨Y, hY⟩ := htot (x + β + 1)
  obtain ⟨Z, -, hZ⟩ := FastGrowing.of_stepsDown hβ (by simp)
    (stepsDown_of_lt hα hβ h (le_trans le_add_self le_self_add)) hY
  obtain ⟨X, -, hX⟩ := FastGrowing.mono hβ (le_trans le_self_add le_self_add) hZ
  use X

/-- If `K = F_α k` with `3 ≤ k` and `α` steps down at `k` to `β + 1`, then
`F_β k < K`, and `F_β k' < K` for every `k' ≤ F_β k`.
- [Fre15, Lemma 3.9] -/
lemma FastGrowing.lt_of_stepsDown_succ (hα : NF α) (hβ : NF β) (hk : 3 ≤ k)
    (hsd : StepsDown k α (addTerm β 0 1)) (hK : FastGrowing α k K) :
    ∃ z < K, FastGrowing β k z ∧ ∀ k' ≤ z, ∃ y < K, FastGrowing β k' y := by
  have hsucc : NF (addTerm β 0 1) := by
    obtain ⟨i, hi⟩ := hsd
    simpa [hi] using (hα.stepDownIterate k i).1
  have hk₀ : k ≠ 0 := by
    rintro rfl
    simp at hk
  obtain ⟨Z, hZK, hZ⟩ := FastGrowing.of_stepsDown hsucc hk₀ hsd hK
  have hfs := fundamentalSequence_addTerm_zero hβ hsucc k
  have hsd₁ : stepDown k (addTerm β 0 1) = β := by simp [stepDown, hfs]
  replace hZ := (fastGrowing_iff_of_succ (by simp [hfs])).mp hZ
  rw [hsd₁] at hZ
  obtain ⟨X, hXZ, hX⟩ := FastGrowingIterate.mono hβ le_rfl
    (show 0 + 1 + 1 + 1 ≤ k by rwa [zero_add, one_add_one_eq_two, two_add_one_eq_three]) hZ
  obtain ⟨z₁, h₁, hX⟩ := fastGrowingIterate_succ_iff.mp hX
  obtain ⟨z₂, h₂, hX⟩ := fastGrowingIterate_succ_iff.mp hX
  obtain ⟨z₃, h₃, hX⟩ := fastGrowingIterate_succ_iff.mp hX
  obtain rfl := fastGrowingIterate_zero_iff.mp hX
  have hz₁ : z₁ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hk₀) h₁.le).ne'
  have hz₂ : z₂ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hz₁) h₂.le).ne'
  have hz₂K : z₂ < K := lt_of_lt_of_le (h₃.lt hz₂) (hXZ.trans hZK)
  use z₁
  and_intros
  · exact lt_trans (h₂.lt hz₁) hz₂K
  · exact h₁
  · intro k' hk'
    obtain ⟨y, hy, h'⟩ := FastGrowing.mono hβ hk' h₂
    use y
    and_intros
    · exact lt_of_le_of_lt hy hz₂K
    · exact h'


/-! ## Lower bounds -/

variable {a i j : V}

/-- `F_(α + 1) x = F_α^[x] x`.
- [Som95, Theorem 5.3] -/
lemma fastGrowing_addTerm_one_iff (hα : NF α) :
    FastGrowing (addTerm α 0 1) x y ↔ FastGrowingIterate α x x y := by
  have hfs := fundamentalSequence_addTerm_zero hα (nf_addTerm_zero hα 1) x
  have hsd : stepDown x (addTerm α 0 1) = α := by
    simpa using stepDown_addTerm_succ hα 0 x
  rw [fastGrowing_iff_of_succ (by simp [hfs]), hsd]

lemma FastGrowingIterate.eq_add_of_zero (h : FastGrowingIterate (0 : V) k x y) : y = x + k := by
  induction k using ISigma1.pi1_succ_induction generalizing x y
  · definability
  case zero => simpa using h
  case succ k ih =>
    obtain ⟨z, hz, h⟩ := fastGrowingIterate_succ_iff.mp h
    rw [ih h, fastGrowing_zero_iff.mp hz, add_assoc, add_comm 1 k]

lemma FastGrowingIterate.threePow_add_le_of_one
    (h : FastGrowingIterate (addTerm 0 0 1) (2 * i) (threePow a) y) : threePow (a + i) ≤ y := by
  have hone : NF (addTerm (0 : V) 0 1) := nf_addTerm_zero_zero 1
  induction i using ISigma1.pi1_succ_induction generalizing a y
  · definability
  case zero =>
    obtain rfl : y = threePow a := by simpa using h
    simp
  case succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by grind] at h
    obtain ⟨z₁, h₁, h⟩ := fastGrowingIterate_succ_iff.mp h
    obtain ⟨z₂, h₂, h⟩ := fastGrowingIterate_succ_iff.mp h
    rw [fastGrowing_addTerm_one_iff nf_zero] at h₁ h₂
    obtain rfl := h₁.eq_add_of_zero
    obtain rfl := h₂.eq_add_of_zero
    have hz : threePow (a + 1) ≤ threePow a + threePow a + (threePow a + threePow a) := by
      rw [threePow_succ]
      exact le_of_le_of_eq (le_add_right (c := threePow a) le_rfl) (by grind)
    obtain ⟨X, hX, h'⟩ := FastGrowingIterate.mono hone hz le_rfl h
    calc threePow (a + (i + 1)) = threePow (a + 1 + i) := by rw [add_comm i 1, add_assoc]
      _ ≤ X := ih h'
      _ ≤ y := hX

private lemma two_mul_add_three_le_threePow (d : V) : 2 * d + 3 ≤ threePow (d + 1) := by
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using (threePow_succ (0 : V)).ge
  case succ d ih =>
    calc 2 * (d + 1) + 3 = (2 * d + 3) + 2 := by grind
      _ ≤ threePow (d + 1) * 1 + 2 := by simpa using ih
      _ ≤ threePow (d + 1 + 1) := threePow_mul_add_le (by norm_num) _

private lemma two_mul_sq_add_le_threePow (d : V) :
    2 * ((d + 1) * (d + 1) + 2) ≤ threePow (d + 1 + 1) := by
  induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    rw [threePow_succ, zero_add, show threePow (1 : V) = 3 by simpa using threePow_succ (0 : V)]
    norm_num
    exact_mod_cast (by norm_num : (6 : ℕ) ≤ 9)
  case succ d ih =>
    calc 2 * ((d + 1 + 1) * (d + 1 + 1) + 2) = 2 * ((d + 1) * (d + 1) + 2) + 2 * (2 * d + 3) := by
          grind
      _ ≤ threePow (d + 1 + 1) + 2 * threePow (d + 1) :=
          add_le_add ih (mul_le_mul_of_nonneg_left (two_mul_add_three_le_threePow d) zero_le)
      _ ≤ threePow (d + 1 + 1) + 2 * threePow (d + 1 + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (threePow_le_threePow le_self_add) zero_le)
      _ = threePow (d + 1 + 1 + 1) := by rw [threePow_succ (d + 1 + 1)]; grind

/-- `3 ^ (j + 1) < F_α (3 ^ (k + 1))` for `1 < α`, `1 ≤ k` and `j ≤ k * k + k + 1`. -/
lemma FastGrowing.threePow_lt (hα : NF α) (h : Lt (oadd 0 1 0) α) (hk : 1 ≤ k)
    (hK : FastGrowing α (threePow (k + 1)) K) (hj : j ≤ k * k + k + 1) :
    threePow (j + 1) < K := by
  have hone : NF (addTerm (0 : V) 0 1) := nf_addTerm_zero_zero 1
  have hx : (1 : V) ≤ threePow (k + 1) := one_le_threePow _
  have htwo : oadd (0 : V) 2 0 = addTerm (addTerm 0 0 1) 0 1 := by
    rw [addTerm_add_one, one_add_one_eq_two, addTerm_zero_left two_ne_zero]
  have hsd : StepsDown (threePow (k + 1)) α (oadd 0 2 0) :=
    ((StepDownArgument.shows_toTwo hα h).mono hx).stepsDown
  obtain ⟨Z, hZK, hZ⟩ := FastGrowing.of_stepsDown (htwo ▸ nf_addTerm_zero hone 1)
    (lt_of_lt_of_le zero_lt_one hx).ne' hsd hK
  rw [htwo, fastGrowing_addTerm_one_iff hone] at hZ
  obtain ⟨d, rfl⟩ := exists_add_of_le hk
  rw [add_comm 1 d] at hZ hj
  obtain ⟨X, hXZ, hX⟩ := FastGrowingIterate.mono hone le_rfl (two_mul_sq_add_le_threePow d) hZ
  calc threePow (j + 1) < threePow (j + 1 + 1) := by
        rw [threePow_succ (j + 1)]
        exact lt_mul_of_one_lt_left (lt_of_lt_of_le zero_lt_one (one_le_threePow _)) (by simp)
    _ ≤ threePow (d + 1 + 1 + ((d + 1) * (d + 1) + 2)) := threePow_le_threePow (by
        calc j + 1 + 1 ≤ (d + 1) * (d + 1) + (d + 1) + 1 + 1 + 1 := by
              simpa using add_le_add_right (add_le_add_right hj 1) 1
          _ = d + 1 + 1 + ((d + 1) * (d + 1) + 2) := by grind)
    _ ≤ X := hX.threePow_add_le_of_one
    _ ≤ Z := hXZ
    _ ≤ K := hZK
end OrdinalNotation

end FFL.FirstOrder.Arithmetic
