module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.FastGrowing
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.HFS.Vec
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation.StepDown

/-!
# The recursion equations of the fast-growing hierarchy in models of $\mathsf{I}\Sigma_1$
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

namespace FastGrowing

variable {s r c t e x y z α k d i n : V}

section run

lemma step_adjoin (e v x : V) : step ⟪e ∷ v, x⟫ = stepAdjoin x (π₁ e) (π₂ e) v := by
  simp [step]

lemma le_pi₂_step (c : V) : π₂ c ≤ π₂ (step c) := by
  unfold step stepAdjoin
  split_ifs <;> simp

lemma pi₂_le_pi₂_run (c n : V) : π₂ c ≤ π₂ (run c n) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => exact le_trans ih (by simpa using le_pi₂_step (run c n))

lemma Reaches.pi₂_le (h : Reaches c t) : π₂ c ≤ π₂ t := by
  obtain ⟨n, rfl⟩ := h
  exact pi₂_le_pi₂_run c n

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

lemma reaches_nil_iff_step : Reaches c ⟪0, y⟫ ↔ Reaches (step c) ⟪0, y⟫ := by
  constructor
  · rintro ⟨n, hn⟩
    rcases zero_or_succ n with (rfl | ⟨n, rfl⟩)
    · rw [run_zero] at hn
      subst hn
      simpa using Reaches.refl (⟪0, y⟫ : V)
    · use n
      rw [← run_one, ← run_add, add_comm, hn]
  · exact Reaches.of_step

end run

section computes

/-- `Computes s x y` states that the machine started from the stack `s` and the argument `x`
ends with `y`. -/
def Computes (s x y : V) : Prop := Reaches ⟪s, x⟫ ⟪0, y⟫

instance computes_definable : 𝚺ᴬ₁-Relation₃ (Computes : V → V → V → Prop) := by
  unfold Computes Reaches
  definability

lemma Computes.unique {y'} (h : Computes s x y) (h' : Computes s x y') : y = y' :=
  Reaches.nil_unique h h'

lemma Computes.le (h : Computes s x y) : x ≤ y := by
  simpa using Reaches.pi₂_le h

@[simp]
lemma computes_nil_iff : Computes 0 x y ↔ y = x := by
  constructor
  · rintro ⟨n, hn⟩
    simp only [run_nil] at hn
    exact (pair_ext_iff.mp hn).2.symm
  · rintro rfl
    exact Reaches.refl _

lemma computes_iff_step : Computes s x y ↔ Computes (π₁ (step ⟪s, x⟫)) (π₂ (step ⟪s, x⟫)) y := by
  unfold Computes
  rw [pair_unpair, reaches_nil_iff_step]

@[simp]
lemma computes_adjoin_zero_iff : Computes (⟪α, 0⟫ ∷ r) x y ↔ Computes r x y := by
  rw [computes_iff_step, step_adjoin_zero]
  simp

lemma step_vecAppend (hs : s ≠ 0) (r x : V) :
    step ⟪vecAppend s r, x⟫ = ⟪vecAppend (π₁ (step ⟪s, x⟫)) r, π₂ (step ⟪s, x⟫)⟫ := by
  obtain ⟨e, v, rfl⟩ := (nil_or_adjoin s).resolve_left hs
  rw [vecAppend_adjoin, step_adjoin, step_adjoin]
  unfold stepAdjoin
  split_ifs <;> simp

lemma run_vecAppend (r : V) (h : ∀ j < i, π₁ run ⟪s, x⟫ j ≠ 0) :
    run ⟪vecAppend s r, x⟫ i = ⟪vecAppend (π₁ (run ⟪s, x⟫ i)) r, π₂ (run ⟪s, x⟫ i)⟫ := by
  revert h
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ i ih =>
    intro h
    have hi : π₁ (run ⟪s, x⟫ i) ≠ 0 := h i (by simp)
    rw [run_succ, ih (fun j hj ↦ h j (lt_trans hj (by simp))), run_succ, step_vecAppend hi,
      pair_unpair]

lemma Computes.exists_first (h : Computes s x y) :
    ∃ n, run ⟪s, x⟫ n = ⟪0, y⟫ ∧ ∀ j < n, π₁ (run ⟪s, x⟫ j) ≠ 0 := by
  obtain ⟨N, hN⟩ := h
  have hP : 𝚺ᴬ₁-Predicate fun j : V ↦ π₁ (run ⟪s, x⟫ j) = 0 := by definability
  obtain ⟨n, hn, hmin⟩ :=
    InductionOnHierarchy.least_number_sigma 𝚺 1 hP (x := N) (by simp [hN])
  have hrun : run ⟪s, x⟫ n = ⟪0, π₂ (run ⟪s, x⟫ n)⟫ := by
    rw [← hn, pair_unpair]
  use n
  constructor
  · rw [hrun, Reaches.nil_unique ⟨n, hrun⟩ ⟨N, hN⟩]
  · exact hmin

/-- The frame property of the machine: a stack placed below does not change the computation
above it. -/
lemma computes_vecAppend_iff :
    Computes (vecAppend s r) x y ↔ ∃ z, Computes s x z ∧ Computes r z y := by
  constructor
  · rintro ⟨N, hN⟩
    have hex : ∃ j, π₁ (run ⟪s, x⟫ j) = 0 := by
      by_contra hne
      push Not at hne
      have := run_vecAppend r (fun j _ ↦ hne j) (i := N)
      rw [hN] at this
      exact hne N (vecAppend_eq_zero_iff.mp (pair_ext_iff.mp this).1.symm).1
    have hP : 𝚺ᴬ₁-Predicate fun j : V ↦ π₁ (run ⟪s, x⟫ j) = 0 := by definability
    obtain ⟨n, hn, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hP hex.choose_spec
    have hrun := run_vecAppend r hmin
    rw [hn, vecAppend_nil] at hrun
    use π₂ (run ⟪s, x⟫ n)
    constructor
    · use n
      rw [← hn, pair_unpair]
    · have hnN : n ≤ N := by
        by_contra hlt
        have := run_vecAppend r (fun j hj ↦ hmin j (lt_trans hj (not_le.mp hlt))) (i := N)
        rw [hN] at this
        exact hmin N (not_le.mp hlt) (vecAppend_eq_zero_iff.mp (pair_ext_iff.mp this).1.symm).1
      obtain ⟨m, rfl⟩ := exists_add_of_le hnN
      use m
      rw [← hrun, ← run_add, hN]
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨n, hn, hmin⟩ := hz.exists_first
    have hrun := run_vecAppend r hmin
    rw [hn, pi₁_pair, pi₂_pair, vecAppend_nil] at hrun
    exact Reaches.trans ⟨n, hrun⟩ hzy

lemma computes_adjoin_iff : Computes (e ∷ r) x y ↔ ∃ z, Computes ?[e] x z ∧ Computes r z y := by
  rw [← vecAppend_singleton, computes_vecAppend_iff]

end computes

end FastGrowing

open FastGrowing

/-- `FastGrowingIterate α k x y` states $F_\alpha^k(x) = y$, as the run of the machine
`FastGrowing.step` from the stack `?[⟪α, k⟫]` and the argument `x`.
- [Som95, §5.2] -/
def FastGrowingIterate (α k x y : V) : Prop := Computes ?[⟪α, k⟫] x y

instance fastGrowingIterate_definable :
    𝚺ᴬ₁-Relation₄ (FastGrowingIterate : V → V → V → V → Prop) := by
  unfold FastGrowingIterate
  definability

variable {s r e x y z α β k d : V}

lemma fastGrowing_iff_fastGrowingIterate_one : FastGrowing α x y ↔ FastGrowingIterate α 1 x y :=
  Iff.rfl

@[simp]
lemma fastGrowingIterate_zero_iff : FastGrowingIterate α 0 x y ↔ y = x := by
  simp [FastGrowingIterate]

namespace FastGrowing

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

lemma computes_push_iff :
    Computes (e ∷ ⟪α, 0⟫ ∷ 0) x y ↔ Computes ?[e] x y := by
  simp [computes_adjoin_iff (r := (⟪α, 0⟫ ∷ 0 : V))]

end FastGrowing

lemma fastGrowing_iff_computes : FastGrowing α x y ↔ Computes (⟪α, 0 + 1⟫ ∷ 0) x y := by
  rw [zero_add]
  exact Iff.rfl

/-- [Som95, Theorem 5.3] -/
lemma fastGrowing_zero_iff : FastGrowing (0 : V) x y ↔ y = x + 1 := by
  rw [fastGrowing_iff_computes, computes_zero_succ_iff, computes_adjoin_zero_iff,
    computes_nil_iff]

/-- [Som95, Theorem 5.3] -/
lemma fastGrowing_iff_of_succ (h : π₁ fundamentalSequence x α = 1) :
    FastGrowing α x y ↔ FastGrowingIterate (stepDown x α) x x y := by
  rw [fastGrowing_iff_computes, computes_succ_iff h, computes_push_iff]
  exact Iff.rfl

/-- [Som95, Theorem 5.3] -/
lemma fastGrowing_iff_of_limit (h : π₁ fundamentalSequence x α = 2) :
    FastGrowing α x y ↔ FastGrowing (stepDown x α) x y := by
  rw [fastGrowing_iff_computes, computes_limit_iff h, computes_push_iff]
  exact Iff.rfl

/-- The top entry `⟪α, k + 1⟫` applies $F_\alpha$ and leaves `⟪α, k⟫`. -/
lemma FastGrowing.computes_adjoin_succ_iff :
    Computes (⟪α, k + 1⟫ ∷ r) x y ↔ ∃ z, FastGrowing α x z ∧ Computes (⟪α, k⟫ ∷ r) z y := by
  rcases step_cases α k r x with (⟨rfl, -⟩ | ⟨-, h₁, -⟩ | ⟨-, h₂, -⟩)
  · simp [computes_zero_succ_iff, fastGrowing_zero_iff]
  · simp [computes_succ_iff h₁, fastGrowing_iff_of_succ h₁, computes_adjoin_iff (r := ⟪α, k⟫ ∷ r),
      FastGrowingIterate]
  · simp [computes_limit_iff h₂, fastGrowing_iff_of_limit h₂, computes_adjoin_iff (r := ⟪α, k⟫ ∷ r)]
    rfl

/-- [Som95, Theorem 5.3] -/
lemma fastGrowingIterate_succ_iff :
    FastGrowingIterate α (k + 1) x y ↔ ∃ z, FastGrowing α x z ∧ FastGrowingIterate α k z y :=
  FastGrowing.computes_adjoin_succ_iff

lemma Computes.lt (h : Computes (e ∷ r) x y) (he : π₂ e ≠ 0) (hx : x ≠ 0) : x < y := by
  have key (i : V) : x < π₂ (run ⟪e ∷ r, x⟫ i) ∨ (π₁ run ⟪e ∷ r, x⟫ i ≠ 0 ∧
      π₂ (fstIdx (π₁ (run ⟪e ∷ r, x⟫ i))) ≠ 0 ∧ π₂ (run ⟪e ∷ r, x⟫ i) = x) := by
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp [he]
    case succ i ih =>
      rcases ih with (ih | ⟨hs, hk, hxi⟩)
      · left
        exact lt_of_lt_of_le ih (by simpa using le_pi₂_step (run ⟪e ∷ r, x⟫ i))
      obtain ⟨f, v, hfv⟩ := (nil_or_adjoin _).resolve_left hs
      obtain ⟨j, hj⟩ := (zero_or_succ (π₂ f)).resolve_left (by simpa [hfv] using hk)
      have hrun : run ⟪e ∷ r, x⟫ i = ⟪⟪π₁ f, j + 1⟫ ∷ v, x⟫ := calc
        _ = ⟪π₁ (run ⟪e ∷ r, x⟫ i), π₂ (run ⟪e ∷ r, x⟫ i)⟫ := (pair_unpair _).symm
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

/-- [Som95, Proposition 5.4] -/
lemma FastGrowingIterate.lt (h : FastGrowingIterate α k x y) (hk : k ≠ 0) (hx : x ≠ 0) : x < y :=
  Computes.lt h (by simpa using hk) hx

/-- [Som95, Proposition 5.4] -/
lemma FastGrowing.lt (h : FastGrowing α x y) (hx : x ≠ 0) : x < y :=
  FastGrowingIterate.lt h one_ne_zero hx

lemma FastGrowingIterate.le (h : FastGrowingIterate α k x y) : x ≤ y := Computes.le h

lemma FastGrowing.le (h : FastGrowing α x y) : x ≤ y := Computes.le h

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
