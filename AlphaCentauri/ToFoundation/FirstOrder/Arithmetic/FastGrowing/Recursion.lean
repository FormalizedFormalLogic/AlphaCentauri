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
      exact eq_pair_of_pi₁_eq hn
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
      have h' : run ⟪?[e], x⟫ n = ⟪0, π₂ (run ⟪?[e], x⟫ n)⟫ := eq_pair_of_pi₁_eq hn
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

/-- `FastGrowingIterate α k x y` states $F_\alpha^k(x) = y$, as the run of the machine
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

/-- $F_0(x) = x + 1$.
- [Som95, Theorem 5.3] -/
lemma fastGrowing_zero_iff : FastGrowing (0 : V) x y ↔ y = x + 1 := by
  rw [fastGrowing_iff_computes, computes_zero_succ_iff, computes_adjoin_zero_iff,
    computes_nil_iff]

/-- $F_\alpha(x) = F_{\{\alpha\}(x)}^x(x)$ at a successor `α`.
- [Som95, Theorem 5.3] -/
lemma fastGrowing_iff_of_succ (h : π₁ fundamentalSequence x α = 1) :
    FastGrowing α x y ↔ FastGrowingIterate (stepDown x α) x x y := by
  rw [fastGrowing_iff_computes, computes_succ_iff h, computes_push_iff]
  exact Iff.rfl

/-- $F_\alpha(x) = F_{\{\alpha\}(x)}(x)$ at a limit `α`.
- [Som95, Theorem 5.3] -/
lemma fastGrowing_iff_of_limit (h : π₁ fundamentalSequence x α = 2) :
    FastGrowing α x y ↔ FastGrowing (stepDown x α) x y := by
  rw [fastGrowing_iff_computes, computes_limit_iff h, computes_push_iff]
  exact Iff.rfl

/-- $F_\alpha^{k + 1}(x) = F_\alpha^k(F_\alpha(x))$.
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

/-- $x < F_\alpha^k(x)$ for $k, x > 0$.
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

/-- $x < F_\alpha(x)$ for $x > 0$.
- [Som95, Proposition 5.4] -/
lemma FastGrowing.lt (h : FastGrowing α x y) (hx : x ≠ 0) : x < y :=
  FastGrowingIterate.lt h one_ne_zero hx

lemma FastGrowingIterate.le (h : FastGrowingIterate α k x y) : x ≤ y := Computes.le h

lemma FastGrowing.le (h : FastGrowing α x y) : x ≤ y := Computes.le h

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
