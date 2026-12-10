module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.FastGrowing.Recursion

/-!
# Monotonicity of the fast-growing hierarchy in models of $\mathsf{I}\Sigma_1$

The run of the machine `FastGrowing.step` on a smaller argument is simulated step by step by the
run on a larger one.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

namespace FastGrowing

variable {s t e f x y α β β' k k' : V}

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
  by_cases h : (EntryLE e f ∧ embedsIndicator s t = 1) ∨ embedsIndicator (e ∷ s) t = 1
  · simp [embedsAux, h]
  · simp only [embedsAux, adjoin_ne_zero, ↓reduceIte, fstIdx_adjoin, sndIdx_adjoin, h]
    simp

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

lemma stepsDown_stepDown_of_limit (hα : NF α) (hxy : x ≤ y) (h : π₁ fundamentalSequence x α = 2) :
    StepsDown y (stepDown y α) (stepDown x α) := by
  have hα₀ : α ≠ 0 := by
    rintro rfl
    simp [fundamentalSequence_zero] at h
  exact (stepsDown_stepDown_of_le hα hxy).stepDown (hα.stepDown hα₀ x).2.ne.symm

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
      exact dominates_of_stepsDown hxy le_rfl hy hd hab
        (stepsDown_stepDown_of_limit hα hxy h₂) hrest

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

variable {c d X Y : V}

lemma exists_run_dominates (h : Dominates c d) (N : V) :
    ∃ m ≤ N, Dominates (run c m) (run d N) := by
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

/-- A dominated configuration ends no later and with no larger value. -/
lemma Dominates.reaches (h : Dominates c d) (hd : Reaches d ⟪0, Y⟫) :
    ∃ X ≤ Y, Reaches c ⟪0, X⟫ := by
  obtain ⟨N, hN⟩ := hd
  obtain ⟨m, -, hm⟩ := exists_run_dominates h N
  rw [hN] at hm
  simp only [Dominates, pi₂_pair, pi₁_pair] at hm
  obtain ⟨hXY, h₀ | ⟨β, s, β', k, t, -, h₀, -⟩⟩ := hm
  · use π₂ (run c m)
    constructor
    · exact hXY
    · use m
      have e := pair_unpair (run c m)
      rw [embeds_zero_right_iff.mp h₀] at e
      exact e.symm
  · simp at h₀

end dominates

end FastGrowing

open FastGrowing

variable {x y Y n α β k k' : V}

/-- $F_\alpha^k(x)$ is monotone in `x` and `k`.
- [Fre15, Lemma 3.8] -/
lemma FastGrowingIterate.mono (hα : NF α) (hxy : x ≤ y) (hk : k ≤ k')
    (h : FastGrowingIterate α k' y Y) : ∃ X ≤ Y, FastGrowingIterate α k x X := by
  have hd : Dominates ⟪⟪α, k⟫ ∷ 0, x⟫ ⟪⟪α, k'⟫ ∷ 0, y⟫ :=
    dominates_of_embeds hxy <| Embeds.adjoin (entryLE_pair hk hα) (embeds_zero_left 0)
  exact hd.reaches h

/-- $F_\alpha$ is monotone.
- [Fre15, Lemma 3.8] -/
lemma FastGrowing.mono (hα : NF α) (hxy : x ≤ y) (h : FastGrowing α y Y) :
    ∃ X ≤ Y, FastGrowing α x X :=
  FastGrowingIterate.mono hα hxy le_rfl h

/-- $F_\alpha(n)$ bounds $F_\beta(n)$ when `α` steps down to `β` at `n`.
- [Fre15, Lemma 3.8] -/
lemma FastGrowing.of_stepsDown (hβ : NF β) (hn : n ≠ 0) (hsd : StepsDown n α β)
    (h : FastGrowing α n Y) : ∃ Z ≤ Y, FastGrowing β n Z := by
  by_cases hab : β = α
  · subst hab
    use Y
  · have hn' : 1 ≤ n := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hn)
    exact (dominates_of_stepsDown le_rfl le_rfl hn' hβ hab hsd (embeds_zero_left 0)).reaches h

/-- If $F_\alpha$ is total then so is $F_\beta$ for every normal form $\beta < \alpha$.
- [Som95, Proposition 5.4] -/
lemma FastGrowing.total_of_lt (hα : NF α) (hβ : NF β) (h : Lt β α)
    (htot : ∀ x, ∃ y, FastGrowing α x y) (x : V) : ∃ y, FastGrowing β x y := by
  obtain ⟨Y, hY⟩ := htot (x + β + 1)
  obtain ⟨Z, -, hZ⟩ := FastGrowing.of_stepsDown hβ (by simp)
    (stepsDown_of_lt hα hβ h (le_trans le_add_self le_self_add)) hY
  obtain ⟨X, -, hX⟩ := FastGrowing.mono hβ (le_trans le_self_add le_self_add) hZ
  use X

/-- If $K = F_\alpha(k)$ with $k \ge 3$ and `α` steps down at `k` to $\beta + 1$, then
$F_\beta(k) < K$, and $F_\beta(k') < K$ for every $k' \le F_\beta(k)$.
- [Fre15, Lemma 3.9] -/
lemma FastGrowing.lt_of_stepsDown_succ {K : V} (hα : NF α) (hβ : NF β) (hk : 3 ≤ k)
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

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
