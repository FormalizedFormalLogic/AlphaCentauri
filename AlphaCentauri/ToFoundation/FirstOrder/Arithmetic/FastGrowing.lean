module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation

/-!
# The fast-growing hierarchy in models of $\mathsf{I}\Sigma_1$

The graph of `ONote.fastGrowing` as a $\Sigma_1$ relation, through the runs of a stack machine.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

namespace FastGrowing

variable {s t u x y α k d r n m : V}

/-- The step of the machine from the stack `⟪α, k⟫ ∷ r` with argument `x`. -/
noncomputable def stepAdjoin (x α k r : V) : V :=
  if k = 0 then ⟪r, x⟫
  else if π₁ (fundamentalSequence x α) = 0 then ⟪⟪α, k - 1⟫ ∷ r, x + 1⟫
  else
    ⟪⟪π₂ (fundamentalSequence x α), if π₁ (fundamentalSequence x α) = 1 then x else 1⟫ ∷
      ⟪α, k - 1⟫ ∷ r, x⟫

/-- The step of the machine computing the fast-growing hierarchy. A state `⟪s, x⟫` consists of an
argument `x` and a stack `s` of entries `⟪α, k⟫`, each standing for the `k`-th iterate of
$F_\alpha$; the entry on top is applied first, and the states with the empty stack are fixed. -/
noncomputable def step (s : V) : V :=
  if π₁ s = 0 then s
  else stepAdjoin (π₂ s) (π₁ (fstIdx (π₁ s))) (π₂ (fstIdx (π₁ s))) (sndIdx (π₁ s))

@[simp]
lemma step_nil (x : V) : step ⟪0, x⟫ = ⟪0, x⟫ := by simp [step]

@[simp]
lemma step_adjoin_zero (α r x : V) : step ⟪⟪α, 0⟫ ∷ r, x⟫ = ⟪r, x⟫ := by
  simp [step, stepAdjoin]

lemma step_of_zero (h : fundamentalSequence x α = ⟪0, 0⟫) :
    step ⟪⟪α, k + 1⟫ ∷ r, x⟫ = ⟪⟪α, k⟫ ∷ r, x + 1⟫ := by
  simp [step, stepAdjoin, h]

lemma step_of_succ (h : fundamentalSequence x α = ⟪1, d⟫) :
    step ⟪⟪α, k + 1⟫ ∷ r, x⟫ = ⟪⟪d, x⟫ ∷ ⟪α, k⟫ ∷ r, x⟫ := by
  simp [step, stepAdjoin, h]

lemma step_of_limit (h : fundamentalSequence x α = ⟪2, d⟫) :
    step ⟪⟪α, k + 1⟫ ∷ r, x⟫ = ⟪⟪d, 1⟫ ∷ ⟪α, k⟫ ∷ r, x⟫ := by
  simp [step, stepAdjoin, h]

def _root_.FFL.FirstOrder.Arithmetic.fastGrowingStepDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “t s. ∃ st, !pi₁Def st s ∧ ∃ x, !pi₂Def x s ∧
    ((st = 0 ∧ t = s) ∨
     (st ≠ 0 ∧ ∃ e, !fstIdxDef e st ∧ ∃ r, !sndIdxDef r st ∧ ∃ α, !pi₁Def α e ∧ ∃ k, !pi₂Def k e ∧
      ((k = 0 ∧ !pairDef t r x) ∨
       (k ≠ 0 ∧ ∃ f, !fundamentalSequenceDef f x α ∧ ∃ j, !pi₁Def j f ∧ ∃ d, !pi₂Def d f ∧
        ∃ k', !subDef k' k 1 ∧ ∃ p, !pairDef p α k' ∧ ∃ b, !adjoinDef b p r ∧
        ((j = 0 ∧ !pairDef t b (x + 1)) ∨
         (j = 1 ∧ ∃ q, !pairDef q d x ∧ ∃ c, !adjoinDef c q b ∧ !pairDef t c x) ∨
         (j ≠ 0 ∧ j ≠ 1 ∧ ∃ q, !pairDef q d 1 ∧ ∃ c, !adjoinDef c q b ∧ !pairDef t c x))))))”

instance step_defined : 𝚺ᴬ₁-Function₁ (step : V → V) via fastGrowingStepDef := .mk fun v ↦ by
  simp only [fastGrowingStepDef, step, stepAdjoin]
  by_cases h₀ : π₁ (v 1) = 0
  · simp [h₀]
  by_cases hk : π₂ (fstIdx (π₁ (v 1))) = 0
  · simp [h₀, hk]
  by_cases hj₀ : π₁ (fundamentalSequence (π₂ (v 1)) (π₁ (fstIdx (π₁ (v 1))))) = 0
  · simp [h₀, hk, hj₀]
  by_cases hj₁ : π₁ (fundamentalSequence (π₂ (v 1)) (π₁ (fstIdx (π₁ (v 1))))) = 1
  · simp [h₀, hk, hj₁]
  · simp [h₀, hk, hj₀, hj₁]

instance step_definable : 𝚺ᴬ₁-Function₁ (step : V → V) := step_defined.to_definable

def runBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “t s. t = s”
  succ := .mkSigma “t u n s. !fastGrowingStepDef t u”

noncomputable def runConstruction : PR.Construction V runBlueprint where
  zero v := v 0
  succ _ _ u := step u
  zero_defined := .mk fun v ↦ by simp [runBlueprint]
  succ_defined := .mk fun v ↦ by
    simp only [runBlueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp [Semiformula.eval_substs, step_defined.iff]

/-- The state after `n` steps from `s`. -/
noncomputable def run (s n : V) : V := runConstruction.result ![s] n

@[simp]
lemma run_zero (s : V) : run s 0 = s := runConstruction.result_zero ![s]

@[simp]
lemma run_succ (s n : V) : run s (n + 1) = step (run s n) := runConstruction.result_succ ![s] n

def _root_.FFL.FirstOrder.Arithmetic.fastGrowingRunDef : 𝚺ᴬ₁.Semisentence 3 :=
  runBlueprint.resultDef.rew (Rew.subst ![#0, #2, #1])

instance run_defined : 𝚺ᴬ₁-Function₂ (run : V → V → V) via fastGrowingRunDef := .mk fun v ↦ by
  simp [fastGrowingRunDef, run, runConstruction.result_defined.iff, Matrix.fun_eq_vec_one]

instance run_definable : 𝚺ᴬ₁-Function₂ (run : V → V → V) := run_defined.to_definable

lemma run_one (s : V) : run s 1 = step s := by simpa using run_succ s 0

lemma run_add (s n m : V) : run s (n + m) = run (run s n) m := by
  induction m using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ m ih => rw [← add_assoc, run_succ, run_succ, ih]

@[simp]
lemma run_nil (x n : V) : run ⟪0, x⟫ n = ⟪0, x⟫ := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [ih]

/-- `s` reaches `t` in finitely many steps. -/
def Reaches (s t : V) : Prop := ∃ n, run s n = t

@[refl]
lemma Reaches.refl (s : V) : Reaches s s := ⟨0, by simp⟩

lemma Reaches.trans (h₁ : Reaches s t) (h₂ : Reaches t u) : Reaches s u := by
  obtain ⟨n, rfl⟩ := h₁
  obtain ⟨m, rfl⟩ := h₂
  exact ⟨n + m, run_add s n m⟩

lemma Reaches.of_step (h : Reaches (step s) t) : Reaches s t :=
  Reaches.trans ⟨1, run_one s⟩ h

lemma Reaches.nil_unique (h₁ : Reaches s ⟪0, x⟫) (h₂ : Reaches s ⟪0, y⟫) : x = y := by
  obtain ⟨n, hn⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  rcases le_total n m with (h | h)
  · obtain ⟨m, rfl⟩ := exists_add_of_le h
    simpa [run_add, hn] using hm
  · obtain ⟨n, rfl⟩ := exists_add_of_le h
    simpa [run_add, hm] using hn.symm

end FastGrowing

open FastGrowing

/-- `FastGrowing α x y` states $F_\alpha(x) = y$ for the fast-growing hierarchy
`ONote.fastGrowing`, as the run of the machine `FastGrowing.step` from the stack `?[⟪α, 1⟫]` and
the argument `x` to the empty stack and `y`. -/
def FastGrowing (α x y : V) : Prop := Reaches ⟪?[⟪α, 1⟫], x⟫ ⟪0, y⟫

lemma FastGrowing.unique {α x y y' : V} (h : FastGrowing α x y) (h' : FastGrowing α x y') :
    y = y' :=
  Reaches.nil_unique h h'

end OrdinalNotation

open OrdinalNotation

/-- The $\Sigma_1$ formula `fastGrowingDef y α x` defining $F_\alpha(x) = y$. -/
def fastGrowingDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y α x. ∃ p, !pairDef p α 1 ∧ ∃ st, !adjoinDef st p 0 ∧ ∃ s, !pairDef s st x ∧
    ∃ t, !pairDef t 0 y ∧ ∃ n, !fastGrowingRunDef t s n”

instance fastGrowing_defined :
    𝚺ᴬ₁.Defined (fun v : Fin 3 → V ↦ FastGrowing (v 1) (v 2) (v 0)) fastGrowingDef :=
  .mk fun v ↦ by simp [fastGrowingDef, FastGrowing, FastGrowing.Reaches, eq_comm]

instance fastGrowing_definable : 𝚺ᴬ₁-Relation₃ (FastGrowing : V → V → V → Prop) :=
  ⟨fastGrowingDef.rew (Rew.embSubsts ![#2, #0, #1]), by
    intro v; simp [fastGrowing_defined.iff]⟩

namespace OrdinalNotation

open FastGrowing

lemma reaches_quote (o : ONote) (k x : ℕ) (r : V) :
    Reaches (⟪⟪⌜o⌝, (k : V)⟫ ∷ r, (x : V)⟫ : V) ⟪r, ((ONote.fastGrowing o)^[k] x : ℕ)⟫ := by
  induction o using (InvImage.wf ONote.repr Ordinal.lt_wf).induction generalizing k x r with
  | _ o ih =>
  induction k generalizing x r with
  | zero =>
    apply Reaches.of_step
    simpa using Reaches.refl (⟪r, (x : V)⟫ : V)
  | succ k ihk =>
    have hfs := ONote.fundamentalSequence_has_prop o
    rcases h : o.fundamentalSequence with (⟨_ | a⟩ | f) <;> rw [h] at hfs
    · have := fundamentalSequence_quote (V := V) x o
      rw [h] at this
      apply Reaches.of_step
      rw [Nat.cast_succ, step_of_zero (by simpa [quoteFundamentalSequence] using this)]
      simpa [Function.iterate_succ_apply, ONote.fastGrowing_zero' o h] using ihk (x + 1) r
    · have := fundamentalSequence_quote (V := V) x o
      rw [h] at this
      apply Reaches.of_step
      rw [Nat.cast_succ, step_of_succ (by simpa [quoteFundamentalSequence] using this)]
      have ha : a < o := by rw [ONote.lt_def, hfs.1]; exact Order.lt_succ _
      refine (ih a ha x x _).trans ?_
      simpa [Function.iterate_succ_apply, ONote.fastGrowing_succ o h] using ihk _ r
    · have := fundamentalSequence_quote (V := V) x o
      rw [h] at this
      apply Reaches.of_step
      rw [Nat.cast_succ, step_of_limit (by simpa [quoteFundamentalSequence] using this)]
      refine (by simpa using ih (f x) (hfs.2.1 x).2.1 1 x _ :
        Reaches (⟪⟪⌜f x⌝, 1⟫ ∷ ⟪⌜o⌝, (k : V)⟫ ∷ r, (x : V)⟫ : V)
          ⟪⟪⌜o⌝, (k : V)⟫ ∷ r, ((ONote.fastGrowing (f x) x : ℕ) : V)⟫).trans ?_
      simpa [Function.iterate_succ_apply, ONote.fastGrowing_limit o h] using ihk _ r

lemma fastGrowing_quote_iff (o : ONote) (x : ℕ) {y : V} :
    FastGrowing (⌜o⌝ : V) (x : V) y ↔ y = (ONote.fastGrowing o x : ℕ) := by
  have h : FastGrowing (⌜o⌝ : V) (x : V) (ONote.fastGrowing o x : ℕ) := by
    simpa [FastGrowing] using reaches_quote (V := V) o 1 x 0
  exact ⟨fun h' ↦ h'.unique h, by rintro rfl; exact h⟩

end OrdinalNotation

lemma eval_fastGrowingDef (o : ONote) (x y : ℕ) :
    fastGrowingDef.val.Evalb ![y, ONote.encodeONote o, x] ↔ y = ONote.fastGrowing o x := by
  simpa [quote_def] using (fastGrowing_quote_iff (V := ℕ) o x (y := y))

/-- The sentence $\forall x\, \exists y\, F_\alpha(x) = y$ for the code $\alpha$ of `o`. -/
def fastGrowingTotal (o : ONote) : ArithmeticSentence :=
  “∀ x, ∃ y, !fastGrowingDef.val y ↑(ONote.encodeONote o) x”

lemma models_fastGrowingTotal_iff (o : ONote) :
    V↓[ℒₒᵣ] ⊧ fastGrowingTotal o ↔ ∀ x : V, ∃ y, FastGrowing (⌜o⌝ : V) x y := by
  simp [fastGrowingTotal, models_iff, quote_def, numeral_eq_natCast]

lemma nat_models_fastGrowingTotal (o : ONote) : ℕ↓[ℒₒᵣ] ⊧ fastGrowingTotal o := by
  apply (models_fastGrowingTotal_iff o).mpr
  intro x
  use ONote.fastGrowing o x
  simpa using (fastGrowing_quote_iff (V := ℕ) o x).mpr rfl

end FFL.FirstOrder.Arithmetic
