module

public import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-!
# Course-of-values recursion in models of $\mathsf{I}\Sigma_1$
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace CourseOfValues

structure Blueprint (k : ℕ) where
  /-- `p.val.Evalb (y :> T :> n :> v)` states that `y` is the value at `n`, where `T` is the
  sequence of the values below `n`. -/
  val : 𝚺ᴬ₁.Semisentence (k + 3)

namespace Blueprint

variable {k : ℕ} (p : Blueprint k)

def prBlueprint : PR.Blueprint k where
  zero := .mkSigma “T. T = 0”
  succ := .mkSigma “T' T n. ∃ y, !p.val y T n ⋯ ∧ !seqConsDef T' T y”

def resultDef : 𝚺ᴬ₁.Semisentence (k + 2) := .mkSigma
  “y n. ∃ T, !p.prBlueprint.resultDef T (n + 1) ⋯ ∧ !znthDef y T n”

end Blueprint

variable (V)

structure Construction {k : ℕ} (p : Blueprint k) where
  /-- `c.val v n T` is the value at `n`, where `T` is the sequence of the values below `n`. -/
  val : (Fin k → V) → V → V → V
  val_defined : 𝚺ᴬ₁.DefinedFunction (fun w ↦ val (w ·.succ.succ) (w 1) (w 0)) p.val

variable {V}

namespace Construction

variable {k : ℕ} {p : Blueprint k} (c : Construction V p) (v : Fin k → V)

noncomputable def prConstruction : PR.Construction V p.prBlueprint where
  zero _ := ∅
  succ v n T := T ⁀' c.val v n T
  zero_defined := .mk fun w ↦ by simp [Blueprint.prBlueprint, emptyset_def]
  succ_defined := .mk fun w ↦ by simp [Blueprint.prBlueprint, c.val_defined.iff]

/-- The sequence of the values below `n`. -/
noncomputable def table (n : V) : V := c.prConstruction.result v n

/-- The value of the recursion at `n`. -/
noncomputable def result (n : V) : V := znth (c.table v (n + 1)) n

variable {v}

@[simp]
lemma table_zero : c.table v 0 = ∅ := c.prConstruction.result_zero v

lemma table_succ (n : V) : c.table v (n + 1) = c.table v n ⁀' c.val v n (c.table v n) :=
  c.prConstruction.result_succ v n

lemma table_definable : 𝚺ᴬ₁-Function₁ (c.table v) :=
  ⟨p.prBlueprint.resultDef.rew (Rew.embSubsts (#0 :> #1 :> fun i ↦ &(v i))), by
    intro w
    simp [table, c.prConstruction.result_defined_iff]⟩

lemma table_seq (n : V) : Seq (c.table v n) ∧ lh (c.table v n) = n := by
  induction n using ISigma1.sigma1_succ_induction
  · exact Bounding.HierarchySymbol.DefinableRel.comp (P := fun t n ↦ Seq t ∧ lh t = n)
      (by definability) c.table_definable (by definability)
  case zero => simp
  case succ n ih =>
    rw [c.table_succ]
    exact ⟨ih.1.seqCons _, by simp [ih.1, ih.2]⟩

lemma mem_table_succ (n : V) : ⟪n, c.val v n (c.table v n)⟫ ∈ c.table v (n + 1) := by
  have h := Seq.mem_seqCons (c.table v n) (c.val v n (c.table v n))
  rwa [(c.table_seq n).2, ← c.table_succ] at h

lemma result_eq (n : V) : c.result v n = c.val v n (c.table v n) :=
  (c.table_seq (n + 1)).1.znth_eq_of_mem (c.mem_table_succ n)

lemma table_subset {m n : V} (h : m ≤ n) : c.table v m ⊆ c.table v n := by
  induction n using ISigma1.sigma1_succ_induction
  · exact Bounding.HierarchySymbol.Definable.imp (by definability)
      (Bounding.HierarchySymbol.DefinableRel.comp (P := (· ⊆ ·)) (by definability)
        (by definability) c.table_definable)
  case zero => simp_all
  case succ n ih =>
    rcases h.lt_or_eq with (h | rfl)
    · rw [c.table_succ]
      exact subset_trans (ih (lt_succ_iff_le.mp h)) (Seq.subset_seqCons _ _)
    · rfl

lemma znth_table {m n : V} (hm : m < n) : znth (c.table v n) m = c.result v m :=
  (c.table_seq n).1.znth_eq_of_mem <|
    c.table_subset (succ_le_iff_lt.mpr hm) (c.result_eq m ▸ c.mem_table_succ m)

lemma result_defined : 𝚺ᴬ₁.DefinedFunction (fun w ↦ c.result (w ·.succ) (w 0)) p.resultDef :=
  .mk fun w ↦ by simp [Blueprint.resultDef, result, table, c.prConstruction.result_defined_iff]

end Construction

/-! ## Recursion on two positions below the argument with a definable step -/

namespace TreeRec

/-- The value at `x` of the table `T` of the values below `i`, and `0` when `x` is not below `i`. -/
noncomputable def below (T i x : V) : V := if x < i then znth T x else 0

def _root_.FFL.FirstOrder.Arithmetic.treeRecBelowDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y T i x. (x < i ∧ !znthDef y T x) ∨ (¬x < i ∧ y = 0)”

instance below_defined : 𝚺ᴬ₁-Function₃ (below : V → V → V → V) via treeRecBelowDef :=
  .mk fun v ↦ by
    by_cases h : v 3 < v 2 <;> simp [treeRecBelowDef, below, h]

instance below_definable : 𝚺ᴬ₁-Function₃ (below : V → V → V → V) := below_defined.to_definable

variable (l r : V → V) (step : V → V → V → V)

/-- `T` lists the values below `n` of the recursion whose value at `i` is `step i` applied to
the values at `l i` and `r i`. -/
def IsTable (n T : V) : Prop :=
  Seq T ∧ lh T = n ∧ ∀ i < n, znth T i = step i (below T i (l i)) (below T i (r i))

variable [𝚺ᴬ₁-Function₁ l] [𝚺ᴬ₁-Function₁ r] [𝚺ᴬ₁-Function₃ step]

instance isTable_definable : 𝚺ᴬ₁-Relation (IsTable l r step) := by
  unfold IsTable
  definability

variable {l r step}

private lemma znth_seqCons_of_lt {T z i : V} (hT : Seq T) (hi : i < lh T) :
    znth (T ⁀' z) i = znth T i :=
  (hT.seqCons z).znth_eq_of_mem (Seq.subset_seqCons _ _ (hT.znth hi))

private lemma below_seqCons {T z i x : V} (hT : Seq T) (hi : i ≤ lh T) :
    below (T ⁀' z) i x = below T i x := by
  by_cases hx : x < i
  · simp [below, hx, znth_seqCons_of_lt hT (lt_of_lt_of_le hx hi)]
  · simp [below, hx]

variable (l r step) in
lemma exists_isTable (n : V) : ∃ T, IsTable l r step n T := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => exact ⟨∅, by simp [IsTable]⟩
  case succ n ih =>
    obtain ⟨T, hT, hlh, hval⟩ := ih
    use T ⁀' step n (below T n (l n)) (below T n (r n))
    refine ⟨hT.seqCons _, by simp [hT, hlh], ?_⟩
    intro i hi
    rw [below_seqCons hT (by simpa [hlh] using lt_succ_iff_le.mp hi),
      below_seqCons hT (by simpa [hlh] using lt_succ_iff_le.mp hi)]
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with (hi | rfl)
    · rw [znth_seqCons_of_lt hT (by simpa [hlh] using hi)]
      exact hval i hi
    · rw [← hlh]
      exact (hT.seqCons _).znth_eq_of_mem (Seq.mem_seqCons T _)

omit [𝚺ᴬ₁-Function₁ l] [𝚺ᴬ₁-Function₁ r] [𝚺ᴬ₁-Function₃ step] in
lemma IsTable.znth_eq {n n' T T' : V} (hT : IsTable l r step n T) (hT' : IsTable l r step n' T') :
    ∀ i, i < n → i < n' → znth T i = znth T' i := by
  intro i
  induction i using ISigma1.sigma1_order_induction
  · definability
  case ind i ih =>
    intro hi hi'
    have hb : ∀ x, below T i x = below T' i x := by
      intro x
      by_cases hx : x < i
      · simp [below, hx, ih x hx (lt_trans hx hi) (lt_trans hx hi')]
      · simp [below, hx]
    rw [hT.2.2 i hi, hT'.2.2 i hi', hb, hb]

variable (l r step) in
/-- The value at `x` of the recursion whose value at `i` is `step i` applied to the values at
`l i` and `r i`, a position not below `i` contributing `0`. -/
noncomputable def result (x : V) : V :=
  znth (Classical.choose (exists_isTable l r step (x + 1))) x

lemma IsTable.znth_eq_result {n T x : V} (hT : IsTable l r step n T) (hx : x < n) :
    znth T x = result l r step x :=
  hT.znth_eq (Classical.choose_spec (exists_isTable l r step (x + 1))) x hx (by simp)

lemma result_eq (x : V) :
    result l r step x = step x (if l x < x then result l r step (l x) else 0)
      (if r x < x then result l r step (r x) else 0) := by
  have hT := Classical.choose_spec (exists_isTable l r step (x + 1))
  have hb : ∀ y, below (Classical.choose (exists_isTable l r step (x + 1))) x y =
      if y < x then result l r step y else 0 := by
    intro y
    by_cases hy : y < x
    · simp [below, hy, hT.znth_eq_result (lt_trans hy (by simp))]
    · simp [below, hy]
  rw [result, hT.2.2 x (by simp), hb, hb]

lemma result_eq_of_lt {x : V} (hl : l x < x) (hr : r x < x) :
    result l r step x = step x (result l r step (l x)) (result l r step (r x)) := by
  rw [result_eq]
  simp [hl, hr]

instance result_definable : 𝚺ᴬ₁-Function₁ (result l r step) := by
  apply Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v ↦ ∃ T, IsTable l r step (v 1 + 1) T ∧ v 0 = znth T (v 1))
  · definability
  · intro v
    constructor
    · intro h
      exact ⟨_, Classical.choose_spec (exists_isTable l r step (v 1 + 1)), h⟩
    · rintro ⟨T, hT, h⟩
      simpa [h] using hT.znth_eq_result (x := v 1) (by simp)

end TreeRec

end CourseOfValues

end FFL.FirstOrder.Arithmetic
