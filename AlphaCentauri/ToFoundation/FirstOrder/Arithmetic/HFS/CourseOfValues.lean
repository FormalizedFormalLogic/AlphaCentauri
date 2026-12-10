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

end CourseOfValues

end FFL.FirstOrder.Arithmetic
