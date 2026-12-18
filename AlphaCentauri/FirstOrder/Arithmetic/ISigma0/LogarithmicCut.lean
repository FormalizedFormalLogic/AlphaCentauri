module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.Shortening
public import AlphaCentauri.FirstOrder.Arithmetic.Exponential.Iterated
/-! # Logarithmic cuts in models of `𝗜𝚺₀` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

namespace ClosedCut

/-- The closed cut obtained by shortening the elements `x` with `2 ^ x` in `I`. -/
def log (I : ClosedCut M) : ClosedCut M :=
  closedCutOfInductive {x | ∃ y ∈ I.carrier, Exponential x y} <| by
    constructor
    · use 1, I.one_mem
      simp
    · rintro x ⟨y, hy, hxy⟩
      use 2 * y, two_mul y ▸ I.add_mem hy hy, Exponential.succ hxy

lemma exists_exponential_of_mem_log {I : ClosedCut M} {x : M} (hx : x ∈ I.log.carrier) :
    ∃ y ∈ I.carrier, Exponential x y := by
  unfold log at hx
  exact closedCutOfInductive_subset _ hx

lemma exists_iteratedExponential_of_mem_log_iterate (m : ℕ) {I : ClosedCut M} {x : M}
    (hx : x ∈ (log^[m] I).carrier) : ∃ y ∈ I.carrier, IteratedExponential m x y := by
  induction m generalizing I with
  | zero =>
    use x, hx
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hx
    obtain ⟨y, hy, hxy⟩ := ih hx
    obtain ⟨z, hz, hyz⟩ := exists_exponential_of_mem_log hy
    use z, hz
    exact IteratedExponential.succ_iff.mpr ⟨y, hxy, hyz⟩

end ClosedCut

/-- The formula defining `I.log` for the closed cut `I` defined by `φ`. -/
def logFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  cutClosureFormula “x. ∃ y, !exponentialDef x y ∧ !φ y”

lemma setOf_logFormula {φ : ArithmeticSemisentence 1} {I : ClosedCut M}
    (h : {x : M | M ⊧/![x] φ} = I.carrier) : {x : M | M ⊧/![x] (logFormula φ)} = I.log.carrier := by
  have h' (y : M) : M ⊧/![y] φ ↔ y ∈ I.carrier := Set.ext_iff.mp h y
  rw [logFormula, setOf_cutClosureFormula]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, ← h']
  simp [Exponential.defined.iff, and_comm]

lemma setOf_logFormula_iterate (m : ℕ) {φ : ArithmeticSemisentence 1} {I : ClosedCut M}
    (h : {x : M | M ⊧/![x] φ} = I.carrier) :
    {x : M | M ⊧/![x] (logFormula^[m] φ)} = (ClosedCut.log^[m] I).carrier := by
  induction m generalizing φ I with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (setOf_logFormula h)

/-- `φ` defines a closed cut in every model of `𝗜𝚺₀`. -/
def IsClosedCutFormula (φ : ArithmeticSemisentence 1) : Prop :=
  ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀],
    ∃ I : ClosedCut M, {x : M | M ⊧/![x] φ} = I.carrier

namespace IsClosedCutFormula

lemma verum : IsClosedCutFormula ⊤ := by
  intro M _ _
  use ClosedCut.univ M
  ext x
  simp [ClosedCut.univ]

variable {φ : ArithmeticSemisentence 1}

lemma logFormula_iterate (hφ : IsClosedCutFormula φ) (m : ℕ) :
    IsClosedCutFormula (logFormula^[m] φ) := by
  intro M _ _
  obtain ⟨I, hI⟩ := hφ M
  use ClosedCut.log^[m] I, setOf_logFormula_iterate m hI

lemma exists_iteratedExponential (hφ : IsClosedCutFormula φ) (m : ℕ) {M : Type} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {x : M} (hx : M ⊧/![x] (logFormula^[m] φ)) :
    ∃ y, IteratedExponential m x y ∧ M ⊧/![y] φ := by
  obtain ⟨I, hI⟩ := hφ M
  have hx : x ∈ (ClosedCut.log^[m] I).carrier := setOf_logFormula_iterate m hI ▸ hx
  obtain ⟨y, hy, hxy⟩ := ClosedCut.exists_iteratedExponential_of_mem_log_iterate m hx
  use y, hxy
  exact (Set.ext_iff.mp hI y).mpr hy

end IsClosedCutFormula

end FFL.FirstOrder.Arithmetic
