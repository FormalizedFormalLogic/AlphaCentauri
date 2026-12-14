import BoundedPrimes.Block

/-!
Fixed-depth iteration as in §1.1. Pack only the states at the boundaries of
blocks. The graph for each whole block, and for the final partial block, is
the graph already obtained at the previous standard depth.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {R : V → V → V → Prop} {I : V → V → V → V → Prop}
variable {k S K n h : V}

/-- One step at the next level runs a complete inner block of n steps. -/
def Jump (I : V → V → V → V → Prop) (n a t x y : V) : Prop :=
  I (a + n * t) n x y

instance jump_definable [𝚺ᴬ₀.DefinableRel₄ I] (n a : V) :
    𝚺ᴬ₀.DefinableRel₃ (Jump I n a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Jump
  definability

/-- Whole-block boundary states, uniformly in the initial time. -/
def Boundary (I : V → V → V → V → Prop) (k S K n a q x v : V) : Prop :=
  Block (Jump I n a) k S K 0 q x v

instance boundary_definable [𝚺ᴬ₀.DefinableRel₄ I] (k S K n : V) :
    𝚺ᴬ₀.DefinableRel₄ (Boundary I k S K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Boundary Block BlockRun Jump
  definability

/-- Run j / n complete blocks and j % n further steps. -/
def ComposeBlocks (I : V → V → V → V → Prop) (k S K n a j x y : V) : Prop :=
  ∃ v < S, Boundary I k S K n a (j / n) x v ∧
    I (a + n * (j / n)) (j % n) v y

instance compose_definable [𝚺ᴬ₀.DefinableRel₄ I] (k S K n : V) :
    𝚺ᴬ₀.DefinableRel₄ (ComposeBlocks I k S K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ComposeBlocks
  definability

lemma Iteration.jumps [𝚺ᴬ₀.DefinableRel₄ I] (it : Iteration R S n I)
    (hs : Exponential k S) (hK : Exponential (k * h) K) (a : V) :
    Iteration (Jump I n a) S h (Block (Jump I n a) k S K) :=
  one_block (fun t => it.total (a + n * t) n le_rfl) hs hK

/-- Composition multiplies the number of available steps by h.
The power witness for storing a single block of h transitions suffices. -/
theorem compose_iteration [𝚺ᴬ₀.DefinableRel₄ I] (it : Iteration R S n I)
    (hn : 0 < n) (hs : Exponential k S) (hK : Exponential (k * h) K) :
    Iteration R S (n * h) (ComposeBlocks I k S K n) := by
  constructor
  · intro a j hj x hx
    have hq : j / n ≤ h := by simpa [hn] using div_monotone hj n
    have hr := (mod_lt j hn).le
    obtain ⟨v, ⟨hv, hv'⟩, uv⟩ := (it.jumps hs hK a).total 0 _ hq x hx
    obtain ⟨y, ⟨hy, hy'⟩, uy⟩ := it.total (a + n * (j / n)) _ hr v hv
    refine ⟨y, ⟨hy, v, hv, hv', hy'⟩, ?_⟩
    rintro z ⟨hz, w, hw, hw', hz'⟩
    rw [uv w ⟨hw, hw'⟩] at hz'
    exact uy z ⟨hz, hz'⟩
  · intro a x hx
    refine ⟨x, hx, ?_, ?_⟩
    · simpa [Boundary] using (it.jumps hs hK a).zero 0 x hx
    · simpa using it.zero a x hx
  · rintro a j hj x hx y hy z hz ⟨v, hv, hv', hy'⟩ hz'
    have hq : j / n < h := div_lt_of_lt_mul (by rwa [mul_comm])
    have hr := mod_lt j hn
    have he : a + n * (j / n) + j % n = a + j := by rw [add_assoc, div_add_mod]
    have last := it.step (a + n * (j / n)) (j % n) hr v hv y hy z hz hy' (he.symm ▸ hz')
    have hj' : j + 1 = n * (j / n) + (j % n + 1) := by rw [← add_assoc, div_add_mod]
    rcases lt_or_eq_of_le (lt_iff_succ_le.mp hr) with lt | eq
    · unfold ComposeBlocks
      rw [hj', div_mul_add' _ _ lt, mod_mul_add' _ _ hn, mod_eq_self_of_lt lt]
      exact ⟨v, hv, hv', last⟩
    · rw [eq] at last
      have jump : Jump I n a (0 + j / n) v z := by simpa [Jump] using last
      have out := (it.jumps hs hK a).step 0 (j / n) hq x hx v hv z hz hv' jump
      have hnext : j + 1 = n * (j / n + 1) := by rw [hj', eq, mul_add, mul_one]
      unfold ComposeBlocks
      rw [hnext, div_mul_right _ hn, mod_mul_self_right]
      exact ⟨z, hz, out, it.zero _ z hz⟩

/-- A fixed standard number of compositions. The length h and the time
parameter are elements of the model, while depth belongs to Lean's ℕ. -/
def iterGraph (R : V → V → V → Prop) (k S K h : V) : ℕ → V → V → V → V → Prop
  | 0 => Block R k S K
  | d + 1 => ComposeBlocks (iterGraph R k S K h d) k S K (h ^ (d + 1))

theorem iterGraph_definable [𝚺ᴬ₀.DefinableRel₃ R] (k S K h : V) (d : ℕ) :
    𝚺ᴬ₀.DefinableRel₄ (iterGraph R k S K h d) := by
  induction d with
  | zero => rw [iterGraph]; infer_instance
  | succ d ih =>
    rw [iterGraph]
    exact compose_definable _ _ _ _

/-- The same short power K works at every fixed standard depth d. -/
theorem short_iteration [𝚺ᴬ₀.DefinableRel₃ R] (r : Transition R S)
    (hh : 0 < h) (hs : Exponential k S) (hK : Exponential (k * h) K) (d : ℕ) :
    Iteration R S (h ^ (d + 1)) (iterGraph R k S K h d) := by
  induction d with
  | zero =>
    rw [iterGraph, pow_one]
    exact one_block r hs hK
  | succ d ih =>
    have := iterGraph_definable (R := R) k S K h d
    rw [iterGraph, pow_succ h (d + 1)]
    exact compose_iteration ih (pow_pos hh _) hs hK

end FFL.FirstOrder.Arithmetic.BoundedPrimes
