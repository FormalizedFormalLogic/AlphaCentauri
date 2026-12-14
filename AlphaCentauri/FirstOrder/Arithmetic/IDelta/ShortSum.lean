import AlphaCentauri.FirstOrder.Arithmetic.IDelta.ShortIteration
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.MissingMessage

/-! # Short sums

Iteration schemata, bit counts and short sums over a model of `𝗜𝚺₀`. -/

/-! ## IterationSchema -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma bounded_unique_iff (S : V) (P : V → Prop) :
    (∃! y, y < S ∧ P y) ↔ (∃ y < S, P y ∧ ∀ z < S, P z → z = y) := by
  constructor
  · rintro ⟨y, ⟨hy, h⟩, hu⟩
    exact ⟨y, hy, h, fun z hz hp => hu z ⟨hz, hp⟩⟩
  · rintro ⟨y, hy, h, hu⟩
    exact ⟨y, ⟨hy, h⟩, fun z hz => hu z hz.1 hz.2⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma iteration_iff (R : V → V → V → Prop) (S n : V) (I : V → V → V → V → Prop) :
    Iteration R S n I ↔
      (∀ a, ∀ j ≤ n, ∀ x < S, ∃! y, y < S ∧ I a j x y) ∧
      (∀ a, ∀ x < S, I a 0 x x) ∧
      (∀ a, ∀ j < n, ∀ x < S, ∀ y < S, ∀ z < S,
        I a j x y → R (a + j) y z → I a (j + 1) x z) :=
  ⟨fun h => ⟨h.total, h.zero, h.step⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

def iterationSpec (φ : ArithmeticSemiformula ℕ 3) (I : ArithmeticSemiformula ℕ 8)
    (d : ℕ) : ArithmeticFormula ℕ :=
  “∀ k, ∀ S, ∀ K, ∀ h,
    0 < h → !exponentialDef k S → !exponentialDef (k * h) K →
    (∀ t, ∀ x < S, ∃ y < S, !φ t x y ∧ ∀ z < S, !φ t x z → z = y) →
    (∀ a, ∀ j <⁺ (!(powerTerm (d + 1)) h), ∀ x < S, ∃ y < S,
      !I k S K h a j x y ∧ ∀ z < S, !I k S K h a j x z → z = y) ∧
    (∀ a, ∀ x < S, !I k S K h a 0 x x) ∧
    (∀ a, ∀ j < (!(powerTerm (d + 1)) h), ∀ x < S, ∀ y < S, ∀ z < S,
      !I k S K h a j x y → !φ (a + j) y z → !I k S K h a (j + 1) x z)”

def iterationSentence (φ : ArithmeticSemiformula ℕ 3) (d : ℕ) : ArithmeticSentence :=
  .univCl (iterationSpec φ (iterationFormula φ d) d)

theorem models_iterationSentence_iff (φ : ArithmeticSemiformula ℕ 3) (d : ℕ) :
    V↓[ℒₒᵣ] ⊧ iterationSentence φ d ↔ ∀ (e : ℕ → V) (k S K h : V),
      0 < h → Exponential k S → Exponential (k * h) K →
      Transition (fun t x y => φ.Eval ![t, x, y] e) S →
      Iteration (fun t x y => φ.Eval ![t, x, y] e) S (h ^ (d + 1))
        (iterGraph (fun t x y => φ.Eval ![t, x, y] e) k S K h d) := by
  simp [models_iff, Semiformula.eval_univCl, iterationSentence, iterationSpec,
    Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'', eval_iterationFormula,
    iteration_iff, Transition, bounded_unique_iff]

theorem iteration_provable {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚺₀ ⊢ iterationSentence φ d := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (models_iterationSentence_iff φ d).mpr
  intro e k S K h hh hs hK ht
  have := graph_definable hφ e
  exact short_iteration ht hh hs hK d

/-- Uniform short iteration for a bounded, time-dependent transition. -/
theorem iteration_idelta0 {φ : ArithmeticSemiformula ℕ 3}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚫₀ ⊢ iterationSentence φ d :=
  (idelta0_iff_isigma0 _).mpr (iteration_provable hφ d)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## PackingSchema -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def codesBits (φ : ArithmeticSemiformula ℕ 1) : ArithmeticSemiformula ℕ 2 :=
  “c n. ∀ i < n, !digitDef 1 i c ↔ !φ i”

def comprehensionFormula (φ : ArithmeticSemiformula ℕ 1) : ArithmeticFormula ℕ :=
  “∀ n, ∀ K, !exponentialDef n K →
    ∃ c < K, !(codesBits φ) c n ∧ ∀ d < K, !(codesBits φ) d n → d = c”

def comprehensionSentence (φ : ArithmeticSemiformula ℕ 1) : ArithmeticSentence :=
  .univCl (comprehensionFormula φ)

def WordExists (P : V → Prop) (n K : V) : Prop :=
  ∃! c, c < K ∧ ∀ i < n, (digit i c = 1 ↔ P i)

theorem models_comprehensionSentence_iff (φ : ArithmeticSemiformula ℕ 1) :
    V↓[ℒₒᵣ] ⊧ comprehensionSentence φ ↔ ∀ (e : ℕ → V) (n K : V),
      Exponential n K → WordExists (fun i => φ.Eval ![i] e) n K := by
  simp [models_iff, Semiformula.eval_univCl, comprehensionSentence, comprehensionFormula,
    WordExists, codesBits, Semiformula.eval_substs, bounded_unique_iff, eq_comm (a := (1 : V))]

lemma word_exists_of_bounded {φ : ArithmeticSemiformula ℕ 1}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (e : ℕ → V) (n K : V) (hK : Exponential n K) :
    WordExists (fun i => φ.Eval ![i] e) n K := by
  have hp : 𝚺ᴬ₀.DefinablePred (fun i => φ.Eval ![i] e) :=
    Bounding.definablePred_of_hierarchy hφ e
  exact @bit_comprehension V _ _ n K (fun i => φ.Eval ![i] e) hp hK

private theorem complete_spec (σ : ArithmeticSentence)
    (P : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], Prop)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], M↓[ℒₒᵣ] ⊧ σ ↔ P M)
    (p : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], P M) : 𝗜𝚺₀ ⊢ σ :=
  Arithmetic.complete.{0} 𝗜𝚺₀ σ fun M _ _ => (h M).mpr (p M)

theorem comprehension_provable {φ : ArithmeticSemiformula ℕ 1}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚺₀ ⊢ comprehensionSentence φ :=
  complete_spec (comprehensionSentence φ)
    (fun M _ _ => ∀ (e : ℕ → M) (n K : M),
      Exponential n K → WordExists (fun i => φ.Eval ![i] e) n K)
    (fun M inst hM => @models_comprehensionSentence_iff M inst hM φ)
    (fun M inst hM => @word_exists_of_bounded M inst hM φ hφ)

theorem comprehension_idelta0 {φ : ArithmeticSemiformula ℕ 1}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚫₀ ⊢ comprehensionSentence φ :=
  (idelta0_iff_isigma0 _).mpr (comprehension_provable hφ)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## BitCount -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def CountStep (P : V → Prop) (S t x y : V) : Prop :=
  (P t ∧ x + 1 < S ∧ y = x + 1) ∨ (¬(P t ∧ x + 1 < S) ∧ y = x)

variable {P : V → Prop} {S k K h N n x : V} {d : ℕ}

instance countStep_definable [𝚺ᴬ₀.DefinablePred P] (S : V) :
    𝚺ᴬ₀.DefinableRel₃ (CountStep P S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold CountStep
  definability

theorem count_transition (P : V → Prop) (S : V) : Transition (CountStep P S) S := by
  intro t x hx
  by_cases hit : P t ∧ x + 1 < S
  · exact ⟨x + 1, ⟨hit.2, Or.inl ⟨hit.1, hit.2, rfl⟩⟩,
      fun _ hy => hy.2.elim (fun h => h.2.2) (fun h => (h.1 hit).elim)⟩
  · exact ⟨x, ⟨hx, Or.inr ⟨hit, rfl⟩⟩,
      fun _ hy => hy.2.elim (fun h => (hit ⟨h.1, h.2.1⟩).elim) (fun h => h.2)⟩

/-- All iterates start at time zero with state zero. -/
def BitCount (P : V → Prop) (k S K h : V) (d : ℕ) (n y : V) : Prop :=
  y < S ∧ iterGraph (CountStep P S) k S K h d 0 n 0 y

instance bitCount_definable [𝚺ᴬ₀.DefinablePred P] (k S K h : V) (d : ℕ) :
    𝚺ᴬ₀.DefinableRel (BitCount P k S K h d) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := iterGraph_definable (R := CountStep P S) k S K h d
  unfold BitCount
  definability

/-- The state capacity and the short power suffice for n through N. -/
structure Short (k S K h : V) (d : ℕ) (N : V) : Prop where
  positive : 0 < h
  states : Exponential k S
  record : Exponential (k * h) K
  steps : N ≤ h ^ (d + 1)
  room : N < S

variable [𝚺ᴬ₀.DefinablePred P]

theorem count_total (s : Short k S K h d N) (hn : n ≤ N) :
    ∃! y, BitCount P k S K h d n y :=
  (short_iteration (count_transition P S) s.positive s.states s.record d).total
    0 n (hn.trans s.steps) 0 s.states.range_pos

theorem count_zero (s : Short k S K h d N) : BitCount P k S K h d 0 0 :=
  ⟨s.states.range_pos,
    (short_iteration (count_transition P S) s.positive s.states s.record d).zero
      0 0 s.states.range_pos⟩

lemma count_next (s : Short k S K h d N) (hn : n < N)
    (hx : BitCount P k S K h d n x) (hxn : x ≤ n) :
    (P n → BitCount P k S K h d (n + 1) (x + 1)) ∧
    (¬P n → BitCount P k S K h d (n + 1) x) := by
  have ht := lt_of_lt_of_le hn s.steps
  have room := lt_of_le_of_lt (lt_iff_succ_le.mp (lt_of_le_of_lt hxn hn)) s.room
  have step := (short_iteration (count_transition P S) s.positive s.states s.record d).step
    0 n ht 0 s.states.range_pos x hx.1
  rw [zero_add] at step
  exact ⟨fun p => ⟨room, step _ room hx.2 (Or.inl ⟨p, room, rfl⟩)⟩,
    fun p => ⟨hx.1, step _ hx.1 hx.2 (Or.inr ⟨fun h => p h.1, rfl⟩)⟩⟩

theorem count_bound (s : Short k S K h d N) (hn : n ≤ N)
    (hx : BitCount P k S K h d n x) : x ≤ n := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∃ y ≤ n, BitCount P k S K h d n y by
    obtain ⟨y, hy, hit⟩ := this
    exact ((count_total s hn).unique hx hit).le.trans hy
  clear hx
  revert hn
  induction n using ISigma0.succ_induction
  · definability
  case zero => exact fun _ => ⟨0, le_rfl, count_zero s⟩
  case succ n ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨y, hy, hit⟩ := ih lt.le
    have e := count_next s lt hit hy
    by_cases p : P n
    · exact ⟨y + 1, add_le_add_left hy _, e.1 p⟩
    · exact ⟨y, hy.trans (lt_add_one n).le, e.2 p⟩

theorem count_recurrence (s : Short k S K h d N) (hn : n < N)
    (hx : BitCount P k S K h d n x) :
    (P n → BitCount P k S K h d (n + 1) (x + 1)) ∧
    (¬P n → BitCount P k S K h d (n + 1) x) :=
  count_next s hn hx (count_bound s hn.le hx)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Column -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- Turn the first free variable into the first argument of a formula. -/
def expose {n : ℕ} (φ : ArithmeticSemiformula ℕ n) : ArithmeticSemiformula ℕ (n + 1) :=
  Rew.rewrite (fun i : ℕ => Nat.casesOn i (#0) (fun j => &j)) ▹ (Rew.bShift ▹ φ)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma eval_expose {n : ℕ} (φ : ArithmeticSemiformula ℕ n) (v : Fin n → V)
    (a : V) (e : ℕ → V) :
    (expose φ).Eval (a :> v) e ↔ φ.Eval v (a :>ₙ e) := by
  rw [expose, Semiformula.eval_rewrite, Semiformula.eval_bShift]
  apply iff_of_eq
  congr 2
  funext i
  cases i <;> simp

@[simp] theorem expose_bounded {n : ℕ} {φ : ArithmeticSemiformula ℕ n} :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (expose φ) ↔ ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ := by
  simp [expose]

/-- Graph convention for the summands. Only values in the rectangle matter. -/
def Entries (F : V → V → Prop) (N B : V) : Prop :=
  ∀ t < N, ∃! v, v < B ∧ F t v

def OnBit (F : V → V → Prop) (B j t : V) : Prop :=
  ∃ v < B, F t v ∧ digit j v = 1

/-- Count the ones in column j of the first m terms. -/
def Column (F : V → V → Prop) (k S K h B : V) (d : ℕ) (j m y : V) : Prop :=
  BitCount (OnBit F B j) k S K h d m y

variable {F : V → V → Prop} {k S K h B N j m x y : V} {d : ℕ}

instance onBit_definable [𝚺ᴬ₀.DefinableRel F] (B j : V) :
    𝚺ᴬ₀.DefinablePred (OnBit F B j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold OnBit
  definability

theorem column_total [𝚺ᴬ₀.DefinableRel F] (s : Short k S K h d N)
    (hm : m ≤ N) (j : V) : ∃! y, Column F k S K h B d j m y :=
  count_total s hm

theorem column_next [𝚺ᴬ₀.DefinableRel F] (s : Short k S K h d N)
    (rows : Entries F N B) (hm : m < N) (hx : x < B) (hf : F m x)
    (hy : Column F k S K h B d j m y) :
    Column F k S K h B d j (m + 1) (y + digit j x) := by
  have next := count_recurrence s hm hy
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j x) with e | e
  · have off : ¬ OnBit F B j m := by
      rintro ⟨v, hv, hfv, he⟩
      rw [(rows m hm).unique ⟨hv, hfv⟩ ⟨hx, hf⟩, e] at he
      exact zero_ne_one he
    rw [e, add_zero]
    exact next.2 off
  · rw [e]
    exact next.1 ⟨x, hx, hf, e⟩

/-- Reserve the first six free positions for j, k, S, K, h, B. -/
def liftSix {n : ℕ} (φ : ArithmeticSemiformula ℕ n) : ArithmeticSemiformula ℕ n :=
  Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ (Rew.shift ▹ φ)))))

def columnStepFormula (φ : ArithmeticSemiformula ℕ 2) : ArithmeticSemiformula ℕ 3 :=
  “t x y. ((∃ v < &5, !(liftSix φ) t v ∧ !digitDef 1 &0 v) ∧ x + 1 < &2 ∧ y = x + 1) ∨
    (¬((∃ v < &5, !(liftSix φ) t v ∧ !digitDef 1 &0 v) ∧ x + 1 < &2) ∧ y = x)”

def columnFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) : ArithmeticSemiformula ℕ 3 :=
  expose (n := 2) “m y. y < &2 ∧
    !(iterationFormula (columnStepFormula φ) d) &1 &2 &3 &4 0 m 0 y”

theorem column_bounded {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (columnFormula φ d) := by
  have hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (columnStepFormula φ) := by
    simp [columnStepFormula, liftSix, Bounding.Hierarchy.pi_zero_iff_sigma_zero, hφ]
  simp [columnFormula, iteration_bounded hs]

def sumEnv (k S K h B : V) (e : ℕ → V) : ℕ → V :=
  k :>ₙ S :>ₙ K :>ₙ h :>ₙ B :>ₙ e

theorem eval_columnFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ)
    (k S K h B j m y : V) (e : ℕ → V) :
    (columnFormula φ d).Eval ![j, m, y] (sumEnv k S K h B e) ↔
      Column (fun t v => φ.Eval ![t,v] e) k S K h B d j m y := by
  rw [columnFormula, eval_expose]
  simp [sumEnv, eval_iterationFormula, Matrix.comp_vecCons'', columnStepFormula,
    liftSix, Column, BitCount, eq_comm (a := (1 : V))]
  intro _
  suffices (fun t x y => ((∃ v < B, φ.Eval ![t,v] e ∧ digit j v = 1) ∧ x + 1 < S ∧ y = x + 1) ∨
    (((∀ v < B, φ.Eval ![t,v] e → ¬digit j v = 1) ∨ S ≤ x + 1) ∧ y = x)) =
      CountStep (OnBit (fun t v => φ.Eval ![t,v] e) B j) S by rw [this]
  funext t x y
  rw [CountStep, Classical.not_and_iff_not_or_not]
  simp [OnBit]

theorem column_uniform {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ)
    (k S K h B : V) (e : ℕ → V) :
    𝚺ᴬ₀.DefinableRel₃ (Column (fun t v => φ.Eval ![t,v] e) k S K h B d) := by
  apply (Bounding.definable_of_hierarchy (column_bounded hφ d) (sumEnv k S K h B e)).of_iff
  intro v
  simpa [← Matrix.fun_eq_vec_three] using
    (eval_columnFormula φ d k S K h B (v 0) (v 1) (v 2) e).symm

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Carry -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def SmallColumns (A : V → V → Prop) (S : V) : Prop :=
  ∀ j, ∃! z, z < S ∧ A j z

def CarryStep (A : V → V → Prop) (S j x y : V) : Prop :=
  ∃ z < S, A j z ∧ y = (x + z) / 2

def Carry (A : V → V → Prop) (k S K h : V) (d : ℕ) (j x : V) : Prop :=
  x < S ∧ iterGraph (CarryStep A S) k S K h d 0 j 0 x

/-- Only the length b of the word needs to be within the time bound.
It can exceed the number of states. -/
structure Width (k S K h : V) (d : ℕ) (b B : V) : Prop where
  positive : 0 < h
  states : Exponential k S
  record : Exponential (k * h) K
  steps : b ≤ h ^ (d + 1)
  word : Exponential b B

variable {A : V → V → Prop} {S k K h b B j x z : V} {d : ℕ}

lemma half_lt (hx : x < S) (hz : z < S) : (x + z) / 2 < S := by
  apply div_lt_of_lt_mul
  rw [mul_two]
  exact lt_trans (add_lt_add_left hx z) (add_lt_add_right hz S)

theorem carry_transition (ha : SmallColumns A S) : Transition (CarryStep A S) S := by
  intro j x hx
  obtain ⟨z, ⟨hz, h⟩, uniq⟩ := ha j
  refine ⟨_, ⟨half_lt hx hz, z, hz, h, rfl⟩, ?_⟩
  rintro y ⟨_, w, hw, hw', rfl⟩
  rw [uniq w ⟨hw, hw'⟩]

variable [𝚺ᴬ₀.DefinableRel A]

instance carryStep_definable (S : V) : 𝚺ᴬ₀.DefinableRel₃ (CarryStep A S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold CarryStep
  definability

instance carry_definable (k S K h : V) (d : ℕ) :
    𝚺ᴬ₀.DefinableRel (Carry A k S K h d) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := iterGraph_definable (R := CarryStep A S) k S K h d
  unfold Carry
  definability

theorem carry_total (r : Width k S K h d b B) (ha : SmallColumns A S)
    (hj : j ≤ b) : ∃! x, Carry A k S K h d j x :=
  (short_iteration (carry_transition ha) r.positive r.states r.record d).total
    0 j (hj.trans r.steps) 0 r.states.range_pos

theorem carry_zero (r : Width k S K h d b B) (ha : SmallColumns A S) :
    Carry A k S K h d 0 0 :=
  ⟨r.states.range_pos,
    (short_iteration (carry_transition ha) r.positive r.states r.record d).zero
      0 0 r.states.range_pos⟩

theorem carry_next (r : Width k S K h d b B) (ha : SmallColumns A S)
    (hj : j < b) (hx : Carry A k S K h d j x) (hz : z < S) (hcol : A j z) :
    Carry A k S K h d (j + 1) ((x + z) / 2) := by
  have step := (short_iteration (carry_transition ha) r.positive r.states r.record d).step
    0 j (lt_of_lt_of_le hj r.steps) 0 r.states.range_pos x hx.1 _ (half_lt hx.1 hz) hx.2
  rw [zero_add] at step
  exact ⟨half_lt hx.1 hz, step ⟨z, hz, hcol, rfl⟩⟩

/-- The low word has the parity of the local carry plus column count. -/
def LowWord (A C : V → V → Prop) (S b l : V) : Prop :=
  ∀ j < b, ∀ x < S, C j x → ∀ z < S, A j z → digit j l = (x + z) % 2

theorem low_word_exists (r : Width k S K h d b B) (ha : SmallColumns A S) :
    ∃ l < B, LowWord A (Carry A k S K h d) S b l := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun j => ∃ x < S, Carry A k S K h d j x ∧ ∃ z < S, A j z ∧ (x + z) % 2 = 1
  have hd : 𝚺ᴬ₀.DefinablePred P := by
    unfold P
    definability
  obtain ⟨l, ⟨hl, bits⟩, _⟩ := bit_comprehension (P := P) r.word
  refine ⟨l, hl, ?_⟩
  intro j hj x hx hc z hz hcol
  have he : digit j l = 1 ↔ (x + z) % 2 = 1 := by
    rw [bits j hj]
    constructor
    · rintro ⟨u, _, hu, w, hw, hw', e⟩
      rw [(carry_total r ha hj.le).unique hu hc, (ha j).unique ⟨hw, hw'⟩ ⟨hz, hcol⟩] at e
      exact e
    · exact fun e => ⟨x, hx, hc, z, hz, hcol, e⟩
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j l) with e | e
  · exact e.trans (mod_two_not_one_iff.mp (fun h => zero_ne_one (e.symm.trans (he.mpr h)))).symm
  · exact e.trans (he.mp e).symm

/-- Full output includes the final carry above the low word. -/
def Readout (A : V → V → Prop) (k S K h : V) (d : ℕ) (b B y : V) : Prop :=
  ∃ l < B, LowWord A (Carry A k S K h d) S b l ∧
    ∃ x < S, Carry A k S K h d b x ∧ y = l + B * x

theorem readout_exists (r : Width k S K h d b B) (ha : SmallColumns A S) :
    ∃ y < B * S, Readout A k S K h d b B y := by
  obtain ⟨l, hl, low⟩ := low_word_exists r ha
  obtain ⟨x, hx⟩ := (carry_total r ha le_rfl).exists
  exact ⟨_, pack_lt hl hx.1, l, hl, low, x, hx.1, hx, rfl⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## CarryLaw -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {A D : V → V → Prop} {S k K h b B j w z x l : V} {d : ℕ}

lemma low_next (hw : Exponential j w) (l : V) :
    l % (2 * w) = l % w + w * digit j l := by
  rw [digit_eq hw, mul_comm 2 w, mod_next_place _ hw.range_pos (by simp : (0 : V) < 2)]

/-- Advancing the low part and carry adds exactly w times the column count. -/
theorem column_value_next (hw : Exponential j w) (bit : digit j l = (x + z) % 2) :
    l % (2 * w) + 2 * w * ((x + z) / 2) = l % w + w * x + w * z := by
  rw [low_next hw, bit, mul_comm 2 w, mul_assoc, add_assoc, ← mul_add,
    add_comm ((x + z) % 2), div_add_mod, mul_add, add_assoc]

variable [𝚺ᴬ₀.DefinableRel A] [𝚺ᴬ₀.DefinableRel D]

/-- Change from column counts A to D by adding the digits of v. -/
theorem readout_add (r : Width k S K h d b B)
    (ha : SmallColumns A S) (hd : SmallColumns D S)
    {v y y' : V} (hv : v < B)
    (inc : ∀ j < b, ∀ z < S, A j z → z + digit j v < S ∧ D j (z + digit j v))
    (h₁ : Readout A k S K h d b B y)
    (h₂ : Readout D k S K h d b B y') : y' = y + v := by
  obtain ⟨l, hl, low, c, _, hc, rfl⟩ := h₁
  obtain ⟨l', hl', low', c', _, hc', rfl⟩ := h₂
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∀ j ≤ b, ∀ w ≤ B, Exponential j w →
      ∃ x < S, Carry A k S K h d j x ∧
        ∃ x' < S, Carry D k S K h d j x' ∧
          l' % w + w * x' = l % w + w * x + v % w by
    obtain ⟨x, _, hx, x', _, hx', eq⟩ := this b le_rfl B le_rfl r.word
    rw [(carry_total r ha le_rfl).unique hx hc, (carry_total r hd le_rfl).unique hx' hc',
      mod_eq_self_of_lt hl, mod_eq_self_of_lt hl', mod_eq_self_of_lt hv] at eq
    exact eq
  intro j
  induction j using ISigma0.succ_induction
  · definability
  case zero =>
    intro _ w _ hw
    exact ⟨0, r.states.range_pos, carry_zero r ha, 0, r.states.range_pos, carry_zero r hd,
      by simp [hw.zero_uniq]⟩
  case succ j ih =>
    intro hj w _ hw
    have hj' := succ_le_iff_lt.mp hj
    obtain ⟨u, ⟨hu, he⟩, _⟩ := power_initial_segment r.word hj'.le
    obtain ⟨x, hx, hcx, x', hx', hcx', eq⟩ := ih hj'.le u hu he
    obtain ⟨z, ⟨hz, hcol⟩, _⟩ := ha j
    obtain ⟨hz', hcol'⟩ := inc j hj' z hz hcol
    have step := carry_next r ha hj' hcx hz hcol
    have step' := carry_next r hd hj' hcx' hz' hcol'
    refine ⟨_, step.1, step, _, step'.1, step', ?_⟩
    rw [hw.uniq he.succ,
      column_value_next he (low' j hj' x' hx' hcx' _ hz' hcol'),
      column_value_next he (low j hj' x hx hcx _ hz hcol),
      eq, low_next he v, mul_add]
    ac_rfl

lemma digit_zero (j : V) : digit j 0 = 0 := by
  unfold digit
  split
  next h =>
    obtain ⟨w, hw, he, _⟩ := h
    exact (not_lt_of_ge hw he.range_pos).elim
  next => rfl

theorem readout_unique (r : Width k S K h d b B) (ha : SmallColumns A S)
    {y y' : V} (h₁ : Readout A k S K h d b B y)
    (h₂ : Readout A k S K h d b B y') : y = y' := by
  have inc : ∀ j < b, ∀ z < S, A j z → z + digit j 0 < S ∧ A j (z + digit j 0) := by
    intro j _ z hz hf
    simpa [digit_zero] using And.intro hz hf
  simpa using readout_add r ha ha r.word.range_pos inc h₂ h₁

theorem readout_zero (r : Width k S K h d b B) (ha : SmallColumns A S)
    (zero : ∀ j, A j 0) : Readout A k S K h d b B 0 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have always : ∀ j ≤ b, Carry A k S K h d j 0 := by
    intro j
    induction j using ISigma0.succ_induction
    · definability
    case zero => exact fun _ => carry_zero r ha
    case succ j ih =>
      intro h
      have lt := succ_le_iff_lt.mp h
      simpa using carry_next r ha lt (ih lt.le) r.states.range_pos (zero j)
  refine ⟨0, r.word.range_pos, ?_, 0, r.states.range_pos, always b le_rfl, by simp⟩
  intro j hj x _ hcx z hz hcol
  rw [(carry_total r ha hj.le).unique hcx (always j hj.le),
    (ha j).unique ⟨hz, hcol⟩ ⟨r.states.range_pos, zero j⟩]
  simp [digit_zero]

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Sum -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def SumGraph (F : V → V → Prop) (k S K h : V) (d : ℕ) (b B m y : V) : Prop :=
  Readout (fun j => Column F k S K h B d j m) k S K h d b B y

/-- Extensional specification used by later calculations. -/
structure PrefixSum (F : V → V → Prop) (N B : V) (A : V → V → Prop) : Prop where
  total : ∀ m ≤ N, ∃! y, A m y
  zero : A 0 0
  next : ∀ m < N, ∀ x < B, F m x → ∀ y, A m y → A (m + 1) (y + x)

variable {F A : V → V → Prop} {S k K h b B N m y : V} {d : ℕ}

theorem PrefixSum.bound [𝚺ᴬ₀.DefinableRel A] (p : PrefixSum F N B A)
    (rows : Entries F N B) (hm : m ≤ N) (hy : A m y) : y ≤ m * B := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∃ z ≤ m * B, A m z by
    obtain ⟨z, hz, h⟩ := this
    exact ((p.total m hm).unique hy h).le.trans hz
  clear hy
  revert hm
  induction m using ISigma0.succ_induction
  · definability
  case zero => exact fun _ => ⟨0, Arithmetic.zero_le _, p.zero⟩
  case succ m ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨z, hz, hit⟩ := ih lt.le
    obtain ⟨v, ⟨hv, hf⟩, _⟩ := rows m lt
    refine ⟨_, ?_, p.next m lt v hv hf z hit⟩
    rw [add_mul, one_mul]
    exact (add_le_add_left hz v).trans (add_le_add_right hv.le _)

/-- Independence of all choices of short iteration witnesses and of the
algorithm, whenever the two graphs satisfy the same summation rules. -/
theorem PrefixSum.agree {A' : V → V → Prop}
    [𝚺ᴬ₀.DefinableRel A] [𝚺ᴬ₀.DefinableRel A']
    (p : PrefixSum F N B A) (q : PrefixSum F N B A') (rows : Entries F N B)
    (hm : m ≤ N) {y' : V} (hy : A m y) (hy' : A' m y') : y = y' := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∃ z ≤ m * B, A m z ∧ A' m z by
    obtain ⟨z, _, h, h'⟩ := this
    exact ((p.total m hm).unique hy h).trans ((q.total m hm).unique h' hy')
  clear hy hy'
  revert hm
  induction m using ISigma0.succ_induction
  · definability
  case zero => exact fun _ => ⟨0, Arithmetic.zero_le _, p.zero, q.zero⟩
  case succ m ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨z, _, hit, hit'⟩ := ih lt.le
    obtain ⟨v, ⟨hv, hf⟩, _⟩ := rows m lt
    have e := p.next m lt v hv hf z hit
    exact ⟨_, p.bound rows h e, e, q.next m lt v hv hf z hit'⟩

variable [𝚺ᴬ₀.DefinableRel F]

lemma columns_small (s : Short k S K h d N) (hm : m ≤ N) :
    SmallColumns (fun j => Column F k S K h B d j m) S := by
  intro j
  obtain ⟨z, hz, uniq⟩ := column_total (F := F) (B := B) s hm j
  exact ⟨z, ⟨hz.1, hz⟩, fun x hx => uniq x hx.2⟩

instance column_at_prefix [𝚺ᴬ₀.DefinableRel₃ (Column F k S K h B d)] (m : V) :
    𝚺ᴬ₀.DefinableRel (fun j => Column F k S K h B d j m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

/-- The nonstandard recurrence for long entries using only small states.
The uniformity hypothesis on columns is proved for every bounded input
formula by column_uniform. -/
theorem short_sum [𝚺ᴬ₀.DefinableRel₃ (Column F k S K h B d)]
    (s : Short k S K h d N) (r : Width k S K h d b B) (rows : Entries F N B) :
    PrefixSum F N B (SumGraph F k S K h d b B) := by
  constructor
  · intro m hm
    have sm := columns_small (F := F) (B := B) s hm
    obtain ⟨y, _, hy⟩ := readout_exists r sm
    exact ⟨y, hy, fun z hz => readout_unique r sm hz hy⟩
  · exact readout_zero r (columns_small s (Arithmetic.zero_le N)) (fun _ => count_zero s)
  · intro m hm x hx hf y hy
    have sm := columns_small (F := F) (B := B) s hm.le
    have sn := columns_small (F := F) (B := B) s (lt_iff_succ_le.mp hm)
    obtain ⟨y', _, hy'⟩ := readout_exists r sn
    have inc : ∀ j < b, ∀ z < S, Column F k S K h B d j m z →
        z + digit j x < S ∧ Column F k S K h B d j (m + 1) (z + digit j x) := by
      intro j _ z _ hz
      have step := column_next s rows hm hx hf hz
      exact ⟨step.1, step⟩
    have eq := readout_add r sm sn hx inc hy hy'
    rw [← eq]
    exact hy'

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## SumFormula -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def carryStepFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) :
    ArithmeticSemiformula ℕ 3 :=
  “j x y. ∃ z < &2, !(Rew.shift ▹ columnFormula φ d) j &0 z ∧ !divDef y (x + z) 2”

def carryFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) :
    ArithmeticSemiformula ℕ 3 :=
  expose (n := 2) “j x. x < &2 ∧
    !(iterationFormula (carryStepFormula φ d) d) &1 &2 &3 &4 0 j 0 x”

def sumCore (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) :
    ArithmeticSemiformula ℕ 3 :=
  “b m y. ∃ l < &4,
    (∀ j < b, ∀ x < &1, !(carryFormula φ d) m j x →
      ∀ z < &1, !(columnFormula φ d) j m z →
        ∃ a < 2, !digitDef a j l ∧ !remDef a (x + z) 2) ∧
    ∃ c < &1, !(carryFormula φ d) m b c ∧ y = l + &4 * c”

def withSizes (f : ArithmeticSemiformula ℕ 3) : ArithmeticSemiformula ℕ 8 :=
  “k S K h B b m y.
    !(expose (expose (expose (expose (expose f))))) B h K S k b m y”

def sumFormula (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) : ArithmeticSemiformula ℕ 8 :=
  withSizes (sumCore φ d)

variable {φ : ArithmeticSemiformula ℕ 2}

theorem carry_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (carryFormula φ d) := by
  have ht : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (carryStepFormula φ d) := by
    simp [carryStepFormula, column_bounded hφ]
  simp [carryFormula, iteration_bounded ht]

theorem sumCore_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (sumCore φ d) := by
  simp [sumCore, Bounding.Hierarchy.pi_zero_iff_sigma_zero, column_bounded hφ, carry_bounded hφ]

/-- Every fixed depth and bounded summand formula give a bounded sum formula. -/
theorem sum_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (sumFormula φ d) := by
  simp [sumFormula, withSizes, sumCore_bounded hφ]

variable (φ) (d : ℕ) (k S K h B b m j x y : V) (e : ℕ → V)

lemma eval_carryStepFormula :
    (carryStepFormula φ d).Eval ![j,x,y] (m :>ₙ sumEnv k S K h B e) ↔
      CarryStep (fun i => Column (fun t v => φ.Eval ![t,v] e) k S K h B d i m) S j x y := by
  have env : sumEnv k S K h B e 1 = S := rfl
  simp [carryStepFormula, CarryStep, env, eval_columnFormula]

theorem eval_carryFormula :
    (carryFormula φ d).Eval ![m,j,x] (sumEnv k S K h B e) ↔
      Carry (fun i => Column (fun t v => φ.Eval ![t,v] e) k S K h B d i m)
        k S K h d j x := by
  rw [carryFormula, eval_expose]
  have env₀ : sumEnv k S K h B e 0 = k := rfl
  have env₁ : sumEnv k S K h B e 1 = S := rfl
  have env₂ : sumEnv k S K h B e 2 = K := rfl
  have env₃ : sumEnv k S K h B e 3 = h := rfl
  simp [env₀, env₁, env₂, env₃, eval_iterationFormula, Matrix.comp_vecCons'',
    eval_carryStepFormula, Carry]

lemma eval_sumCore :
    (sumCore φ d).Eval ![b,m,y] (sumEnv k S K h B e) ↔
      SumGraph (fun t v => φ.Eval ![t,v] e) k S K h d b B m y := by
  have env₁ : sumEnv k S K h B e 1 = S := rfl
  have env₄ : sumEnv k S K h B e 4 = B := rfl
  have bit : ∀ i l x : V, digit i l = x % 2 ↔ x % 2 = digit i l := fun _ _ _ => eq_comm
  simp [sumCore, env₁, env₄, eval_carryFormula, eval_columnFormula, SumGraph,
    Readout, LowWord, bit]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma eval_withSizes (f : ArithmeticSemiformula ℕ 3) (v : Fin 8 → V) :
    (withSizes f).Eval v e ↔
      f.Eval ![v 5,v 6,v 7] (sumEnv (v 0) (v 1) (v 2) (v 3) (v 4) e) := by
  simp [withSizes, Matrix.comp_vecCons'', eval_expose, sumEnv]

theorem eval_sumFormula (v : Fin 8 → V) :
    (sumFormula φ d).Eval v e ↔
      SumGraph (fun t z => φ.Eval ![t,z] e)
        (v 0) (v 1) (v 2) (v 3) d (v 5) (v 4) (v 6) (v 7) := by
  rw [sumFormula, eval_withSizes, eval_sumCore]

/-- Boundedness in the prefix length and output with all other arguments fixed. -/
theorem sum_uniform {ψ : ArithmeticSemiformula ℕ 2}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ) :
    𝚺ᴬ₀.DefinableRel (SumGraph (fun t z => ψ.Eval ![t,z] e) k S K h d b B) := by
  let f : ArithmeticSemiformula ℕ 2 := “m y. !(Rew.shift ▹ sumCore ψ d) &0 m y”
  have hf : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 f := by simp [f, sumCore_bounded hψ]
  apply (Bounding.definableRel_of_hierarchy hf (b :>ₙ sumEnv k S K h B e)).of_iff
  intro v
  simp [f, eval_sumCore]

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## SumSchema -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def CorrectSum (F A : V → V → Prop) (N B : V) : Prop :=
  PrefixSum F N B A ∧ ∀ m ≤ N, ∀ y, A m y → y ≤ m * B

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma prefix_iff (F A : V → V → Prop) (N B : V) :
    PrefixSum F N B A ↔
      (∀ m ≤ N, ∃! y, A m y) ∧ A 0 0 ∧
      ∀ m < N, ∀ x < B, F m x → ∀ y, A m y → A (m + 1) (y + x) :=
  ⟨fun p => ⟨p.total, p.zero, p.next⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- All input and output lengths are elements of the model, with the single
external parameter d fixing the number of rounds of block composition. -/
def sumSpec (φ : ArithmeticSemiformula ℕ 2) (ψ : ArithmeticSemiformula ℕ 8)
    (d : ℕ) : ArithmeticFormula ℕ :=
  “∀ k, ∀ S, ∀ K, ∀ h, ∀ B, ∀ b, ∀ N,
    0 < h → !exponentialDef k S → !exponentialDef (k * h) K → !exponentialDef b B →
    N < S → N < (!(powerTerm (d + 1)) h) + 1 → b < (!(powerTerm (d + 1)) h) + 1 →
    (∀ t < N, ∃ v < B, !φ t v ∧ ∀ w < B, !φ t w → w = v) →
    ((∀ m <⁺ N, ∃ y, !ψ k S K h B b m y ∧
      ∀ z, !ψ k S K h B b m z → z = y) ∧
      !ψ k S K h B b 0 0 ∧
      ∀ m < N, ∀ x < B, !φ m x → ∀ y, !ψ k S K h B b m y →
        !ψ k S K h B b (m + 1) (y + x)) ∧
    ∀ m <⁺ N, ∀ y, !ψ k S K h B b m y → y < m * B + 1”

def sumSentence (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) : ArithmeticSentence :=
  .univCl (sumSpec φ (sumFormula φ d) d)

def SumStatement (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) (M : Type*)
    [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ (e : ℕ → M) (k S K h B b N : M),
    0 < h → Exponential k S → Exponential (k * h) K → Exponential b B →
    N < S → N ≤ h ^ (d + 1) → b ≤ h ^ (d + 1) →
    Entries (fun t v => φ.Eval ![t,v] e) N B →
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (SumGraph (fun t v => φ.Eval ![t,v] e) k S K h d b B) N B

theorem models_sumSentence_iff (φ : ArithmeticSemiformula ℕ 2) (d : ℕ) :
    V↓[ℒₒᵣ] ⊧ sumSentence φ d ↔ SumStatement φ d V := by
  simp [models_iff, Semiformula.eval_univCl, sumSentence, sumSpec, SumStatement,
    Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'', eval_sumFormula,
    Entries, CorrectSum, prefix_iff, ExistsUnique, and_assoc, le_iff_lt_succ]

theorem sum_statement {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) : SumStatement φ d V := by
  intro e k S K h B b N hh hs hK hB hN hn hb rows
  have hf : 𝚺ᴬ₀.DefinableRel (fun t v => φ.Eval ![t,v] e) :=
    Bounding.definableRel_of_hierarchy hφ e
  have hc := column_uniform hφ d k S K h B e
  have ha := sum_uniform d k S K h B b e hφ
  have s : Short k S K h d N := ⟨hh, hs, hK, hn, hN⟩
  have w : Width k S K h d b B := ⟨hh, hs, hK, hb, hB⟩
  have p := short_sum s w rows
  exact ⟨p, fun _ hm _ hy => p.bound rows hm hy⟩

theorem sum_provable {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚺₀ ⊢ sumSentence φ d := by
  apply Arithmetic.complete.{0}
  intro V _ _
  exact (models_sumSentence_iff φ d).mpr (sum_statement hφ d)

theorem sum_idelta0 {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚫₀ ⊢ sumSentence φ d :=
  (idelta0_iff_isigma0 _).mpr (sum_provable hφ d)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Sizes -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def rounds (a : ℕ) : ℕ := 4 * a + 7

def cutoff (a c : ℕ) : ℕ :=
  let p := rounds a + 1
  (p * (2 * p + 4) + 2) ^ 2 + 2 * (c + 1)

noncomputable def radix (X : V) : V := √(log X)

noncomputable def wordLength (X : V) (c : ℕ) : V := (log X + 1) * ((c + 1 : ℕ) : V)

/-- w, S and K are the three power witnesses needed by the summation graph. -/
def Sizes (X w S K : V) : Prop :=
  Exponential (log X) w ∧ Exponential (radix X) S ∧
  Exponential (radix X * radix X) K

variable {a c : ℕ} {X w S K N : V}

theorem sizes_exist (pos : 0 < X) : ∃ w ≤ X, ∃ S ≤ X, ∃ K ≤ X, Sizes X w S K := by
  obtain ⟨w, hw, he, _⟩ := log_pos pos
  obtain ⟨S, ⟨hs, hs'⟩, _⟩ := power_initial_segment he (sqrt_le_self (log X))
  obtain ⟨K, ⟨hk, hk'⟩, _⟩ := power_initial_segment he (sqrt_spec_le (log X))
  exact ⟨w, hw, S, hs.trans hw, K, hk.trans hw, he, hs', hk'⟩

lemma Sizes.unique {v T L : V} (s : Sizes X w S K) (s' : Sizes X v T L) :
    w = v ∧ S = T ∧ K = L :=
  ⟨s.1.uniq s'.1, s.2.1.uniq s'.2.1, s.2.2.uniq s'.2.2⟩

lemma radix_big (big : (cutoff a c : V) ≤ log X) :
    1 < radix X ∧
    ((rounds a + 1 : ℕ) : V) * (2 * ((rounds a + 1 : ℕ) : V) + 4) ≤ radix X ∧
    2 * ((c + 1 : ℕ) : V) ≤ log X := by
  let p := ((rounds a + 1 : ℕ) : V)
  have he : (p * (2 * p + 4) + 2) ^ 2 + 2 * ((c + 1 : ℕ) : V) ≤ log X := by
    simpa [cutoff, p] using big
  have hh : p * (2 * p + 4) + 2 ≤ radix X := by
    exact lt_succ_iff_le.mp (Arithmetic.sq_lt_sq.mp
      (lt_of_le_of_lt (le_trans le_self_add he) (sqrt_lt_sq (log X))))
  exact ⟨lt_of_lt_of_le one_lt_two (le_trans le_add_self hh),
    le_trans le_self_add hh, le_trans le_add_self he⟩

lemma length_fits (big : (cutoff a c : V) ≤ log X) :
    (log X) ^ a ≤ (radix X) ^ (rounds a + 1) ∧
    wordLength X c ≤ (radix X) ^ (rounds a + 1) := by
  obtain ⟨hr, _, hc⟩ := radix_big big
  have h1 : 1 ≤ log X := le_trans hr.le (sqrt_le_self _)
  have bound : (log X) ^ (a + 2) ≤ (radix X) ^ (rounds a + 1) := by
    have e : rounds a + 1 = 4 * (a + 2) := by unfold rounds; omega
    rw [e]
    exact log_length_bound hr (sqrt_lt_sq _) _
  have small : log X + 1 ≤ 2 * log X := by
    rw [two_mul]
    exact add_le_add_right h1 _
  constructor
  · exact (pow_le_pow_right₀ h1 (Nat.le_add_right a 2)).trans bound
  · apply le_trans _ bound
    calc
      wordLength X c ≤ 2 * log X * ((c + 1 : ℕ) : V) := Arithmetic.mul_le_mul_right small
      _ = log X * (2 * ((c + 1 : ℕ) : V)) := by rw [mul_comm 2 (log X), mul_assoc]
      _ ≤ log X * log X := Arithmetic.mul_le_mul_left hc
      _ = log X ^ 2 := (sq _).symm
      _ ≤ log X ^ (a + 2) := pow_le_pow_right₀ h1 (Nat.le_add_left _ _)

/-- Both short machines use a state width and block length of floor(sqrt H).
The packed single-block record is thus below X squared. -/
theorem sum_sizes (big : (cutoff a c : V) ≤ log X) (hn : N ≤ (log X) ^ a)
    (s : Sizes X w S K) :
    Short (radix X) S K (radix X) (rounds a) N ∧
    Width (radix X) S K (radix X) (rounds a) (wordLength X c) ((2 * w) ^ (c + 1)) ∧
    X ^ (c + 1) ≤ (2 * w) ^ (c + 1) := by
  obtain ⟨hr, hp, _⟩ := radix_big big
  obtain ⟨h₁, h₂⟩ := length_fits big
  have pos := zero_lt_one.trans hr
  have lt := polynomial_lt_power s.2.1 (rounds a + 1) (Nat.succ_ne_zero _) hp
  exact ⟨⟨pos, s.2.1, s.2.2, hn.trans h₁, lt_of_le_of_lt (hn.trans h₁) lt⟩,
    ⟨pos, s.2.1, s.2.2, h₂, power_scale s.1.succ (c + 1)⟩,
    pow_le_pow_left₀ (Arithmetic.zero_le X) (lt_exponential_log_self s.1).le _⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## PolySum -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def Restrict (F : V → V → Prop) (L t v : V) : Prop := v < L ∧ F t v

/-- All auxiliary power witnesses are bounded by X. -/
def PolySum (F : V → V → Prop) (a c : ℕ) (X m y : V) : Prop :=
  ∃ w ≤ X, ∃ S ≤ X, ∃ K ≤ X, Sizes X w S K ∧
    SumGraph (Restrict F (X ^ (c + 1))) (radix X) S K (radix X)
      (rounds a) (wordLength X c) ((2 * w) ^ (c + 1)) m y

variable {F A : V → V → Prop} {a c : ℕ} {X w S K N L B : V}

theorem polySum_iff (s : Sizes X w S K) (pos : 0 < X) (m y : V) :
    PolySum F a c X m y ↔
      SumGraph (Restrict F (X ^ (c + 1))) (radix X) S K (radix X)
        (rounds a) (wordLength X c) ((2 * w) ^ (c + 1)) m y := by
  obtain ⟨v, hv, T, ht, R, hr, size⟩ := sizes_exist pos
  obtain ⟨rfl, rfl, rfl⟩ := s.unique size
  constructor
  · rintro ⟨v, _, T, _, R, _, size', h⟩
    obtain ⟨rfl, rfl, rfl⟩ := s.unique size'
    exact h
  · exact fun h => ⟨_, hv, _, ht, _, hr, s, h⟩

lemma restrict_entries (rows : Entries F N L) (bound : L ≤ B) :
    Entries (Restrict F L) N B := by
  intro t ht
  obtain ⟨x, ⟨hx, h⟩, uniq⟩ := rows t ht
  exact ⟨x, ⟨lt_of_lt_of_le hx bound, hx, h⟩, fun z hz => uniq z hz.2⟩

lemma PrefixSum.of_restrict (p : PrefixSum (Restrict F L) N B A) (bound : L ≤ B) :
    PrefixSum F N L A :=
  ⟨p.total, p.zero, fun m hm x hx hf =>
    p.next m hm x (lt_of_lt_of_le hx bound) ⟨hx, hf⟩⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma PrefixSum.transfer {D : V → V → Prop} (p : PrefixSum F N L A)
    (e : ∀ m y, D m y ↔ A m y) : PrefixSum F N L D := by
  have he : D = A := by funext m y; exact propext (e m y)
  exact he.symm ▸ p

/-- Restrict the input graph using the first free variable X. -/
def restrictFormula (φ : ArithmeticSemiformula ℕ 2) (c : ℕ) :
    ArithmeticSemiformula ℕ 2 :=
  “t v. v < !(powerTerm (c + 1)) &0 ∧ !(Rew.shift ▹ φ) t v”

def polyFormula (φ : ArithmeticSemiformula ℕ 2) (a c : ℕ) :
    ArithmeticSemiformula ℕ 3 :=
  “X m y. ∃ H <⁺ X, !logDef H X ∧ ∃ q <⁺ X, !sqrtDef q H ∧
    ∃ w <⁺ X, ∃ S <⁺ X, ∃ K <⁺ X,
      (!exponentialDef H w ∧ !exponentialDef q S ∧ !exponentialDef (q * q) K) ∧
      !(expose (sumFormula (restrictFormula φ c) (rounds a)))
        X q S K q (!(powerTerm (c + 1)) (2 * w)) ((H + 1) * ↑(c + 1)) m y”

variable {φ : ArithmeticSemiformula ℕ 2}

lemma restrict_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (c : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (restrictFormula φ c) := by
  simp [restrictFormula, hφ]

theorem poly_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (polyFormula φ a c) := by
  simp [polyFormula, sum_bounded (restrict_bounded hφ c)]

lemma restrict_eval (φ : ArithmeticSemiformula ℕ 2) (c : ℕ) (X : V) (e : ℕ → V) :
    (fun t v => (restrictFormula φ c).Eval ![t,v] (X :>ₙ e)) =
      Restrict (fun t v => φ.Eval ![t,v] e) (X ^ (c + 1)) := by
  funext t v
  simp [restrictFormula, Semiterm.val_substs, val_powerTerm, Restrict]

theorem eval_polyFormula (φ : ArithmeticSemiformula ℕ 2) (a c : ℕ)
    (X m y : V) (e : ℕ → V) :
    (polyFormula φ a c).Eval ![X,m,y] e ↔
      PolySum (fun t v => φ.Eval ![t,v] e) a c X m y := by
  have sq : √(log X) ≤ X := (sqrt_le_self _).trans (log_le_self _)
  simp [polyFormula, Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'',
    eval_expose, eval_sumFormula, restrict_eval, PolySum, Sizes, radix, wordLength, sq, numeral_eq_natCast]

theorem poly_uniform (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (a c : ℕ) (X : V) (e : ℕ → V) :
    𝚺ᴬ₀.DefinableRel (PolySum (fun t v => φ.Eval ![t,v] e) a c X) := by
  let ψ : ArithmeticSemiformula ℕ 2 := “m y. !(Rew.shift ▹ polyFormula φ a c) &0 m y”
  have hd : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ := by simp [ψ, poly_bounded hφ]
  apply (Bounding.definableRel_of_hierarchy hd (X :>ₙ e)).of_iff
  intro v
  simp [ψ, eval_polyFormula]

theorem poly_correct (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (e : ℕ → V)
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : N ≤ (log X) ^ a)
    (rows : Entries (fun t v => φ.Eval ![t,v] e) N (X ^ (c + 1))) :
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (PolySum (fun t v => φ.Eval ![t,v] e) a c X) N (X ^ (c + 1)) := by
  obtain ⟨w, _, S, _, K, _, sz⟩ := sizes_exist pos
  obtain ⟨s, r, bound⟩ := sum_sizes big hn sz
  have ev := restrict_eval φ c X e
  have inputs := restrict_entries rows bound
  rw [← ev] at inputs
  have p := sum_statement (restrict_bounded hφ c) (rounds a) (X :>ₙ e)
    (radix X) S K (radix X) _ _ N s.positive s.states s.record r.word s.room s.steps r.steps inputs
  rw [ev] at p
  have q : PrefixSum _ _ _ (PolySum (fun t v => φ.Eval ![t,v] e) a c X) :=
    (p.1.of_restrict bound).transfer (polySum_iff sz pos)
  have := poly_uniform hφ a c X e
  exact ⟨q, fun _ hm _ hy => q.bound rows hm hy⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## PolySchema -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def polySpec (φ : ArithmeticSemiformula ℕ 2) (ψ : ArithmeticSemiformula ℕ 3)
    (a c : ℕ) : ArithmeticFormula ℕ :=
  “∀ X, ∀ N, ∀ H, !logDef H X → 0 < X → ↑(cutoff a c) < H + 1 →
    N < (!(powerTerm a) H) + 1 →
    (∀ t < N, ∃ v < (!(powerTerm (c + 1)) X), !φ t v ∧
      ∀ w < (!(powerTerm (c + 1)) X), !φ t w → w = v) →
    ((∀ m <⁺ N, ∃ y, !ψ X m y ∧ ∀ z, !ψ X m z → z = y) ∧
      !ψ X 0 0 ∧
      ∀ m < N, ∀ v < (!(powerTerm (c + 1)) X), !φ m v →
        ∀ y, !ψ X m y → !ψ X (m + 1) (y + v)) ∧
    ∀ m <⁺ N, ∀ y, !ψ X m y → y < m * (!(powerTerm (c + 1)) X) + 1”

def polySentence (φ : ArithmeticSemiformula ℕ 2) (a c : ℕ) : ArithmeticSentence :=
  .univCl (polySpec φ (polyFormula φ a c) a c)

def PolyStatement (φ : ArithmeticSemiformula ℕ 2) (a c : ℕ) (M : Type*)
    [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ (e : ℕ → M) (X N : M), 0 < X → (cutoff a c : M) ≤ log X → N ≤ (log X) ^ a →
    Entries (fun t v => φ.Eval ![t,v] e) N (X ^ (c + 1)) →
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (PolySum (fun t v => φ.Eval ![t,v] e) a c X) N (X ^ (c + 1))

theorem models_polySentence_iff (φ : ArithmeticSemiformula ℕ 2) (a c : ℕ) :
    V↓[ℒₒᵣ] ⊧ polySentence φ a c ↔ PolyStatement φ a c V := by
  simp [models_iff, Semiformula.eval_univCl, polySentence, polySpec, PolyStatement,
    Semiterm.val_substs, val_powerTerm, numeral_eq_natCast, eval_polyFormula,
    Entries, CorrectSum, prefix_iff, ExistsUnique, and_assoc, le_iff_lt_succ]

theorem poly_provable {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    𝗜𝚺₀ ⊢ polySentence φ a c := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply (models_polySentence_iff φ a c).mpr
  intro e X N pos big hn rows
  exact poly_correct hφ e pos big hn rows

/-- Each fixed bounded formula yields a derivation of the short-sum laws.
The boundedness of the constructed graph itself is poly_bounded. -/
theorem poly_sum_idelta0 {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    𝗜𝚫₀ ⊢ polySentence φ a c :=
  (idelta0_iff_isigma0 _).mpr (poly_provable hφ a c)

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Level -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {z w B : V}

theorem level_exists (z : V) : ∃! w, Exponential (log z) w := by
  rcases (Arithmetic.zero_le z).eq_or_lt with h | h
  · rw [← h, log_zero]
    exact ⟨1, by simp, fun _ hw => Exponential.zero_uniq hw⟩
  obtain ⟨w, _, hw, _⟩ := log_pos h
  exact ⟨w, hw, fun _ hu => hu.uniq hw⟩

noncomputable def level (z : V) : V := Classical.choose! (level_exists z)

lemma level_graph (w z : V) : w = level z ↔ Exponential (log z) w :=
  Classical.choose!_eq_iff_right _

lemma level_pow (z : V) : Exponential (log z) (level z) := (level_graph _ z).mp rfl

lemma level_spec (hz : 0 < z) : level z ≤ z ∧ z < 2*level z := by
  obtain ⟨w, l, hw, h⟩ := log_pos hz
  rw [← (level_graph w z).mpr hw]
  exact ⟨l, h⟩

instance level_bounded : Bounded₁ (level : V → V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₁ (fun x : V => x+1) := by definability
  obtain ⟨t, ht⟩ := d.1
  refine ⟨t, ?_⟩
  intro v
  apply le_trans _ (ht v)
  change level (v 0) ≤ v 0 + 1
  rcases (Arithmetic.zero_le (v 0)).eq_or_lt with h | h
  · have l : (1 : V) = level 0 := (level_graph _ _).mpr (by simp)
    rw [← h, ← l, zero_add]
  · exact le_trans (level_spec h).1 (show v 0 ≤ v 0 + 1 from le_self_add)

instance level_definable : 𝚺ᴬ₀.DefinableFunction₁ (level : V → V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel (fun w z : V => Exponential (log z) w) := by definability
  exact d.of_iff (fun _ => level_graph _ _)

lemma level_eq (hw : Pow2 w) (l : w ≤ z) (h : z < 2*w) : level z = w := by
  symm
  apply (level_graph _ _).mpr
  rw [log_eq_of_pos (lt_of_lt_of_le hw.pos l) (exponential_of_pow2 hw) l h]
  exact exponential_of_pow2 hw

lemma level_left (hz : 0 < z) : level (2*z) = 2*level z := by
  symm
  apply (level_graph _ _).mpr
  rw [log_two_mul_of_pos hz]
  exact (level_pow z).succ

lemma level_right (hz : 0 < z) : level (2*z+1) = 2*level z := by
  symm
  apply (level_graph _ _).mpr
  rw [log_two_mul_add_one_of_pos hz]
  exact (level_pow z).succ

lemma level_div (hB : Pow2 B) (hz : 0 < z) (l : z < 2*B) :
    level z * (B / level z) = B := by
  have hw := (level_pow z).range_pow2
  have ge := (level_spec hz).1
  exact mul_div_self_of_dvd.mpr
    (hw.dvd_of_le hB ((hw.le_iff_lt_two hB).mpr (lt_of_le_of_lt ge l)))

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## ShortIntervals -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y : V} {d : ℕ}

structure CountRoom (X : V) (a : ℕ) : Prop where
  large : 1 < X
  cutoff_le : (cutoff a 1 : V) ≤ log X

lemma times_le {x y u v : V} (h : x ≤ u) (k : y ≤ v) : x*y ≤ u*v :=
  (Arithmetic.mul_le_mul_right h).trans (Arithmetic.mul_le_mul_left k)

lemma le_of_balance {a b x y : V} (h : x ≤ y) (e : a+y = b+x) : a ≤ b := by
  apply (add_le_add_iff_right x).mp
  exact (add_le_add_right h _).trans_eq e

lemma standard_power (k : ℕ) : Exponential (k : V) ((2^k : ℕ) : V) := by
  simpa using power_scale (V := V) Exponential.exponential_one_two k

lemma cutoff_step {a c : ℕ} (h : (cutoff a (c + 1) : V) ≤ log X) : (cutoff a c : V) ≤ log X := by
  have hc : cutoff a c ≤ cutoff a (c + 1) := by simp only [cutoff]; omega
  exact le_trans (Nat.cast_le.mpr hc) h

def Brief (n : V) : Prop := ∃ X d, CountRoom X d ∧ n ≤ (log X)^d

lemma CountRoom.enlarge (room : CountRoom X d) (le : X ≤ Y) : CountRoom Y d :=
  ⟨room.large.trans_le le, room.cutoff_le.trans (log_monotone le)⟩

lemma Brief.mono (h : Brief n) (le : m ≤ n) : Brief m := by
  obtain ⟨X,d,room,bound⟩ := h
  exact ⟨X,d,room,le.trans bound⟩

lemma brief_of_bound (h : n ≤ (log X)^d) : Brief n := by
  let L : V := ((2^cutoff d 1 : ℕ) : V)
  let Y := 2+X+L
  have two : (2 : V) ≤ Y := le_trans le_self_add le_self_add
  have xl : X ≤ Y := le_trans le_add_self le_self_add
  have lim : (cutoff d 1 : V) ≤ log Y :=
    (standard_power (V := V) (cutoff d 1)).log_eq_of_exp.ge.trans
      (log_monotone (show L ≤ Y from le_add_self))
  exact ⟨Y,d,⟨one_lt_two.trans_le two,lim⟩,
    h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone xl) d)⟩

lemma Brief.mul (l : Brief m) (r : Brief n) : Brief (m*n) := by
  obtain ⟨X,d,_,hm⟩ := l
  obtain ⟨Y,e,_,hn⟩ := r
  apply brief_of_bound (X := X+Y) (d := d+e)
  rw [pow_add]
  exact times_le (hm.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le_self_add) d))
    (hn.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le_add_self) e))

lemma standard_brief (m : ℕ) : Brief (m : V) := by
  apply brief_of_bound (d := 1) (X := ((2^m : ℕ) : V))
  rw [pow_one,(standard_power (V := V) m).log_eq_of_exp]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
