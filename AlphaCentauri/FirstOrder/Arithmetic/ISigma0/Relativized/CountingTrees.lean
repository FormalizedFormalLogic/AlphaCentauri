module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.Relativized.ShortSum
public import Foundation.Vorspiel.Tactic.Disj
/-! # Relativized counting trees

Sums over families and counting trees over `ℒₒᵣ(R)`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V]
    [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction]

section SumRules

/-- A bounded-definable running sum up to the endpoint n. -/
structure Running (n : V) (f f₀ : V → V) : Prop where
  bounded : Bounded₁ f₀
  formula : 𝚺ᴿ₀.DefinableFunction₁ f₀
  zero : f₀ 0 = 0
  next : ∀ i < n, f₀ (i + 1) = f₀ i + f i

def Sums (n : V) (f : V → V) (a : V) : Prop := ∃ f₀, Running n f f₀ ∧ f₀ n = a

variable {n m a b : V} {f g f₀ f₁ : V → V}

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Running.restrict (hu : Running n f f₀) (hm : m ≤ n) : Running m f f₀ :=
  ⟨hu.bounded, hu.formula, hu.zero, fun i h ↦ hu.next i (lt_of_lt_of_le h hm)⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Running.sums (hu : Running n f f₀) : Sums n f (f₀ n) := ⟨f₀, hu, rfl⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Sums.congr (ha : Sums n f a) (e : ∀ i < n, f i = g i) : Sums n g a := by
  obtain ⟨f₀, hu, endpt⟩ := ha
  use f₀
  exact ⟨⟨hu.bounded, hu.formula, hu.zero, fun i hi ↦ by rw [hu.next i hi, e i hi]⟩, endpt⟩

lemma Sums.mono (ha : Sums n f a) (hb : Sums n g b) (le : ∀ i < n, f i ≤ g i) :
    a ≤ b := by
  obtain ⟨f₀, hu, rfl⟩ := ha
  obtain ⟨f₁, hv, rfl⟩ := hb
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have vb := hv.bounded
  have vf := hv.formula
  suffices ∀ i ≤ n, f₀ i ≤ f₁ i from this n le_rfl
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero => simp [hu.zero, hv.zero]
  case succ i ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    rw [hu.next i lt, hv.next i lt]
    exact (add_le_add_left (ih lt.le) (f i)).trans (add_le_add_right (le i lt) _)

lemma Sums.unique (ha : Sums n f a) (hb : Sums n f b) : a = b :=
  le_antisymm (ha.mono hb (fun _ _ ↦ le_rfl)) (hb.mono ha (fun _ _ ↦ le_rfl))

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Sums.add (ha : Sums n f a) (hb : Sums n g b) :
    Sums n (fun i ↦ f i + g i) (a + b) := by
  obtain ⟨f₀, hu, rfl⟩ := ha
  obtain ⟨f₁, hv, rfl⟩ := hb
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have vb := hv.bounded
  have vf := hv.formula
  have hd : Graph₁ (fun i ↦ f₀ i + f₁ i) := by definability
  use fun i ↦ f₀ i + f₁ i
  refine ⟨⟨hd.bound, hd.graph, by simp [hu.zero, hv.zero], ?_⟩, rfl⟩
  intro i hi
  rw [hu.next i hi, hv.next i hi]
  ac_rfl

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Sums.scale (ha : Sums n f a) (c : V) :
    Sums n (fun i ↦ c * f i) (c * a) := by
  obtain ⟨f₀, hu, rfl⟩ := ha
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have hd : Graph₁ (fun i ↦ c * f₀ i) := by definability
  exact ⟨fun i ↦ c * f₀ i, ⟨hd.bound, hd.graph, by simp [hu.zero],
    fun i hi ↦ by rw [hu.next i hi, mul_add]⟩, rfl⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma sum_constant (n c : V) : Sums n (fun _ ↦ c) (n * c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hd : Graph₁ (fun i ↦ i * c) := by definability
  exact ⟨fun i ↦ i * c, ⟨hd.bound, hd.graph, by simp, fun _ _ ↦ by simp [add_mul]⟩, rfl⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma sum_zero (n : V) : Sums n (fun _ ↦ (0 : V)) 0 := by
  simpa using sum_constant n 0

lemma Sums.bound (ha : Sums n f a) (h : ∀ i < n, f i ≤ b) : a ≤ n * b :=
  ha.mono (sum_constant n b) h

/-- Split two consecutive intervals by the uniqueness of the shifted run. -/
lemma sum_append (whole : Sums (n + m) f a) (left : Sums n f b)
    {c : V} (right : Sums m (fun i ↦ f (n + i)) c) : a = b + c := by
  obtain ⟨f₀, hu, rfl⟩ := whole
  obtain ⟨f₁, hv, rfl⟩ := right
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have vb := hv.bounded
  have vf := hv.formula
  suffices ∀ i ≤ m, f₀ (n + i) = b + f₁ i from this m le_rfl
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero =>
    intro _
    rw [add_zero, hv.zero, add_zero]
    exact (hu.restrict le_self_add).sums.unique left
  case succ i ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    rw [← add_assoc, hu.next _ (add_lt_add_right lt _), hv.next i lt, ih lt.le, add_assoc]

end SumRules

section SumFamily

variable {a c : ℕ} {X m n : V}

private def slice (φ : Semiformula ℒₒᵣ(R) ℕ 3) : Semiformula ℒₒᵣ(R) ℕ 2 :=
  “i v. !(Rew.shift ▹ φ) &0 i v”

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
/-- One formula for the sums of all rows, with the row number as an input. -/
lemma family_formula {F : V → V → V → Prop} [hF : 𝚺ᴿ₀.DefinableRel₃ F]
    (a c : ℕ) (X : V) :
    𝚺ᴿ₀.DefinableRel₃ (fun t i y ↦ PolySum (F t) a c X i y) := by
  obtain ⟨e, φ, hφ, rfl⟩ : ∃ (e : ℕ → V) (φ : Semiformula ℒₒᵣ(R) ℕ 3),
      ℬ[<, ℒₒᵣ(R)].Hierarchy 𝚺 0 φ ∧ F = fun t i v ↦ φ.Eval ![t, i, v] e := by
    rcases hF with ⟨θ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
      (by funext t i v; simp [Semiformula.eval_rewriteMap, hp.df.iff])⟩
  have hs : ℬ[<, ℒₒᵣ(R)].Hierarchy 𝚺 0 (slice φ) := by simp [slice, hφ]
  let ψ : Semiformula ℒₒᵣ(R) ℕ 3 :=
    “t i y. !(Rew.shift ▹ expose (polyFormula (slice φ) a c)) t &0 i y”
  have hd : ℬ[<, ℒₒᵣ(R)].Hierarchy 𝚺 0 ψ := by simp [ψ, poly_bounded hs]
  apply (Bounding.definable_of_hierarchy hd (X :>ₙ e)).of_iff
  intro v
  simp [ψ, eval_expose, eval_polyFormula, slice]

lemma model_sum {R : V → V → Prop} [hF : 𝚺ᴿ₀.DefinableRel R]
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a)
    (rows : Entries R n (X ^ (c + 1))) :
    CorrectSum R (PolySum R a c X) n (X ^ (c + 1)) := by
  obtain ⟨e, φ, hφ, rfl⟩ : ∃ (e : ℕ → V) (φ : Semiformula ℒₒᵣ(R) ℕ 2),
      ℬ[<, ℒₒᵣ(R)].Hierarchy 𝚺 0 φ ∧ R = fun t v ↦ φ.Eval ![t, v] e := by
    rcases hF with ⟨θ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
      (by funext t v; simp [Semiformula.eval_rewriteMap, hp.df.iff])⟩
  exact poly_correct hφ e pos big hn rows

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
private lemma realize {f : V → V → V} {l : V} {S : V → V → V → Prop}
    [𝚺ᴿ₀.DefinableRel₃ S] (small : ∀ t < m, ∀ i < n, f t i < l)
    (correct : ∀ t < m, CorrectSum (fun i y ↦ f t i = y) (S t) n l) :
    ∃ U : V → V → V, Bounded₂ U ∧ 𝚺ᴿ₀.DefinableFunction₂ U ∧
      ∀ t < m, Running n (f t) (U t) ∧ ∀ i ≤ n, U t i ≤ i * l := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let pick := fun y t i ↦ (t < m ∧ S t i y) ∨ (¬ t < m ∧ y = 0)
  have dD : 𝚺ᴿ₀.DefinableRel₃ pick := by unfold pick; definability
  let B := m + n * l + 1
  have room : m < B := le_iff_lt_succ.mp le_self_add
  have dec : DecoderGraph pick B n := by
    intro t _ i hi
    by_cases ht : t < m
    · obtain ⟨y, hy, un⟩ := (correct t ht).1.total i hi
      have hyb : y ≤ n * l := ((correct t ht).2 i hi y hy).trans (Arithmetic.mul_le_mul_right hi)
      refine ⟨y, le_iff_lt_succ.mp (hyb.trans le_add_self), .inl ⟨ht, hy⟩, ?_⟩
      rintro z _ (⟨_, hz⟩ | ⟨h, _⟩)
      · exact un z hz
      · exact (h ht).elim
    · use 0
      refine ⟨(Arithmetic.zero_le _).trans_lt room, .inr ⟨ht, rfl⟩, ?_⟩
      rintro z _ (⟨h, _⟩ | ⟨_, hz⟩)
      · exact (ht h).elim
      · exact hz
  use decoder dec
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro t ht
  have good (i : V) (hi : i ≤ n) : S t i (decoder dec t i) := by
    rcases (decoder_spec dec (ht.trans room) hi).2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (h ht).elim
  have d : Graph₁ (fun i ↦ decoder dec t i) := by definability
  have p := (correct t ht).1
  refine ⟨⟨d.bound, d.graph,
    (p.total 0 (Arithmetic.zero_le _)).unique (good 0 (Arithmetic.zero_le _)) p.zero, ?_⟩,
    fun i hi ↦ (correct t ht).2 _ hi _ (good i hi)⟩
  intro i hi
  have s := succ_le_iff_lt.mpr hi
  exact (p.total _ s).unique (good _ s) (p.next i hi _ (small _ ht _ hi) rfl _ (good i hi.le))

/-- Totalize a whole table of sums. A model element indexes the rows.
Only the number of columns is required to be short. -/
lemma uniform_sums {f : V → V → V} [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a)
    (small : ∀ t < m, ∀ i < n, f t i < X ^ (c + 1)) :
    ∃ U : V → V → V, Bounded₂ U ∧ 𝚺ᴿ₀.DefinableFunction₂ U ∧
      ∀ t < m, Running n (f t) (U t) ∧ ∀ i ≤ n, U t i ≤ i * X ^ (c + 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun t i y ↦ f t i = y
  let l := X ^ (c + 1)
  let S := fun t i y ↦ PolySum (R t) a c X i y
  have hF : 𝚺ᴿ₀.DefinableRel₃ R := by unfold R; definability
  have hA : 𝚺ᴿ₀.DefinableRel₃ S := family_formula (F := R) a c X
  have correct (t : V) (ht : t < m) : CorrectSum (R t) (S t) n l := by
    have : 𝚺ᴿ₀.DefinableRel (fun i y ↦ f t i = y) := by definability
    apply model_sum pos big hn
    intro i hi
    exact ⟨f t i, ⟨small t ht i hi, rfl⟩, fun _ h ↦ h.2.symm⟩
  exact realize (S := S) small correct

lemma sum_exists {f : V → V} [Bounded₁ f] [𝚺ᴿ₀.DefinableFunction₁ f]
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a)
    (small : ∀ i < n, f i < X ^ (c + 1)) :
    ∃! y, Sums n f y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (fun (_ : V) i ↦ f i) := by definability
  have := d.bound
  have := d.graph
  obtain ⟨U, _, _, h⟩ := uniform_sums (f := fun (_ : V) i ↦ f i) (m := 1)
    pos big hn (fun _ _ ↦ small)
  have r := (h 0 zero_lt_one).1.sums
  exact ⟨_, r, fun _ e ↦ e.unique r⟩

end SumFamily

section Rectangle

variable {a c : ℕ} {X m n u v : V} {f : V → V → V}

def DoubleSum (m n : V) (f : V → V → V) (u : V) : Prop :=
  ∃ r : V → V, (∀ i < m, Sums n (f i) (r i)) ∧ Sums m r u

lemma DoubleSum.unique (hu : DoubleSum m n f u) (hv : DoubleSum m n f v) : u = v := by
  obtain ⟨_, ru, su⟩ := hu
  obtain ⟨_, rv, sv⟩ := hv
  exact (su.congr (fun i hi ↦ (ru i hi).unique (rv i hi))).unique sv

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma cutoff_step (h : (cutoff a (c + 1) : V) ≤ log X) : (cutoff a c : V) ≤ log X := by
  have hc : cutoff a c ≤ cutoff a (c + 1) := by simp only [cutoff]; omega
  exact le_trans (Nat.cast_le.mpr hc) h

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma short_lt (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a) :
    n < X := by
  obtain ⟨_, _, _, hS, _, _, sz⟩ := sizes_exist pos
  exact lt_of_lt_of_le (sum_sizes big hn sz).1.room hS

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma subtotal_lt (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a)
    {i y : V} (hi : i ≤ n) (hy : y ≤ i * X ^ (c + 1)) :
    y < X ^ (c + 1 + 1) := by
  rw [pow_succ, mul_comm]
  exact lt_of_le_of_lt hy (mul_lt_mul_of_pos_right
    (lt_of_le_of_lt hi (short_lt pos big hn)) (pow_pos pos _))

variable [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]

lemma double_exists (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X) ^ a) (hn : n ≤ (log X) ^ a)
    (small : ∀ i < m, ∀ j < n, f i j < X ^ (c + 1)) :
    ∃! y, DoubleSum m n f y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨U, _, _, h⟩ := uniform_sums pos (cutoff_step big) hn small
  have d : Graph₁ (fun i ↦ U i n) := by definability
  have := d.bound
  have := d.graph
  obtain ⟨y, hy, _⟩ := sum_exists (f := fun i ↦ U i n) pos big hm
    (fun i hi ↦ subtotal_lt pos (cutoff_step big) hn le_rfl ((h i hi).2 n le_rfl))
  have hd : DoubleSum m n f y := ⟨_, fun i hi ↦ (h i hi).1.sums, hy⟩
  exact ⟨_, hd, fun _ e ↦ e.unique hd⟩

/-- A double sum is unchanged by swapping rows and columns. -/
lemma DoubleSum.swap (h : DoubleSum m n f u)
    (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X) ^ a) (hn : n ≤ (log X) ^ a)
    (small : ∀ i < m, ∀ j < n, f i j < X ^ (c + 1)) :
    DoubleSum n m (fun j i ↦ f i j) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨r, hr, su⟩ := h
  have d : Graph₂ (fun j i ↦ f i j) := by definability
  have := d.bound
  have := d.graph
  obtain ⟨U, _, _, hU⟩ := uniform_sums (f := fun j i ↦ f i j) (m := n)
    pos (cutoff_step big) hm (fun j hj i hi ↦ small i hi j hj)
  have e : Graph₂ (fun i j ↦ U j i) := by definability
  have := e.bound
  have := e.graph
  obtain ⟨T, _, _, hT⟩ := uniform_sums (f := fun i j ↦ U j i) (m := m + 1)
    pos big hn (fun i hi j hj ↦ subtotal_lt pos (cutoff_step big) hm
      (lt_succ_iff_le.mp hi) ((hU j hj).2 i (lt_succ_iff_le.mp hi)))
  have ht (i : V) (hi : i ≤ m) : Sums n (fun j ↦ U j i) (T i n) :=
    (hT i (le_iff_lt_succ.mp hi)).1.sums
  have dT : Graph₁ (fun i ↦ T i n) := by definability
  have run : Running m r (fun i ↦ T i n) := by
    refine ⟨dT.bound, dT.graph, ?_, ?_⟩
    · exact ((ht 0 (Arithmetic.zero_le m)).congr
        (g := fun _ ↦ 0) (fun j hj ↦ (hU j hj).1.zero)).unique (sum_zero n)
    · intro i hi
      apply Sums.unique (ht _ (succ_le_iff_lt.mpr hi))
      exact ((ht i hi.le).add (hr i hi)).congr (fun j hj ↦ ((hU j hj).1.next i hi).symm)
  exact ⟨fun j ↦ U j m, fun j hj ↦ (hU j hj).1.sums, (run.sums.unique su) ▸ ht m le_rfl⟩

end Rectangle

section Reindex

variable {a c : ℕ} {X m n u k : V} {f g : V → V}

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
/-- A single nonzero entry, possibly of weight zero. -/
lemma sum_single (hk : k < n) (hz : ∀ i < n, i ≠ k → f i = 0) :
    Sums n f (f k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let g := fun i ↦ if k < i then f k else 0
  have bd : Bounded₁ g := by
    use &(f k)
    intro w
    by_cases h : k < w 0
    · simp [g, h]
    · simp [g, h]
  have df : 𝚺ᴿ₀.DefinableFunction₁ g := by
    have d : 𝚺ᴿ₀.DefinableRel (fun y i ↦ (k < i ∧ y = f k) ∨ (¬k < i ∧ y = 0)) := by
      definability
    apply d.of_iff
    intro w
    by_cases h : k < w 1 <;> simp [g, h]
  use g
  refine ⟨⟨bd, df, by simp [g], ?_⟩, by simp [g, hk]⟩
  intro i hi
  rcases lt_trichotomy i k with lt | rfl | gt
  · simp [g, hz i hi lt.ne, lt_succ_iff_le, lt.not_ge, lt.not_gt]
  · simp [g]
  · simp [g, hz i hi gt.ne', gt, lt_succ_iff_le, gt.le]

open Classical in
noncomputable def masked (R : V → V → Prop) (f : V → V) (i j : V) : V :=
  if R i j then f i else 0

variable {R : V → V → Prop} [𝚺ᴿ₀.DefinableRel R]
variable [Bounded₁ f] [𝚺ᴿ₀.DefinableFunction₁ f]

instance masked_bounded : Bounded₂ (masked R f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (fun i (_ : V) ↦ f i) := by definability
  obtain ⟨t, ht⟩ := d.bound
  use t
  intro w
  apply le_trans _ (ht w)
  by_cases h : R (w 0) (w 1) <;> simp [masked, h]

instance masked_definable : 𝚺ᴿ₀.DefinableFunction₂ (masked R f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴿ₀.DefinableRel₃
      (fun y i j ↦ (R i j ∧ y = f i) ∨ (¬ R i j ∧ y = 0)) := by definability
  apply d.of_iff
  intro w
  by_cases h : R (w 1) (w 2) <;> simp [masked, h]

/-- Sum over the columns of the graph of a short map, allowing nontrivial fibers. -/
lemma sum_fibers (s : Sums m f u) (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X) ^ a) (hn : n ≤ (log X) ^ a) (small : ∀ i < m, f i < X ^ (c + 1))
    (rows : ∀ i < m, ∃! j, j < n ∧ R i j) :
    DoubleSum n m (fun j i ↦ masked R f i j) u := by
  have h : DoubleSum m n (masked R f) u := by
    refine ⟨f, ?_, s⟩
    intro i hi
    obtain ⟨j, ⟨hj, hp⟩, hu⟩ := rows i hi
    have r := sum_single (f := masked R f i) hj (fun l hl ne ↦ by
      have z : ¬R i l := fun e ↦ ne (hu l ⟨hl, e⟩)
      simp [masked, z])
    rwa [show masked R f i j = f i by simp [masked, hp]] at r
  apply h.swap pos big hm hn
  intro i hi j _
  by_cases e : R i j
  · simpa [masked, e] using small i hi
  · simpa [masked, e] using (pow_pos pos (c + 1))

lemma sum_reindex (s : Sums m f u) (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X) ^ a) (hn : n ≤ (log X) ^ a) (small : ∀ i < m, f i < X ^ (c + 1))
    (rows : ∀ i < m, ∃! j, j < n ∧ R i j)
    (cols : ∀ j < n, ∃! i, i < m ∧ R i j)
    (matchval : ∀ i < m, ∀ j < n, R i j → f i = g j) :
    Sums n g u := by
  obtain ⟨r, hr, sr⟩ := sum_fibers s pos big hm hn small rows
  apply sr.congr
  intro j hj
  obtain ⟨i, ⟨hi, hp⟩, hu⟩ := cols j hj
  have single := sum_single (f := fun l ↦ masked R f l j) hi (fun l hl ne ↦ by
    have z : ¬R l j := fun e ↦ ne (hu l ⟨hl, e⟩)
    simp [masked, z])
  exact ((hr j hj).unique single).trans (by simp [masked, hp, matchval _ hi _ hj hp])

end Reindex

section Union

variable {n v : V} {g : V → V}

lemma Running.mono {f : V → V} (h : Running n g f) {i j : V} (hij : i ≤ j) (hj : j ≤ n) :
    f i ≤ f j := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  suffices ∀ k ≤ n, i ≤ k → f i ≤ f k from this j hj hij
  intro k
  induction k using Relativized.succ_induction
  · definability
  case zero =>
    intro _ hi
    rw [le_antisymm hi (Arithmetic.zero_le i)]
  case succ k ih =>
    intro hk hi
    rcases hi.eq_or_lt with eq | lt
    · rw [eq]
    · have hkn := succ_le_iff_lt.mp hk
      rw [h.next k hkn]
      exact (ih hkn.le (lt_succ_iff_le.mp lt)).trans le_self_add

lemma Sums.entry_le (s : Sums n g v) {j : V} (hj : j < n) : g j ≤ v := by
  obtain ⟨f, hr, rfl⟩ := s
  apply le_trans _ (hr.mono (succ_le_iff_lt.mpr hj) le_rfl)
  rw [hr.next j hj]
  exact le_add_self

end Union

section Tree

variable {t B e d : V} {f g : V → V}

/-- One direction of the averaging inequality for the difference f - g. -/
def GapTree (B e : V) (f g : V → V) : Prop :=
  ∀ z, 0 < z → z < B →
    2 * f z + (g (2 * z) + g (2 * z + 1)) ≤
      2 * g z + (f (2 * z) + f (2 * z + 1)) + 2 * e

/-- Two-sided averaging error for a single nonnegative numerator. -/
def AverageTree (B e : V) (f : V → V) : Prop :=
  GapTree B e f (fun _ ↦ 0) ∧ GapTree B e (fun _ ↦ 0) f

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma children {z : V} (hz : 0 < z) (lt : z < B) :
    0 < 2 * z ∧ 2 * z < 2 * B ∧ 0 < 2 * z + 1 ∧ 2 * z + 1 < 2 * B := by
  have pos := mul_pos zero_lt_two hz
  have l : 2 * z + 1 < 2 * B :=
    lt_of_lt_of_le (by rw [mul_add, mul_one]; exact add_lt_add_right one_lt_two _)
      (Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr lt))
  exact ⟨pos, (lt_add_one _).trans l, pos.trans (lt_add_one _), l⟩

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
private lemma combine_children {x y u v s r : V}
    (h : 2 * x + (u + v) ≤ 2 * y + (s + r) + 2 * e)
    (l : s ≤ u + d) (rr : r ≤ v + d) : x ≤ y + (d + e) := by
  have sr : s + r ≤ (u + v) + 2 * d := by
    rw [two_mul, add_add_add_comm]
    exact (add_le_add_left l r).trans (add_le_add_right rr _)
  have he := h.trans (add_le_add_left (add_le_add_right sr (2 * y)) (2 * e))
  apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : V) < 2)).mp
  apply (add_le_add_iff_right (u + v)).mp
  simpa only [mul_add, add_assoc, add_comm, add_left_comm] using he

/-- A leaf bound `d` on `f - g` gives the root bound `d + t * e`. -/
lemma GapTree.root [Bounded₁ f] [𝚺ᴿ₀.DefinableFunction₁ f]
    [Bounded₁ g] [𝚺ᴿ₀.DefinableFunction₁ g]
    (h : GapTree B e f g) (pow : Exponential t B)
    (leaf : ∀ z, B ≤ z → z < 2 * B → f z ≤ g z + d) :
    f 1 ≤ g 1 + (d + t * e) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have aux (i : V) : ∀ w ≤ B, Exponential i w → ∀ z < 2 * B,
      0 < z → B ≤ z * w → f z ≤ g z + (d + i * e) := by
    induction i using Relativized.succ_induction
    · definability
    case zero =>
      intro w _ hw z l _ b
      rw [Exponential.zero_uniq hw, mul_one] at b
      simpa using leaf z b l
    case succ i ih =>
      intro w hw hex z l hz b
      rcases lt_or_ge z B with lt | ge
      · obtain ⟨v, rfl, hv⟩ := Exponential.exponential_succ.mp hex
        have r := ih v (le_trans le_two_mul_left hw) hv
        obtain ⟨pl, ll, pr, lr⟩ := children hz lt
        have b' : B ≤ 2 * z * v := by rwa [mul_comm 2 z, mul_assoc]
        have b'' : B ≤ (2 * z + 1) * v := b'.trans (Arithmetic.mul_le_mul_right le_self_add)
        rw [add_mul, one_mul, ← add_assoc d]
        exact combine_children (h z hz lt) (r _ ll pl b') (r _ lr pr b'')
      · exact (leaf z ge l).trans (add_le_add_right le_self_add _)
  have b := pos_iff_one_le.mp pow.range_pos
  have lt : 1 < 2 * B := lt_of_lt_of_le one_lt_two (by simpa using b)
  exact aux t B le_rfl pow 1 lt zero_lt_one (by simp)

end Tree

section Forest

variable {a c : ℕ} {t B e d X n u v : V} {f g : V → V → V} {f₀ f₁ : V → V}

lemma sum_gap (hp : ∀ z < 2 * B, Sums n (f z) (f₀ z))
    (hq : ∀ z < 2 * B, Sums n (g z) (f₁ z))
    (trees : ∀ j < n, GapTree B e (fun z ↦ f z j) (fun z ↦ g z j)) :
    GapTree B (n * e) f₀ f₁ := by
  intro z hz lt
  obtain ⟨_, ll, _, lr⟩ := children hz lt
  have lz := lt_of_lt_of_le lt le_two_mul_left
  have s := ((hp z lz).scale 2).add ((hq _ ll).add (hq _ lr))
  have r := (((hq z lz).scale 2).add ((hp _ ll).add (hp _ lr))).add ((sum_constant n e).scale 2)
  exact s.mono r (fun j hj ↦ trees j hj z hz lt)

/-- A large discrepancy at the common root forces a short sum
discrepancy on a single leaf. All values are scaled by one denominator. -/
lemma forest_leaf [Bounded₂ f] [𝚺ᴿ₀.DefinableFunction₂ f]
    [Bounded₂ g] [𝚺ᴿ₀.DefinableFunction₂ g]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X) ^ a) (nz : 0 < n)
    (sp : ∀ z < 2 * B, ∀ j < n, f z j < X ^ (c + 1))
    (sq : ∀ z < 2 * B, ∀ j < n, g z j < X ^ (c + 1))
    (trees : ∀ j < n, GapTree B e (fun z ↦ f z j) (fun z ↦ g z j))
    (roots : ∀ j < n, f 1 j = u ∧ g 1 j = v)
    (gap : v + (d + t * e) < u) :
    ∃ z, B ≤ z ∧ z < 2 * B ∧ ∃ x y, Sums n (f z) x ∧ Sums n (g z) y ∧ y + n * d < x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨f₂, _, _, hR⟩ := uniform_sums pos big len sp
  obtain ⟨f₃, _, _, hS⟩ := uniform_sums pos big len sq
  have rp : Graph₁ (fun z ↦ f₂ z n) := by definability
  have rq : Graph₁ (fun z ↦ f₃ z n) := by definability
  have := rp.bound
  have := rp.graph
  have := rq.bound
  have := rq.graph
  have hp (z : V) (hz : z < 2 * B) := (hR z hz).1.sums
  have hq (z : V) (hz : z < 2 * B) := (hS z hz).1.sums
  have h := sum_gap (f₀ := fun z ↦ f₂ z n) (f₁ := fun z ↦ f₃ z n) hp hq trees
  by_contra no
  have leaves (z : V) (l : B ≤ z) (r : z < 2 * B) : f₂ z n ≤ f₃ z n + n * d :=
    le_of_not_gt (fun gt ↦ no ⟨z, l, r, _, _, hp z r, hq z r, gt⟩)
  have bound := h.root pow leaves
  have b := pos_iff_one_le.mp pow.range_pos
  have lt : 1 < 2 * B := lt_of_lt_of_le one_lt_two (by simpa using b)
  have pu := ((hp 1 lt).congr (g := fun _ ↦ u) (fun j hj ↦ (roots j hj).1)).unique
    (sum_constant n u)
  have qv := ((hq 1 lt).congr (g := fun _ ↦ v) (fun j hj ↦ (roots j hj).2)).unique
    (sum_constant n v)
  apply gap.not_ge
  apply (mul_le_mul_iff_right₀ nz).mp
  rw [pu, qv] at bound
  simpa only [mul_add, mul_left_comm] using bound

end Forest

section Mask

variable {B e : V} {f g f₀ f₁ : V → V}

/-- One transformation on node indices, extended to the dummy node zero. -/
structure TreeMask (B : V) (f₂ : V → V) : Prop where
  root : f₂ 1 = 1
  within : ∀ z < 2 * B, f₂ z < 2 * B
  inner : ∀ z, 0 < z → z < B → 0 < f₂ z ∧ f₂ z < B
  branch : ∀ z, 0 < z → z < B →
    (f₂ (2 * z) = 2 * f₂ z ∧ f₂ (2 * z + 1) = 2 * f₂ z + 1) ∨
    (f₂ (2 * z) = 2 * f₂ z + 1 ∧ f₂ (2 * z + 1) = 2 * f₂ z)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma GapTree.mask {f₂ : V → V} (h : GapTree B e f g) (m : TreeMask B f₂) :
    GapTree B e (fun z ↦ f (f₂ z)) (fun z ↦ g (f₂ z)) := by
  intro z hz lz
  obtain ⟨hl, hr⟩ := m.inner z hz lz
  have step := h (f₂ z) hl hr
  dsimp only
  rcases m.branch z hz lz with ⟨l, r'⟩ | ⟨l, r'⟩
  · rwa [l, r']
  · rw [l, r', add_comm (g (2 * f₂ z + 1)), add_comm (f (2 * f₂ z + 1))]
    exact step

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma GapTree.add {e' : V} (h : GapTree B e f g) (k : GapTree B e' f₀ f₁) :
    GapTree B (e + e') (fun z ↦ f z + f₀ z) (fun z ↦ g z + f₁ z) := by
  intro z hz lz
  have hg := h z hz lz
  have hf := k z hz lz
  have total := (add_le_add_left hg _).trans (add_le_add_right hf _)
  simpa only [mul_add, add_assoc, add_comm, add_left_comm] using total

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
/-- Twice the signed combination of average trees, with numerator error `4 * e`. -/
lemma combination (hp : AverageTree B e f) (hq : AverageTree B e g)
    (hr : AverageTree B e f₀) :
    GapTree B ((e + e) + (e + e)) (fun z ↦ 2 * f z) (fun z ↦ g z + f₀ z) ∧
    GapTree B ((e + e) + (e + e)) (fun z ↦ g z + f₀ z) (fun z ↦ 2 * f z) := by
  constructor
  · simpa only [two_mul, add_zero, zero_add] using
      (hp.1.add hp.1).add (hq.2.add hr.2)
  · simpa only [two_mul, add_zero, zero_add] using
      (hq.1.add hr.1).add (hp.2.add hp.2)

end Mask

instance binaryLevel_definable : 𝚺ᴿ₀.DefinableFunction₁ (binaryLevel : V → V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴿ₀.DefinableRel (fun w z : V ↦ Exponential (log z) w) := by definability
  exact d.of_iff (fun _ ↦ binaryLevel_graph _ _)

section Exact

variable {B x y z k : V} {f g : V → V}

noncomputable def mass (g : V → V) (x k : V) := g (x + k) - g x

lemma Running.interval (h : Running B f g) (lim : x + k ≤ B) :
    Sums k (fun i ↦ f (x + i)) (mass g x k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  have d : Graph₁ (fun i ↦ g (x + i) - g x) := by definability
  use fun i ↦ g (x + i) - g x
  refine ⟨⟨d.bound, d.graph, by simp, ?_⟩, rfl⟩
  intro i hi
  have l := lt_of_lt_of_le (add_lt_add_right hi x) lim
  rw [← add_assoc, h.next _ l, add_comm (g (x + i)), add_sub_of_le (h.mono le_self_add l.le),
    add_comm]

lemma Running.mass_split (h : Running B f g) (lim : x + (y + k) ≤ B) :
    mass g x (y + k) = mass g x y + mass g (x + y) k := by
  have e : x + y + k ≤ B := by rwa [add_assoc]
  apply sum_append (h.interval lim) (h.interval (le_self_add.trans e))
  exact (h.interval e).congr (by intro i _; rw [add_assoc])

noncomputable def node (B : V) (g : V → V) (z : V) : V :=
  let w := binaryLevel z
  let k := B / w
  w * mass g ((z - w) * k) k

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma node_defined [Bounded₁ g] [𝚺ᴿ₀.DefinableFunction₁ g] (B : V) :
    Graph₁ (node B g) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold node mass
  definability

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma node_limit (hB : Pow2 B) (hz : 0 < z) (lt : z < 2 * B) :
    (z - binaryLevel z) * (B / binaryLevel z) + B / binaryLevel z ≤ B := by
  obtain ⟨l, r⟩ := binaryLevel_spec hz
  rw [two_mul] at r
  have d : z - binaryLevel z + 1 ≤ binaryLevel z :=
    succ_le_iff_lt.mpr ((Arithmetic.tsub_lt_iff_left l).mpr r)
  apply le_trans _ (binaryLevel_div hB hz lt).le
  simpa only [add_mul, one_mul] using
    (Arithmetic.mul_le_mul_right d : (z - binaryLevel z + 1) * (B / binaryLevel z) ≤ _)

lemma node_bound (hB : Pow2 B) (h : Running B f g) (bit : ∀ i < B, f i ≤ 1)
    (hz : 0 < z) (lt : z < 2 * B) : node B g z ≤ B := by
  have lim := node_limit hB hz lt
  have b := (h.interval lim).bound (b := 1)
    (fun i hi ↦ bit _ (lt_of_lt_of_le (add_lt_add_right hi _) lim))
  rw [mul_one] at b
  exact le_trans (Arithmetic.mul_le_mul_left b) (binaryLevel_div hB hz lt).le

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma node_leaf (hB : Pow2 B) (h : Running B f g) (hi : x < B) :
    node B g (B + x) = B * f x := by
  have l : B + x < 2 * B := by rw [two_mul]; exact add_lt_add_right hi _
  simp only [node, mass, binaryLevel_eq hB le_self_add l, div_self hB.pos, add_sub_self',
    mul_one, h.next _ hi]

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma node_root (h : Running B f g) : node B g 1 = g B := by
  have one : (1 : V) = binaryLevel 1 := (binaryLevel_graph _ _).mpr (by simp)
  simp [node, ← one, mass, h.zero]

lemma node_step (hB : Pow2 B) (h : Running B f g) (hz : 0 < z) (lt : z < B) :
    2 * node B g z = node B g (2 * z) + node B g (2 * z + 1) := by
  let w := binaryLevel z
  let k := B / (2 * w)
  let i := (z - w) * (B / w)
  have l := lt_of_lt_of_le lt le_two_mul_left
  obtain ⟨hl, ll, _, _⟩ := children hz lt
  have div : 2 * w * k = B := by
    have d := binaryLevel_div hB hl ll
    rwa [binaryLevel_left hz] at d
  have half : B / w = k + k := by
    apply mul_left_cancel₀ (binaryLevel_pow z).range_pos.ne'
    rw [binaryLevel_div hB hz l, ← two_mul, ← mul_assoc, mul_comm w 2, div]
  have ge : w ≤ z := (binaryLevel_spec hz).1
  have start : (2 * z - 2 * w) * k = i := by
    unfold i
    rw [← Arithmetic.mul_sub ge, half, ← two_mul, mul_comm 2 (z - w), mul_assoc]
  have middle : (2 * z + 1 - 2 * w) * k = i + k := by
    rw [add_comm (2 * z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_mul, one_mul, start, add_comm]
  have lim : i + (k + k) ≤ B := by rw [← half]; exact node_limit hB hz l
  have split : mass g i (B / w) = mass g i k + mass g (i + k) k := by
    rw [half]
    exact h.mass_split lim
  simp only [node, binaryLevel_left hz, binaryLevel_right hz]
  change 2 * (w * mass g i (B / w)) =
    2 * w * mass g ((2 * z - 2 * w) * k) k + 2 * w * mass g ((2 * z + 1 - 2 * w) * k) k
  rw [start, middle, split, ← mul_assoc, mul_add]

end Exact

section Xor

variable {t B z v x y i b : V}

def XorSpec (t z x y : V) : Prop :=
  y < binaryLevel z ∧ ∀ i < log z, digit i y = 1 ↔
    digit i (z - binaryLevel z) ≠ digit (t - log z + i) x

lemma xor_exists (t z x : V) : ∃! y, XorSpec t z x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i ↦ digit i (z - binaryLevel z) ≠ digit (t - log z + i) x
  have hp : 𝚺ᴿ₀.DefinablePred P := by unfold P; definability
  exact bit_comprehension (P := P) (binaryLevel_pow z)

noncomputable def xorPath (t z x : V) := Classical.choose! (xor_exists t z x)

lemma xor_graph (t z x y : V) : y = xorPath t z x ↔ XorSpec t z x y :=
  Classical.choose!_eq_iff_right _

lemma xor_spec (t z x : V) : XorSpec t z x (xorPath t z x) := (xor_graph _ _ _ _).mp rfl

instance xor_definable (t : V) : 𝚺ᴿ₀.DefinableFunction₂ (xorPath t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴿ₀.DefinableRel₃ (fun y z x ↦ XorSpec t z x y) := by
    unfold XorSpec
    definability
  exact d.of_iff (fun _ ↦ xor_graph _ _ _ _)

instance xor_bounded (t : V) : Bounded₂ (xorPath t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (fun z (_ : V) ↦ binaryLevel z) := by definability
  obtain ⟨u, h⟩ := d.bound
  use u
  intro w
  exact (xor_spec t _ _).1.le.trans (h w)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma digit_succ (hi : i < log z) (v : V) : digit (i + 1) v = digit i (v / 2) := by
  obtain ⟨a, ⟨_, ha⟩, _⟩ := power_initial_segment (binaryLevel_pow z) hi.le
  rw [digit_eq ha.succ, digit_eq ha, Arithmetic.div_mul]

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma digit_low (y : V) : digit 0 y = y % 2 := by
  rw [digit_eq Exponential.exponential_zero_one, div_one]

/-- Passing to the parent removes the lowest bit of the masked path. -/
lemma xor_parent (lt : log z < t) (dep : log v = log z + 1)
    (step : v - binaryLevel v = 2 * (z - binaryLevel z) + b) (hb : b < 2) (x : V) :
    xorPath t v x / 2 = xorPath t z x := by
  apply (xor_graph _ _ _ _).mpr
  have hw : binaryLevel v = 2 * binaryLevel z := by
    have e := binaryLevel_pow v
    rw [dep] at e
    exact e.uniq (binaryLevel_pow z).succ
  constructor
  · have l := (xor_spec t v x).1
    rw [hw, mul_comm] at l
    exact div_lt_of_lt_mul l
  intro i hi
  have l : i + 1 < log v := by rw [dep]; exact add_lt_add_left hi _
  rw [← digit_succ hi, (xor_spec t v x).2 _ l, digit_succ hi, step,
    div_mul_add' _ _ hb, dep, sub_succ_add_succ lt i]

lemma xor_low (dep : log v = log z + 1) (step : v - binaryLevel v = 2 * (z - binaryLevel z) + b)
    (hb : b < 2) (t x : V) :
    xorPath t v x % 2 = 1 ↔ b ≠ digit (t - (log z + 1)) x := by
  have pos : 0 < log v := by rw [dep]; exact (Arithmetic.zero_le _).trans_lt (lt_add_one _)
  rw [← digit_low, (xor_spec t v x).2 _ pos, digit_low, step,
    mod_mul_add' _ _ zero_lt_two, mod_eq_self_of_lt hb, dep, add_zero]

noncomputable def xorNode (t z x : V) := binaryLevel z + xorPath t z x

lemma xor_range (t z x : V) : xorNode t z x < 2 * binaryLevel z := by
  rw [two_mul]
  exact add_lt_add_right (xor_spec t z x).1 _

lemma xor_children (hz : 0 < z) (lt : log z < t) (x : V) :
    (xorNode t (2 * z) x = 2 * xorNode t z x ∧ xorNode t (2 * z + 1) x = 2 * xorNode t z x + 1) ∨
    (xorNode t (2 * z) x = 2 * xorNode t z x + 1 ∧
      xorNode t (2 * z + 1) x = 2 * xorNode t z x) := by
  have dl := log_two_mul_of_pos hz
  have dr := log_two_mul_add_one_of_pos hz
  have ge := (binaryLevel_spec hz).1
  have l : 2 * z - binaryLevel (2 * z) = 2 * (z - binaryLevel z) + 0 := by
    rw [add_zero, binaryLevel_left hz, Arithmetic.mul_sub ge]
  have r : 2 * z + 1 - binaryLevel (2 * z + 1) = 2 * (z - binaryLevel z) + 1 := by
    rw [binaryLevel_right hz, add_comm (2 * z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_comm 1, Arithmetic.mul_sub ge]
  have lowL := xor_low dl l zero_lt_two t x
  have lowR := xor_low dr r one_lt_two t x
  have eL := div_add_mod (xorPath t (2 * z) x) 2
  have eR := div_add_mod (xorPath t (2 * z + 1) x) 2
  rw [xor_parent lt dl l zero_lt_two] at eL
  rw [xor_parent lt dr r one_lt_two] at eR
  unfold xorNode
  rw [binaryLevel_left hz, binaryLevel_right hz, mul_add, ← eL, ← eR]
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one (t - (log z + 1)) x) with h | h
  · have m := mod_two_not_one_iff.mp (fun eq ↦ lowL.mp eq h.symm)
    have m' := lowR.mpr (by rw [h]; exact one_ne_zero)
    disj 1
    rw [m, m', add_zero, add_assoc]
    exact ⟨rfl, rfl⟩
  · have m := lowL.mpr (by rw [h]; exact zero_ne_one)
    have m' := mod_two_not_one_iff.mp (fun eq ↦ lowR.mp eq h.symm)
    disj 2
    rw [m, m', add_zero, add_assoc]
    exact ⟨rfl, rfl⟩

lemma xor_tree_mask (pow : Exponential t B) (x : V) :
    TreeMask B (fun z ↦ xorNode t z x) := by
  have lt (z : V) (hz : z < B) (l : 0 < z) : log z < t :=
    ((binaryLevel_pow z).monotone_iff pow).mpr (lt_of_le_of_lt (binaryLevel_spec l).1 hz)
  have lev (z : V) (hz : z < 2 * B) : binaryLevel z ≤ B := by
    rcases (Arithmetic.zero_le z).eq_or_lt with h | h
    · exact (binaryLevel_pow z).monotone_le pow (by rw [← h, log_zero]; exact Arithmetic.zero_le _)
    · exact ((binaryLevel_pow z).range_pow2.le_iff_lt_two pow.range_pow2).mpr
        (lt_of_le_of_lt (binaryLevel_spec h).1 hz)
  refine ⟨?_, fun z hz ↦ lt_of_lt_of_le (xor_range _ _ _) (Arithmetic.mul_le_mul_left (lev _ hz)),
    ?_, fun z hz l ↦ xor_children hz (lt z l hz) x⟩
  · have one : (1 : V) = binaryLevel 1 := (binaryLevel_graph _ _).mpr (by simp)
    have s := (xor_spec t 1 x).1
    rw [← one] at s
    have e := le_antisymm (lt_succ_iff_le.mp (by simpa using s : xorPath t 1 x < 0 + 1))
      (Arithmetic.zero_le _)
    simp [xorNode, ← one, e]
  · intro z hz h
    exact ⟨lt_of_lt_of_le (binaryLevel_pow z).range_pos le_self_add,
      lt_of_lt_of_le (xor_range _ _ _) ((binaryLevel_pow z).succ.monotone_le pow
        (succ_le_iff_lt.mpr (lt z h hz)))⟩

/-- XOR of two words, truncated to t bits, read at the corresponding leaf. -/
noncomputable def xorWord (t B y x : V) := xorPath t (B + y) x

lemma xor_bits (pow : Exponential t B) (hy : y < B) (x : V) :
    xorWord t B y x < B ∧ ∀ i < t,
      (digit i (xorWord t B y x) = 1 ↔ digit i y ≠ digit i x) := by
  have l : B + y < 2 * B := by rw [two_mul]; exact add_lt_add_right hy _
  have s := xor_spec t (B + y) x
  unfold XorSpec at s
  rw [binaryLevel_eq pow.range_pow2 le_self_add l,
    log_eq_of_pos (lt_of_lt_of_le pow.range_pos le_self_add) pow le_self_add l] at s
  simpa only [add_sub_self', Arithmetic.sub_self, zero_add, xorWord] using s

end Xor

section Discrepancy

variable {a c : ℕ} {t B e d X n : V} {f g f₀ f₁ : V → V}

def Apart (d x y : V) : Prop := y + d < x ∨ x + d < y

/-- XOR one fixed leaf with all the masks. The two sums record the positive
and negative parts of the signed expression, before division by n. -/
def LeafGap (t B n d : V) (f₁ f g : V → V) : Prop :=
  ∃ y < B, ∃ u v,
    Sums n (fun j ↦ f (B + xorWord t B y (f₁ j))) u ∧
    Sums n (fun j ↦ g (B + xorWord t B y (f₁ j))) v ∧ v + n * d < u

lemma xor_leaf [Bounded₁ f] [𝚺ᴿ₀.DefinableFunction₁ f]
    [Bounded₁ g] [𝚺ᴿ₀.DefinableFunction₁ g] [Bounded₁ f₁]
    [𝚺ᴿ₀.DefinableFunction₁ f₁]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X) ^ a) (nz : 0 < n)
    (sp : ∀ z, 0 < z → z < 2 * B → f z < X ^ (c + 1))
    (sq : ∀ z, 0 < z → z < 2 * B → g z < X ^ (c + 1))
    (tree : GapTree B e f g) (gap : g 1 + (d + t * e) < f 1) :
    LeafGap t B n d f₁ f g := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let σ := fun z j ↦ xorNode t z (f₁ j)
  have ds : Graph₂ σ := by unfold σ xorNode; definability
  have := ds.bound
  have := ds.graph
  have dp : Graph₂ (fun z j ↦ f (σ z j)) := by definability
  have dq : Graph₂ (fun z j ↦ g (σ z j)) := by definability
  have := dp.bound
  have := dp.graph
  have := dq.bound
  have := dq.graph
  have ms (j : V) : TreeMask B (fun z ↦ σ z j) := xor_tree_mask pow (f₁ j)
  have hz (z j : V) : 0 < σ z j := lt_of_lt_of_le (binaryLevel_pow z).range_pos le_self_add
  obtain ⟨z, l, h, u, v, hu, hv, bound⟩ :=
    forest_leaf (f := fun z j ↦ f (σ z j)) (g := fun z j ↦ g (σ z j))
      pow pos big len nz (fun z h j _ ↦ sp _ (hz z j) ((ms j).within z h))
      (fun z h j _ ↦ sq _ (hz z j) ((ms j).within z h))
      (fun j _ ↦ tree.mask (ms j))
      (fun j _ ↦ by rw [show σ 1 j = 1 from (ms j).root]; simp) gap
  have lt : z - B < B := (Arithmetic.tsub_lt_iff_left l).mpr (by rwa [← two_mul])
  have eq (j : V) : σ z j = B + xorWord t B (z - B) (f₁ j) := by
    unfold σ xorNode xorWord
    rw [add_tsub_self_of_le l, binaryLevel_eq pow.range_pow2 l h]
  exact ⟨z - B, lt, u, v, hu.congr (fun j _ ↦ congrArg f (eq j)),
    hv.congr (fun j _ ↦ congrArg g (eq j)), bound⟩

/-- The two signs of the discrepancy for three trees on the same integral scale `s`. -/
lemma xor_discrepancy {s : V} [Bounded₁ f] [𝚺ᴿ₀.DefinableFunction₁ f]
    [Bounded₁ g] [𝚺ᴿ₀.DefinableFunction₁ g] [Bounded₁ f₀]
    [𝚺ᴿ₀.DefinableFunction₁ f₀]
    (f₁ : V → V) [Bounded₁ f₁] [𝚺ᴿ₀.DefinableFunction₁ f₁]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X) ^ a) (nz : 0 < n) (room : 2 * s < X ^ (c + 1))
    (bounds : ∀ z, 0 < z → z < 2 * B → f z ≤ s ∧ g z ≤ s ∧ f₀ z ≤ s)
    (hp : AverageTree B e f) (hq : AverageTree B e g) (hr : AverageTree B e f₀)
    (gap : Apart (2 * (d + t * (2 * e))) (2 * f 1) (g 1 + f₀ 1)) :
    LeafGap t B n (2 * d) f₁ (fun z ↦ 2 * f z) (fun z ↦ g z + f₀ z) ∨
    LeafGap t B n (2 * d) f₁ (fun z ↦ g z + f₀ z) (fun z ↦ 2 * f z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : Graph₁ (fun z ↦ 2 * f z) := by definability
  have dq : Graph₁ (fun z ↦ g z + f₀ z) := by definability
  have := dp.bound
  have := dp.graph
  have := dq.bound
  have := dq.graph
  have left (z : V) (hz : 0 < z) (lt : z < 2 * B) : 2 * f z < X ^ (c + 1) :=
    lt_of_le_of_lt (Arithmetic.mul_le_mul_left (bounds z hz lt).1) room
  have right (z : V) (hz : 0 < z) (lt : z < 2 * B) : g z + f₀ z < X ^ (c + 1) := by
    obtain ⟨_, l, h⟩ := bounds z hz lt
    apply lt_of_le_of_lt _ room
    rw [two_mul]
    exact (add_le_add_left l _).trans (add_le_add_right h _)
  have scale : 2 * (d + t * (2 * e)) = 2 * d + t * ((e + e) + (e + e)) := by
    rw [mul_add, mul_left_comm 2 t, two_mul (2 * e), two_mul e]
  rw [scale] at gap
  obtain ⟨hpos, hneg⟩ := combination hp hq hr
  rcases gap with g | g
  · exact Or.inl (xor_leaf pow pos big len nz left right hpos g)
  · exact Or.inr (xor_leaf pow pos big len nz right left hneg g)

end Discrepancy

section Seed

variable {a : ℕ} {t B X : V}

noncomputable def flag (R : V → V → Prop) := masked R (fun _ ↦ 1)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma flag_spec (R : V → V → Prop) (i j : V) :
    flag R i j ≤ 1 ∧ (flag R i j = 1 ↔ R i j) ∧ (flag R i j = 0 ↔ ¬ R i j) := by
  by_cases h : R i j <;> simp [flag, masked, h]

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma flag_defined (R : V → V → Prop) [𝚺ᴿ₀.DefinableRel R] :
    Graph₂ (flag R) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₁ (fun _ : V ↦ (1 : V)) := by definability
  have := d.bound
  have := d.graph
  unfold flag
  exact ⟨inferInstance, inferInstance⟩

/-- A single bounded-definable function returns every node for every row, with leaves `0` or `B`
according to `R`. -/
lemma seed_trees (R : V → V → Prop) [𝚺ᴿ₀.DefinableRel R] (m : V)
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a 0 : V) ≤ log X)
    (len : B ≤ (log X) ^ a) :
    ∃ f : V → V → V, Bounded₂ f ∧ 𝚺ᴿ₀.DefinableFunction₂ f ∧ ∀ i < m,
      (∀ z, 0 < z → z < 2 * B → f i z ≤ B) ∧
      (∀ y < B, (R i y → f i (B + y) = B) ∧ (¬R i y → f i (B + y) = 0)) ∧
      AverageTree B 0 (f i) ∧ Sums B (flag R i) (f i 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := (flag_defined R).bound
  have := (flag_defined R).graph
  have hx : 1 < X := lt_of_le_of_lt (pos_iff_one_le.mp pow.range_pos) (short_lt pos big len)
  have small (i : V) (_ : i < m) (y : V) (_ : y < B) : flag R i y < X ^ (0 + 1 : ℕ) := by
    simpa using lt_of_le_of_lt (flag_spec R i y).1 hx
  obtain ⟨f₀, _, _, h⟩ := uniform_sums pos big len small
  have d : Graph₂ (fun i z ↦ node B (f₀ i) z) := by
    unfold node mass
    definability
  use fun i z ↦ node B (f₀ i) z
  refine ⟨d.bound, d.graph, ?_⟩
  intro i hi
  dsimp only
  have hr := (h i hi).1
  use fun _ ↦ node_bound pow.range_pow2 hr (fun j _ ↦ (flag_spec R i j).1)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [node_leaf pow.range_pow2 hr hj]
    obtain ⟨_, hy, hn⟩ := flag_spec R i j
    exact ⟨fun s ↦ by rw [hy.mpr s, mul_one], fun s ↦ by rw [hn.mpr s, mul_zero]⟩
  · constructor <;> intro z hz lt <;> simp [node_step pow.range_pow2 hr hz lt]
  · rw [node_root hr]
    exact hr.sums

end Seed

section Subcube

variable {t B w N x y a : V} {f : V → V}

structure Positions (f : V → V) (w t : V) : Prop where
  inside : ∀ k < w, f k < t
  inj : ∀ k < w, ∀ j < w, f k = f j → k = j

def Outside (f : V → V) (w t x y : V) : Prop :=
  ∀ i < t, (¬ ∃ k < w, f k = i) → digit i x = digit i y

def MaskBits (f : V → V) (w t B a u : V) : Prop :=
  u < B ∧ ∀ i < t, (digit i u = 1 ↔ ∃ k < w, f k = i ∧ digit k a = 1)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma bit_flip (i x y u : V) :
    (digit i y = 1 ↔ digit i x ≠ digit i u) ↔
    (digit i u = 1 ↔ digit i x ≠ digit i y) := by
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with h | h <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with l | l <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i u) with r | r <;>
    simp [h, l, r]

lemma word_ext (ht : Exponential t B) (hx : x < B) (hy : y < B)
    (same : ∀ i < t, digit i x = 1 ↔ digit i y = 1) : x = y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴿ₀.DefinablePred (fun i ↦ digit i y = 1) := by definability
  exact (bit_comprehension (P := fun i ↦ digit i y = 1) ht).unique
    ⟨hx, same⟩ ⟨hy, fun _ _ ↦ Iff.rfl⟩

lemma xor_difference (ht : Exponential t B) (hx : x < B) (hy : y < B) (u : V) :
    xorWord t B x u = y ↔ ∀ i < t, (digit i u = 1 ↔ digit i x ≠ digit i y) := by
  obtain ⟨lt, bits⟩ := xor_bits ht hx u
  constructor
  · intro h i hi
    rw [← h]
    exact (bit_flip _ _ _ _).mp (bits i hi)
  · intro h
    exact word_ext ht lt hy fun i hi ↦
      (bits i hi).trans ((bit_flip _ _ _ _).mpr (h i hi)).symm

variable [Bounded₁ f] [𝚺ᴿ₀.DefinableFunction₁ f]

lemma mask_exists (ht : Exponential t B) (w : V) (f : V → V)
    [Bounded₁ f] [𝚺ᴿ₀.DefinableFunction₁ f] (a : V) : ∃! u, MaskBits f w t B a u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i ↦ ∃ k < w, f k = i ∧ digit k a = 1
  have d : 𝚺ᴿ₀.DefinablePred P := by unfold P; definability
  exact bit_comprehension (P := P) ht

noncomputable def interleave (ht : Exponential t B) (w : V) (f : V → V)
    [Bounded₁ f] [𝚺ᴿ₀.DefinableFunction₁ f] (a : V) :=
  Classical.choose! (mask_exists ht w f a)

lemma mask_graph (ht : Exponential t B) (u : V) :
    u = interleave ht w f a ↔ MaskBits f w t B a u := Classical.choose!_eq_iff_right _

lemma interleave_spec (ht : Exponential t B) (w a : V) :
    MaskBits f w t B a (interleave ht w f a) := (mask_graph ht _).mp rfl

instance interleave_bounded (ht : Exponential t B) (w : V) : Bounded₁ (interleave ht w f) :=
  ⟨&B, fun v ↦ by simpa using (interleave_spec (f := f) ht w (v 0)).1.le⟩

instance interleave_defined (ht : Exponential t B) (w : V) :
    𝚺ᴿ₀.DefinableFunction₁ (interleave ht w f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴿ₀.DefinableRel (fun u a ↦ MaskBits f w t B a u) := by
    unfold MaskBits
    definability
  exact d.of_iff (fun _ ↦ mask_graph ht _)

/-- The mask bit in position k is forced by the prescribed word y. -/
lemma interleave_iff (ht : Exponential t B) (hs : Positions f w t)
    (hx : x < B) (hy : y < B) :
    xorWord t B x (interleave ht w f a) = y ↔
      Outside f w t x y ∧
      ∀ k < w, (digit k a = 1 ↔ digit (f k) x ≠ digit (f k) y) := by
  rw [xor_difference ht hx hy]
  have mask := (interleave_spec (f := f) ht w a).2
  constructor
  · intro h
    constructor
    · intro i hi off
      by_contra ne
      obtain ⟨k, hk, e, _⟩ := (mask i hi).mp ((h i hi).mpr ne)
      exact off ⟨k, hk, e⟩
    · intro k hk
      have l := hs.inside k hk
      rw [← h (f k) l, mask (f k) l]
      refine ⟨fun hit ↦ ⟨k, hk, rfl, hit⟩, ?_⟩
      rintro ⟨j, hj, eq, hit⟩
      rwa [hs.inj j hj k hk eq] at hit
  · rintro ⟨off, sel⟩ i hi
    rw [mask i hi]
    constructor
    · rintro ⟨k, hk, rfl, hit⟩
      exact (sel k hk).mp hit
    · intro ne
      obtain ⟨k, hk, rfl⟩ := Classical.byContradiction (fun h ↦ ne (off i hi h))
      exact ⟨k, hk, rfl, (sel k hk).mpr ne⟩

/-- Outside positions are preserved, and every compatible target has exactly one preimage in the
mask interval. -/
lemma subcube_bijection (ht : Exponential t B) (hw : Exponential w N)
    (hs : Positions f w t) (hx : x < B) :
    (∀ a < N, xorWord t B x (interleave ht w f a) < B ∧
      Outside f w t x (xorWord t B x (interleave ht w f a))) ∧
    ∀ y < B, Outside f w t x y →
      ∃! a, a < N ∧ xorWord t B x (interleave ht w f a) = y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor
  · intro a _
    have hy := (xor_bits ht hx (interleave ht w f a)).1
    exact ⟨hy, ((interleave_iff (a := a) ht hs hx hy).mp rfl).1⟩
  intro y hy ho
  let P := fun k ↦ digit (f k) x ≠ digit (f k) y
  have d : 𝚺ᴿ₀.DefinablePred P := by unfold P; definability
  obtain ⟨a, ⟨ha, hit⟩, un⟩ := bit_comprehension (P := P) hw
  refine ⟨a, ⟨ha, (interleave_iff ht hs hx hy).mpr ⟨ho, hit⟩⟩, ?_⟩
  rintro b ⟨hb, eq⟩
  exact un b ⟨hb, ((interleave_iff ht hs hx hy).mp eq).2⟩

end Subcube

section Counting

structure CountRoom (X : V) (a : ℕ) : Prop where
  large : 1 < X
  cutoff_le : (cutoff a 1 : V) ≤ log X

open Classical in
noncomputable def truthBit (P : Prop) : V := if P then 1 else 0

def CountOf (n : V) (P : V → Prop) (u : V) : Prop :=
  Sums n (fun j ↦ truthBit (P j)) u

variable {X m n u v : V} {a : ℕ} {P : V → Prop} {G : V → V → Prop}

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma CountRoom.pos (h : CountRoom X a) : 0 < X := zero_lt_one.trans h.large

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma CountRoom.bit (h : CountRoom X a) (P : Prop) : (truthBit P : V) < X ^ (0 + 1 : ℕ) := by
  by_cases e : P
  · simpa [truthBit, e] using h.large
  · simpa [truthBit, e] using h.pos

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma bit_defined (P : V → Prop) [𝚺ᴿ₀.DefinablePred P] :
    Graph₁ (fun i ↦ (truthBit (P i) : V)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have b : Bounded₁ (fun i ↦ (truthBit (P i) : V)) := by
    use &(1 : V)
    intro w
    by_cases h : P (w 0) <;> simp [truthBit, h]
  have d : 𝚺ᴿ₀.DefinableRel (fun y i ↦ (P i ∧ y = 1) ∨ (¬P i ∧ y = 0)) := by
    definability
  use b
  apply d.of_iff
  intro w
  by_cases h : P (w 1) <;> simp [truthBit, h]

lemma count_exists [𝚺ᴿ₀.DefinablePred P] (h : CountRoom X a) (hn : n ≤ (log X) ^ a) :
    ∃! y, CountOf n P y := by
  have := (bit_defined P).bound
  have := (bit_defined P).graph
  exact sum_exists h.pos (cutoff_step (c := 0) h.cutoff_le) hn (fun i _ ↦ h.bit (P i))

lemma CountOf.unique (h : CountOf n P u) (k : CountOf n P v) : u = v :=
  Sums.unique h k

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma count_none (h : ∀ i < n, ¬P i) : CountOf n P 0 :=
  (sum_zero n).congr (fun i hi ↦ by simp [truthBit, h i hi])

/-- Count a definable bijection from an entire short interval
onto a specified subset of another short interval. -/
lemma count_image [𝚺ᴿ₀.DefinableRel G]
    (h : CountRoom X a) (hm : m ≤ (log X) ^ a) (hn : n ≤ (log X) ^ a)
    (rows : ∀ i < m, ∃! j, j < n ∧ G i j)
    (into : ∀ i < m, ∀ j < n, G i j → P j)
    (onto : ∀ j < n, P j → ∃! i, i < m ∧ G i j) :
    CountOf n P m := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₁ (fun _ : V ↦ (1 : V)) := by definability
  have := d.bound
  have := d.graph
  have one : Sums m (fun _ ↦ 1) m := by simpa using sum_constant m 1
  obtain ⟨r, hr, sr⟩ := sum_fibers one h.pos (c := 0) h.cutoff_le hm hn
    (fun _ _ ↦ by simpa using h.large) rows
  apply sr.congr
  intro j hj
  by_cases e : P j
  · obtain ⟨i, ⟨hi, hit⟩, un⟩ := onto j hj e
    have single := sum_single (f := fun l ↦ masked G (fun _ ↦ 1) l j) hi (fun l hl ne ↦ by
      have z : ¬G l j := fun b ↦ ne (un l ⟨hl, b⟩)
      simp [masked, z])
    exact ((hr j hj).unique single).trans (by simp [masked, hit, truthBit, e])
  · have z (i : V) (hi : i < m) : ¬G i j := fun b ↦ e (into i hi j hj b)
    have non := (sum_zero m).congr (g := fun i ↦ masked G (fun _ ↦ 1) i j)
      (fun i hi ↦ by simp [masked, z i hi])
    exact ((hr j hj).unique non).trans (by simp [truthBit, e])

end Counting

section Cover

variable {a : ℕ} {X m n d v : V} {P : V → Prop} {G : V → V → Prop}

lemma count_cover [𝚺ᴿ₀.DefinableRel G]
    (h : CountRoom X a) (hm : m ≤ (log X) ^ a) (hn : n ≤ (log X) ^ a)
    (row : ∀ i < m, ∃ u ≤ d, CountOf n (G i) u)
    (target : CountOf n P v) (cover : ∀ j < n, P j → ∃ i < m, G i j) :
    v ≤ m * d := by
  have := (flag_defined G).bound
  have := (flag_defined G).graph
  have small (i : V) (_ : i < m) (j : V) (_ : j < n) :
      flag G i j < X ^ (0 + 1 : ℕ) := h.bit (G i j)
  obtain ⟨u, su, _⟩ := double_exists h.pos (c := 0) h.cutoff_le hm hn small
  have bound : u ≤ m * d := by
    obtain ⟨r, hr, s⟩ := su
    apply s.bound
    intro i hi
    obtain ⟨y, hy, eq⟩ := row i hi
    exact le_trans ((hr i hi).unique eq).le hy
  obtain ⟨r, cols, total⟩ := su.swap h.pos (c := 0) h.cutoff_le hm hn small
  apply le_trans _ bound
  apply Sums.mono target total
  intro j hj
  by_cases hit : P j
  · obtain ⟨i, hi, e⟩ := cover j hj hit
    exact le_trans (by simp [truthBit, hit, (flag_spec G i j).2.1.mpr e] :
      (truthBit (P j) : V) ≤ flag G i j) ((cols j hj).entry_le hi)
  · simp [truthBit, hit]

lemma avoid_cover [𝚺ᴿ₀.DefinableRel G]
    (h : CountRoom X a) (hm : m ≤ (log X) ^ a) (hn : n ≤ (log X) ^ a)
    (row : ∀ i < m, ∃ u ≤ d, CountOf n (G i) u) (low : m * d < n) :
    ∃ j < n, ∀ i < m, ¬ G i j := by
  have all : CountOf n (fun _ ↦ True) n :=
    (show Sums n (fun _ ↦ 1) n by simpa using sum_constant n 1).congr
      (fun _ _ ↦ by simp [truthBit])
  by_contra! hbad
  exact low.not_ge (count_cover h hm hn row all (fun j hj _ ↦ hbad j hj))

end Cover

end FFL.FirstOrder.Arithmetic.Relativized
