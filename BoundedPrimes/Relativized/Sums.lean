import BoundedPrimes.Relativized.PolySum
import BoundedPrimes.Relativized.Schema

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section
variable {V : Type*} [ORingStructure V] [Oracle V]

abbrev Graph₁ (f : V → V) := FunctionGraph (k := 1) (fun v => f (v 0))
abbrev Graph₂ (f : V → V → V) := FunctionGraph (k := 2) (fun v => f (v 0) (v 1))
abbrev Graph₃ (f : V → V → V → V) := FunctionGraph (k := 3) (fun v => f (v 0) (v 1) (v 2))
end

section SumRules

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

/-- A bounded-definable running sum up to the endpoint n. -/
structure Running (n : V) (f u : V → V) : Prop where
  bounded : Bounded₁ u
  formula : Relativized.level.DefinableFunction₁ u
  zero : u 0 = 0
  next : ∀ i < n, u (i + 1) = u i + f i

def Sums (n : V) (f : V → V) (a : V) : Prop := ∃ u, Running n f u ∧ u n = a

variable {n m a b : V} {f g u v : V → V}

lemma Running.restrict (hu : Running n f u) (hm : m ≤ n) : Running m f u :=
  ⟨hu.bounded, hu.formula, hu.zero, fun i h => hu.next i (lt_of_lt_of_le h hm)⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme] in
lemma Running.sums (hu : Running n f u) : Sums n f (u n) := ⟨u, hu, rfl⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme] in
lemma Sums.congr (ha : Sums n f a) (e : ∀ i < n, f i = g i) : Sums n g a := by
  obtain ⟨u, hu, endpt⟩ := ha
  exact ⟨u, ⟨hu.bounded, hu.formula, hu.zero,
    fun i hi => by rw [hu.next i hi, e i hi]⟩, endpt⟩

theorem Sums.mono (ha : Sums n f a) (hb : Sums n g b) (le : ∀ i < n, f i ≤ g i) :
    a ≤ b := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have vb := hv.bounded
  have vf := hv.formula
  suffices ∀ i ≤ n, u i ≤ v i from this n le_rfl
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero => simp [hu.zero, hv.zero]
  case succ i ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    rw [hu.next i lt, hv.next i lt]
    exact (add_le_add_left (ih lt.le) (f i)).trans (add_le_add_right (le i lt) _)

theorem Sums.unique (ha : Sums n f a) (hb : Sums n f b) : a = b :=
  le_antisymm (ha.mono hb (fun _ _ => le_rfl)) (hb.mono ha (fun _ _ => le_rfl))

theorem Sums.add (ha : Sums n f a) (hb : Sums n g b) :
    Sums n (fun i => f i + g i) (a + b) := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have vb := hv.bounded
  have vf := hv.formula
  have hd : Graph₁ (fun i => u i + v i) := by definability
  refine ⟨fun i => u i + v i, ⟨hd.1, hd.2, by simp [hu.zero, hv.zero], ?_⟩, rfl⟩
  intro i hi
  rw [hu.next i hi, hv.next i hi]
  ac_rfl

theorem Sums.scale (ha : Sums n f a) (c : V) :
    Sums n (fun i => c * f i) (c * a) := by
  obtain ⟨u, hu, rfl⟩ := ha
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have hd : Graph₁ (fun i => c * u i) := by definability
  exact ⟨fun i => c * u i, ⟨hd.1, hd.2, by simp [hu.zero],
    fun i hi => by rw [hu.next i hi, mul_add]⟩, rfl⟩

theorem sum_constant (n c : V) : Sums n (fun _ => c) (n * c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hd : Graph₁ (fun i => i * c) := by definability
  exact ⟨fun i => i * c, ⟨hd.1, hd.2, by simp, fun _ _ => by simp [add_mul]⟩, rfl⟩

theorem sum_zero (n : V) : Sums n (fun _ => (0 : V)) 0 := by
  simpa using sum_constant n 0

theorem Sums.bound (ha : Sums n f a) (h : ∀ i < n, f i ≤ b) : a ≤ n * b :=
  ha.mono (sum_constant n b) h

/-- Split two consecutive intervals by the uniqueness of the shifted run. -/
theorem sum_append (whole : Sums (n + m) f a) (left : Sums n f b)
    {c : V} (right : Sums m (fun i => f (n + i)) c) : a = b + c := by
  obtain ⟨u, hu, rfl⟩ := whole
  obtain ⟨v, hv, rfl⟩ := right
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ub := hu.bounded
  have uf := hu.formula
  have vb := hv.bounded
  have vf := hv.formula
  suffices ∀ i ≤ m, u (n + i) = b + v i from this m le_rfl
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

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a c : ℕ} {X m n : V}

private def slice (φ : Semiformula lang ℕ 3) : Semiformula lang ℕ 2 :=
  “i v. !(Rew.shift ▹ φ) &0 i v”

/-- One formula for the sums of all rows, with the row number as an input. -/
theorem family_formula {F : V → V → V → Prop} [hF : Relativized.level.DefinableRel₃ F]
    (a c : ℕ) (X : V) :
    Relativized.level.DefinableRel₃ (fun t i y => PolySum (F t) a c X i y) := by
  obtain ⟨e, φ, hφ, rfl⟩ : ∃ (e : ℕ → V) (φ : Semiformula lang ℕ 3),
      ℬ[<, lang].Hierarchy 𝚺 0 φ ∧ F = fun t i v => φ.Eval ![t,i,v] e := by
    rcases hF with ⟨θ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
      by funext t i v; simp [Semiformula.eval_rewriteMap, hp.df.iff]⟩
  have hs : ℬ[<, lang].Hierarchy 𝚺 0 (slice φ) := by simp [slice, hφ]
  let ψ : Semiformula lang ℕ 3 :=
    “t i y. !(Rew.shift ▹ expose (polyFormula (slice φ) a c)) t &0 i y”
  have hd : ℬ[<, lang].Hierarchy 𝚺 0 ψ := by simp [ψ, poly_bounded hs]
  apply (Bounding.definable_of_hierarchy hd (X :>ₙ e)).of_iff
  intro v
  simp [ψ, eval_expose, eval_polyFormula, slice]

theorem model_sum {F : V → V → Prop} [hF : Relativized.level.DefinableRel F]
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a)
    (rows : Entries F n (X ^ (c + 1))) :
    CorrectSum F (PolySum F a c X) n (X ^ (c + 1)) := by
  obtain ⟨e, φ, hφ, rfl⟩ : ∃ (e : ℕ → V) (φ : Semiformula lang ℕ 2),
      ℬ[<, lang].Hierarchy 𝚺 0 φ ∧ F = fun t v => φ.Eval ![t,v] e := by
    rcases hF with ⟨θ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
      by funext t v; simp [Semiformula.eval_rewriteMap, hp.df.iff]⟩
  exact poly_correct hφ e pos big hn rows

private theorem realize {f : V → V → V} {L : V} {A : V → V → V → Prop}
    [Relativized.level.DefinableRel₃ A] (small : ∀ t < m, ∀ i < n, f t i < L)
    (correct : ∀ t < m, CorrectSum (fun i y => f t i = y) (A t) n L) :
    ∃ U : V → V → V, Bounded₂ U ∧ Relativized.level.DefinableFunction₂ U ∧
      ∀ t < m, Running n (f t) (U t) ∧ ∀ i ≤ n, U t i ≤ i * L := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let D := fun y t i => (t < m ∧ A t i y) ∨ (¬ t < m ∧ y = 0)
  have dD : Relativized.level.DefinableRel₃ D := by unfold D; definability
  let B := m + n * L + 1
  have room : m < B := le_iff_lt_succ.mp le_self_add
  have dec : DecoderGraph D B n := by
    intro t _ i hi
    by_cases ht : t < m
    · obtain ⟨y, hy, un⟩ := (correct t ht).1.total i hi
      have hyb : y ≤ n * L := ((correct t ht).2 i hi y hy).trans (Arithmetic.mul_le_mul_right hi)
      refine ⟨y, le_iff_lt_succ.mp (hyb.trans le_add_self), .inl ⟨ht, hy⟩, ?_⟩
      rintro z _ (⟨_, hz⟩ | ⟨h, _⟩)
      · exact un z hz
      · exact (h ht).elim
    · refine ⟨0, (Arithmetic.zero_le _).trans_lt room, .inr ⟨ht, rfl⟩, ?_⟩
      rintro z _ (⟨h, _⟩ | ⟨_, hz⟩)
      · exact (ht h).elim
      · exact hz
  refine ⟨decoder dec, inferInstance, inferInstance, ?_⟩
  intro t ht
  have good (i : V) (hi : i ≤ n) : A t i (decoder dec t i) := by
    rcases (decoder_spec dec (ht.trans room) hi).2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (h ht).elim
  have d : Graph₁ (fun i => decoder dec t i) := by definability
  have p := (correct t ht).1
  refine ⟨⟨d.1, d.2, (p.total 0 (Arithmetic.zero_le _)).unique (good 0 (Arithmetic.zero_le _)) p.zero, ?_⟩,
    fun i hi => (correct t ht).2 _ hi _ (good i hi)⟩
  intro i hi
  have s := succ_le_iff_lt.mpr hi
  exact (p.total _ s).unique (good _ s) (p.next i hi _ (small _ ht _ hi) rfl _ (good i hi.le))

/-- Totalize a whole table of sums. A model element indexes the rows.
Only the number of columns is required to be short. -/
theorem uniform_sums {f : V → V → V} [Bounded₂ f] [Relativized.level.DefinableFunction₂ f]
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a)
    (small : ∀ t < m, ∀ i < n, f t i < X ^ (c + 1)) :
    ∃ U : V → V → V, Bounded₂ U ∧ Relativized.level.DefinableFunction₂ U ∧
      ∀ t < m, Running n (f t) (U t) ∧ ∀ i ≤ n, U t i ≤ i * X ^ (c + 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun t i y => f t i = y
  let L := X ^ (c + 1)
  let A := fun t i y => PolySum (F t) a c X i y
  have hF : Relativized.level.DefinableRel₃ F := by unfold F; definability
  have hA : Relativized.level.DefinableRel₃ A := family_formula (F := F) a c X
  have correct (t : V) (ht : t < m) : CorrectSum (F t) (A t) n L := by
    have : Relativized.level.DefinableRel (fun i y => f t i = y) := by definability
    apply model_sum pos big hn
    intro i hi
    exact ⟨f t i, ⟨small t ht i hi, rfl⟩, fun _ h => h.2.symm⟩
  exact realize (A := A) small correct

theorem sum_exists {f : V → V} [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a)
    (small : ∀ i < n, f i < X ^ (c + 1)) :
    ∃! y, Sums n f y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (fun (_ : V) i => f i) := by definability
  have := d.1
  have := d.2
  obtain ⟨U, _, _, h⟩ := uniform_sums (f := fun (_ : V) i => f i) (m := 1)
    pos big hn (fun _ _ => small)
  have r := (h 0 zero_lt_one).1.sums
  exact ⟨_, r, fun _ e => e.unique r⟩

end SumFamily

section Cauchy

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a b c n : V} {f g : V → V}

private theorem quadratic (hf : Sums n (fun i => (f i)^2) a)
    (hg : Sums n (fun i => (g i)^2) b) (hfg : Sums n (fun i => f i * g i) c)
    (s t : V) : 2 * s * t * c ≤ s^2 * a + t^2 * b := by
  apply (hfg.scale (2 * s * t)).mono ((hf.scale (s^2)).add (hg.scale (t^2)))
  intro i _
  simpa only [mul_pow, mul_assoc, mul_comm, mul_left_comm] using
    two_mul_le_add_sq (s * f i) (t * g i)

private theorem cauchy_pos (h : 0 < a) (q : 2 * c * a * c ≤ c^2 * a + a^2 * b) :
    c^2 ≤ a * b := by
  have e : 2 * c * a * c = c^2 * a + c^2 * a := by
    rw [← two_mul, sq]
    ac_rfl
  rw [e, add_le_add_iff_left, sq a, mul_assoc a a, mul_comm (c^2) a] at q
  exact (mul_le_mul_iff_right₀ h).mp q

/-- Finite Cauchy-Schwarz in any model of bounded induction. None of the
indices or summands has been converted to a Lean natural number. -/
theorem sum_cauchy (hf : Sums n (fun i => (f i)^2) a)
    (hg : Sums n (fun i => (g i)^2) b) (hfg : Sums n (fun i => f i * g i) c) :
    c^2 ≤ a * b := by
  rcases (Arithmetic.zero_le a).eq_or_lt with ha | ha
  · rcases (Arithmetic.zero_le b).eq_or_lt with hb | hb
    · have h := quadratic hf hg hfg 1 1
      simp only [← ha, ← hb, mul_zero, add_zero, mul_one, two_mul] at h
      have hc : c = 0 := le_antisymm (le_self_add.trans h) (Arithmetic.zero_le _)
      rw [hc, sq, zero_mul]
      exact Arithmetic.zero_le _
    · rw [mul_comm a b]
      have hgf : Sums n (fun i => g i * f i) c := hfg.congr (fun _ _ => mul_comm _ _)
      exact cauchy_pos hb (quadratic hg hf hgf c b)
  · exact cauchy_pos ha (quadratic hf hg hfg c a)

end Cauchy

section Rectangle

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a c : ℕ} {X m n u v : V} {f : V → V → V}

def DoubleSum (m n : V) (f : V → V → V) (u : V) : Prop :=
  ∃ r : V → V, (∀ i < m, Sums n (f i) (r i)) ∧ Sums m r u

theorem DoubleSum.unique (hu : DoubleSum m n f u) (hv : DoubleSum m n f v) : u = v := by
  obtain ⟨_, ru, su⟩ := hu
  obtain ⟨_, rv, sv⟩ := hv
  exact (su.congr (fun i hi => (ru i hi).unique (rv i hi))).unique sv

lemma cutoff_step (h : (cutoff a (c + 1) : V) ≤ log X) : (cutoff a c : V) ≤ log X := by
  have hc : cutoff a c ≤ cutoff a (c + 1) := by simp only [cutoff]; omega
  exact le_trans (Nat.cast_le.mpr hc) h

lemma short_lt (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X)^a) :
    n < X := by
  obtain ⟨_, _, _, hS, _, _, sz⟩ := sizes_exist pos
  exact lt_of_lt_of_le (sum_sizes big hn sz).1.room hS

lemma subtotal_lt (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X)^a)
    {i y : V} (hi : i ≤ n) (hy : y ≤ i * X ^ (c + 1)) :
    y < X ^ (c + 1 + 1) := by
  rw [pow_succ, mul_comm]
  exact lt_of_le_of_lt hy (mul_lt_mul_of_pos_right
    (lt_of_le_of_lt hi (short_lt pos big hn)) (pow_pos pos _))

variable [Bounded₂ f] [Relativized.level.DefinableFunction₂ f]

theorem double_exists (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (small : ∀ i < m, ∀ j < n, f i j < X ^ (c + 1)) :
    ∃! y, DoubleSum m n f y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨U, _, _, h⟩ := uniform_sums pos (cutoff_step big) hn small
  have d : Graph₁ (fun i => U i n) := by definability
  have := d.1
  have := d.2
  obtain ⟨y, hy, _⟩ := sum_exists (f := fun i => U i n) pos big hm
    (fun i hi => subtotal_lt pos (cutoff_step big) hn le_rfl ((h i hi).2 n le_rfl))
  have hd : DoubleSum m n f y := ⟨_, fun i hi => (h i hi).1.sums, hy⟩
  exact ⟨_, hd, fun _ e => e.unique hd⟩

/-- The sums of column prefixes obey the outer row recurrence.
Uniqueness of running sums then carries out bounded induction. -/
theorem DoubleSum.swap (h : DoubleSum m n f u)
    (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (small : ∀ i < m, ∀ j < n, f i j < X ^ (c + 1)) :
    DoubleSum n m (fun j i => f i j) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨r, hr, su⟩ := h
  have d : Graph₂ (fun j i => f i j) := by definability
  have := d.1
  have := d.2
  obtain ⟨U, _, _, hU⟩ := uniform_sums (f := fun j i => f i j) (m := n)
    pos (cutoff_step big) hm (fun j hj i hi => small i hi j hj)
  have e : Graph₂ (fun i j => U j i) := by definability
  have := e.1
  have := e.2
  obtain ⟨T, _, _, hT⟩ := uniform_sums (f := fun i j => U j i) (m := m + 1)
    pos big hn (fun i hi j hj => subtotal_lt pos (cutoff_step big) hm
      (lt_succ_iff_le.mp hi) ((hU j hj).2 i (lt_succ_iff_le.mp hi)))
  have ht (i : V) (hi : i ≤ m) : Sums n (fun j => U j i) (T i n) :=
    (hT i (le_iff_lt_succ.mp hi)).1.sums
  have dT : Graph₁ (fun i => T i n) := by definability
  have run : Running m r (fun i => T i n) := by
    refine ⟨dT.1, dT.2, ?_, ?_⟩
    · exact ((ht 0 (Arithmetic.zero_le m)).congr
        (g := fun _ => 0) (fun j hj => (hU j hj).1.zero)).unique (sum_zero n)
    · intro i hi
      apply Sums.unique (ht _ (succ_le_iff_lt.mpr hi))
      exact ((ht i hi.le).add (hr i hi)).congr (fun j hj => ((hU j hj).1.next i hi).symm)
  exact ⟨fun j => U j m, fun j hj => (hU j hj).1.sums,
    (run.sums.unique su) ▸ ht m le_rfl⟩

end Rectangle

section Reindex

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a c : ℕ} {X m n u v k : V} {f g : V → V}

/-- A single nonzero entry, possibly of weight zero. -/
theorem sum_single (hk : k < n) (hz : ∀ i < n, i ≠ k → f i = 0) :
    Sums n f (f k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun i => if k < i then f k else 0
  have bd : Bounded₁ R := by
    refine ⟨&(f k), ?_⟩
    intro w
    by_cases h : k < w 0
    · simp [R, h]
    · simp [R, h]
  have df : Relativized.level.DefinableFunction₁ R := by
    have d : Relativized.level.DefinableRel (fun y i => (k < i ∧ y = f k) ∨ (¬k < i ∧ y = 0)) := by
      definability
    apply d.of_iff
    intro w
    by_cases h : k < w 1 <;> simp [R, h]
  refine ⟨R, ⟨bd, df, by simp [R], ?_⟩, by simp [R, hk]⟩
  intro i hi
  rcases lt_trichotomy i k with lt | rfl | gt
  · simp [R, hz i hi lt.ne, lt_succ_iff_le, lt.not_ge, lt.not_gt]
  · simp [R]
  · simp [R, hz i hi gt.ne', gt, lt_succ_iff_le, gt.le]

open Classical in
noncomputable def masked (P : V → V → Prop) (f : V → V) (i j : V) : V :=
  if P i j then f i else 0

variable {P : V → V → Prop} [Relativized.level.DefinableRel P]
variable [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]

instance masked_bounded : Bounded₂ (masked P f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (fun i (_ : V) => f i) := by definability
  obtain ⟨t, ht⟩ := d.1
  refine ⟨t, ?_⟩
  intro w
  apply le_trans _ (ht w)
  by_cases h : P (w 0) (w 1) <;> simp [masked, h]

instance masked_definable : Relativized.level.DefinableFunction₂ (masked P f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel₃
      (fun y i j => (P i j ∧ y = f i) ∨ (¬ P i j ∧ y = 0)) := by definability
  apply d.of_iff
  intro w
  by_cases h : P (w 1) (w 2) <;> simp [masked, h]

/-- Sum over the columns of the graph of a short map, allowing nontrivial fibers. -/
theorem sum_fibers (s : Sums m f u) (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a) (small : ∀ i < m, f i < X ^ (c + 1))
    (rows : ∀ i < m, ∃! j, j < n ∧ P i j) :
    DoubleSum n m (fun j i => masked P f i j) u := by
  have h : DoubleSum m n (masked P f) u := by
    refine ⟨f, ?_, s⟩
    intro i hi
    obtain ⟨j, ⟨hj, hp⟩, hu⟩ := rows i hi
    have r := sum_single (f := masked P f i) hj (fun l hl ne => by
      have z : ¬P i l := fun e => ne (hu l ⟨hl, e⟩)
      simp [masked, z])
    rwa [show masked P f i j = f i by simp [masked, hp]] at r
  apply h.swap pos big hm hn
  intro i hi j _
  by_cases e : P i j
  · simpa [masked, e] using small i hi
  · simpa [masked, e] using (pow_pos pos (c + 1))

theorem sum_reindex (s : Sums m f u) (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a) (small : ∀ i < m, f i < X ^ (c + 1))
    (rows : ∀ i < m, ∃! j, j < n ∧ P i j)
    (cols : ∀ j < n, ∃! i, i < m ∧ P i j)
    (matchval : ∀ i < m, ∀ j < n, P i j → f i = g j) :
    Sums n g u := by
  obtain ⟨r, hr, sr⟩ := sum_fibers s pos big hm hn small rows
  apply sr.congr
  intro j hj
  obtain ⟨i, ⟨hi, hp⟩, hu⟩ := cols j hj
  have single := sum_single (f := fun l => masked P f l j) hi (fun l hl ne => by
    have z : ¬P l j := fun e => ne (hu l ⟨hl, e⟩)
    simp [masked, z])
  exact ((hr j hj).unique single).trans (by simp [masked, hp, matchval _ hi _ hj hp])

end Reindex

section Union

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a c : ℕ} {X m n u v : V} {g : V → V} {f : V → V → V}

theorem Running.mono {r : V → V} (h : Running n g r) {i j : V} (hij : i ≤ j) (hj : j ≤ n) :
    r i ≤ r j := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  suffices ∀ k ≤ n, i ≤ k → r i ≤ r k from this j hj hij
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

theorem Sums.entry_le (s : Sums n g v) {j : V} (hj : j < n) : g j ≤ v := by
  obtain ⟨r, hr, rfl⟩ := s
  apply le_trans _ (hr.mono (succ_le_iff_lt.mpr hj) le_rfl)
  rw [hr.next j hj]
  exact le_add_self

/-- If every point of weight g(j) is covered by one row of at least that
weight, the sum of all row weights bounds the total weight. -/
theorem sum_union [Bounded₂ f] [Relativized.level.DefinableFunction₂ f]
    (s : DoubleSum m n f u) (t : Sums n g v)
    (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (small : ∀ i < m, ∀ j < n, f i j < X ^ (c + 1))
    (cover : ∀ j < n, ∃ i < m, g j ≤ f i j) :
    v ≤ u := by
  obtain ⟨_, cols, total⟩ := s.swap pos big hm hn small
  apply t.mono total
  intro j hj
  obtain ⟨i, hi, hit⟩ := cover j hj
  exact hit.trans ((cols j hj).entry_le hi)

/-- A family of short rows of total mass less than the number of columns
has a common zero column. There is no assumption of independence. -/
theorem avoid [Bounded₂ f] [Relativized.level.DefinableFunction₂ f]
    (s : DoubleSum m n f u)
    (pos : 0 < X) (big : (cutoff a (c + 1) : V) ≤ log X)
    (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (small : ∀ i < m, ∀ j < n, f i j < X ^ (c + 1)) (low : u < n) :
    ∃ j < n, ∀ i < m, f i j = 0 := by
  by_contra! h
  have cover (j : V) (hj : j < n) : ∃ i < m, 1 ≤ f i j := by
    obtain ⟨i, hi, ne⟩ := h j hj
    have lt := lt_of_le_of_ne (Arithmetic.zero_le _) (Ne.symm ne)
    exact ⟨i, hi, by simpa using succ_le_iff_lt.mpr lt⟩
  have b := sum_union s (sum_constant n 1) pos big hm hn small cover
  exact low.not_ge (by simpa using b)

end Union

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
