import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.ShortSum
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.MissingMessage

/-! # Relativized counting trees

Sums over families and counting trees over the language with one extra predicate. -/

/-! ## Sums -/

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

/-! ## Trees -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section
variable {V : Type*} [ORingStructure V] [Oracle V] {k : ℕ}

theorem iff_defined {A B : (Fin k → V) → Prop}
    (da : Relativized.level.Definable A) (db : Relativized.level.Definable B) :
    Relativized.level.Definable (fun v => A v ↔ B v) :=
  ((FunctionGraph.implies da db).and (FunctionGraph.implies db da)).of_iff (fun _ => iff_iff_implies_and_implies)

attribute [aesop 1 (rule_sets := [Definability]) safe] iff_defined

end

section Tree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {t B e d : V} {p q : V → V}

/-- One direction of the averaging inequality for the difference p - q. -/
def GapTree (B e : V) (p q : V → V) : Prop :=
  ∀ z, 0 < z → z < B →
    2 * p z + (q (2*z) + q (2*z+1)) ≤
      2 * q z + (p (2*z) + p (2*z+1)) + 2 * e

/-- Two-sided averaging error for a single nonnegative numerator. -/
def AverageTree (B e : V) (p : V → V) : Prop :=
  GapTree B e p (fun _ => 0) ∧ GapTree B e (fun _ => 0) p

lemma children {z : V} (hz : 0 < z) (lt : z < B) :
    0 < 2*z ∧ 2*z < 2*B ∧ 0 < 2*z+1 ∧ 2*z+1 < 2*B := by
  have pos := mul_pos zero_lt_two hz
  have l : 2*z+1 < 2*B :=
    lt_of_lt_of_le (by rw [mul_add, mul_one]; exact add_lt_add_right one_lt_two _)
      (Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr lt))
  exact ⟨pos, (lt_add_one _).trans l, pos.trans (lt_add_one _), l⟩

private lemma combine_children {x y u v s r : V}
    (h : 2*x + (u+v) ≤ 2*y + (s+r) + 2*e)
    (l : s ≤ u+d) (rr : r ≤ v+d) : x ≤ y + (d+e) := by
  have sr : s+r ≤ (u+v)+2*d := by
    rw [two_mul, add_add_add_comm]
    exact (add_le_add_left l r).trans (add_le_add_right rr _)
  have he := h.trans (add_le_add_left (add_le_add_right sr (2*y)) (2*e))
  apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : V) < 2)).mp
  apply (add_le_add_iff_right (u+v)).mp
  simpa only [mul_add, add_assoc, add_comm, add_left_comm] using he

/-- The induction predicate only refers to bounded-definable functions.
At height i we treat all z with B ≤ z * 2^i. -/
theorem GapTree.root [Bounded₁ p] [Relativized.level.DefinableFunction₁ p]
    [Bounded₁ q] [Relativized.level.DefinableFunction₁ q]
    (h : GapTree B e p q) (pow : Exponential t B)
    (leaf : ∀ z, B ≤ z → z < 2*B → p z ≤ q z + d) :
    p 1 ≤ q 1 + (d + t*e) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have aux (i : V) : ∀ w ≤ B, Exponential i w → ∀ z < 2*B,
      0 < z → B ≤ z*w → p z ≤ q z + (d + i*e) := by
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
        have b' : B ≤ 2*z*v := by rwa [mul_comm 2 z, mul_assoc]
        have b'' : B ≤ (2*z+1)*v := b'.trans (Arithmetic.mul_le_mul_right le_self_add)
        rw [add_mul, one_mul, ← add_assoc d]
        exact combine_children (h z hz lt) (r _ ll pl b') (r _ lr pr b'')
      · exact (leaf z ge l).trans (add_le_add_right le_self_add _)
  have b := pos_iff_one_le.mp pow.range_pos
  have lt : 1 < 2*B := lt_of_lt_of_le one_lt_two (by simpa using b)
  exact aux t B le_rfl pow 1 lt zero_lt_one (by simp)

end Tree

section Forest

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a c : ℕ} {t B e d X n u v : V} {P Q : V → V → V} {p q : V → V}

theorem sum_gap (hp : ∀ z < 2*B, Sums n (P z) (p z))
    (hq : ∀ z < 2*B, Sums n (Q z) (q z))
    (trees : ∀ j < n, GapTree B e (fun z => P z j) (fun z => Q z j)) :
    GapTree B (n*e) p q := by
  intro z hz lt
  obtain ⟨_, ll, _, lr⟩ := children hz lt
  have lz := lt_of_lt_of_le lt le_two_mul_left
  have s := ((hp z lz).scale 2).add ((hq _ ll).add (hq _ lr))
  have r := (((hq z lz).scale 2).add ((hp _ ll).add (hp _ lr))).add ((sum_constant n e).scale 2)
  exact s.mono r (fun j hj => trees j hj z hz lt)

/-- A large discrepancy at the common root forces a short sum
discrepancy on a single leaf. All values are scaled by one denominator. -/
theorem forest_leaf [Bounded₂ P] [Relativized.level.DefinableFunction₂ P]
    [Bounded₂ Q] [Relativized.level.DefinableFunction₂ Q]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X)^a) (nz : 0 < n)
    (sp : ∀ z < 2*B, ∀ j < n, P z j < X ^ (c + 1))
    (sq : ∀ z < 2*B, ∀ j < n, Q z j < X ^ (c + 1))
    (trees : ∀ j < n, GapTree B e (fun z => P z j) (fun z => Q z j))
    (roots : ∀ j < n, P 1 j = u ∧ Q 1 j = v)
    (gap : v + (d + t*e) < u) :
    ∃ z, B ≤ z ∧ z < 2*B ∧ ∃ x y, Sums n (P z) x ∧ Sums n (Q z) y ∧ y + n*d < x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨R, _, _, hR⟩ := uniform_sums pos big len sp
  obtain ⟨S, _, _, hS⟩ := uniform_sums pos big len sq
  have rp : Graph₁ (fun z => R z n) := by definability
  have rq : Graph₁ (fun z => S z n) := by definability
  have := rp.1
  have := rp.2
  have := rq.1
  have := rq.2
  have hp (z : V) (hz : z < 2*B) := (hR z hz).1.sums
  have hq (z : V) (hz : z < 2*B) := (hS z hz).1.sums
  have h := sum_gap (p := fun z => R z n) (q := fun z => S z n) hp hq trees
  by_contra no
  have leaves (z : V) (l : B ≤ z) (r : z < 2*B) : R z n ≤ S z n + n*d :=
    le_of_not_gt (fun gt => no ⟨z, l, r, _, _, hp z r, hq z r, gt⟩)
  have bound := h.root pow leaves
  have b := pos_iff_one_le.mp pow.range_pos
  have lt : 1 < 2*B := lt_of_lt_of_le one_lt_two (by simpa using b)
  have pu := ((hp 1 lt).congr (g := fun _ => u) (fun j hj => (roots j hj).1)).unique
    (sum_constant n u)
  have qv := ((hq 1 lt).congr (g := fun _ => v) (fun j hj => (roots j hj).2)).unique
    (sum_constant n v)
  apply gap.not_ge
  apply (mul_le_mul_iff_right₀ nz).mp
  rw [pu, qv] at bound
  simpa only [mul_add, mul_left_comm] using bound

end Forest

section Mask

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a c : ℕ} {t B e d X n : V} {p q r s : V → V} {σ : V → V → V}

/-- One transformation on node indices, extended to the dummy node zero. -/
structure TreeMask (B : V) (M : V → V) : Prop where
  root : M 1 = 1
  within : ∀ z < 2*B, M z < 2*B
  inner : ∀ z, 0 < z → z < B → 0 < M z ∧ M z < B
  branch : ∀ z, 0 < z → z < B →
    (M (2*z) = 2*M z ∧ M (2*z+1) = 2*M z + 1) ∨
    (M (2*z) = 2*M z + 1 ∧ M (2*z+1) = 2*M z)

theorem GapTree.mask {M : V → V} (h : GapTree B e p q) (m : TreeMask B M) :
    GapTree B e (fun z => p (M z)) (fun z => q (M z)) := by
  intro z hz lz
  obtain ⟨hl, hr⟩ := m.inner z hz lz
  have step := h (M z) hl hr
  dsimp only
  rcases m.branch z hz lz with ⟨l, r'⟩ | ⟨l, r'⟩
  · rwa [l, r']
  · rw [l, r', add_comm (q (2*M z+1)), add_comm (p (2*M z+1))]
    exact step

theorem GapTree.add {e' : V} (h : GapTree B e p q) (k : GapTree B e' r s) :
    GapTree B (e + e') (fun z => p z + r z) (fun z => q z + s z) := by
  intro z hz lz
  have g := h z hz lz
  have f := k z hz lz
  have total := (add_le_add_left g _).trans (add_le_add_right f _)
  simpa only [mul_add, add_assoc, add_comm, add_left_comm] using total

/-- Twice the signed combination in §2, so the numerator error is 4e.
For the opposite sign interchange the two sides. -/
theorem combination (hp : AverageTree B e p) (hq : AverageTree B e q)
    (hr : AverageTree B e r) :
    GapTree B ((e+e)+(e+e)) (fun z => 2*p z) (fun z => q z + r z) ∧
    GapTree B ((e+e)+(e+e)) (fun z => q z + r z) (fun z => 2*p z) := by
  constructor
  · simpa only [two_mul, add_zero, zero_add] using
      (hp.1.add hp.1).add (hq.2.add hr.2)
  · simpa only [two_mul, add_zero, zero_add] using
      (hq.1.add hr.1).add (hp.2.add hp.2)

/-- Equation (2), stated for one sign on a common scale. The opposite sign
uses the same theorem with p and q exchanged. Only the masks are summed. -/
theorem masked_leaf [Bounded₁ p] [Relativized.level.DefinableFunction₁ p]
    [Bounded₁ q] [Relativized.level.DefinableFunction₁ q] [Bounded₂ σ] [Relativized.level.DefinableFunction₂ σ]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X)^a) (nz : 0 < n)
    (sp : ∀ z < 2*B, p z < X ^ (c + 1)) (sq : ∀ z < 2*B, q z < X ^ (c + 1))
    (ms : ∀ j < n, TreeMask B (fun z => σ z j)) (tree : GapTree B e p q)
    (gap : q 1 + (d + t*e) < p 1) :
    ∃ z, B ≤ z ∧ z < 2*B ∧ ∃ x y,
      Sums n (fun j => p (σ z j)) x ∧ Sums n (fun j => q (σ z j)) y ∧ y + n*d < x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : Graph₂ (fun z j => p (σ z j)) := by definability
  have dq : Graph₂ (fun z j => q (σ z j)) := by definability
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  exact forest_leaf (P := fun z j => p (σ z j)) (Q := fun z j => q (σ z j))
    pow pos big len nz (fun z hz j hj => sp _ ((ms j hj).within z hz))
    (fun z hz j hj => sq _ ((ms j hj).within z hz))
    (fun j hj => tree.mask (ms j hj))
    (fun j hj => by rw [show σ 1 j = 1 from (ms j hj).root]; simp) gap

end Mask

section Level

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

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
  have d : Graph₁ (fun x : V => x+1) := by definability
  obtain ⟨t, ht⟩ := d.1
  refine ⟨t, ?_⟩
  intro v
  apply le_trans _ (ht v)
  change level (v 0) ≤ v 0 + 1
  rcases (Arithmetic.zero_le (v 0)).eq_or_lt with h | h
  · have l : (1 : V) = level 0 := (level_graph _ _).mpr (by simp)
    rw [← h, ← l, zero_add]
  · exact le_trans (level_spec h).1 (show v 0 ≤ v 0 + 1 from le_self_add)

instance level_definable : Relativized.level.DefinableFunction₁ (level : V → V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun w z : V => Exponential (log z) w) := by definability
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

end Level

section Exact

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {t B x y z k : V} {f R : V → V}

noncomputable def mass (R : V → V) (x k : V) := R (x+k) - R x

lemma Running.interval (h : Running B f R) (lim : x+k ≤ B) :
    Sums k (fun i => f (x+i)) (mass R x k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  have d : Graph₁ (fun i => R (x+i) - R x) := by definability
  refine ⟨fun i => R (x+i) - R x, ⟨d.1, d.2, by simp, ?_⟩, rfl⟩
  intro i hi
  have l := lt_of_lt_of_le (add_lt_add_right hi x) lim
  rw [← add_assoc, h.next _ l, add_comm (R (x+i)), add_sub_of_le (h.mono le_self_add l.le),
    add_comm]

lemma Running.mass_split (h : Running B f R) (lim : x+(y+k) ≤ B) :
    mass R x (y+k) = mass R x y + mass R (x+y) k := by
  have e : x+y+k ≤ B := by rwa [add_assoc]
  apply sum_append (h.interval lim) (h.interval (le_self_add.trans e))
  exact (h.interval e).congr (by intro i _; rw [add_assoc])

noncomputable def node (B : V) (R : V → V) (z : V) : V :=
  let w := level z
  let k := B / w
  w * mass R ((z-w)*k) k

lemma node_defined [Bounded₁ R] [Relativized.level.DefinableFunction₁ R] (B : V) :
    Graph₁ (node B R) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold node mass
  definability

lemma node_limit (hB : Pow2 B) (hz : 0 < z) (lt : z < 2*B) :
    (z-level z)*(B/level z) + B/level z ≤ B := by
  obtain ⟨l,r⟩ := level_spec hz
  rw [two_mul] at r
  have d : z - level z + 1 ≤ level z :=
    succ_le_iff_lt.mpr ((Arithmetic.tsub_lt_iff_left l).mpr r)
  apply le_trans _ (level_div hB hz lt).le
  simpa only [add_mul, one_mul] using
    (Arithmetic.mul_le_mul_right d : (z - level z + 1) * (B / level z) ≤ _)

lemma node_bound (hB : Pow2 B) (h : Running B f R) (bit : ∀ i < B, f i ≤ 1)
    (hz : 0 < z) (lt : z < 2*B) : node B R z ≤ B := by
  have lim := node_limit hB hz lt
  have b := (h.interval lim).bound (b := 1)
    (fun i hi => bit _ (lt_of_lt_of_le (add_lt_add_right hi _) lim))
  rw [mul_one] at b
  exact le_trans (Arithmetic.mul_le_mul_left b) (level_div hB hz lt).le

lemma node_leaf (hB : Pow2 B) (h : Running B f R) (hi : x < B) :
    node B R (B+x) = B * f x := by
  have l : B+x < 2*B := by rw [two_mul]; exact add_lt_add_right hi _
  simp only [node, mass, level_eq hB le_self_add l, div_self hB.pos, add_sub_self',
    mul_one, h.next _ hi]

lemma node_root (h : Running B f R) : node B R 1 = R B := by
  have one : (1 : V) = level 1 := (level_graph _ _).mpr (by simp)
  simp [node, ← one, mass, h.zero]

lemma node_step (hB : Pow2 B) (h : Running B f R) (hz : 0 < z) (lt : z < B) :
    2 * node B R z = node B R (2*z) + node B R (2*z+1) := by
  let w := level z
  let k := B / (2*w)
  let i := (z-w)*(B/w)
  have l := lt_of_lt_of_le lt le_two_mul_left
  obtain ⟨hl, ll, _, _⟩ := children hz lt
  have div : 2*w*k = B := by
    have d := level_div hB hl ll
    rwa [level_left hz] at d
  have half : B / w = k + k := by
    apply mul_left_cancel₀ (level_pow z).range_pos.ne'
    rw [level_div hB hz l, ← two_mul, ← mul_assoc, mul_comm w 2, div]
  have ge : w ≤ z := (level_spec hz).1
  have start : (2*z-2*w)*k = i := by
    unfold i
    rw [← Arithmetic.mul_sub ge, half, ← two_mul, mul_comm 2 (z-w), mul_assoc]
  have middle : (2*z+1-2*w)*k = i+k := by
    rw [add_comm (2*z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_mul, one_mul, start, add_comm]
  have lim : i + (k+k) ≤ B := by rw [← half]; exact node_limit hB hz l
  have split : mass R i (B/w) = mass R i k + mass R (i+k) k := by
    rw [half]
    exact h.mass_split lim
  simp only [node, level_left hz, level_right hz]
  change 2 * (w * mass R i (B/w)) =
    2*w * mass R ((2*z-2*w)*k) k + 2*w * mass R ((2*z+1-2*w)*k) k
  rw [start, middle, split, ← mul_assoc, mul_add]

/-- Short initial seed tree, with a single denominator B = 2^t.
It also records the exact total count at the root. -/
theorem exact_tree {a : ℕ} {X : V} [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a 0 : V) ≤ log X)
    (len : B ≤ (log X)^a) (bit : ∀ i < B, f i ≤ 1) :
    ∃ p : V → V, Bounded₁ p ∧ Relativized.level.DefinableFunction₁ p ∧
      (∀ z, 0 < z → z < 2*B → p z ≤ B) ∧
      (∀ i < B, p (B+i) = B * f i) ∧
      (∀ z, 0 < z → z < B → 2*p z = p (2*z) + p (2*z+1)) ∧
      AverageTree B 0 p ∧ Sums B f (p 1) := by
  have hx : 1 < X := lt_of_le_of_lt (pos_iff_one_le.mp pow.range_pos) (short_lt pos big len)
  have small (i : V) (hi : i < B) : f i < X ^ (0 + 1 : ℕ) := by
    simpa using lt_of_le_of_lt (bit i hi) hx
  obtain ⟨_, ⟨R, hr, rfl⟩, _⟩ := sum_exists pos big len small
  have := hr.bounded
  have := hr.formula
  have defn := node_defined (R := R) B
  have step (z : V) (hz : 0 < z) (lt : z < B) := node_step pow.range_pow2 hr hz lt
  refine ⟨node B R, defn.1, defn.2, fun _ => node_bound pow.range_pow2 hr bit,
    fun _ => node_leaf pow.range_pow2 hr, step, ?_, ?_⟩
  · constructor <;> intro z hz lt <;> simp [step z hz lt]
  · rw [node_root hr]
    exact hr.sums

end Exact

section Xor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {t B z v x y i b : V}

def XorSpec (t z x y : V) : Prop :=
  y < level z ∧ ∀ i < log z, digit i y = 1 ↔
    digit i (z - level z) ≠ digit (t - log z + i) x

theorem xor_exists (t z x : V) : ∃! y, XorSpec t z x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i => digit i (z - level z) ≠ digit (t - log z + i) x
  have hp : Relativized.level.DefinablePred P := by unfold P; definability
  exact bit_comprehension (P := P) (level_pow z)

noncomputable def xorPath (t z x : V) := Classical.choose! (xor_exists t z x)

lemma xor_graph (t z x y : V) : y = xorPath t z x ↔ XorSpec t z x y :=
  Classical.choose!_eq_iff_right _

lemma xor_spec (t z x : V) : XorSpec t z x (xorPath t z x) := (xor_graph _ _ _ _).mp rfl

instance xor_definable (t : V) : Relativized.level.DefinableFunction₂ (xorPath t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel₃ (fun y z x => XorSpec t z x y) := by
    unfold XorSpec
    definability
  exact d.of_iff (fun _ => xor_graph _ _ _ _)

instance xor_bounded (t : V) : Bounded₂ (xorPath t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (fun z (_ : V) => level z) := by definability
  obtain ⟨u, h⟩ := d.1
  exact ⟨u, fun w => (xor_spec t _ _).1.le.trans (h w)⟩

lemma digit_succ (hi : i < log z) (v : V) : digit (i+1) v = digit i (v/2) := by
  obtain ⟨a, ⟨_, ha⟩, _⟩ := power_initial_segment (level_pow z) hi.le
  rw [digit_eq ha.succ, digit_eq ha, Arithmetic.div_mul]

lemma digit_low (y : V) : digit 0 y = y % 2 := by
  rw [digit_eq Exponential.exponential_zero_one, div_one]

/-- Passing to the parent removes the lowest bit of the masked path. -/
theorem xor_parent (lt : log z < t) (dep : log v = log z + 1)
    (step : v - level v = 2*(z-level z) + b) (hb : b < 2) (x : V) :
    xorPath t v x / 2 = xorPath t z x := by
  apply (xor_graph _ _ _ _).mpr
  have hw : level v = 2*level z := by
    have e := level_pow v
    rw [dep] at e
    exact e.uniq (level_pow z).succ
  constructor
  · have l := (xor_spec t v x).1
    rw [hw, mul_comm] at l
    exact div_lt_of_lt_mul l
  intro i hi
  have l : i+1 < log v := by rw [dep]; exact add_lt_add_left hi _
  rw [← digit_succ hi, (xor_spec t v x).2 _ l, digit_succ hi, step,
    div_mul_add' _ _ hb, dep, sub_succ_add_succ lt i]

lemma xor_low (dep : log v = log z + 1) (step : v - level v = 2*(z-level z) + b)
    (hb : b < 2) (t x : V) :
    xorPath t v x % 2 = 1 ↔ b ≠ digit (t - (log z + 1)) x := by
  have pos : 0 < log v := by rw [dep]; exact (Arithmetic.zero_le _).trans_lt (lt_add_one _)
  rw [← digit_low, (xor_spec t v x).2 _ pos, digit_low, step,
    mod_mul_add' _ _ zero_lt_two, mod_eq_self_of_lt hb, dep, add_zero]

noncomputable def xorNode (t z x : V) := level z + xorPath t z x

lemma xor_range (t z x : V) : xorNode t z x < 2 * level z := by
  rw [two_mul]
  exact add_lt_add_right (xor_spec t z x).1 _

lemma xor_children (hz : 0 < z) (lt : log z < t) (x : V) :
    (xorNode t (2*z) x = 2*xorNode t z x ∧ xorNode t (2*z+1) x = 2*xorNode t z x + 1) ∨
    (xorNode t (2*z) x = 2*xorNode t z x + 1 ∧ xorNode t (2*z+1) x = 2*xorNode t z x) := by
  have dl := log_two_mul_of_pos hz
  have dr := log_two_mul_add_one_of_pos hz
  have ge := (level_spec hz).1
  have l : 2*z - level (2*z) = 2*(z-level z) + 0 := by
    rw [add_zero, level_left hz, Arithmetic.mul_sub ge]
  have r : 2*z+1 - level (2*z+1) = 2*(z-level z) + 1 := by
    rw [level_right hz, add_comm (2*z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_comm 1, Arithmetic.mul_sub ge]
  have lowL := xor_low dl l zero_lt_two t x
  have lowR := xor_low dr r one_lt_two t x
  have eL := div_add_mod (xorPath t (2*z) x) 2
  have eR := div_add_mod (xorPath t (2*z+1) x) 2
  rw [xor_parent lt dl l zero_lt_two] at eL
  rw [xor_parent lt dr r one_lt_two] at eR
  unfold xorNode
  rw [level_left hz, level_right hz, mul_add, ← eL, ← eR]
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one (t - (log z+1)) x) with h | h
  · have m := mod_two_not_one_iff.mp (fun eq => lowL.mp eq h.symm)
    have m' := lowR.mpr (by rw [h]; exact one_ne_zero)
    left
    rw [m, m', add_zero, add_assoc]
    exact ⟨rfl, rfl⟩
  · have m := lowL.mpr (by rw [h]; exact zero_ne_one)
    have m' := mod_two_not_one_iff.mp (fun eq => lowR.mp eq h.symm)
    right
    rw [m, m', add_zero, add_assoc]
    exact ⟨rfl, rfl⟩

theorem xor_tree_mask (pow : Exponential t B) (x : V) :
    TreeMask B (fun z => xorNode t z x) := by
  have lt (z : V) (hz : z < B) (l : 0 < z) : log z < t :=
    ((level_pow z).monotone_iff pow).mpr (lt_of_le_of_lt (level_spec l).1 hz)
  have lev (z : V) (hz : z < 2*B) : level z ≤ B := by
    rcases (Arithmetic.zero_le z).eq_or_lt with h | h
    · exact (level_pow z).monotone_le pow (by rw [← h, log_zero]; exact Arithmetic.zero_le _)
    · exact ((level_pow z).range_pow2.le_iff_lt_two pow.range_pow2).mpr
        (lt_of_le_of_lt (level_spec h).1 hz)
  refine ⟨?_, fun z hz => lt_of_lt_of_le (xor_range _ _ _) (Arithmetic.mul_le_mul_left (lev _ hz)),
    ?_, fun z hz l => xor_children hz (lt z l hz) x⟩
  · have one : (1 : V) = level 1 := (level_graph _ _).mpr (by simp)
    have s := (xor_spec t 1 x).1
    rw [← one] at s
    have e := le_antisymm (lt_succ_iff_le.mp (by simpa using s : xorPath t 1 x < 0+1))
      (Arithmetic.zero_le _)
    simp [xorNode, ← one, e]
  · intro z hz h
    exact ⟨lt_of_lt_of_le (level_pow z).range_pos le_self_add,
      lt_of_lt_of_le (xor_range _ _ _) ((level_pow z).succ.monotone_le pow
        (succ_le_iff_lt.mpr (lt z h hz)))⟩

/-- XOR of two words, truncated to t bits, read at the corresponding leaf. -/
noncomputable def xorWord (t B y x : V) := xorPath t (B+y) x

theorem xor_bits (pow : Exponential t B) (hy : y < B) (x : V) :
    xorWord t B y x < B ∧ ∀ i < t,
      (digit i (xorWord t B y x) = 1 ↔ digit i y ≠ digit i x) := by
  have l : B+y < 2*B := by rw [two_mul]; exact add_lt_add_right hy _
  have s := xor_spec t (B+y) x
  unfold XorSpec at s
  rw [level_eq pow.range_pow2 le_self_add l,
    log_eq_of_pos (lt_of_lt_of_le pow.range_pos le_self_add) pow le_self_add l] at s
  simpa only [add_sub_self', Arithmetic.sub_self, zero_add, xorWord] using s

end Xor

section Discrepancy

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a c : ℕ} {t B e d X n : V} {p q r M : V → V}

def Apart (d x y : V) : Prop := y + d < x ∨ x + d < y

/-- XOR one fixed leaf with all the masks. The two sums record the positive
and negative parts of the signed expression, before division by n. -/
def LeafGap (t B n d : V) (M p q : V → V) : Prop :=
  ∃ y < B, ∃ u v,
    Sums n (fun j => p (B + xorWord t B y (M j))) u ∧
    Sums n (fun j => q (B + xorWord t B y (M j))) v ∧ v + n*d < u

theorem xor_leaf [Bounded₁ p] [Relativized.level.DefinableFunction₁ p]
    [Bounded₁ q] [Relativized.level.DefinableFunction₁ q] [Bounded₁ M] [Relativized.level.DefinableFunction₁ M]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X)^a) (nz : 0 < n)
    (sp : ∀ z, 0 < z → z < 2*B → p z < X ^ (c + 1))
    (sq : ∀ z, 0 < z → z < 2*B → q z < X ^ (c + 1))
    (tree : GapTree B e p q) (gap : q 1 + (d + t*e) < p 1) :
    LeafGap t B n d M p q := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let σ := fun z j => xorNode t z (M j)
  have ds : Graph₂ σ := by unfold σ xorNode; definability
  have := ds.1
  have := ds.2
  have dp : Graph₂ (fun z j => p (σ z j)) := by definability
  have dq : Graph₂ (fun z j => q (σ z j)) := by definability
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  have ms (j : V) : TreeMask B (fun z => σ z j) := xor_tree_mask pow (M j)
  have hz (z j : V) : 0 < σ z j := lt_of_lt_of_le (level_pow z).range_pos le_self_add
  obtain ⟨z, l, h, u, v, hu, hv, bound⟩ :=
    forest_leaf (P := fun z j => p (σ z j)) (Q := fun z j => q (σ z j))
      pow pos big len nz (fun z h j _ => sp _ (hz z j) ((ms j).within z h))
      (fun z h j _ => sq _ (hz z j) ((ms j).within z h))
      (fun j _ => tree.mask (ms j))
      (fun j _ => by rw [show σ 1 j = 1 from (ms j).root]; simp) gap
  have lt : z-B < B := (Arithmetic.tsub_lt_iff_left l).mpr (by rwa [← two_mul])
  have eq (j : V) : σ z j = B + xorWord t B (z-B) (M j) := by
    unfold σ xorNode xorWord
    rw [add_tsub_self_of_le l, level_eq pow.range_pow2 l h]
  exact ⟨z-B, lt, u, v, hu.congr (fun j _ => congrArg p (eq j)),
    hv.congr (fun j _ => congrArg q (eq j)), bound⟩

/-- The two signs of (2) for three trees on the same integral scale D.
The root discrepancy is tested at d + 2te, and the conclusion at d.
The factors of two clear the halves in the linear combination. -/
theorem xor_discrepancy {D : V} [Bounded₁ p] [Relativized.level.DefinableFunction₁ p]
    [Bounded₁ q] [Relativized.level.DefinableFunction₁ q] [Bounded₁ r] [Relativized.level.DefinableFunction₁ r]
    (M : V → V) [Bounded₁ M] [Relativized.level.DefinableFunction₁ M]
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : n ≤ (log X)^a) (nz : 0 < n) (room : 2*D < X^(c+1))
    (bounds : ∀ z, 0 < z → z < 2*B → p z ≤ D ∧ q z ≤ D ∧ r z ≤ D)
    (hp : AverageTree B e p) (hq : AverageTree B e q) (hr : AverageTree B e r)
    (gap : Apart (2*(d + t*(2*e))) (2*p 1) (q 1 + r 1)) :
    LeafGap t B n (2*d) M (fun z => 2*p z) (fun z => q z + r z) ∨
    LeafGap t B n (2*d) M (fun z => q z + r z) (fun z => 2*p z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : Graph₁ (fun z => 2*p z) := by definability
  have dq : Graph₁ (fun z => q z + r z) := by definability
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  have left (z : V) (hz : 0 < z) (lt : z < 2*B) : 2*p z < X^(c+1) :=
    lt_of_le_of_lt (Arithmetic.mul_le_mul_left (bounds z hz lt).1) room
  have right (z : V) (hz : 0 < z) (lt : z < 2*B) : q z + r z < X^(c+1) := by
    obtain ⟨_, l, h⟩ := bounds z hz lt
    apply lt_of_le_of_lt _ room
    rw [two_mul]
    exact (add_le_add_left l _).trans (add_le_add_right h _)
  have scale : 2*(d+t*(2*e)) = 2*d + t*((e+e)+(e+e)) := by
    rw [mul_add, mul_left_comm 2 t, two_mul (2*e), two_mul e]
  rw [scale] at gap
  obtain ⟨hpos, hneg⟩ := combination hp hq hr
  rcases gap with g | g
  · exact Or.inl (xor_leaf pow pos big len nz left right hpos g)
  · exact Or.inr (xor_leaf pow pos big len nz right left hneg g)

end Discrepancy

section Seed

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {t B X : V}

noncomputable def flag (P : V → V → Prop) := masked P (fun _ => 1)

lemma flag_spec (P : V → V → Prop) (i j : V) :
    flag P i j ≤ 1 ∧ (flag P i j = 1 ↔ P i j) ∧ (flag P i j = 0 ↔ ¬ P i j) := by
  by_cases h : P i j <;> simp [flag, masked, h]

theorem flag_defined (P : V → V → Prop) [Relativized.level.DefinableRel P] :
    Graph₂ (flag P) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₁ (fun _ : V => (1 : V)) := by definability
  have := d.1
  have := d.2
  unfold flag
  exact ⟨inferInstance, inferInstance⟩

/-- A single bounded-definable function returns every node for every row.
Leaves are 0 or B according to P. The root is the unnormalized count. -/
theorem seed_trees (P : V → V → Prop) [Relativized.level.DefinableRel P] (m : V)
    (pow : Exponential t B) (pos : 0 < X) (big : (cutoff a 0 : V) ≤ log X)
    (len : B ≤ (log X)^a) :
    ∃ T : V → V → V, Bounded₂ T ∧ Relativized.level.DefinableFunction₂ T ∧ ∀ i < m,
      (∀ z, 0 < z → z < 2*B → T i z ≤ B) ∧
      (∀ y < B, (P i y → T i (B+y) = B) ∧ (¬P i y → T i (B+y) = 0)) ∧
      AverageTree B 0 (T i) ∧ Sums B (flag P i) (T i 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := (flag_defined P).1
  have := (flag_defined P).2
  have hx : 1 < X := lt_of_le_of_lt (pos_iff_one_le.mp pow.range_pos) (short_lt pos big len)
  have small (i : V) (_ : i < m) (y : V) (_ : y < B) : flag P i y < X^(0+1 : ℕ) := by
    simpa using lt_of_le_of_lt (flag_spec P i y).1 hx
  obtain ⟨R, _, _, h⟩ := uniform_sums pos big len small
  have d : Graph₂ (fun i z => node B (R i) z) := by
    unfold node mass
    definability
  refine ⟨fun i z => node B (R i) z, d.1, d.2, ?_⟩
  intro i hi
  dsimp only
  have hr := (h i hi).1
  refine ⟨fun _ => node_bound pow.range_pow2 hr (fun j _ => (flag_spec P i j).1), ?_, ?_, ?_⟩
  · intro j hj
    rw [node_leaf pow.range_pow2 hr hj]
    obtain ⟨_, hy, hn⟩ := flag_spec P i j
    exact ⟨fun s => by rw [hy.mpr s, mul_one], fun s => by rw [hn.mpr s, mul_zero]⟩
  · constructor <;> intro z hz lt <;> simp [node_step pow.range_pow2 hr hz lt]
  · rw [node_root hr]
    exact hr.sums

end Seed

section Subcube

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {t B w N x y a : V} {s : V → V}

structure Positions (s : V → V) (w t : V) : Prop where
  inside : ∀ k < w, s k < t
  inj : ∀ k < w, ∀ j < w, s k = s j → k = j

def Outside (s : V → V) (w t x y : V) : Prop :=
  ∀ i < t, (¬ ∃ k < w, s k = i) → digit i x = digit i y

def MaskBits (s : V → V) (w t B a u : V) : Prop :=
  u < B ∧ ∀ i < t, (digit i u = 1 ↔ ∃ k < w, s k = i ∧ digit k a = 1)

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
  have d : Relativized.level.DefinablePred (fun i => digit i y = 1) := by definability
  exact (bit_comprehension (P := fun i => digit i y = 1) ht).unique
    ⟨hx, same⟩ ⟨hy, fun _ _ => Iff.rfl⟩

lemma xor_difference (ht : Exponential t B) (hx : x < B) (hy : y < B) (u : V) :
    xorWord t B x u = y ↔ ∀ i < t, (digit i u = 1 ↔ digit i x ≠ digit i y) := by
  obtain ⟨lt, bits⟩ := xor_bits ht hx u
  constructor
  · intro h i hi
    rw [← h]
    exact (bit_flip _ _ _ _).mp (bits i hi)
  · intro h
    exact word_ext ht lt hy fun i hi =>
      (bits i hi).trans ((bit_flip _ _ _ _).mpr (h i hi)).symm

variable [Bounded₁ s] [Relativized.level.DefinableFunction₁ s]

lemma mask_exists (ht : Exponential t B) (w : V) (s : V → V)
    [Bounded₁ s] [Relativized.level.DefinableFunction₁ s] (a : V) : ∃! u, MaskBits s w t B a u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i => ∃ k < w, s k = i ∧ digit k a = 1
  have d : Relativized.level.DefinablePred P := by unfold P; definability
  exact bit_comprehension (P := P) ht

noncomputable def interleave (ht : Exponential t B) (w : V) (s : V → V)
    [Bounded₁ s] [Relativized.level.DefinableFunction₁ s] (a : V) := Classical.choose! (mask_exists ht w s a)

lemma mask_graph (ht : Exponential t B) (u : V) :
    u = interleave ht w s a ↔ MaskBits s w t B a u := Classical.choose!_eq_iff_right _

lemma interleave_spec (ht : Exponential t B) (w a : V) :
    MaskBits s w t B a (interleave ht w s a) := (mask_graph ht _).mp rfl

instance interleave_bounded (ht : Exponential t B) (w : V) : Bounded₁ (interleave ht w s) :=
  ⟨&B, fun v => by simpa using (interleave_spec (s := s) ht w (v 0)).1.le⟩

instance interleave_defined (ht : Exponential t B) (w : V) :
    Relativized.level.DefinableFunction₁ (interleave ht w s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun u a => MaskBits s w t B a u) := by
    unfold MaskBits
    definability
  exact d.of_iff (fun _ => mask_graph ht _)

/-- The mask bit in position k is forced by the prescribed word y. -/
theorem interleave_iff (ht : Exponential t B) (hs : Positions s w t)
    (hx : x < B) (hy : y < B) :
    xorWord t B x (interleave ht w s a) = y ↔
      Outside s w t x y ∧
      ∀ k < w, (digit k a = 1 ↔ digit (s k) x ≠ digit (s k) y) := by
  rw [xor_difference ht hx hy]
  have mask := (interleave_spec (s := s) ht w a).2
  constructor
  · intro h
    constructor
    · intro i hi off
      by_contra ne
      obtain ⟨k, hk, e, _⟩ := (mask i hi).mp ((h i hi).mpr ne)
      exact off ⟨k, hk, e⟩
    · intro k hk
      have l := hs.inside k hk
      rw [← h (s k) l, mask (s k) l]
      refine ⟨fun hit => ⟨k, hk, rfl, hit⟩, ?_⟩
      rintro ⟨j, hj, eq, hit⟩
      rwa [hs.inj j hj k hk eq] at hit
  · rintro ⟨off, sel⟩ i hi
    rw [mask i hi]
    constructor
    · rintro ⟨k, hk, rfl, hit⟩
      exact (sel k hk).mp hit
    · intro ne
      obtain ⟨k, hk, rfl⟩ := Classical.byContradiction (fun h => ne (off i hi h))
      exact ⟨k, hk, rfl, (sel k hk).mpr ne⟩

/-- All outside positions are preserved, and every compatible target
has exactly one preimage in the mask interval. Only the two indicated
powers have been assumed to exist. -/
theorem subcube_bijection (ht : Exponential t B) (hw : Exponential w N)
    (hs : Positions s w t) (hx : x < B) :
    (∀ a < N, xorWord t B x (interleave ht w s a) < B ∧
      Outside s w t x (xorWord t B x (interleave ht w s a))) ∧
    ∀ y < B, Outside s w t x y →
      ∃! a, a < N ∧ xorWord t B x (interleave ht w s a) = y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor
  · intro a _
    have hy := (xor_bits ht hx (interleave ht w s a)).1
    exact ⟨hy, ((interleave_iff (a := a) ht hs hx hy).mp rfl).1⟩
  intro y hy ho
  let P := fun k => digit (s k) x ≠ digit (s k) y
  have d : Relativized.level.DefinablePred P := by unfold P; definability
  obtain ⟨a, ⟨ha, hit⟩, un⟩ := bit_comprehension (P := P) hw
  refine ⟨a, ⟨ha, (interleave_iff ht hs hx hy).mpr ⟨ho, hit⟩⟩, ?_⟩
  rintro b ⟨hb, eq⟩
  exact un b ⟨hb, ((interleave_iff ht hs hx hy).mp eq).2⟩

/-- Equation (2) with the concrete masks for an arbitrary ordered set of
positions. See subcube_bijection for the range and multiplicities of the sum. -/
theorem subcube_discrepancy {a c : ℕ} {X D e d : V} {p q r : V → V}
    [Bounded₁ p] [Relativized.level.DefinableFunction₁ p] [Bounded₁ q] [Relativized.level.DefinableFunction₁ q]
    [Bounded₁ r] [Relativized.level.DefinableFunction₁ r]
    (ht : Exponential t B) (hw : Exponential w N) (hs : Positions s w t)
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X)
    (len : N ≤ (log X)^a) (room : 2*D < X^(c+1))
    (bounds : ∀ z, 0 < z → z < 2*B → p z ≤ D ∧ q z ≤ D ∧ r z ≤ D)
    (hp : AverageTree B e p) (hq : AverageTree B e q) (hr : AverageTree B e r)
    (gap : Apart (2*(d + t*(2*e))) (2*p 1) (q 1 + r 1)) :
    ((∀ x < B, ∀ y < B, Outside s w t x y →
        ∃! j, j < N ∧ xorWord t B x (interleave ht w s j) = y)) ∧
    (LeafGap t B N (2*d) (interleave ht w s) (fun z => 2*p z) (fun z => q z + r z) ∨
     LeafGap t B N (2*d) (interleave ht w s) (fun z => q z + r z) (fun z => 2*p z)) :=
  ⟨fun _ hx => (subcube_bijection ht hw hs hx).2,
    xor_discrepancy (interleave ht w s) ht pos big len hw.range_pos room bounds hp hq hr gap⟩

end Subcube

section Counting

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

structure CountRoom (X : V) (a : ℕ) : Prop where
  large : 1 < X
  cutoff_le : (cutoff a 1 : V) ≤ log X

open Classical in
noncomputable def truthBit (P : Prop) : V := if P then 1 else 0

def CountOf (n : V) (P : V → Prop) (u : V) : Prop :=
  Sums n (fun j => truthBit (P j)) u

variable {X m n u v : V} {a : ℕ} {P : V → Prop} {G : V → V → Prop}

lemma CountRoom.pos (h : CountRoom X a) : 0 < X := zero_lt_one.trans h.large

lemma CountRoom.bit (h : CountRoom X a) (P : Prop) : (truthBit P : V) < X ^ (0 + 1 : ℕ) := by
  by_cases e : P
  · simpa [truthBit, e] using h.large
  · simpa [truthBit, e] using h.pos

lemma bit_defined (P : V → Prop) [Relativized.level.DefinablePred P] :
    Graph₁ (fun i => (truthBit (P i) : V)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have b : Bounded₁ (fun i => (truthBit (P i) : V)) := by
    refine ⟨&(1 : V), ?_⟩
    intro w
    by_cases h : P (w 0) <;> simp [truthBit, h]
  have d : Relativized.level.DefinableRel (fun y i => (P i ∧ y = 1) ∨ (¬P i ∧ y = 0)) := by
    definability
  refine ⟨b, d.of_iff ?_⟩
  intro w
  by_cases h : P (w 1) <;> simp [truthBit, h]

lemma count_exists [Relativized.level.DefinablePred P] (h : CountRoom X a) (hn : n ≤ (log X)^a) :
    ∃! y, CountOf n P y := by
  have := (bit_defined P).1
  have := (bit_defined P).2
  exact sum_exists h.pos (cutoff_step (c := 0) h.cutoff_le) hn (fun i _ => h.bit (P i))

lemma CountOf.unique (h : CountOf n P u) (k : CountOf n P v) : u = v :=
  Sums.unique h k

lemma count_none (h : ∀ i < n, ¬P i) : CountOf n P 0 :=
  (sum_zero n).congr (fun i hi => by simp [truthBit, h i hi])

/-- Count a definable bijection from an entire short interval
onto a specified subset of another short interval. -/
theorem count_image [Relativized.level.DefinableRel G]
    (h : CountRoom X a) (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (rows : ∀ i < m, ∃! j, j < n ∧ G i j)
    (into : ∀ i < m, ∀ j < n, G i j → P j)
    (onto : ∀ j < n, P j → ∃! i, i < m ∧ G i j) :
    CountOf n P m := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₁ (fun _ : V => (1 : V)) := by definability
  have := d.1
  have := d.2
  have one : Sums m (fun _ => 1) m := by simpa using sum_constant m 1
  obtain ⟨r, hr, sr⟩ := sum_fibers one h.pos (c := 0) h.cutoff_le hm hn
    (fun _ _ => by simpa using h.large) rows
  apply sr.congr
  intro j hj
  by_cases e : P j
  · obtain ⟨i, ⟨hi, hit⟩, un⟩ := onto j hj e
    have single := sum_single (f := fun l => masked G (fun _ => 1) l j) hi (fun l hl ne => by
      have z : ¬G l j := fun b => ne (un l ⟨hl, b⟩)
      simp [masked, z])
    exact ((hr j hj).unique single).trans (by simp [masked, hit, truthBit, e])
  · have z (i : V) (hi : i < m) : ¬G i j := fun b => e (into i hi j hj b)
    have non := (sum_zero m).congr (g := fun i => masked G (fun _ => 1) i j)
      (fun i hi => by simp [masked, z i hi])
    exact ((hr j hj).unique non).trans (by simp [truthBit, e])

theorem subcube_count {t B w N x : V} {s : V → V} [Bounded₁ s] [Relativized.level.DefinableFunction₁ s]
    (h : CountRoom X a) (ht : Exponential t B) (hw : Exponential w N)
    (hs : Positions s w t) (hx : x < B) (short : B ≤ (log X)^a) (small : N ≤ (log X)^a) :
    CountOf B (Outside s w t x) N := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun j y => xorWord t B x (interleave ht w s j) = y
  have d : Relativized.level.DefinableRel G := by unfold G xorWord; definability
  obtain ⟨go, back⟩ := subcube_bijection ht hw hs hx
  apply count_image (G := G) h small short _ _ back
  · intro j hj
    exact ⟨_, ⟨(go j hj).1, rfl⟩, fun _ e => e.2.symm⟩
  · rintro j hj _ _ rfl
    exact (go j hj).2

end Counting

section Cover

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X m n d v : V} {P : V → Prop} {G : V → V → Prop}

theorem count_cover [Relativized.level.DefinableRel G]
    (h : CountRoom X a) (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (row : ∀ i < m, ∃ u ≤ d, CountOf n (G i) u)
    (target : CountOf n P v) (cover : ∀ j < n, P j → ∃ i < m, G i j) :
    v ≤ m*d := by
  have := (flag_defined G).1
  have := (flag_defined G).2
  have small (i : V) (_ : i < m) (j : V) (_ : j < n) :
      flag G i j < X ^ (0 + 1 : ℕ) := h.bit (G i j)
  obtain ⟨u, su, _⟩ := double_exists h.pos (c := 0) h.cutoff_le hm hn small
  have bound : u ≤ m*d := by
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

theorem avoid_cover [Relativized.level.DefinableRel G]
    (h : CountRoom X a) (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (row : ∀ i < m, ∃ u ≤ d, CountOf n (G i) u) (low : m*d < n) :
    ∃ j < n, ∀ i < m, ¬ G i j := by
  have all : CountOf n (fun _ => True) n :=
    (show Sums n (fun _ => 1) n by simpa using sum_constant n 1).congr
      (fun _ _ => by simp [truthBit])
  by_contra! hbad
  exact low.not_ge (count_cover h hm hn row all (fun j hj _ => hbad j hj))

end Cover

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
