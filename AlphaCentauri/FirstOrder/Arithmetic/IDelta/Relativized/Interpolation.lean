import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Curves
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Designs

/-! # Interpolation

Candidates, analysis, restrictions and interpolation for the relativized argument. -/

/-! ## Candidates -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section CountFamily

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n X : V} {d : ℕ}

lemma count_bit_bound {P : V → Prop} {u : V} (h : CountOf n P u) : u ≤ n := by
  have b (i : V) (_ : i < n) : (truthBit (P i) : V) ≤ 1 := by
    by_cases e : P i <;> simp [truthBit, e]
  simpa only [mul_one] using Sums.bound h b

lemma fix_middle (A : V → V → V → Prop) [Relativized.level.DefinableRel₃ A] (n : V) :
    Relativized.level.DefinableRel (fun t u => A t n u) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

theorem count_family (room : CountRoom X d) (short : n ≤ (log X) ^ d)
    (P : V → V → Prop) [Relativized.level.DefinableRel P] :
    Relativized.level.DefinableRel (fun t u => CountOf n (P t) u) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := (flag_defined P).1
  have := (flag_defined P).2
  let G := fun t i v => v = flag P t i
  have dg : Relativized.level.DefinableRel₃ G := by unfold G; definability
  let A := fun t i y => PolySum (G t) d 0 X i y
  have uniform : Relativized.level.DefinableRel₃ A := family_formula (F := G) d 0 X
  have graph := fix_middle A n
  have eq (t : V) : Relativized.level.DefinableRel (G t) := by
    change Relativized.level.DefinableRel (fun i v => G t i v)
    definability
  have same (t u : V) : PolySum (G t) d 0 X n u ↔ CountOf n (P t) u := by
    have dt : Relativized.level.DefinablePred (fun i => P t i) := by definability
    obtain ⟨env, φ, hφ, e⟩ : ∃ (e : ℕ → V) (φ : Semiformula lang ℕ 2),
        ℬ[<, lang].Hierarchy 𝚺 0 φ ∧ G t = fun i v => φ.Eval ![i, v] e := by
      rcases eq t with ⟨θ, hθ⟩
      have : Inhabited V := Classical.inhabited_of_nonempty'
      exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
        by funext i v; simp [Semiformula.eval_rewriteMap, hθ.df.iff]⟩
    rw [e]
    apply counted_iff (P := fun i => P t i) hφ env _ room short
    intro i v
    change (fun i v => φ.Eval ![i, v] env) i v ↔ _
    rw [← e]
    rfl
  exact graph.of_iff (fun _ => (same _ _).symm)

end CountFamily

section ScoreFormula

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p X N : V} {d : ℕ}

def Wins (N D : V) (E J : V → V → Prop) (t : V) : Prop :=
  ∃ u v, CountOf N (E t) u ∧ CountOf N (J t) v ∧ D * v + N ≤ D * u

lemma wins_graph (L R : V → V → Prop) [Relativized.level.DefinableRel L]
    [Relativized.level.DefinableRel R] (N D : V) :
    Relativized.level.DefinablePred (fun t => ∃ u ≤ N, ∃ v ≤ N,
      L t u ∧ R t v ∧ D * v + N ≤ D * u) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

lemma wins_formula (room : CountRoom X d) (short : N ≤ (log X) ^ d) (D : V)
    (E J : V → V → Prop) [Relativized.level.DefinableRel E] [Relativized.level.DefinableRel J] :
    Relativized.level.DefinablePred (Wins N D E J) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let L := fun t u => CountOf N (E t) u
  let R := fun t v => CountOf N (J t) v
  have dl : Relativized.level.DefinableRel L := count_family room short E
  have dr : Relativized.level.DefinableRel R := count_family room short J
  apply (wins_graph L R N D).of_iff
  intro t
  exact ⟨fun ⟨u, v, l, r, h⟩ => ⟨u, count_bit_bound l, v, count_bit_bound r, l, r, h⟩,
    fun ⟨u, _, v, _, l, r, h⟩ => ⟨u, v, l, r, h⟩⟩

lemma unpack_four (A : V → Prop) [Relativized.level.DefinablePred A] :
    Relativized.level.DefinableRel₄ (fun x y z u => A ⟪⟪x, y⟫, ⟪z, u⟫⟫) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

namespace WordField

variable (F : WordField p)

def PackedEvent (G H : V → V → Prop) (w m P K n t i : V) : Prop :=
  F.Event (G (π₁ (π₁ t))) (H (π₁ (π₁ t))) w m P K n
    (π₂ (π₁ t)) (π₁ (π₂ t)) (π₂ (π₂ t)) i

instance packed_event_defined (G H : V → V → Prop)
    [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H] (w m P K n : V) :
    Relativized.level.DefinableRel (F.PackedEvent G H w m P K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PackedEvent Event testPoint
  definability

theorem score_formula (room : CountRoom X d) (short : testSize p ≤ (log X) ^ d)
    (G H : V → V → Prop) [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H]
        (w m P K n D : V) :
    Relativized.level.DefinableRel₄ (fun j y q a => F.Score (G j) (H j) w m P K n D y q a) := by
  let A := Wins (testSize p) D (F.PackedEvent G H w m P K n) (F.PackedEvent H G w m P K n)
  have da : Relativized.level.DefinablePred A := wins_formula room short D _ _
  apply (unpack_four A).of_iff
  intro v
  have e (U T : V → V → Prop) :
      F.PackedEvent U T w m P K n ⟪⟪v 0, v 1⟫, ⟪v 2, v 3⟫⟫ =
        F.Event (U (v 0)) (T (v 0)) w m P K n (v 1) (v 2) (v 3) := by
    funext j
    simp [PackedEvent]
  simp only [A, Wins, Score, e]

end WordField

end ScoreFormula

section Candidate

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

def CheckAnchor (w m P K n : V) (S : V → V → V → V → Prop)
    (j h y a : V) : Prop :=
  a < K ∧ h < P * P * p ∧ F.Evaluates w K n a 1 (h / (P * P)) ∧
    ∃ q < P * P, F.Anchor w m P y 1 q (h % (P * P)) ∧ S j y q a

theorem check_anchor_formula (w m P K n : V) (S : V → V → V → V → Prop)
    [Relativized.level.DefinableRel₄ S] :
    Relativized.level.DefinableRel₄ (F.CheckAnchor w m P K n S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold CheckAnchor Anchor OnCurve curve
  definability

def Candidate (G H : V → V → Prop) (w m P K n D : V) (j h y a : V) : Prop :=
  F.CheckAnchor w m P K n (fun l => F.Score (G l) (H l) w m P K n D) j h y a

def OutputOne (w K n a : V) : Prop := F.Evaluates w K n a 0 1

instance output_one_defined (w K n : V) : Relativized.level.DefinablePred (F.OutputOne w K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold OutputOne
  definability

theorem candidate_formula (room : CountRoom X d) (short : testSize p ≤ (log X) ^ d)
    (G H : V → V → Prop) [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H]
        (w m P K n D : V) :
    Relativized.level.DefinableRel₄ (F.Candidate G H w m P K n D) := by
  have s := F.score_formula room short G H w m P K n D
  exact F.check_anchor_formula w m P K n (fun j y q a => F.Score (G j) (H j) w m P K n D y q a)

variable {j y q z u a : V} {G H : V → V → Prop}

theorem candidate_correct (hp : Exponential w p) (hP : Exponential (w * m) P)
    (hq : q < P * P) (hz : z < P * P) (anchor : F.Anchor w m P y 1 q z)
    (hu : u < p) (ha : a < K) (value : F.Evaluates w K n a 1 u)
    (pass : F.Score (G j) (H j) w m P K n D y q a)
    (good : ¬ F.Competitor (G j) (H j) w m P K n D y q a 1) :
    ∀ b, F.Candidate G H w m P K n D j (z + P * P * u) y b ↔ b = a := by
  intro b
  have pos := mul_pos hP.range_pos hP.range_pos
  have low : (z + P * P * u) % (P * P) = z := by
    rw [add_comm, mul_comm (P * P), mod_mul_add_of_lt _ _ hz]
  have high : (z + P * P * u) / (P * P) = u := by
    rw [div_add_mul_self' _ _ pos, div_eq_zero_of_lt _ hz, zero_add]
  unfold Candidate CheckAnchor
  rw [low, high]
  constructor
  · rintro ⟨hb, _, eb, q', hq', anchor', pass'⟩
    have same := ((F.anchor_permutation hp hP F.closed.size one_ne_zero y).backward z hz).unique
      ⟨hq', anchor'⟩ ⟨hq, anchor⟩
    subst q'
    exact of_not_not fun ne => good ⟨b, hb, ne, pass', u, hu, value, eb⟩
  · rintro rfl
    exact ⟨ha, pack_lt hz hu, value, q, hq, anchor, pass⟩

end WordField

end Candidate

section CurveFailure

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

def Restriction (f : V → V) (w m P K n y q a : V) : Prop :=
  ∀ t < p, ∃ x < P, F.OnCurve w m y t (q % P) (q / P) x ∧ F.Evaluates w K n a t (f x)

instance restriction_defined (f : V → V) [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    (w m P K n : V) : Relativized.level.DefinableRel₃ (F.Restriction f w m P K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Restriction OnCurve curve
  definability

def Failure (f : V → V) (G H : V → V → Prop) (w m P K n D j y z : V) : Prop :=
  ∃ q < P * P, F.Anchor w m P y 1 q z ∧ ∃ a < K, F.Restriction f w m P K n y q a ∧
    (¬ F.Score (G j) (H j) w m P K n D y q a ∨ F.Competitor (G j) (H j) w m P K n D y q a 1)

def FailedTest (R : V → V → V → Prop) (S : V → V → V → V → Prop)
    (w m P K n j y z : V) : Prop :=
  ∃ q < P * P, F.Anchor w m P y 1 q z ∧ ∃ a < K, R y q a ∧
    (¬ S j y q a ∨ ∃ e < K, e ≠ a ∧ S j y q e ∧ F.Common w K n a e 1)

lemma failed_test_defined (R : V → V → V → Prop) (S : V → V → V → V → Prop)
    [Relativized.level.DefinableRel₃ R] [Relativized.level.DefinableRel₄ S] (w m P K n : V) :
    Relativized.level.DefinableRel₃ (F.FailedTest R S w m P K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold FailedTest Anchor OnCurve curve
  definability

theorem failure_formula (room : CountRoom X d) (short : testSize p ≤ (log X) ^ d)
    (f : V → V) [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    (G H : V → V → Prop) [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H]
        (w m P K n D : V) :
    Relativized.level.DefinableRel₃ (F.Failure f G H w m P K n D) := by
  have s := F.score_formula room short G H w m P K n D
  exact F.failed_test_defined (F.Restriction f w m P K n)
    (fun j y q a => F.Score (G j) (H j) w m P K n D y q a) w m P K n

lemma curve_zero (hp : Exponential w p) (m y a b : V) : F.OnCurve w m y 0 a b y := by
  intro i _
  have z (x : V) (hx : x < p) : F.mul 0 x = 0 :=
    congrArg Subtype.val ((F.algebra.mul_comm F.closed.origin ⟨x, hx⟩).trans (F.algebra.mul_zero _))
  have small := F.closed.add_lt _ (slot_lt hp a i) _
    (F.closed.mul_lt _ F.pow.pos _ (slot_lt hp b i))
  rw [curve, z _ small]
  exact congrArg Subtype.val (F.algebra.add_zero ⟨_, slot_lt hp y i⟩)

theorem restriction_at_zero {f : V → V} {y q a : V} (hp : Exponential w p)
    (hP : Exponential (w * m) P) (hK : Exponential (w * n) K)
    (hy : y < P) (hf : f y < p) (e : F.Restriction f w m P K n y q a) :
    F.OutputOne w K n a ↔ f y = 1 := by
  obtain ⟨x, hx, point, value⟩ := e 0 F.pow.pos
  have eq := (F.curve_value hp hP F.pow.pos y (q % P) (q / P)).unique ⟨hx, point⟩
    ⟨hy, F.curve_zero hp m y _ _⟩
  subst x
  exact ⟨fun h => (F.evaluate_unique hp hK le_rfl F.pow.pos a).unique
    ⟨hf, value⟩ ⟨F.closed.size, h⟩, fun h => by rw [h] at value; exact value⟩

end WordField

end CurveFailure

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Analysis -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section CharacterCorrelation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K n a b X s : V} {d C : ℕ}

theorem WordField.character_correlation (F : WordField p)
    (hp : Exponential w p) (hK : Exponential (w * (n + 1)) K)
    (room : CountRoom X d) (short : p ≤ (log X) ^ d) (hn : n ≤ (log X) ^ d)
    (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ r ≤ n, CountOf (p - 1) (fun t => F.Common w K (n + 1) a b (1 + t)) r ∧
      ∃ u, DoubleSum (p - 1) p
        (fun t v => truthBit (F.SameChar w K (n + 1) a b (1 + t) v)) u ∧
        2 * u = (p - 1) * p + p * r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dP : Relativized.level.DefinablePred (fun t => F.Common w K (n + 1) a b t) := by definability
  obtain ⟨k, hk, count⟩ := F.polynomial_agreement hp hK room short hn ha hb ne
  obtain ⟨r, hr, tail⟩ := count_tail (P := fun t => F.Common w K (n + 1) a b t)
    room short F.closed.size.le count
  have outer := (sum_constant (p - 1) (p / 2)).add (Sums.scale tail (p / 2))
  refine ⟨r, hr.trans hk, tail, _, ⟨_, ?_, outer⟩, ?_⟩
  · intro t ht
    have lim : 1 + t < p := by
      rw [add_comm]
      exact lt_of_lt_of_eq (add_lt_add_left ht 1) (sub_add_self_of_le F.closed.size.le)
    exact F.character_row hp hK room short lim a b
  · rw [mul_add, mul_left_comm, ← mul_assoc 2 (p / 2) r, F.pow.two_mul_div_two F.closed.size.ne']

theorem DecoderScale.correlation (S : DecoderScale X C d s w p K) (F : WordField p)
    (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ u, DoubleSum (p - 1) p
        (fun t v => truthBit (F.SameChar w K (curveDegree s + 1) a b (1 + t) v)) u ∧
        2 * u ≤ (p - 1) * p + p * curveDegree s := by
  obtain ⟨r, hr, _, u, su, eq⟩ :=
    F.character_correlation S.alphabet S.power S.room S.field_short S.degree_short ha hb ne
  exact ⟨u, su, eq.trans_le (add_le_add_right (Arithmetic.mul_le_mul_left hr) _)⟩

end CharacterCorrelation

section CurveRecovery

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j b : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

def Interpolates (loc f : V → V) (Y : V → V → Prop) (w m P K n b : V) : Prop :=
  (∀ x < P, f x < p) ∧ (∀ i < (b + 1) * b, loc i < P) ∧
  (∀ i ≤ b, ∀ l < b, ∀ y, Y y i → (f (loc (i * b + l)) = 1 ↔ digit l y = 1)) ∧
  ∀ i < (b + 1) * b, ∀ q < P * P, ∃ a < K, F.Restriction f w m P K n (loc i) q a

def FailureRate (loc f : V → V) (G H : V → V → Prop) (X w m P K n D b j : V) : Prop :=
  ∀ i < (b + 1) * b, ∃ v, CountOf (P * P) (F.Failure f G H w m P K n D j (loc i)) v ∧
    (log X) ^ 12 * v ≤ P * P

lemma locate_test (T : V → V → V → V → Prop) (loc : V → V)
    [Relativized.level.DefinableRel₄ T] [Bounded₁ loc] [Relativized.level.DefinableFunction₁ loc] :
    Relativized.level.DefinableRel₄ (fun j h i a => T j h (loc i) a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

lemma locate_failure (T : V → V → V → Prop) (loc : V → V) (j : V)
    [Relativized.level.DefinableRel₃ T] [Bounded₁ loc] [Relativized.level.DefinableFunction₁ loc] :
    Relativized.level.DefinableRel (fun i z => T j (loc i) z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

theorem curve_recovery {loc f : V → V} {Y G H : V → V → Prop}
    [Bounded₁ loc] [Relativized.level.DefinableFunction₁ loc] [Bounded₁ f]
        [Relativized.level.DefinableFunction₁ f]
    [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H] (hp : Exponential w p)
    (hP : Exponential (w * m) P) (hK : Exponential (w * n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X) ^ d)
    (sample : P * P ≤ (log X) ^ d) (key : P * P * p ≤ X) (small : K ≤ X)
    (interp : F.Interpolates loc f Y w m P K n b)
    (rate : F.FailureRate loc f G H X w m P K n D b j) :
    Pointwise (fun l h i a => F.Candidate G H w m P K n D l h (loc i) a)
      (F.OutputOne w K n) Y X b j d := by
  obtain ⟨rangeF, rangeL, bits, restrict⟩ := interp
  have pos := mul_pos hP.range_pos hP.range_pos
  have := F.failure_formula room short f G H w m P K n D
  refine ⟨P * P, pos, sample, fun z => z + P * P * f (z % P),
    fun i z => F.Failure f G H w m P K n D j (loc i) z, ?_,
    locate_failure _ loc j, rate, ?_⟩
  · intro z hz
    exact (pack_lt hz (rangeF _ (mod_lt z hP.range_pos))).trans_le key
  · intro z hz i hi l hl good
    have li : i * b + l < (b + 1) * b := by
      rw [add_mul, one_mul]
      exact add_lt_add_of_le_of_lt (Arithmetic.mul_le_mul_right hi) hl
    let y := loc (i * b + l)
    obtain ⟨q, ⟨hq, anchor⟩, _⟩ :=
      (F.anchor_permutation hp hP F.closed.size one_ne_zero y).backward z hz
    obtain ⟨a, ha, e⟩ := restrict _ li q hq
    have ok := not_or.mp (fun h => good ⟨q, hq, anchor, a, ha, e, h⟩)
    obtain ⟨x, hx, point, value⟩ := e 1 F.closed.size
    have same := (F.curve_value hp hP F.closed.size y (q % P) (q / P)).unique ⟨hx, point⟩
      ⟨mod_lt z hP.range_pos, anchor.1⟩
    rw [same] at value
    have iff := F.candidate_correct (G := G) (H := H) (j := j) (D := D)
      hp hP hq hz anchor (rangeF _ (mod_lt z hP.range_pos))
      ha value (of_not_not ok.1) ok.2
    exact ⟨a, ha.trans_le small, (iff a).mpr rfl, fun u _ => (iff u).mp,
      fun v hv => (F.restriction_at_zero hp hP hK (rangeL _ li) (rangeF _ (rangeL _ li)) e).trans
        (bits i hi l hl v hv)⟩

end WordField

end CurveRecovery

section LocalAnalysis

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p X s w K : V} {C d : ℕ}

namespace WordField

variable (F : WordField p)

def Encoded (f : V → V) (P u : V) : Prop := F.charBit (f (u % P)) (u / P) = 1

instance encoded_defined (f : V → V) [Bounded₁ f] [Relativized.level.DefinableFunction₁ f] (P : V) :
    Relativized.level.DefinablePred (F.Encoded f P) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Encoded
  definability

def Interpolation (X : V) (C : ℕ) (s w K : V) (loc : V → V) : Prop :=
  ∀ B, Exponential (messageLength X C) B →
    ∀ Y : V → V → Prop, Relativized.level.DefinableRel Y → WordTable Y B (messageLength X C) →
      ∃ f : V → V, Bounded₁ f ∧ Relativized.level.DefinableFunction₁ f ∧
        F.Interpolates loc f Y w 32 (p ^ 32) K (curveDegree s + 1) (messageLength X C)

def RateBound (X : V) (C d : ℕ) (s w K : V) (loc : V → V) : Prop :=
  ∀ (f : V → V) (Y : V → V → Prop), Bounded₁ f → Relativized.level.DefinableFunction₁ f →
    F.Interpolates loc f Y w 32 (p ^ 32) K (curveDegree s + 1) (messageLength X C) →
    ∀ (G H : V → V → Prop), Relativized.level.DefinableRel G →
        Relativized.level.DefinableRel H → ∀ j,
      Advantage (F.Encoded f (p ^ 32)) (G j) (H j) (p ^ 33) ((log X) ^ d) 1 →
      F.FailureRate loc f G H X w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d)
        (messageLength X C) j

end WordField

lemma DecoderScale.test_short (S : DecoderScale X C d s w p K) :
    testSize p ≤ (log X) ^ (decoderCount d) := by
  have e : p * p ≤ p ^ 65 := by
    rw [← sq]
    exact pow_le_pow_right₀ (pos_iff_one_le.mp S.alphabet.range_pos) (by decide)
  exact (Arithmetic.mul_le_mul_left (sub_le_self p 1)).trans (e.trans S.short)

theorem DecoderScale.point_code (S : DecoderScale X C d s w p K) (F : WordField p)
    (loc : V → V) [Bounded₁ loc] [Relativized.level.DefinableFunction₁ loc]
    (grid : F.Interpolation X C s w K loc) (error : F.RateBound X C d s w K loc)
    (L q : ℕ) (width : decoderWidth d ≤ L) : HasPointCode X C L d q := by
  obtain ⟨low, high, power⟩ := S.input_width
  have upper := high.trans (Arithmetic.mul_le_mul_right (Nat.cast_le.mpr width))
  have hP : Exponential (w * 32) (p ^ 32) := by
    simpa only [Nat.cast_ofNat] using power_scale S.alphabet 32
  have sample : p ^ 32 * p ^ 32 ≤ (log X) ^ (decoderCount d) := by
    rw [← pow_add]
    exact S.sample_short.2
  have key : p ^ 32 * p ^ 32 * p ≤ X := by
    rw [← pow_add, ← pow_succ]
    exact S.key_small.le
  refine ⟨_, _, low, upper, power, ?_⟩
  intro G H dG dH
  let T := F.Candidate G H w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d)
  have dT : Relativized.level.DefinableRel₄ T := F.candidate_formula S.room
      S.test_short G H _ _ _ _ _ _
  refine ⟨decoderCount d, fun j h i a => T j h (loc i) a, F.OutputOne w K (curveDegree s + 1),
    Nat.le_add_right _ _, S.room, WordField.locate_test T loc, inferInstance, ?_⟩
  intro B hB Y dY table
  obtain ⟨f, bf, df, interp⟩ := grid B hB Y dY table
  refine ⟨F.Encoded f (p ^ 32), inferInstance, ?_⟩
  intro j _ adv
  exact F.curve_recovery S.alphabet hP S.power S.room S.test_short sample key S.small interp
    (error f Y bf df interp G H dG dH j adv)

end LocalAnalysis

section SectionSixCurves

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X n : V} {C d : ℕ}

def CurveInputs (X : V) (C d : ℕ) : Prop :=
  ∀ s w p K, DecoderScale X C d s w p K → ∀ F : WordField p,
    ∃ loc : V → V, Bounded₁ loc ∧ Relativized.level.DefinableFunction₁ loc ∧
      F.Interpolation X C s w K loc ∧ F.RateBound X C d s w K loc

theorem CurveInputs.coding (h : CurveInputs X C d)
    (large : (decoderThreshold C d : V) ≤ log X)
    (L q : ℕ) (width : decoderWidth d ≤ L) : HasPointCode X C L d q := by
  obtain ⟨s, w, p, K, scale, ⟨F⟩⟩ := decoder_scale C d large
  obtain ⟨loc, bl, dl, grid, rate⟩ := h s w p K scale F
  exact scale.point_code F loc grid rate L q width

def curveThreshold (C d : ℕ) := sixThreshold C (decoderWidth (d + 10)) d +
  messageFactor C + decoderThreshold C (d + 10) + decoderThreshold C d

theorem section_six_from_curves (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V) * log X) (first : CurveInputs X C (d + 10)) (second : CurveInputs X C d) :
    ∃ N D, Exponential n N ∧ N ≤ X ^ C ∧ 0 < D ∧
      D ≤ (log X) ^ (d + 10 + 2 * firstScale (decoderWidth (d + 10))) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D
          ((log X) ^ d) r := by
  have total : (sixThreshold C (decoderWidth (d + 10)) d : V) +
      (messageFactor C : V) + (decoderThreshold C (d + 10) : V) + (decoderThreshold C d : V)
        ≤ log X := by simpa only [curveThreshold, Nat.cast_add] using large
  have left := le_trans le_self_add total
  have base := le_trans le_self_add left
  exact section_six_from_pointwise C (decoderWidth (d + 10)) d hc (le_trans le_self_add base)
    (le_trans le_add_self base) length
    (first.coding (le_trans le_add_self left) _ _ le_rfl)
    (second.coding (le_trans le_add_self total) _ _ (by unfold decoderWidth fieldExponent; omega))

end SectionSixCurves

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Restrictions -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section FieldRules

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p a b x y c : V}

namespace WordField

variable (F : WordField p)
include F

lemma add_zero (ha : a < p) : fieldAdd p a 0 = a := F.laws.1 _ ha
lemma zero_add (ha : a < p) : fieldAdd p 0 a = a :=
  (F.laws.2.2.1 _ F.pow.pos _ ha).trans (F.add_zero ha)
lemma add_self (ha : a < p) : fieldAdd p a a = 0 := F.laws.2.1 _ ha
lemma mul_zero (ha : a < p) : F.mul a 0 = 0 :=
  congrArg Subtype.val (F.algebra.mul_zero ⟨_, ha⟩)
lemma zero_mul (ha : a < p) : F.mul 0 a = 0 :=
  congrArg Subtype.val ((F.algebra.mul_comm F.closed.origin ⟨_, ha⟩).trans (F.algebra.mul_zero _))
lemma mul_one (ha : a < p) : F.mul a 1 = a :=
  congrArg Subtype.val (F.algebra.mul_one ⟨_, ha⟩)
lemma one_mul (ha : a < p) : F.mul 1 a = a :=
  congrArg Subtype.val ((F.algebra.mul_comm F.closed.unit ⟨_, ha⟩).trans (F.algebra.mul_one _))
lemma times_comm (ha : a < p) (hb : b < p) : F.mul a b = F.mul b a :=
  congrArg Subtype.val (F.algebra.mul_comm ⟨_, ha⟩ ⟨_, hb⟩)
lemma distribute (hc : c < p) (ha : a < p) (hb : b < p) :
    F.mul c (fieldAdd p a b) = fieldAdd p (F.mul c a) (F.mul c b) :=
  congrArg Subtype.val (F.algebra.mul_add ⟨_, hc⟩ ⟨_, ha⟩ ⟨_, hb⟩)
lemma associate (hc : c < p) (ha : a < p) (hb : b < p) :
    F.mul (F.mul c a) b = F.mul c (F.mul a b) :=
  congrArg Subtype.val (F.algebra.mul_assoc ⟨_, hc⟩ ⟨_, ha⟩ ⟨_, hb⟩)
lemma add_swap (ha : a < p) (hb : b < p) (hx : x < p) (hy : y < p) :
    fieldAdd p (fieldAdd p a b) (fieldAdd p x y) =
      fieldAdd p (fieldAdd p a x) (fieldAdd p b y) := by
  let A := F.closed.plus
  have am : Std.Associative A := ⟨F.algebra.add_assoc⟩
  have cm : Std.Commutative A := ⟨F.algebra.add_comm⟩
  exact congrArg Subtype.val (show A (A ⟨a, ha⟩ ⟨b, hb⟩) (A ⟨x, hx⟩ ⟨y, hy⟩) =
    A (A ⟨a, ha⟩ ⟨x, hx⟩) (A ⟨b, hb⟩ ⟨y, hy⟩) from by ac_rfl)

end WordField

end FieldRules

section HornerLinear

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h n a b c x y z u v t i d : V}

structure PolySpace (p w K h : V) : Prop where
  hp : Exponential w p
  hk : Exponential (w * (h + 1)) K

namespace PolySpace

variable (R : PolySpace p w K h) (F : WordField p)
include R

lemma eval_add (ht : t < p) (ha : F.Evaluates w K (h + 1) a t x)
    (hb : F.Evaluates w K (h + 1) b t y)
    (sum : ∀ i < h + 1, slot w p c i = fieldAdd p (slot w p a i) (slot w p b i)) :
    F.Evaluates w K (h + 1) c t (fieldAdd p x y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u, _, hu, rfl⟩ := ha
  obtain ⟨v, _, hv, rfl⟩ := hb
  obtain ⟨z, lz, hz⟩ := F.horner_exists R.hp R.hk le_rfl ht c
  refine ⟨z, lz, hz, ?_⟩
  suffices ∀ i ≤ h + 1, slot w p z i = fieldAdd p (slot w p u i) (slot w p v i) from
    this _ le_rfl
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero =>
    intro _
    rw [hu.1, hv.1, hz.1, F.add_zero F.pow.pos]
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    rw [hu.2 i lt, hv.2 i lt, hz.2 i lt, sum i lt, ih lt.le,
      F.distribute ht (slot_lt R.hp _ _) (slot_lt R.hp _ _)]
    exact F.add_swap (slot_lt R.hp a i) (slot_lt R.hp b i)
      (F.closed.mul_lt _ ht _ (slot_lt R.hp u i)) (F.closed.mul_lt _ ht _ (slot_lt R.hp v i))

lemma eval_scale (ht : t < p) (hc : c < p) (ha : F.Evaluates w K (h + 1) a t x)
    (scale : ∀ i < h + 1, slot w p b i = F.mul c (slot w p a i)) :
    F.Evaluates w K (h + 1) b t (F.mul c x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u, _, hu, rfl⟩ := ha
  obtain ⟨v, lv, hv⟩ := F.horner_exists R.hp R.hk le_rfl ht b
  refine ⟨v, lv, hv, ?_⟩
  suffices ∀ i ≤ h + 1, slot w p v i = F.mul c (slot w p u i) from this _ le_rfl
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero =>
    intro _
    rw [hu.1, hv.1, F.mul_zero hc]
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    have l := slot_lt R.hp u i
    rw [hu.2 i lt, hv.2 i lt, scale i lt, ih lt.le,
      F.distribute hc (slot_lt R.hp _ _) (F.closed.mul_lt _ ht _ l),
      ← F.associate ht hc l, ← F.associate hc ht l, F.times_comm ht hc]

end PolySpace

end HornerLinear

section HornerShift

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h n a b c x y z u v t i d : V}

namespace PolySpace

variable (R : PolySpace p w K h) (F : WordField p)
include R

lemma eval_constant (ht : t < p) (init : ∀ i < h, slot w p a i = 0)
    (last : slot w p a h = c) : F.Evaluates w K (h + 1) a t c := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨z, lz, hz⟩ := F.horner_exists R.hp R.hk le_rfl ht a
  have partialEq (i : V) : i ≤ h → slot w p z i = 0 := by
    induction i using Relativized.succ_induction
    · definability
    case zero => exact fun _ => hz.1
    case succ i ih =>
      intro hi
      have l := succ_le_iff_lt.mp hi
      rw [hz.2 i (lt_succ_iff_le.mpr l.le), init i l, ih l.le, F.mul_zero ht, F.add_zero F.pow.pos]
  refine ⟨z, lz, hz, ?_⟩
  rw [hz.2 h (lt_add_one _), partialEq h le_rfl, F.mul_zero ht,
    F.add_zero (slot_lt R.hp _ _), last]

lemma eval_shift (ht : t < p) (ha : F.Evaluates w K (h + 1) a t x)
    (first : slot w p a 0 = 0) (step : ∀ i < h, slot w p b i = slot w p a (i + 1))
    (last : slot w p b h = 0) : F.Evaluates w K (h + 1) b t (F.mul t x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u, _, hu, rfl⟩ := ha
  obtain ⟨v, lv, hv⟩ := F.horner_exists R.hp R.hk le_rfl ht b
  have partialEq (i : V) : i ≤ h → slot w p v i = slot w p u (i + 1) := by
    induction i using Relativized.succ_induction
    · definability
    case zero =>
      intro hi
      rw [hv.1, hu.2 0 (lt_succ_iff_le.mpr hi), first, hu.1, F.mul_zero ht, F.add_zero F.pow.pos]
    case succ i ih =>
      intro hi
      have l := succ_le_iff_lt.mp hi
      rw [hv.2 i (lt_succ_iff_le.mpr l.le), hu.2 _ (lt_succ_iff_le.mpr hi), step i l, ih l.le]
  refine ⟨v, lv, hv, ?_⟩
  rw [hv.2 h (lt_add_one _), partialEq h le_rfl, last,
    F.zero_add (F.closed.mul_lt _ ht _ (slot_lt R.hp _ _))]

end PolySpace

end HornerShift

section Represents

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h n a b c x y z u v t i d : V}

def PolyRep (F : WordField p) (w K h d : V) (f : V → V) : Prop :=
  ∃ a < K, (∀ i < h, i + d < h → slot w p a i = 0) ∧
    ∀ t < p, F.Evaluates w K (h + 1) a t (f t)

variable {F : WordField p} {f g : V → V}

namespace PolyRep

lemma congr (r : PolyRep F w K h d f) (eq : ∀ t < p, f t = g t) :
    PolyRep F w K h d g := by
  obtain ⟨a, la, deg, val⟩ := r
  exact ⟨a, la, deg, fun t ht => by rw [← eq t ht]; exact val t ht⟩

lemma weaken (r : PolyRep F w K h d f) (le : d ≤ n) : PolyRep F w K h n f := by
  obtain ⟨a, la, deg, val⟩ := r
  exact ⟨a, la, fun i hi l => deg i hi (lt_of_le_of_lt (add_le_add_right le _) l), val⟩

lemma constant (R : PolySpace p w K h) (F : WordField p) (d : V) (hc : c < p) :
    PolyRep F w K h d (fun _ => c) := by
  obtain ⟨a, la, last, keep⟩ := slot_replace R.hp R.hk (lt_add_one h) hc 0
  have init (i : V) (hi : i < h) : slot w p a i = 0 :=
    (keep i hi).trans (le_antisymm (slot_le _ _ _ _) (Arithmetic.zero_le _))
  exact ⟨a, la, fun i hi _ => init i hi, fun _ ht => R.eval_constant F ht init last⟩

theorem add (r : PolyRep F w K h d f) (s : PolyRep F w K h d g)
    (R : PolySpace p w K h) : PolyRep F w K h d (fun t => fieldAdd p (f t) (g t)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨a, _, da, va⟩ := r
  obtain ⟨b, _, db, vb⟩ := s
  let G := fun i z => z = fieldAdd p (slot w p a i) (slot w p b i)
  have dg : Relativized.level.DefinableRel G := by unfold G; definability
  obtain ⟨z, lz, e⟩ := slot_pack (F := G) R.hp R.hk (fun i _ =>
    ⟨_, F.closed.add_lt _ (slot_lt R.hp a i) _ (slot_lt R.hp b i), rfl⟩)
  refine ⟨z, lz, ?_, fun t ht => R.eval_add F ht (va t ht) (vb t ht) e⟩
  intro i hi l
  exact (e i (lt_succ_iff_le.mpr hi.le)).trans
    (by rw [da i hi l, db i hi l, F.add_zero F.pow.pos])

theorem scale (r : PolyRep F w K h d f) (R : PolySpace p w K h) (hc : c < p) :
    PolyRep F w K h d (fun t => F.mul c (f t)) := by
  obtain ⟨a, _, da, va⟩ := r
  obtain ⟨z, ⟨lz, e⟩, _⟩ := F.scale_forward R.hp R.hk hc a
  refine ⟨z, lz, ?_, fun t ht => R.eval_scale F ht hc (va t ht) (fun i hi => (e i hi).symm)⟩
  intro i hi l
  rw [← e i (lt_succ_iff_le.mpr hi.le), da i hi l, F.mul_zero hc]

theorem shift (r : PolyRep F w K h d f) (R : PolySpace p w K h) (lt : d < h) :
    PolyRep F w K h (d + 1) (fun t => F.mul t (f t)) := by
  obtain ⟨a, _, da, va⟩ := r
  obtain ⟨u, _, eq⟩ := quotient_pack R.hp R.hk (show h ≤ h + 1 from le_self_add) a
  obtain ⟨z, lz, last, keep⟩ := slot_replace R.hp R.hk (lt_add_one h) F.pow.pos u
  have top := da 0 (lt_of_le_of_lt (Arithmetic.zero_le _) lt) (by rwa [zero_add])
  have step (i : V) (hi : i < h) := (keep i hi).trans (eq i hi)
  refine ⟨z, lz, ?_, fun t ht => R.eval_shift F ht (va t ht) top step last⟩
  intro i hi l
  have b : i + 1 + d < h := by rwa [add_assoc, add_comm (1 : V) d]
  exact (step i hi).trans (da _ (lt_of_le_of_lt le_self_add b) b)

end PolyRep

end Represents

section CurveFactor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h n a b c x y z u v t i d : V}

variable {F : WordField p} {f : V → V}

lemma PolyRep.range (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (ht : t < p) : f t < p := by
  obtain ⟨_, _, _, val⟩ := r
  obtain ⟨q, _, _, e⟩ := val t ht
  exact e ▸ slot_lt R.hp q (h + 1)

lemma WordField.factor_step (F : WordField p) (ha : a < p) (ht : t < p)
    (hb : b < p) (hx : x < p) :
    fieldAdd p (F.mul a x) (F.mul t (F.mul b x)) = F.mul (fieldAdd p a (F.mul t b)) x := by
  have e := congrArg Subtype.val
    (F.algebra.add_mul ⟨a, ha⟩ (F.closed.times ⟨t, ht⟩ ⟨b, hb⟩) ⟨x, hx⟩)
  rw [← F.associate ht hb hx]
  exact e.symm

theorem PolyRep.curve (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (hd : d + 2 ≤ h) (hy : y < p) (ha : a < p) (hb : b < p) :
    PolyRep F w K h (d + 2) (fun t => F.mul (F.curve y t a b) (f t)) := by
  have lim : d + 1 + 1 ≤ h := by rwa [add_assoc, one_add_one_eq_two]
  have lt := succ_le_iff_lt.mp lim
  have le : d ≤ d + 1 := le_self_add
  have inner := ((r.scale R ha).weaken le).add
    ((r.scale R hb).shift R (lt_of_le_of_lt le lt)) R
  have outer := ((r.scale R hy).weaken (show d ≤ d + 1 + 1 from le.trans le_self_add)).add
    (inner.shift R lt) R
  rw [← one_add_one_eq_two, ← add_assoc]
  apply outer.congr
  intro t ht
  have hx := r.range R ht
  rw [F.factor_step ha ht hb hx, F.factor_step hy ht
    (F.closed.add_lt _ ha _ (F.closed.mul_lt _ ht _ hb)) hx]
  rfl

theorem PolyRep.factor (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (hd : d + 2 ≤ h) (hy : y < p) (ha : a < p) (hb : b < p) (hc : c < p) :
    PolyRep F w K h (d + 2) (fun t => F.mul (fieldAdd p (F.curve y t a b) c) (f t)) := by
  apply ((r.curve R hd hy ha hb).add ((r.scale R hc).weaken le_self_add) R).congr
  intro t ht
  exact congrArg Subtype.val (F.algebra.add_mul ⟨_, F.curve_lt hy ht ha hb⟩
    ⟨c, hc⟩ ⟨_, r.range R ht⟩).symm

end CurveFactor

section UniformBlock

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h n a b c x y z u v t i d : V}

theorem choose_table {D : V → V → V → Prop} [Relativized.level.DefinableRel₃ D]
    (ex : ∀ t i, ∃! y, y < p ∧ D t i y) :
    ∃ U : V → V → V, Bounded₂ U ∧ Relativized.level.DefinableFunction₂ U ∧
      ∀ t i, U t i < p ∧ D t i (U t i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let U := fun t i => Classical.choose! (ex t i)
  have spec (t i : V) : U t i < p ∧ D t i (U t i) := Classical.choose!_spec (ex t i)
  have g : Relativized.level.DefinableRel₃ (fun y t i => y < p ∧ D t i y) := by definability
  exact ⟨U, ⟨&p, fun v => by simpa using (spec (v 0) (v 1)).1.le⟩,
    g.of_iff (fun _ => Classical.choose!_eq_iff_right _), spec⟩

structure BlockValues (p n : V) (init : V → V) (step : V → V → V → V)
    (U : V → V → V) : Prop where
  bound : Bounded₂ U
  formula : Relativized.level.DefinableFunction₂ U
  small : ∀ t i, U t i < p
  start : ∀ t, U t 0 = init t
  next : ∀ t, ∀ i < n, U t (i + 1) = step t i (U t i)

theorem uniform_block (hp : Exponential w p) (hK : Exponential (w * n) K)
    (init : V → V) (step : V → V → V → V)
    [Bounded₁ init] [Relativized.level.DefinableFunction₁ init]
    [Bounded₃ step] [Relativized.level.DefinableFunction₃ step]
    (start : ∀ t, init t < p) (closed : ∀ t, ∀ i < n, ∀ x < p, step t i x < p) :
    ∃ U, BlockValues p n init step U := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun t i x y => (i < n ∧ y = step t i x) ∨ (¬i < n ∧ y = 0)
  have dr (t : V) : Relativized.level.DefinableRel₃ (R t) := by unfold R; definability
  have tr (t : V) : Transition (R t) p := by
    intro i x hx
    by_cases h : i < n
    · exact ⟨_, ⟨closed t i h x hx, Or.inl ⟨h, rfl⟩⟩, fun _ e =>
        (e.2.resolve_right (fun k => k.1 h)).2⟩
    · exact ⟨0, ⟨hp.range_pos, Or.inr ⟨h, rfl⟩⟩, fun _ e => (e.2.resolve_left (fun k => h k.1)).2⟩
  let I := fun t i y => Block (R t) w p K 0 i (init t) y
  have di : Relativized.level.DefinableRel₃ I := by unfold I Block BlockRun R; definability
  have it (t : V) := one_block (tr t) hp hK
  let D := fun t i y => (i ≤ n ∧ I t i y) ∨ (¬ i ≤ n ∧ y = 0)
  have dd : Relativized.level.DefinableRel₃ D := by unfold D; definability
  have ex (t i : V) : ∃! y, y < p ∧ D t i y := by
    by_cases hi : i ≤ n
    · simpa only [D, hi, true_and, not_true_eq_false, false_and, or_false] using
        (show ∃! y, y < p ∧ I t i y from (it t).total 0 i hi _ (start t))
    · exact ⟨0, ⟨hp.range_pos, Or.inr ⟨hi, rfl⟩⟩, fun _ e => (e.2.resolve_left (fun k => hi k.1)).2⟩
  obtain ⟨U, bu, du, spec⟩ := choose_table ex
  have ok (t i : V) (hi : i ≤ n) : I t i (U t i) := ((spec t i).2.resolve_right (fun k => k.1 hi)).2
  refine ⟨U, bu, du, fun t i => (spec t i).1, ?_, ?_⟩
  · intro t
    exact ((it t).total 0 0 (Arithmetic.zero_le _) _ (start t)).unique
      ⟨(spec t 0).1, ok _ _ (Arithmetic.zero_le _)⟩ ⟨start t, (it t).zero 0 _ (start t)⟩
  · intro t i hi
    have le := succ_le_iff_lt.mpr hi
    have hu := (spec t i).1
    have e : R t (0 + i) (U t i) (step t i (U t i)) := by rw [zero_add]; exact Or.inl ⟨hi, rfl⟩
    exact ((it t).total 0 _ le _ (start t)).unique ⟨(spec t _).1, ok _ _ le⟩
      ⟨closed _ _ hi _ hu, (it t).step 0 _ hi _ (start t) _ hu _ (closed _ _ hi _ hu)
          (ok t i hi.le) e⟩

end UniformBlock

section OmittedIndex

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

open Classical in
noncomputable def omitDigit (s j i : V) := if i = j then s - 1 else i

theorem omit_defined (s : V) : Graph₂ (omitDigit s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have g : Relativized.level.DefinableRel₃ (fun y j i => (i = j ∧ y = s - 1) ∨ (i≠j ∧ y = i)) := by
      definability
  have b : Graph₂ (fun (_ i : V) => s + i) := by definability
  obtain ⟨B, hB⟩ := b.1
  refine ⟨⟨B, fun v => le_trans ?_ (hB v)⟩, g.of_iff ?_⟩
  · change omitDigit s (v 0) (v 1) ≤ s + v 1
    unfold omitDigit
    split
    · exact (sub_le_self _ _).trans le_self_add
    · exact le_add_self
  · intro v
    by_cases h : v 2 = v 1 <;> simp [h, omitDigit]

instance omit_bounded (s : V) : Bounded₂ (omitDigit s) := (omit_defined s).1
instance omit_formula (s : V) : Relativized.level.DefinableFunction₂ (omitDigit s) :=
    (omit_defined s).2

variable {s i j l : V}

lemma pred_below (h : 0 < s) : s - 1 < s :=
  succ_le_iff_lt.mp (sub_add_self_of_le (pos_iff_one_le.mp h)).le

lemma omitted_lt (h : 0 < s) (hi : i < s - 1) (j : V) :
    omitDigit s j i < s ∧ omitDigit s j i ≠ j := by
  by_cases e : i = j
  · subst j
    rw [omitDigit, ite_eq_left rfl]
    exact ⟨pred_below h, hi.ne'⟩
  · rw [omitDigit, ite_eq_right e]
    exact ⟨hi.trans (pred_below h), e⟩

lemma omitted_hits (hj : j < s) (hl : l < s) (ne : l ≠ j) :
    ∃ i < s - 1, omitDigit s j i = l := by
  have pos := pos_iff_one_le.mp (lt_of_le_of_lt (Arithmetic.zero_le _) hj)
  have last (x : V) (lt : x < s) : x ≤ s - 1 :=
    (add_le_add_iff_right (1 : V)).mp (by rw [sub_add_self_of_le pos]; exact succ_le_iff_lt.mpr lt)
  rcases (last l hl).eq_or_lt with e | lt
  · exact ⟨j, lt_of_le_of_ne (last j hj) (by rwa [← e, ne_comm]), by simp [omitDigit, e]⟩
  · exact ⟨l, lt, by simp [omitDigit, ne]⟩

end OmittedIndex

section LagrangeFactor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

noncomputable def lagStep (F : WordField p) (j l x u : V) :=
  F.mul (F.inv (fieldAdd p j l)) (F.mul (fieldAdd p x l) u)

lemma lag_lt (F : WordField p) (j : V) (hl : l < p) (hx : x < p) (hu : u < p) :
    lagStep F j l x u < p :=
  F.closed.mul_lt _ (F.inv_lt _) _ (F.closed.mul_lt _ (F.closed.add_lt _ hx _ hl) _ hu)

lemma lag_keep (F : WordField p) (hj : j < p) (hl : l < p) (ne : l ≠ j) (hu : u < p) :
    lagStep F j l j u = u := by
  have pos : fieldAdd p j l ≠ 0 := fun e => F.algebra.add_ne_zero (a := ⟨j, hj⟩) (b := ⟨l, hl⟩)
    (fun z => ne (congrArg Subtype.val z.symm)) (Subtype.ext e)
  have lt := F.closed.add_lt _ hj _ hl
  rw [lagStep, ← F.associate (F.inv_lt _) lt hu, F.times_comm (F.inv_lt _) lt,
    F.mul_inv lt pos, F.one_mul hu]

lemma lag_hit (F : WordField p) (j : V) (hl : l < p) (hu : u < p) :
    lagStep F j l l u = 0 := by
  rw [lagStep, F.add_self hl, F.zero_mul hu, F.mul_zero (F.inv_lt _)]

lemma lag_zero (F : WordField p) (j : V) (hl : l < p) (hx : x < p) :
    lagStep F j l x 0 = 0 := by
  rw [lagStep, F.mul_zero (F.closed.add_lt _ hx _ hl), F.mul_zero (F.inv_lt _)]

lemma PolyRep.lagrange {f : V → V} (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (hd : d + 2 ≤ h) (hy : y < p) (ha : a < p) (hb : b < p) (hl : l < p) (j : V) :
    PolyRep F w K h (d + 2) (fun t => lagStep F j l (F.curve y t a b) (f t)) :=
  (r.factor R hd hy ha hb hl).scale R (F.inv_lt _)

structure GridRoom (p w K h s : V) : Prop extends PolySpace p w K h where
  positive : 0 < s
  below : s < p
  width : s ≤ h + 1

lemma GridRoom.block (R : GridRoom p w K h s) (hi : i ≤ s) :
    ∃ B, Exponential (w * i) B := by
  obtain ⟨B, _, e⟩ := place_exists R.hk (hi.trans R.width)
  exact ⟨B, e⟩

end LagrangeFactor

section LagrangeRun

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}

structure LagrangeRun (F : WordField p) (w s k : V) (g U : V → V → V) : Prop where
  bound : Bounded₂ U
  formula : Relativized.level.DefinableFunction₂ U
  small : ∀ t i, U t i < p
  start : ∀ r x, U ⟪r, x⟫ 0 = g r x
  next : ∀ r x, ∀ i < s - 1, U ⟪r, x⟫ (i + 1) =
    lagStep F (r % s) (omitDigit s (r % s) i) (slot w p x k) (U ⟪r, x⟫ i)

theorem lagrange_run (R : GridRoom p w K h s) (F : WordField p)
    (k : V) [Bounded₂ g] [Relativized.level.DefinableFunction₂ g] (hg : ∀ r x, g r x < p) :
    ∃ U, LagrangeRun F w s k g U := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let init := fun t => g (π₁ t) (π₂ t)
  let step := fun t i u => lagStep F ((π₁ t) % s)
    (omitDigit s ((π₁ t) % s) i) (slot w p (π₂ t) k) u
  have di : Graph₁ init := by unfold init; definability
  have ds : Graph₃ step := by unfold step lagStep; definability
  have := di.1
  have := di.2
  have := ds.1
  have := ds.2
  obtain ⟨B, hB⟩ := R.block (sub_le_self s 1)
  have closed (t : V) (i : V) (hi : i < s - 1) (u : V) (hu : u < p) : step t i u < p :=
    lag_lt F _ ((omitted_lt R.positive hi _).1.trans R.below) (slot_lt R.hp _ _) hu
  obtain ⟨U, run⟩ := uniform_block R.hp hB init step (fun t => hg _ _) closed
  exact ⟨U, run.bound, run.formula, run.small, fun r x => by simpa [init] using run.start ⟪r, x⟫,
    fun r x i hi => by simpa [step] using run.next ⟪r, x⟫ i hi⟩

namespace LagrangeRun

variable (run : LagrangeRun F w s k g U) (R : GridRoom p w K h s)
include run R

theorem at_digit (hit : slot w p x k = r % s) :
    U ⟪r, x⟫ (s - 1) = g r x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  suffices ∀ i ≤ s - 1, U ⟪r, x⟫ i = U ⟪r, x⟫ 0 by rw [this _ le_rfl, run.start]
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero => exact fun _ => rfl
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    obtain ⟨ls, ne⟩ := omitted_lt R.positive lt (r % s)
    rw [run.next _ _ _ lt, hit, lag_keep F ((mod_lt r R.positive).trans R.below)
      (ls.trans R.below) ne (run.small _ _), ih lt.le]

theorem off_digit (hx : slot w p x k < s) (miss : slot w p x k ≠ r % s) :
    U ⟪r, x⟫ (s - 1) = 0 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  obtain ⟨j, hj, eq⟩ := omitted_hits (mod_lt r R.positive) hx miss
  suffices ∀ i ≤ s - 1, j < i → U ⟪r, x⟫ i = 0 from this _ le_rfl hj
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero => exact fun _ lt => (lt.not_ge (Arithmetic.zero_le j)).elim
  case succ i ih =>
    intro hi ji
    have lt := succ_le_iff_lt.mp hi
    rw [run.next _ _ _ lt]
    rcases (lt_succ_iff_le.mp ji).eq_or_lt with e | e
    · subst i
      rw [eq, lag_hit F _ (hx.trans R.below) (run.small _ _)]
    · rw [ih lt.le e]
      exact lag_zero F _ ((omitted_lt R.positive lt _).1.trans R.below) (slot_lt R.hp _ _)

end LagrangeRun

end LagrangeRun

section LagrangeDegree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}

variable {path : V → V} [Bounded₁ path] [Relativized.level.DefinableFunction₁ path]

theorem LagrangeRun.degree (run : LagrangeRun F w s k g U)
    (R : GridRoom p w K h s) (cap : d + 2 * (s - 1) ≤ h)
    (hy : y < p) (ha : a < p) (hb : b < p)
    (curve : ∀ t < p, slot w p (path t) k = F.curve y t a b)
    (base : PolyRep F w K h d (fun t => g r (path t))) :
    PolyRep F w K h (d + 2 * (s - 1)) (fun t => U ⟪r, path t⟫ (s - 1)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  suffices ∀ i ≤ s - 1, PolyRep F w K h (d + 2 * i) (fun t => U ⟪r, path t⟫ i) from this _ le_rfl
  intro i
  induction i using Relativized.succ_induction
  · unfold PolyRep
    definability
  case zero =>
    intro _
    rw [mul_zero, add_zero]
    exact base.congr (fun t _ => (run.start r (path t)).symm)
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    have hl := (omitted_lt R.positive lt (r % s)).1.trans R.below
    have lim := (add_le_add_right (Arithmetic.mul_le_mul_left hi) d).trans cap
    rw [mul_add, mul_one, ← add_assoc] at lim ⊢
    apply ((ih lt.le).lagrange R.toPolySpace lim hy ha hb hl (r % s)).congr
    intro t ht
    rw [run.next _ _ _ lt, curve t ht]

end LagrangeDegree

section LagrangeSum

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}

structure LagrangeSum (F : WordField p) (s : V) (U S : V → V → V) : Prop where
  bound : Bounded₂ S
  formula : Relativized.level.DefinableFunction₂ S
  small : ∀ t i, S t i < p
  start : ∀ j x, S ⟪j, x⟫ 0 = 0
  next : ∀ j x, ∀ i < s, S ⟪j, x⟫ (i + 1) =
    fieldAdd p (S ⟪j, x⟫ i) (U ⟪j * s + i, x⟫ (s - 1))

theorem lagrange_sum (R : GridRoom p w K h s) (run : LagrangeRun F w s k g U) :
    ∃ S, LagrangeSum F s U S := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  let init := fun _ : V => (0 : V)
  let step := fun t i u => fieldAdd p u (U ⟪π₁ t * s + i, π₂ t⟫ (s - 1))
  have di : Graph₁ init := by unfold init; definability
  have ds : Graph₃ step := by unfold step; definability
  have := di.1
  have := di.2
  have := ds.1
  have := ds.2
  obtain ⟨B, hB⟩ := R.block le_rfl
  have closed (t : V) (i : V) (_ : i < s) (u : V) (hu : u < p) : step t i u < p :=
    F.closed.add_lt _ hu _ (run.small _ _)
  obtain ⟨S, sum⟩ := uniform_block R.hp hB init step (fun _ => F.pow.pos) closed
  exact ⟨S, sum.bound, sum.formula, sum.small, fun j x => sum.start ⟪j, x⟫,
    fun j x i hi => by simpa [step] using sum.next ⟪j, x⟫ i hi⟩

namespace LagrangeSum

variable (sum : LagrangeSum F s U S) (R : GridRoom p w K h s)
include sum R

theorem degree {path : V → V} [Bounded₁ path] [Relativized.level.DefinableFunction₁ path]
    (terms : ∀ i < s, PolyRep F w K h d (fun t => U ⟪j * s + i, path t⟫ (s - 1))) :
    PolyRep F w K h d (fun t => S ⟪j, path t⟫ s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := sum.bound
  have := sum.formula
  suffices ∀ i ≤ s, PolyRep F w K h d (fun t => S ⟪j, path t⟫ i) from this _ le_rfl
  intro i
  induction i using Relativized.succ_induction
  · unfold PolyRep
    definability
  case zero =>
    intro _
    exact (PolyRep.constant R.toPolySpace F d F.pow.pos).congr
      (fun t _ => (sum.start _ _).symm)
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    exact ((ih lt.le).add (terms i lt) R.toPolySpace).congr (fun t _ => (sum.next _ _ _ lt).symm)

theorem at_grid (run : LagrangeRun F w s k g U) (hx : slot w p x k < s) (j : V) :
    S ⟪j, x⟫ s = g (j * s + slot w p x k) x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := sum.bound
  have := sum.formula
  let l := slot w p x k
  let v := g (j * s + l) x
  have inv (i : V) : i ≤ s →
      (i ≤ l → S ⟪j, x⟫ i = 0) ∧ (l < i → S ⟪j, x⟫ i = v) := by
    induction i using Relativized.succ_induction
    · definability
    case zero => exact fun _ => ⟨fun _ => sum.start _ _, fun h =>
        (h.not_ge (Arithmetic.zero_le _)).elim⟩
    case succ i ih =>
      intro hi
      have lt := succ_le_iff_lt.mp hi
      have eq : (j * s + i) % s = i := mod_mul_add_of_lt _ _ lt
      rw [sum.next _ _ _ lt]
      by_cases e : l = i
      · subst i
        rw [run.at_digit R (show slot w p x k = (j * s + l) % s from eq.symm), (ih lt.le).1 le_rfl,
          F.zero_add (show g (j * s + l) x < p by rw [← run.start]; exact run.small _ _)]
        exact ⟨fun h => ((lt_add_one _).not_ge h).elim, fun _ => rfl⟩
      · rw [run.off_digit R hx (by rwa [eq]), F.add_zero (sum.small _ _)]
        exact ⟨fun h => (ih lt.le).1 (le_trans le_self_add h),
          fun h => (ih lt.le).2 (lt_of_le_of_ne (lt_succ_iff_le.mp h) e)⟩
  exact (inv s le_rfl).2 hx

end LagrangeSum

end LagrangeSum

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Interpolation -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section GridLocation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

noncomputable def gridLocation (s p : V) : ℕ → V → V
  | 0, _ => 0
  | k + 1, i => gridLocation s p k (i % s ^ k) + p ^ k * (i / s ^ k)

def MatchesGrid (w p s : V) : ℕ → V → V → Prop
  | 0, _, _ => True
  | k + 1, i, x => MatchesGrid w p s k (i % s ^ k) x ∧ slot w p x (k : V) = i / s ^ k

theorem grid_location_defined (s p : V) (k : ℕ) :
    Graph₁ (gridLocation s p k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  induction k with
  | zero =>
    change Graph₁ (fun _ : V => (0 : V))
    definability
  | succ k ih =>
    have := ih.1
    have := ih.2
    let B := s ^ k
    let D := p ^ k
    change Graph₁ (fun i => gridLocation s p k (i % B) + D * (i / B))
    definability

instance grid_location_bounded (s p : V) (k : ℕ) : Bounded₁ (gridLocation s p k) :=
  (grid_location_defined s p k).1
instance grid_location_formula (s p : V) (k : ℕ) :
    Relativized.level.DefinableFunction₁ (gridLocation s p k) := (grid_location_defined s p k).2

lemma grid_stable {k : ℕ} (matchx : MatchesGrid w p s k i x)
    (same : ∀ j < (k : V), slot w p y j = slot w p x j) :
    MatchesGrid w p s k i y := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih =>
    rw [MatchesGrid] at matchx ⊢
    rw [Nat.cast_succ] at same
    exact ⟨ih matchx.1 (fun j hj => same j (lt_succ_iff_le.mpr hj.le)),
      (same _ (lt_add_one _)).trans matchx.2⟩

lemma grid_digit_lt {k : ℕ} (hi : i < s ^ (k + 1)) : i / s ^ k < s :=
  div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])

theorem grid_location (hp : Exponential w p) (pos : 0 < s) (below : s < p)
    (k : ℕ) (hi : i < s ^ k) : gridLocation s p k i < p ^ k ∧
      MatchesGrid w p s k i (gridLocation s p k i) := by
  induction k generalizing i with
  | zero => exact ⟨by simp [gridLocation], trivial⟩
  | succ k ih =>
    obtain ⟨lt, e⟩ := ih (mod_lt i (pow_pos pos k))
    obtain ⟨bound, last, keep⟩ := slot_append hp (power_scale hp k) lt
        ((grid_digit_lt hi).trans below)
    rw [gridLocation, MatchesGrid, pow_succ]
    exact ⟨bound, grid_stable e keep, last⟩

end GridLocation

section TensorStep

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}

noncomputable def tensorDegree (s : V) (k : ℕ) := (k : V) * (2 * (s - 1))

structure Tensor (F : WordField p) (w K h s m : V) (msg : V → V) (k : ℕ)
    (g : V → V → V) : Prop where
  bound : Bounded₂ g
  formula : Relativized.level.DefinableFunction₂ g
  small : ∀ j x, g j x < p
  grid : ∀ j i x, i < s ^ k → MatchesGrid w p s k i x → g j x = msg (j * s ^ k + i)
  degree : ∀ (path : V → V), Bounded₁ path → Relativized.level.DefinableFunction₁ path →
    ∀ y a b, (∀ t < p, F.OnCurve w m y t a b (path t)) →
    ∀ j, PolyRep F w K h (tensorDegree s k) (fun t => g j (path t))

lemma tensor_degree_succ (s : V) (k : ℕ) :
    tensorDegree s (k + 1) = tensorDegree s k + 2 * (s - 1) := by
  rw [tensorDegree, tensorDegree, Nat.cast_succ, add_mul, one_mul]

lemma tensor_index (s i j : V) (k : ℕ) :
    (j * s + i / s ^ k) * s ^ k + i % s ^ k = j * s ^ (k + 1) + i := by
  rw [add_mul, mul_assoc, mul_comm (i / s ^ k), add_assoc, div_add_mod, pow_succ,
      mul_comm s (s ^ k)]

theorem tensor_step {msg : V → V} {k : ℕ} (R : GridRoom p w K h s)
    (T : Tensor F w K h s m msg k g) (km : (k : V) < m)
    (cap : tensorDegree s (k + 1) ≤ h) :
    ∃ G, Tensor F w K h s m msg (k + 1) G := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := T.bound
  have := T.formula
  obtain ⟨U, run⟩ := lagrange_run R F (k : V) T.small
  obtain ⟨S, sum⟩ := lagrange_sum R run
  have := sum.bound
  have := sum.formula
  let G := fun j x => S ⟪j, x⟫ s
  have dg : Graph₂ G := by unfold G; definability
  refine ⟨G, dg.1, dg.2, fun j x => sum.small _ _, ?_, ?_⟩
  · intro j i x hi e
    rw [MatchesGrid] at e
    have digit := grid_digit_lt hi
    have small : slot w p x (k : V) < s := e.2.trans_lt digit
    unfold G
    rw [sum.at_grid R run small j, e.2, T.grid _ _ _ (mod_lt _ (pow_pos R.positive k)) e.1,
      tensor_index]
  · intro path bp dp y a b curve j
    rw [tensor_degree_succ] at cap ⊢
    apply sum.degree (j := j) R
    intro i _
    exact run.degree R cap (slot_lt R.hp y _) (slot_lt R.hp a _) (slot_lt R.hp b _)
      (fun t ht => (curve t ht _ km).symm) (T.degree path bp dp y a b curve _)

end TensorStep

section TensorInterpolation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}

variable {msg : V → V}

theorem tensor_exists (R : GridRoom p w K h s) (F : WordField p)
    [Bounded₁ msg] [Relativized.level.DefinableFunction₁ msg] (small : ∀ i, msg i < p)
    (k : ℕ) (km : (k : V) ≤ m) (cap : tensorDegree s k ≤ h) :
    ∃ G, Tensor F w K h s m msg k G := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  induction k with
  | zero =>
    have dg : Graph₂ (fun i (_ : V) => msg i) := by definability
    refine ⟨_, dg.1, dg.2, fun j _ => small j, ?_, ?_⟩
    · intro j i _ hi _
      rw [pow_zero] at hi
      rw [pow_zero, mul_one]
      have z : i = 0 := le_antisymm (lt_succ_iff_le.mp (by simpa using hi)) (Arithmetic.zero_le i)
      rw [z, add_zero]
    · intro path _ _ _ _ _ _ j
      exact PolyRep.constant R.toPolySpace F _ (small j)
  | succ k ih =>
    rw [Nat.cast_succ] at km
    have lt := succ_le_iff_lt.mp km
    have le : tensorDegree s k ≤ h := le_trans le_self_add
      (show tensorDegree s k + 2 * (s - 1) ≤ h by rwa [← tensor_degree_succ])
    obtain ⟨_, T⟩ := ih lt.le le
    exact tensor_step R T lt cap

theorem curve_path (F : WordField p) (hp : Exponential w p) (hP : Exponential (w * m) P)
    (y a b : V) : ∃ path : V → V, Bounded₁ path ∧ Relativized.level.DefinableFunction₁ path ∧
      (∀ t, path t < P) ∧ ∀ t < p, F.OnCurve w m y t a b (path t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let D := fun t (_ : V) z => (t < p ∧ F.OnCurve w m y t a b z) ∨ (¬ t < p ∧ z = 0)
  have dd : Relativized.level.DefinableRel₃ D := by unfold D; definability
  have ex (t i : V) : ∃! z, z < P ∧ D t i z := by
    by_cases h : t < p
    · simpa only [D, h, true_and, not_true_eq_false, false_and, or_false] using
        F.curve_value hp hP h y a b
    · exact ⟨0, ⟨hP.range_pos, Or.inr ⟨h, rfl⟩⟩,
        fun _ e => (e.2.resolve_left (fun k => h k.1)).2⟩
  obtain ⟨U, bu, du, spec⟩ := choose_table ex
  have d : Graph₁ (fun t => U t 0) := by definability
  exact ⟨_, d.1, d.2, fun t => (spec t 0).1, fun t ht =>
    ((spec t 0).2.resolve_right (fun k => k.1 ht)).2⟩

theorem Tensor.restriction {k : ℕ} (T : Tensor F w K h s m msg k g)
    (hp : Exponential w p) (hP : Exponential (w * m) P) (y q : V) :
    ∃ a < K, F.Restriction (g 0) w m P K (h + 1) y q a := by
  obtain ⟨path, bp, dp, range, curve⟩ := curve_path F hp hP y (q % P) (q / P)
  obtain ⟨a, la, _, val⟩ := T.degree path bp dp y (q % P) (q / P) curve 0
  exact ⟨a, la, fun t ht => ⟨_, range t, curve t ht, val t ht⟩⟩

end TensorInterpolation

section GridMessage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p b B : V} {Y : V → V → Prop}

def MsgAt (Y : V → V → Prop) (b B i : V) : Prop :=
  i / b ≤ b ∧ ∃ y < B, Y y (i / b) ∧ digit (i % b) y = 1

instance msg_at_defined (b B : V) [Relativized.level.DefinableRel Y] :
    Relativized.level.DefinablePred (MsgAt Y b B) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold MsgAt
  definability

theorem grid_message (F : WordField p) [Relativized.level.DefinableRel Y]
    (table : WordTable Y B b) :
    ∃ msg : V → V, Bounded₁ msg ∧ Relativized.level.DefinableFunction₁ msg ∧ (∀ i, msg i < p) ∧
      ∀ i ≤ b, ∀ l < b, ∀ y, Y y i → (msg (i * b + l) = 1 ↔ digit l y = 1) := by
  have d := bit_defined (MsgAt Y b B)
  refine ⟨fun i => (truthBit (MsgAt Y b B i) : V), d.1, d.2, ?_, ?_⟩
  · intro i
    by_cases h : MsgAt Y b B i
    · simpa [truthBit, h] using F.closed.size
    · simpa [truthBit, h] using F.pow.pos
  · intro i hi l hl y hy
    obtain ⟨z, hz, ez, un⟩ := table i hi
    have eq := un y hy
    subst z
    have ok : MsgAt Y b B (i * b + l) ↔ digit l y = 1 := by
      rw [MsgAt, div_mul_add _ _ hl, mod_mul_add_of_lt _ _ hl]
      exact ⟨fun ⟨_, v, _, hv, h⟩ => by rwa [un v hv] at h, fun h => ⟨hi, y, hz, hy, h⟩⟩
    by_cases h : digit l y = 1 <;> simp [truthBit, ok, h]

end GridMessage

section Interpolation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p X s w K : V} {C d : ℕ}

lemma DecoderScale.grid_room (S : DecoderScale X C d s w p K) :
    GridRoom p w K (curveDegree s) s := by
  refine ⟨⟨S.alphabet, S.power⟩, zero_lt_one.trans S.grid.1, S.grid_small, ?_⟩
  have large : (1 : V) ≤ 64 := by simp
  have le : s - 1 ≤ curveDegree s := le_mul_of_one_le_left (Arithmetic.zero_le _) large
  exact (sub_add_self_of_le S.grid.1.le).symm.le.trans (add_le_add_left le 1)

lemma tensor_degree_full (s : V) : tensorDegree s 32 = curveDegree s := by
  have e : (32 : V) * 2 = 64 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : V)) (by decide : 32 * 2 = 64)
  rw [tensorDegree, Nat.cast_ofNat, ← mul_assoc, e, curveDegree]

theorem DecoderScale.interpolation (S : DecoderScale X C d s w p K) (F : WordField p) :
    F.Interpolation X C s w K (gridLocation s p 32) := by
  intro B _ Y dY table
  obtain ⟨msg, bmsg, dmsg, lt, bits⟩ := grid_message F table
  obtain ⟨g, T⟩ := tensor_exists (m := (32 : V)) S.grid_room F lt 32
    (by simp) (tensor_degree_full s).le
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := T.bound
  have := T.formula
  have dg : Graph₁ (fun x => g 0 x) := by definability
  have hP : Exponential (w * 32) (p ^ 32) := by
    simpa only [Nat.cast_ofNat] using power_scale S.alphabet 32
  have loc {i : V} (hi : i < s ^ 32) := grid_location S.alphabet S.grid_room.positive
      S.grid_small 32 hi
  refine ⟨g 0, dg.1, dg.2, fun x _ => T.small 0 x, fun _ hi => (loc (hi.trans S.capacity)).1,
    ?_, fun _ _ q _ => T.restriction S.alphabet hP _ q⟩
  intro i hi l hl y hy
  let b := messageLength X C
  have li : i * b + l < (b + 1) * b := by
    rw [add_mul, one_mul]
    exact add_lt_add_of_le_of_lt (Arithmetic.mul_le_mul_right hi) hl
  have bound := li.trans S.capacity
  have read := T.grid 0 _ _ bound (loc bound).2
  rw [zero_mul, zero_add] at read
  rw [read]
  exact bits i hi l hl y hy

end Interpolation

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
