import BoundedPrimes.Relativized.Grid
import BoundedPrimes.Relativized.Candidates

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section CharacterCorrelation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K n a b X s : V} {d C : ℕ}

theorem WordField.character_correlation (F : WordField p)
    (hp : Exponential w p) (hK : Exponential (w*(n+1)) K)
    (room : CountRoom X d) (short : p ≤ (log X)^d) (hn : n ≤ (log X)^d)
    (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ r ≤ n, CountOf (p-1) (fun t => F.Common w K (n+1) a b (1+t)) r ∧
      ∃ u, DoubleSum (p-1) p
        (fun t v => truthBit (F.SameChar w K (n+1) a b (1+t) v)) u ∧
        2*u = (p-1)*p+p*r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dP : Relativized.level.DefinablePred (fun t => F.Common w K (n+1) a b t) := by definability
  obtain ⟨k, hk, count⟩ := F.polynomial_agreement hp hK room short hn ha hb ne
  obtain ⟨r, hr, tail⟩ := count_tail (P := fun t => F.Common w K (n+1) a b t)
    room short F.closed.size.le count
  have outer := (sum_constant (p-1) (p/2)).add (Sums.scale tail (p/2))
  refine ⟨r, hr.trans hk, tail, _, ⟨_, ?_, outer⟩, ?_⟩
  · intro t ht
    have lim : 1+t < p := by
      rw [add_comm]
      exact lt_of_lt_of_eq (add_lt_add_left ht 1) (sub_add_self_of_le F.closed.size.le)
    exact F.character_row hp hK room short lim a b
  · rw [mul_add, mul_left_comm, ← mul_assoc 2 (p/2) r, F.pow.two_mul_div_two F.closed.size.ne']

theorem DecoderScale.correlation (S : DecoderScale X C d s w p K) (F : WordField p)
    (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ u, DoubleSum (p-1) p
        (fun t v => truthBit (F.SameChar w K (curveDegree s+1) a b (1+t) v)) u ∧
        2*u ≤ (p-1)*p+p*curveDegree s := by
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
  (∀ x < P, f x < p) ∧ (∀ i < (b+1)*b, loc i < P) ∧
  (∀ i ≤ b, ∀ l < b, ∀ y, Y y i → (f (loc (i*b+l)) = 1 ↔ digit l y = 1)) ∧
  ∀ i < (b+1)*b, ∀ q < P*P, ∃ a < K, F.Restriction f w m P K n (loc i) q a

def FailureRate (loc f : V → V) (G H : V → V → Prop) (X w m P K n D b j : V) : Prop :=
  ∀ i < (b+1)*b, ∃ v, CountOf (P*P) (F.Failure f G H w m P K n D j (loc i)) v ∧
    (log X)^12*v ≤ P*P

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
    [Bounded₁ loc] [Relativized.level.DefinableFunction₁ loc] [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H] (hp : Exponential w p)
    (hP : Exponential (w*m) P) (hK : Exponential (w*n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (sample : P*P ≤ (log X)^d) (key : P*P*p ≤ X) (small : K ≤ X)
    (interp : F.Interpolates loc f Y w m P K n b)
    (rate : F.FailureRate loc f G H X w m P K n D b j) :
    Pointwise (fun l h i a => F.Candidate G H w m P K n D l h (loc i) a)
      (F.OutputOne w K n) Y X b j d := by
  obtain ⟨rangeF, rangeL, bits, restrict⟩ := interp
  have pos := mul_pos hP.range_pos hP.range_pos
  have := F.failure_formula room short f G H w m P K n D
  refine ⟨P*P, pos, sample, fun z => z+P*P*f (z%P),
    fun i z => F.Failure f G H w m P K n D j (loc i) z, ?_,
    locate_failure _ loc j, rate, ?_⟩
  · intro z hz
    exact (pack_lt hz (rangeF _ (mod_lt z hP.range_pos))).trans_le key
  · intro z hz i hi l hl good
    have li : i*b+l < (b+1)*b := by
      rw [add_mul, one_mul]
      exact add_lt_add_of_le_of_lt (Arithmetic.mul_le_mul_right hi) hl
    let y := loc (i*b+l)
    obtain ⟨q, ⟨hq, anchor⟩, _⟩ :=
      (F.anchor_permutation hp hP F.closed.size one_ne_zero y).backward z hz
    obtain ⟨a, ha, e⟩ := restrict _ li q hq
    have ok := not_or.mp (fun h => good ⟨q,hq,anchor,a,ha,e,h⟩)
    obtain ⟨x, hx, point, value⟩ := e 1 F.closed.size
    have same := (F.curve_value hp hP F.closed.size y (q%P) (q/P)).unique ⟨hx,point⟩
      ⟨mod_lt z hP.range_pos,anchor.1⟩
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

def Encoded (f : V → V) (P u : V) : Prop := F.charBit (f (u%P)) (u/P) = 1

instance encoded_defined (f : V → V) [Bounded₁ f] [Relativized.level.DefinableFunction₁ f] (P : V) :
    Relativized.level.DefinablePred (F.Encoded f P) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Encoded
  definability

def Interpolation (X : V) (C : ℕ) (s w K : V) (loc : V → V) : Prop :=
  ∀ B, Exponential (messageLength X C) B →
    ∀ Y : V → V → Prop, Relativized.level.DefinableRel Y → WordTable Y B (messageLength X C) →
      ∃ f : V → V, Bounded₁ f ∧ Relativized.level.DefinableFunction₁ f ∧
        F.Interpolates loc f Y w 32 (p^32) K (curveDegree s+1) (messageLength X C)

def RateBound (X : V) (C d : ℕ) (s w K : V) (loc : V → V) : Prop :=
  ∀ (f : V → V) (Y : V → V → Prop), Bounded₁ f → Relativized.level.DefinableFunction₁ f →
    F.Interpolates loc f Y w 32 (p^32) K (curveDegree s+1) (messageLength X C) →
    ∀ (G H : V → V → Prop), Relativized.level.DefinableRel G → Relativized.level.DefinableRel H → ∀ j,
      Advantage (F.Encoded f (p^32)) (G j) (H j) (p^33) ((log X)^d) 1 →
      F.FailureRate loc f G H X w 32 (p^32) K (curveDegree s+1) (4*(log X)^d)
        (messageLength X C) j

end WordField

lemma DecoderScale.test_short (S : DecoderScale X C d s w p K) :
    testSize p ≤ (log X)^(decoderCount d) := by
  have e : p*p ≤ p^65 := by
    rw [← sq]
    exact pow_le_pow_right₀ (pos_iff_one_le.mp S.alphabet.range_pos) (by decide)
  exact (Arithmetic.mul_le_mul_left (sub_le_self p 1)).trans (e.trans S.short)

theorem DecoderScale.point_code (S : DecoderScale X C d s w p K) (F : WordField p)
    (loc : V → V) [Bounded₁ loc] [Relativized.level.DefinableFunction₁ loc]
    (grid : F.Interpolation X C s w K loc) (error : F.RateBound X C d s w K loc)
    (L q : ℕ) (width : decoderWidth d ≤ L) : HasPointCode X C L d q := by
  obtain ⟨low, high, power⟩ := S.input_width
  have upper := high.trans (Arithmetic.mul_le_mul_right (Nat.cast_le.mpr width))
  have hP : Exponential (w*32) (p^32) := by simpa only [Nat.cast_ofNat] using power_scale S.alphabet 32
  have sample : p^32*p^32 ≤ (log X)^(decoderCount d) := by
    rw [← pow_add]
    exact S.sample_short.2
  have key : p^32*p^32*p ≤ X := by
    rw [← pow_add, ← pow_succ]
    exact S.key_small.le
  refine ⟨_, _, low, upper, power, ?_⟩
  intro G H dG dH
  let T := F.Candidate G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d)
  have dT : Relativized.level.DefinableRel₄ T := F.candidate_formula S.room S.test_short G H _ _ _ _ _ _
  refine ⟨decoderCount d, fun j h i a => T j h (loc i) a, F.OutputOne w K (curveDegree s+1),
    Nat.le_add_right _ _, S.room, WordField.locate_test T loc, inferInstance, ?_⟩
  intro B hB Y dY table
  obtain ⟨f, bf, df, interp⟩ := grid B hB Y dY table
  refine ⟨F.Encoded f (p^32), inferInstance, ?_⟩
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
  obtain ⟨s,w,p,K,scale,⟨F⟩⟩ := decoder_scale C d large
  obtain ⟨loc,bl,dl,grid,rate⟩ := h s w p K scale F
  exact scale.point_code F loc grid rate L q width

def curveThreshold (C d : ℕ) := sixThreshold C (decoderWidth (d+10)) d +
  messageFactor C + decoderThreshold C (d+10) + decoderThreshold C d

theorem section_six_from_curves (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V)*log X) (first : CurveInputs X C (d+10)) (second : CurveInputs X C d) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r := by
  have total : (sixThreshold C (decoderWidth (d+10)) d : V) +
      (messageFactor C : V) + (decoderThreshold C (d+10) : V) + (decoderThreshold C d : V)
        ≤ log X := by simpa only [curveThreshold, Nat.cast_add] using large
  have left := le_trans le_self_add total
  have base := le_trans le_self_add left
  exact section_six_from_pointwise C (decoderWidth (d+10)) d hc (le_trans le_self_add base)
    (le_trans le_add_self base) length
    (first.coding (le_trans le_add_self left) _ _ le_rfl)
    (second.coding (le_trans le_add_self total) _ _ (by unfold decoderWidth fieldExponent; omega))

end SectionSixCurves

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
