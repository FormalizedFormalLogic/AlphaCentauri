import BoundedPrimes.Relativized.Passes
import BoundedPrimes.Relativized.CubicDesign

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section DescriptionBounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X n N U V' M W k : V} {C : ℕ}

theorem CodingFor.shrink (h : CodingFor X U M W k) (le : V' ≤ U) :
    CodingFor X V' M W k := fun c hc => h c (hc.trans le)

lemma output_power (pos : 0 < X) (size : n ≤ (C : V)*log X) :
    ∃ N, Exponential n N ∧ N ≤ X^C := by
  obtain ⟨b, lb, hb, _⟩ := log_pos pos
  obtain ⟨N, ⟨ln, hn⟩, _⟩ := power_initial_segment (power_scale hb C) (show n ≤ log X*(C : V) by rwa [mul_comm])
  exact ⟨N, hn, ln.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) lb _)⟩

lemma batch_size (hn : Exponential n N) (le : N ≤ X^C) :
    X^4*((n+1)*N) ≤ X^(4+C*2) := by
  rw [pow_add X 4, pow_mul, sq]
  exact Arithmetic.mul_le_mul_left (times_le ((succ_le_iff_lt.mpr hn.lt).trans le) le)

lemma full_size (hn : Exponential n N) (le : N ≤ X^C) :
    predictorSize n N (N^16) ≤ X^(C*19) := by
  calc
    _ ≤ N*(N*(N*N^16)) :=
      Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hn.lt.le))
    _ = N^19 := by
      rw [pow_succ N 18, pow_succ N 17, pow_succ N 16]
      ac_rfl
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (Arithmetic.zero_le _) le _

lemma four_bits : Exponential (4 : V) ((16 : ℕ) : V) := by
  have h := standard_power (V := V) 4
  rw [show (2^4 : ℕ) = 16 from rfl, Nat.cast_ofNat] at h
  exact h

/-- Two instances of §5, one for each precision. Widths can be different. -/
def LocalCodes (X : V) (C K d : ℕ) : Prop :=
  (∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V)*ceilingLog (log X) ∧
    Exponential w M ∧ CodingFor X (X^(4+C*2)) M ((log X)^(d+10)) 2) ∧
  (∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V)*ceilingLog (log X) ∧
    Exponential w M ∧ CodingFor X (X^(C*19)) M ((log X)^d) 1)

end DescriptionBounds

section SectionSix

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X n : V}

def sixFloor (C K : ℕ) := 2 + 124*(2*124+4) + C + K
def sixDegree (K d : ℕ) := 2+d+(d+10+2*firstScale K) + 2*K
def sixThreshold (C K d : ℕ) :=
  firstThreshold K + 2^sixFloor C K + cutoff (sixDegree K d) 1

theorem six_sizes (C K d : ℕ) (large : (sixThreshold C K d : V) ≤ log X) :
    (firstThreshold K : V) ≤ log X ∧ CountRoom X (sixDegree K d) ∧
    2 ≤ ceilingLog (log X) ∧ (124 : V)*(2*124+4) ≤ ceilingLog (log X) ∧
    (C : V) ≤ ceilingLog (log X) ∧ (K : V) ≤ ceilingLog (log X) := by
  have large' : (firstThreshold K : V) + ((2^sixFloor C K : ℕ) : V) +
      (cutoff (sixDegree K d) 1 : V) ≤ log X := by
    simpa only [sixThreshold, Nat.cast_add] using large
  have big := le_trans le_self_add large'
  have first := le_trans le_self_add big
  obtain ⟨_, room, U, hu, low, _⟩ := first_threshold K first
  have fl := ((standard_power (sixFloor C K)).monotone_le_iff hu).mpr
    (le_trans le_add_self (big.trans low))
  have fl' : (2 : V)+124*(2*124+4)+(C : V)+(K : V) ≤ ceilingLog (log X) := by
    simpa only [sixFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using fl
  have both := le_trans le_self_add fl'
  have left := le_trans le_self_add both
  exact ⟨first, ⟨room.large, le_trans le_add_self large'⟩, le_trans le_self_add left,
    le_trans le_add_self left, le_trans le_add_self both, le_trans le_add_self fl'⟩

/-- Equation (9), in arbitrary models, assuming the per-bit input from §5.
D is chosen before A. The same r supplies all suffix values and all tree nodes. -/
theorem section_six (C K d : ℕ) (hc : 1 ≤ C)
    (large : (sixThreshold C K d : V) ≤ log X) (length : n ≤ (C : V)*log X)
    (codes : LocalCodes X C K d) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧ D ≤ (log X)^(d+10+2*firstScale K) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r := by
  obtain ⟨big, room, base, floor, cl, kl⟩ := six_sizes C K d large
  obtain ⟨⟨w₁, M₁, l₁, u₁, hm₁, code₁⟩, w, M, l, u, hm, code₂⟩ := codes
  obtain ⟨N, hn, bound⟩ := output_power room.pos length
  obtain ⟨high, _, U, hu, _, cap, _⟩ := first_threshold K big
  have width : w ≤ ceilingLog (log X)^2 := by
    rw [sq]
    exact u.trans (Arithmetic.mul_le_mul_right kl)
  have short : M ≤ (log X)^(sixDegree K d) := by
    obtain ⟨M', hm', small⟩ := scaled_length hu cap high K
      (show w ≤ ceilingLog (log X)*(K : V) by rwa [mul_comm])
    rw [hm'.uniq hm] at small
    exact small.trans (pow_le_pow_right₀ (one_lt_two.le.trans high) (Nat.le_add_left _ _))
  have hc' : (1 : V) ≤ (C : V) := by simpa using (Nat.cast_le (α := V)).mpr hc
  obtain ⟨B, _, _, positive, size, design⟩ := second_design room hm short
    (lt_of_lt_of_le one_lt_two high) floor base hc' cl width length (one_lt_two.le.trans (base.trans l))
  obtain ⟨b, _, hb, _⟩ := log_pos room.pos
  obtain ⟨S, ⟨_, ht⟩, _⟩ := power_initial_segment hb (cube_lengths positive size).1
  obtain ⟨D, pd, small, all⟩ := two_pass_counting K d big room (Nat.le_add_right _ _)
    l₁ u₁ hm₁ positive size design ht hn hm four_bits (power_scale hn 16) short
    (code₁.shrink (batch_size hn bound)) (code₂.shrink (full_size hn bound))
  exact ⟨N, D, hn, bound, pd, small, all⟩

end SectionSix

section MessageSizes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X H b B R v : V} {q : ℕ}

def messageFactor (C : ℕ) := 2^20*(C+1)
noncomputable def messageLength (X : V) (C : ℕ) := log X * (messageFactor C : V)

theorem message_power (C : ℕ) (pos : 0 < X) : ∃ B, Exponential (messageLength X C) B := by
  obtain ⟨U, _, hu, _⟩ := log_pos pos
  exact ⟨_, power_scale hu _⟩

lemma locations_bound (base : 2 ≤ H) (size : b ≤ H^2) :
    (b+1)*b < H^12 := by
  have hh : 1 < H := lt_of_lt_of_le one_lt_two base
  have le : 1 ≤ H^2 := one_le_pow₀ hh.le
  have left : b+1 ≤ H^3 := calc
    _ ≤ H^2+H^2 := (add_le_add_left size 1).trans (add_le_add_right le _)
    _ = 2*H^2 := (two_mul _).symm
    _ ≤ H*H^2 := Arithmetic.mul_le_mul_right base
    _ = H^3 := by rw [pow_succ H 2, mul_comm]
  apply lt_of_le_of_lt (times_le left size)
  rw [← pow_add]
  exact pow_lt_pow_right₀ hh (by decide)

theorem message_space (C : ℕ) (base : 2 ≤ log X)
    (fit : 2*(q+1) ≤ messageFactor C) (hb : Exponential (messageLength X C) B) :
    X^q * X ≤ B := by
  have one := one_lt_two.le.trans base
  obtain ⟨U, _, hu, lt⟩ := log_pos (lt_of_lt_of_le (zero_lt_one.trans_le one) (log_le_self X))
  have small : log X+1 ≤ log X*2 := by rw [mul_two]; exact add_le_add_right one _
  have f : (2 : V)*((q+1 : ℕ) : V) ≤ (messageFactor C : V) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := V)).mpr fit
  have le : (log X+1)*((q+1 : ℕ) : V) ≤ messageLength X C := by
    apply le_trans (Arithmetic.mul_le_mul_right small)
    rw [mul_assoc]
    exact Arithmetic.mul_le_mul_left f
  rw [← pow_succ]
  exact (pow_le_pow_left₀ (Arithmetic.zero_le _) lt.le _).trans
    ((power_scale hu.succ (q+1)).monotone_le hb le)

theorem message_locations (C : ℕ) (base : 2 ≤ log X)
    (big : (messageFactor C : V) ≤ log X) :
    0 < messageLength X C ∧ (messageLength X C+1)*messageLength X C < (log X)^12 := by
  have m : (0 : V) < (messageFactor C : V) := by
    have h : 0 < messageFactor C := by unfold messageFactor; omega
    simpa using (Nat.cast_lt (α := V)).mpr h
  exact ⟨mul_pos (lt_of_lt_of_le zero_lt_two base) m, locations_bound base
    (by rw [sq]; exact Arithmetic.mul_le_mul_left big)⟩

lemma rate_to_count (h : 0 < H) (rate : H^12*v ≤ R) : v ≤ R/H^12 := by
  have e := div_monotone rate (H^12)
  rwa [div_mul_right _ (pow_pos h 12)] at e

lemma rate_to_total {m : V} (h : 0 < R) (size : m < H^12) : m*(R/H^12) < R := by
  rcases (Arithmetic.zero_le (R/H^12)).eq_or_lt with z | pos
  · rwa [← z, mul_zero]
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right size pos) (mul_div_le _ _)

end MessageSizes

section Pointwise

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X N M W k b B : V} {C q : ℕ}

/-- A test for a unique candidate q and its bit at zero must work with a
key below X. R counts the possible random choices. The field construction
is still needed to supply this hypothesis. -/
def Pointwise (Test : V → V → V → V → Prop) (One : V → Prop)
    (Y : V → V → Prop) (X b p : V) (a : ℕ) : Prop :=
  ∃ R, 0 < R ∧ R ≤ (log X)^a ∧
    ∃ (key : V → V) (bad : V → V → Prop),
      (∀ j < R, key j < X) ∧ Relativized.level.DefinableRel bad ∧
      (∀ i < (b+1)*b, ∃ v, CountOf R (bad i) v ∧ (log X)^12*v ≤ R) ∧
      ∀ j < R, ∀ i ≤ b, ∀ l < b, ¬bad (i*b+l) j →
        ∃ q < X, Test p (key j) (i*b+l) q ∧
          (∀ r < X, Test p (key j) (i*b+l) r → r = q) ∧
          ∀ y, Y y i → (One q ↔ digit l y = 1)

/-- The polynomial coefficient vectors and anchor data fit below X.
The candidate check is fixed before the message, with no advice from it. -/
def PointCode (X M W : V) (C q : ℕ) : Prop :=
  ∀ (G H : V → V → Prop), Relativized.level.DefinableRel G → Relativized.level.DefinableRel H →
    ∃ (a : ℕ) (Test : V → V → V → V → Prop) (One : V → Prop),
      12 ≤ a ∧ CountRoom X a ∧ Relativized.level.DefinableRel₄ Test ∧ Relativized.level.DefinablePred One ∧
      ∀ B, Exponential (messageLength X C) B →
        ∀ Y : V → V → Prop, Relativized.level.DefinableRel Y → WordTable Y B (messageLength X C) →
          ∃ P : V → Prop, Relativized.level.DefinablePred P ∧ ∀ p < X^q,
            Advantage P (G p) (H p) M W 1 → Pointwise Test One Y X (messageLength X C) p a

lemma Advantage.lower {P G H : V → Prop} (h : Advantage P G H M W k) (hk : 1 ≤ k) :
    Advantage P G H M W 1 := by
  obtain ⟨u, v, cu, cv, lt⟩ := h
  exact ⟨u, v, cu, cv, lt_of_le_of_lt (add_le_add_right (Arithmetic.mul_le_mul_right hk) _) lt⟩

theorem PointCode.coding (localCode : PointCode X M W C q)
    (base : 2 ≤ log X) (big : (messageFactor C : V) ≤ log X)
    (fit : 2*(q+1) ≤ messageFactor C) (hk : 1 ≤ k) :
    CodingFor X (X^q) M W k := by
  intro L le G H dG dH
  obtain ⟨a, Test, One, deg, room, test, one, encode⟩ := localCode G H dG dH
  obtain ⟨B, hb⟩ := message_power C room.pos
  obtain ⟨pos, size⟩ := message_locations C base big
  have short := size.le.trans (pow_le_pow_right₀ (one_lt_two.le.trans base) deg)
  have space := (Arithmetic.mul_le_mul_right le).trans (message_space C base fit hb)
  refine ⟨a, room, _, B, X, X, pos, hb, short, space, Test, One, test, one, ?_⟩
  intro Y dy valid
  obtain ⟨P, dp, localBound⟩ := encode B hb Y dy valid
  refine ⟨P, dp, ?_⟩
  intro p hp adv
  obtain ⟨R, pr, small, key, bad, bound, db, rate, ok⟩ :=
    localBound p (lt_of_lt_of_le hp le) (adv.lower hk)
  refine ⟨R, R/((log X)^12), small, rate_to_total pr size, key, bad, bound, db, ?_, ok⟩
  intro i hi
  obtain ⟨v, count, good⟩ := rate i hi
  exact ⟨v, rate_to_count (lt_of_lt_of_le zero_lt_two base) good, count⟩

def HasPointCode (X : V) (C K d q : ℕ) : Prop :=
  ∃ w M, ceilingLog (log X) ≤ w ∧ w ≤ (K : V)*ceilingLog (log X) ∧
    Exponential w M ∧ PointCode X M ((log X)^d) C q

/-- Both passes of §6 under the stated local input at precisions d+10 and d.
No design, seed oracle, compression, global decoder, or tree is a hypothesis. -/
theorem section_six_from_pointwise {n : V} (C K d : ℕ) (hc : 1 ≤ C)
    (large : (sixThreshold C K d : V) ≤ log X)
    (big : (messageFactor C : V) ≤ log X) (length : n ≤ (C : V)*log X)
    (first : HasPointCode X C K (d+10) (4+C*2))
    (second : HasPointCode X C K d (C*19)) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧ D ≤ (log X)^(d+10+2*firstScale K) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r := by
  have base := (first_threshold K (six_sizes C K d large).1).1
  obtain ⟨v, U, lv, uv, hv, code₁⟩ := first
  obtain ⟨w, M, lw, uw, hm, code₂⟩ := second
  exact section_six C K d hc large length
    ⟨⟨v, U, lv, uv, hv, code₁.coding base big (by unfold messageFactor; omega) one_lt_two.le⟩,
      w, M, lw, uw, hm, code₂.coding base big (by unfold messageFactor; omega) le_rfl⟩

end Pointwise

section Subtree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {L N i z : V}

noncomputable def branch (L i z : V) := (L+i)*level z + (z-level z)

theorem branch_children (L i : V) (hz : 0 < z) :
    branch L i (2*z) = 2*branch L i z ∧ branch L i (2*z+1) = 2*branch L i z + 1 := by
  have ge := (level_spec hz).1
  have r : 2*z+1 - level (2*z+1) = 2*(z-level z) + 1 := by
    rw [level_right hz, add_comm (2*z) 1, add_sub_of_le (Arithmetic.mul_le_mul_left ge),
      add_comm 1, Arithmetic.mul_sub ge]
  unfold branch
  rw [level_left hz, ← Arithmetic.mul_sub ge, r, level_right hz, mul_left_comm (L+i) 2,
    mul_add, add_assoc]
  exact ⟨rfl, rfl⟩

lemma branch_level (hi : i < L) (hz : 0 < z) :
    0 < branch L i z ∧ branch L i z < (2*L)*level z := by
  have low := lt_of_le_of_lt (Arithmetic.zero_le _) hi
  have l : z-level z < level z :=
    (Arithmetic.tsub_lt_iff_left (level_spec hz).1).mpr (by rw [← two_mul]; exact (level_spec hz).2)
  have lim : L+i < 2*L := by rw [two_mul]; exact add_lt_add_right hi _
  exact ⟨lt_of_lt_of_le (mul_pos (lt_of_lt_of_le low le_self_add) (level_pow z).range_pos)
      le_self_add, by rw [mul_comm (2*L)]; exact join_lt l lim⟩

lemma branch_range (hi : i < L) (hn : Pow2 N) (hz : 0 < z) (lt : z < 2*N) :
    0 < branch L i z ∧ branch L i z < 2*(L*N) := by
  have le : level z ≤ N := ((level_pow z).range_pow2.le_iff_lt_two hn).mpr
    (lt_of_le_of_lt (level_spec hz).1 lt)
  have h := branch_level hi hz
  exact ⟨h.1, by rw [← mul_assoc]; exact lt_of_lt_of_le h.2 (Arithmetic.mul_le_mul_left le)⟩

lemma branch_inside (hi : i < L) (hn : Pow2 N) (hz : 0 < z) (lt : z < N) :
    0 < branch L i z ∧ branch L i z < L*N := by
  have le : 2*level z ≤ N := ((level_pow z).succ.range_pow2.le_iff_lt_two hn).mpr
    (mul_lt_mul_of_pos_left (lt_of_le_of_lt (level_spec hz).1 lt) zero_lt_two)
  have h := branch_level hi hz
  rw [mul_comm 2 L, mul_assoc] at h
  exact ⟨h.1, lt_of_lt_of_le h.2 (Arithmetic.mul_le_mul_left le)⟩

lemma branch_leaf (L i : V) (hn : Pow2 N) {y : V} (hy : y < N) :
    branch L i (N+y) = L*N+(i*N+y) := by
  have l : N+y < 2*N := by rw [two_mul]; exact add_lt_add_right hy _
  rw [branch, level_eq hn le_self_add l, add_tsub_cancel_left, add_mul, add_assoc]

theorem SeedRow.subtree {p : V → V} {A : V → Prop} {D η : V}
    (row : SeedRow (L*N) D η A p) (hi : i < L) (hn : Pow2 N) :
    SeedRow N D η (fun y => A (i*N+y)) (fun z => p (branch L i z)) := by
  constructor
  · intro z hz lt
    have h := branch_range hi hn hz lt
    exact row.bound _ h.1 h.2
  · intro y hy
    have lim : i*N+y < L*N := by rw [mul_comm L N]; exact join_lt hy hi
    rw [branch_leaf L i hn hy, row.leaf _ lim]
  · have step (z : V) (hz : 0 < z) := branch_children L i hz
    constructor
    · intro z hz lt
      have h := branch_inside hi hn hz lt
      simp only [(step z hz).1, (step z hz).2]
      exact row.tree.1 _ h.1 h.2
    · intro z hz lt
      have h := branch_inside hi hn hz lt
      simp only [(step z hz).1, (step z hz).2]
      exact row.tree.2 _ h.1 h.2

end Subtree

section UniformSix

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X m n L N D W : V}

theorem estimates_oracle (hl : Exponential m L) (hn : Exponential n N)
    (all : ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A (m+n) (L*N) D W r) :
    SeedOracle N (W*D) D L := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro F df
  let A := fun u => F (u/N) (u%N)
  have da : Relativized.level.DefinablePred A := by unfold A; definability
  obtain ⟨r, est⟩ := all A da
  have := est.bounded
  have := est.formula
  let p := asTree (hl.add_mul hn) W r
  let T := fun i z => p (branch L i z)
  have d : Graph₂ T := by
    unfold T p asTree branch
    definability
  refine ⟨T, d.1, d.2, ?_⟩
  intro i hi
  have row := (est.tree (hl.add_mul hn)).subtree hi hn.range_pow2
  refine ⟨row.bound, ?_, row.tree⟩
  intro y hy
  have l := row.leaf _ hy
  simpa only [A, div_mul_add _ _ hy, mod_mul_add_of_lt _ _ hy] using l

/-- Uniform version for §7 and later. Both parameter and leaf lengths
can be nonstandard. The total bit length is charged against C·log X. -/
theorem section_six_uniform (C K d : ℕ) (hc : 1 ≤ C)
    (large : (sixThreshold C K d : V) ≤ log X)
    (big : (messageFactor C : V) ≤ log X) (length : m+n ≤ (C : V)*log X)
    (first : HasPointCode X C K (d+10) (4+C*2))
    (second : HasPointCode X C K d (C*19)) :
    ∃ L N D, Exponential m L ∧ Exponential n N ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale K) ∧ SeedOracle N ((log X)^d*D) D L := by
  obtain ⟨B, D, hb, _, pos, small, all⟩ :=
    section_six_from_pointwise C K d hc large big length first second
  obtain ⟨L, ⟨_, hl⟩, _⟩ := power_initial_segment hb (show m ≤ m+n from le_self_add)
  obtain ⟨N, ⟨_, hn⟩, _⟩ := power_initial_segment hb (show n ≤ m+n from le_add_self)
  rw [hb.uniq (hl.add_mul hn)] at all
  exact ⟨L, N, D, hl, hn, pos, small, estimates_oracle hl hn all⟩

end UniformSix

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
