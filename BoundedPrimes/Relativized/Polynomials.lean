import BoundedPrimes.Relativized.Fields
import BoundedPrimes.Relativized.CubicDesign
import BoundedPrimes.DivisionIdentity

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section FieldSizes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w L H : V}

lemma certificate_size (base : 4 ≤ L) (poly : L^11 ≤ 2*H) (pw : Pow2 w) (width : w ≤ L^2) :
    certBits w ≤ H := by
  have two : (2 : V) ≤ L := (show (2 : V) ≤ 4 from by simpa using (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 4)).trans base
  have le : w+1 ≤ L^2*L := calc
    _ ≤ w+w := add_le_add_right (pos_iff_one_le.mp pw.pos) _
    _ = w*2 := (mul_two _).symm
    _ ≤ _ := times_le width two
  calc
    certBits w ≤ (L^2*L*L)*(L^2)^3 :=
      times_le (times_le le base) (pow_le_pow_left₀ (Arithmetic.zero_le _) width 3)
    _ = L^10 := by rw [← pow_succ, ← pow_succ, ← pow_mul, ← pow_add]
    _ ≤ H := by
      apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : V) < 2)).mp
      apply le_trans (Arithmetic.mul_le_mul_right two)
      rwa [mul_comm, ← pow_succ]

def fieldFloor (a : ℕ) := 4 + 11*(2*11+4) + 2*a
def fieldThreshold (a : ℕ) := 2 + 2^fieldFloor a

theorem decoder_field (a : ℕ) (ha : 1 ≤ a) (large : (fieldThreshold a : V) ≤ log X) :
    ∃ w p, Pow2 w ∧ (a : V)*ceilingLog (log X) ≤ w ∧
      w ≤ ((2*a : ℕ) : V)*ceilingLog (log X) ∧ Exponential w p ∧
      (log X)^a ≤ p ∧ p ≤ (log X)^(2*(2*a)) ∧ Nonempty (WordField p) := by
  have l : (2 : V)+((2^fieldFloor a : ℕ) : V) ≤ log X := by
    simpa only [fieldThreshold, Nat.cast_add, Nat.cast_ofNat] using large
  have h : (2 : V) ≤ log X := le_trans le_self_add l
  obtain ⟨U, hu, low, cap⟩ := ceiling_spec (one_lt_two.trans_le h)
  have size := ((standard_power (fieldFloor a)).monotone_le_iff hu).mpr
    (le_trans le_add_self (l.trans low))
  have floor : (4 : V)+11*(2*11+4)+((2*a : ℕ) : V) ≤ ceilingLog (log X) := by
    simpa only [fieldFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using size
  have left := le_trans le_self_add floor
  have four := le_trans le_self_add left
  have poly := (polynomial_lt_power hu 11 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  have a1 : (1 : V) ≤ (a : V) := by simpa using (Nat.cast_le (α := V)).mpr ha
  have one : (1 : V) < 4 := by simp
  have l' : 1 < (a : V)*ceilingLog (log X) :=
    (one.trans_le four).trans_le (le_mul_of_one_le_left (Arithmetic.zero_le _) a1)
  obtain ⟨w, hw, bot, top⟩ := ceiling_spec l'
  have bound : w ≤ ((2*a : ℕ) : V)*ceilingLog (log X) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using top
  have width : w ≤ ceilingLog (log X)^2 := by
    rw [sq]
    exact bound.trans (Arithmetic.mul_le_mul_right (le_trans le_add_self floor))
  obtain ⟨p, hp, small⟩ := scaled_length (j := w) hu cap h (2*a) (by rwa [mul_comm])
  have pos : 0 < X := zero_lt_one.trans ((one_lt_two.trans_le h).trans_le (log_le_self _))
  obtain ⟨_, _, hb, _⟩ := log_pos pos
  obtain ⟨A, ⟨_, hA⟩, _⟩ := power_initial_segment hb
    (certificate_size four poly hw.range_pow2 width)
  exact ⟨w, p, hw.range_pow2, bot, bound, hp, (pow_le_pow_left₀ (Arithmetic.zero_le _) low a).trans
    ((power_scale hu a).monotone_le hp (by rwa [mul_comm])), small,
      binary_field hw.range_pow2 hp hA⟩

end FieldSizes

section Horner

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n x z a b : V}

namespace WordField

variable (F : WordField p)

def Horner (w n a x z : V) : Prop :=
  slot w p z 0 = 0 ∧ ∀ i < n, slot w p z (i+1) =
    fieldAdd p (slot w p a i) (F.mul x (slot w p z i))

instance horner_defined (w : V) : Relativized.level.DefinableRel₄ (F.Horner w) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Horner
  definability

def Evaluates (w K n a x y : V) : Prop :=
  ∃ z < K*p, F.Horner w n a x z ∧ slot w p z n = y

instance evaluates_defined (w K : V) : Relativized.level.DefinableRel₄ (F.Evaluates w K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Evaluates
  definability

theorem horner_exists (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hn : n ≤ N) (hx : x < p) (a : V) : ∃ z < K*p, F.Horner w n a x z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun i y u => u = fieldAdd p (slot w p a i) (F.mul x y)
  have dr : Relativized.level.DefinableRel₃ R := by unfold R; definability
  have r : Transition R p := fun i y hy => ⟨_, ⟨F.closed.add_lt _ (slot_lt hp a i)
    _ (F.closed.mul_lt _ hx _ hy), rfl⟩, fun _ e => e.2⟩
  obtain ⟨v, le, hv⟩ := place_exists hK hn
  obtain ⟨z, lz, hz⟩ := block_run_exists r hp hK 0 hp.range_pos hn v le hv
  refine ⟨z, lz.trans_le (Arithmetic.mul_le_mul_right le), ?_, ?_⟩
  · simpa using (slot_eq (k := w) (i := 0) (u := 1) (by simp) p z).trans (by simpa using hz.1)
  · intro i hi
    obtain ⟨u, lu, hu⟩ := place_exists hK (hi.le.trans hn)
    rw [slot_eq hu p z, slot_eq (next_place hu hp)]
    simpa only [R, zero_add] using hz.2 i hi u lu hu

theorem horner_unique {z' : V} (hz : F.Horner w n a x z) (hz' : F.Horner w n a x z') :
    ∀ i ≤ n, slot w p z i = slot w p z' i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero => exact fun _ => hz.1.trans hz'.1.symm
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    rw [hz.2 i lt, hz'.2 i lt, ih lt.le]

theorem evaluate_unique (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hn : n ≤ N) (hx : x < p) (a : V) : ∃! y, y < p ∧ F.Evaluates w K n a x y := by
  obtain ⟨z, lz, hz⟩ := F.horner_exists hp hK hn hx a
  refine ⟨_, ⟨slot_lt hp z n, z, lz, hz, rfl⟩, ?_⟩
  rintro _ ⟨_, z', _, hz', rfl⟩
  exact F.horner_unique hz' hz n le_rfl

def Common (w K n a b x : V) : Prop :=
  ∃ y < p, F.Evaluates w K n a x y ∧ F.Evaluates w K n b x y

instance common_defined (w K : V) : Relativized.level.DefinableRel₄ (F.Common w K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Common
  definability

end WordField

end Horner

section Synthetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n x t u v r a q : V}

def QuotientSlots (w p n v q : V) : Prop :=
  ∀ i < n, slot w p q i = slot w p v (i+1)

theorem quotient_pack (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hn : n ≤ N) (v : V) : ∃ q < K, QuotientSlots w p n v q := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun i y => y = slot w p v (i+1)
  have d : Relativized.level.DefinableRel R := by unfold R; definability
  obtain ⟨q, hq, eq⟩ := slot_pack (F := R) hp hK (fun i _ => ⟨_, slot_lt hp _ _, rfl⟩)
  exact ⟨q, hq, fun i h => eq i (h.trans_le hn)⟩

namespace WordField

variable (F : WordField p)

theorem synthetic (hp : Exponential w p) (hx : x < p) (ht : t < p)
    (hu : F.Horner w (n+1) a x u) (hv : F.Horner w (n+1) a t v)
    (hq : QuotientSlots w p n v q) (hr : F.Horner w n q x r) :
    ∀ i ≤ n, slot w p u (i+1) =
      fieldAdd p (slot w p v (i+1)) (F.mul (fieldAdd p x t) (slot w p r i)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let W := fun z i => (⟨slot w p z i, slot_lt hp z i⟩ : FieldWord p)
  let X : FieldWord p := ⟨x, hx⟩
  let T : FieldWord p := ⟨t, ht⟩
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero =>
    intro _
    have lt := lt_succ_iff_le.mpr (Arithmetic.zero_le n)
    rw [hu.2 _ lt, hv.2 _ lt, hu.1, hv.1, hr.1]
    have mz (y : FieldWord p) : F.mul y 0 = 0 := congrArg Subtype.val (F.algebra.mz y)
    rw [mz X, mz T, show F.mul (fieldAdd p x t) 0 = 0 from mz (F.closed.plus X T)]
    exact (congrArg Subtype.val (F.algebra.az (F.closed.plus (W a 0) F.closed.origin))).symm
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    have step := lt_succ_iff_le.mpr hi
    rw [hu.2 _ step, hv.2 _ step, hr.2 i lt, hq _ lt, ih lt.le]
    exact congrArg Subtype.val (F.algebra.division_step (W a (i+1)) X T (W v (i+1)) (W r i))

end WordField

end Synthetic

section CommonReduction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n x t v v' a b q q' : V}

def Different (w p n a b : V) : Prop := ∃ i < n, slot w p a i ≠ slot w p b i

namespace WordField

variable (F : WordField p)

theorem quotient_different (hp : Exponential w p) (ht : t < p)
    (hv : F.Horner w (n+1) a t v) (hv' : F.Horner w (n+1) b t v')
    (same : slot w p v (n+1) = slot w p v' (n+1))
    (hq : QuotientSlots w p n v q) (hq' : QuotientSlots w p n v' q')
    (diff : Different w p (n+1) a b) : Different w p n q q' := by
  by_contra fail
  have eq (i : V) (hi : i < n) : slot w p v (i+1) = slot w p v' (i+1) := by
    rw [← hq i hi, ← hq' i hi]
    exact of_not_not fun e => fail ⟨i, hi, e⟩
  obtain ⟨i, hi, ne⟩ := diff
  have last : slot w p v (i+1) = slot w p v' (i+1) := by
    rcases (lt_succ_iff_le.mp hi).eq_or_lt with rfl | l
    · exact same
    · exact eq i l
  have prev : slot w p v i = slot w p v' i := by
    rcases (Arithmetic.zero_le i).eq_or_lt with e | pos
    · rw [← e, hv.1, hv'.1]
    · have e := sub_add_self_of_le (pos_iff_one_le.mp pos)
      have h := eq (i-1) (succ_le_iff_lt.mp (e.le.trans (lt_succ_iff_le.mp hi)))
      rwa [e] at h
  rw [hv.2 i hi, hv'.2 i hi, prev] at last
  let W := fun z => (⟨slot w p z i, slot_lt hp z i⟩ : FieldWord p)
  let d := F.closed.times ⟨t, ht⟩ (W v')
  have e : F.closed.plus (W a) d = F.closed.plus (W b) d := Subtype.ext last
  rw [F.algebra.ac (W a), F.algebra.ac (W b)] at e
  exact ne (congrArg Subtype.val (F.algebra.add_cancel e))

lemma quotient_common (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hn : n ≤ N) (hx : x < p) (ht : t < p) (ne : x ≠ t)
    (hv : F.Horner w (n+1) a t v) (hv' : F.Horner w (n+1) b t v')
    (same : slot w p v (n+1) = slot w p v' (n+1))
    (hq : QuotientSlots w p n v q) (hq' : QuotientSlots w p n v' q')
    (hit : F.Common w K (n+1) a b x) : F.Common w K n q q' x := by
  obtain ⟨_, _, ⟨u, _, hu, eu⟩, u', _, hu', eu'⟩ := hit
  obtain ⟨r, lr, hr⟩ := F.horner_exists hp hK hn hx q
  obtain ⟨s, ls, hs⟩ := F.horner_exists hp hK hn hx q'
  have e := eu.trans eu'.symm
  rw [F.synthetic hp hx ht hu hv hq hr n le_rfl, F.synthetic hp hx ht hu' hv' hq' hs n le_rfl,
    same] at e
  have eq := F.algebra.division_cancel (x := ⟨x,hx⟩) (t := ⟨t,ht⟩)
    (v := ⟨_, slot_lt hp v' (n+1)⟩) (r := ⟨_, slot_lt hp r n⟩) (s := ⟨_, slot_lt hp s n⟩)
    (fun h => ne (congrArg Subtype.val h)) (Subtype.ext e)
  exact ⟨_, slot_lt hp r n, ⟨r, lr, hr, rfl⟩, s, ls, hs, congrArg Subtype.val eq.symm⟩

theorem common_reduction (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hn : n ≤ N) (ht : t < p) (diff : Different w p (n+1) a b)
    (hit : F.Common w K (n+1) a b t) :
    ∃ q < K, ∃ q' < K, Different w p n q q' ∧
      ∀ x < p, F.Common w K (n+1) a b x → x ≠ t → F.Common w K n q q' x := by
  obtain ⟨_, _, ⟨v, _, hv, ev⟩, v', _, hv', ev'⟩ := hit
  obtain ⟨q, lq, hq⟩ := quotient_pack hp hK hn v
  obtain ⟨q', lq', hq'⟩ := quotient_pack hp hK hn v'
  have same := ev.trans ev'.symm
  exact ⟨q, lq, q', lq', F.quotient_different hp ht hv hv' same hq hq' diff,
    fun _ hx e ne => F.quotient_common hp hK hn hx ht ne hv hv' same hq hq' e⟩

end WordField

end CommonReduction

section RootCover

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n x i : V}

theorem slot_replace (hp : Exponential w p) (hK : Exponential (w*N) K)
    (hi : i < N) (hx : x < p) (z : V) :
    ∃ c < K, slot w p c i = x ∧ ∀ j < i, slot w p c j = slot w p z j := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let R := fun j y => (j = i ∧ y = x) ∨ (j ≠ i ∧ y = slot w p z j)
  have d : Relativized.level.DefinableRel R := by unfold R; definability
  have total (j : V) (_ : j < N) : ∃ y < p, R j y := by
    by_cases h : j = i
    · exact ⟨x, hx, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, slot_lt hp z j, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨c, hc, h⟩ := slot_pack hp hK total
  refine ⟨c, hc, by simpa [R] using h i hi, ?_⟩
  intro j hj
  simpa [R, hj.ne] using h j (hj.trans hi)

namespace WordField

variable (F : WordField p)

theorem root_cover (hp : Exponential w p) (hK : Exponential (w*N) K) :
    n+1 ≤ N → ∀ a < K, ∀ b < K, Different w p (n+1) a b →
      ∃ c < K, ∀ x < p, F.Common w K (n+1) a b x → ∃ j < n, slot w p c j = x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  induction n using Relativized.succ_induction
  · unfold Different
    definability
  case zero =>
    intro h a _ b _ diff
    refine ⟨0, hK.range_pos, ?_⟩
    intro x hx hit
    obtain ⟨_, _, _, _, ⟨i, hi, _⟩, _⟩ :=
      F.common_reduction hp hK (le_trans le_self_add h) hx diff hit
    exact (hi.not_ge (Arithmetic.zero_le i)).elim
  case succ n ih =>
    intro hn a _ b _ diff
    by_cases meet : ∃ t < p, F.Common w K (n+1+1) a b t
    · obtain ⟨t, ht, hit⟩ := meet
      have h := le_trans le_self_add hn
      obtain ⟨q, lq, q', lq', dq, step⟩ := F.common_reduction hp hK h ht diff hit
      obtain ⟨c, _, cover⟩ := ih h q lq q' lq' dq
      obtain ⟨d, ld, at_t, keep⟩ := slot_replace hp hK (succ_le_iff_lt.mp h) ht c
      refine ⟨d, ld, ?_⟩
      intro x hx e
      by_cases xt : x = t
      · exact ⟨n, lt_succ_iff_le.mpr le_rfl, at_t.trans xt.symm⟩
      obtain ⟨j, hj, hjx⟩ := cover x hx (step x hx e xt)
      exact ⟨j, lt_succ_iff_le.mpr hj.le, (keep j hj).trans hjx⟩
    · exact ⟨0, hK.range_pos, fun x hx e => (meet ⟨x, hx, e⟩).elim⟩

end WordField

end RootCover

section PolynomialAgreement

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K n a b t X : V} {d : ℕ}

theorem count_singleton (ht : t < p) : CountOf p (fun x => x = t) 1 := by
  have h := sum_single (f := fun x => (truthBit (x = t) : V)) ht
    (fun i _ ne => by simp [truthBit, ne])
  simpa only [CountOf, truthBit, ite_true] using h

/-- The canonical polynomial codes have n+1 slots even when the leading
coefficient vanishes. No external finiteness of the field is assumed. -/
theorem WordField.polynomial_agreement (F : WordField p)
    (hp : Exponential w p) (hK : Exponential (w*(n+1)) K)
    (room : CountRoom X d) (short : p ≤ (log X)^d) (hn : n ≤ (log X)^d)
    (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    ∃ r ≤ n, CountOf p (F.Common w K (n+1) a b) r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have diff : Different w p (n+1) a b := by
    by_contra nodiff
    exact ne (slot_ext hp hK ha hb (fun i hi => of_not_not fun e => nodiff ⟨i, hi, e⟩))
  obtain ⟨c, _, cover⟩ := F.root_cover hp hK le_rfl a ha b hb diff
  have defn : Relativized.level.DefinablePred (fun x => F.Common w K (n+1) a b x) := by definability
  obtain ⟨r, hr, _⟩ := count_exists (P := fun x => F.Common w K (n+1) a b x) room short
  let G := fun i x => x = slot w p c i
  have dg : Relativized.level.DefinableRel G := by unfold G; definability
  have bound := count_cover (G := G) (d := 1) room hn short
    (fun i _ => ⟨1, le_rfl, count_singleton (slot_lt hp c i)⟩) hr (by
      intro x hx hit
      obtain ⟨i, hi, eq⟩ := cover x hx hit
      exact ⟨i, hi, eq.symm⟩)
  exact ⟨r, by simpa using bound, hr⟩

end PolynomialAgreement

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
