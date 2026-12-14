import BoundedPrimes.Relativized.MatrixRows
import BoundedPrimes.Relativized.Totals
import BoundedPrimes.Relativized.Analysis
import BoundedPrimes.Relativized.Interpolation

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section FailureParts

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

def Miss (f : V → V) (G H : V → Prop) (w m P K n D y q : V) : Prop :=
  ∃ a < K, F.Restriction f w m P K n y q a ∧ ¬ F.Score G H w m P K n D y q a

def Rival (f : V → V) (G H : V → Prop) (w m P K n D y q c : V) : Prop :=
  ∃ a < K, F.Restriction f w m P K n y q a ∧ F.Competitor G H w m P K n D y q a c

lemma error_formulas (R S : V → V → Prop) [Relativized.level.DefinableRel R] [Relativized.level.DefinableRel S]
    (w K n : V) :
    Relativized.level.DefinablePred (fun q => ∃ a < K, R q a ∧ ¬ S q a) ∧
    Relativized.level.DefinableRel (fun q c => ∃ a < K, R q a ∧ ∃ e < K,
      e ≠ a ∧ S q e ∧ F.Common w K n a e c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor <;> definability

lemma fix_test (T : V → V → V → V → Prop) [Relativized.level.DefinableRel₄ T] (j y : V) :
    Relativized.level.DefinableRel (fun q e => T j y q e) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

theorem parts_defined (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (f : V → V) [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    (G H : V → V → Prop) [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H] (w m P K n D y j : V) :
    Relativized.level.DefinablePred (F.Miss f (G j) (H j) w m P K n D y) ∧
    Relativized.level.DefinableRel (F.Rival f (G j) (H j) w m P K n D y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ds := F.score_formula room short G H w m P K n D
  have dS : Relativized.level.DefinableRel (fun q e => F.Score (G j) (H j) w m P K n D y q e) :=
    fix_test (fun j y q e => F.Score (G j) (H j) w m P K n D y q e) j y
  have dR : Relativized.level.DefinableRel (fun q a => F.Restriction f w m P K n y q a) := by definability
  exact F.error_formulas w K n (R := fun q a => F.Restriction f w m P K n y q a)
    (S := fun q e => F.Score (G j) (H j) w m P K n D y q e)

end WordField

end FailureParts

section RivalChange

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem restriction_change (hp : Exponential w p) (hK : Exponential (w*n) K)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r)
    (sub : F.Substitute w n r a b) (scale : F.Rescale w m P c q z) (f : V → V) (y : V) :
    F.Restriction f w m P K n y z b ↔ F.Restriction f w m P K n y q a := by
  constructor
  · intro test u hu
    obtain ⟨t, ⟨ht, rfl⟩, _⟩ := F.solve_mul hc nc hu
    obtain ⟨x,hx,e,v⟩ := test t ht
    exact ⟨x,hx,(F.rescale_on_curve hp ht hc scale y x).mp e,
      (F.substitute_evaluation hp hK hc ht h sub _).mp v⟩
  · intro test t ht
    obtain ⟨x,hx,e,v⟩ := test _ (F.closed.mul_lt _ hc _ ht)
    exact ⟨x,hx,(F.rescale_on_curve hp ht hc scale y x).mpr e,
      (F.substitute_evaluation hp hK hc ht h sub _).mpr v⟩

theorem rival_change (hp : Exponential w p) (hK : Exponential (w*n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (hc : c < p) (nc : c ≠ 0) (scale : F.Rescale w m P c q z) (f : V → V)
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] (y D : V) :
    F.Rival f G H w m P K n D y q c ↔ F.Rival f G H w m P K n D y z 1 := by
  obtain ⟨r,_,h⟩ := F.weights_exist hp hK hc
  have perm := F.substitution_permutation hp hK hc nc h
  constructor
  · rintro ⟨a,ha,good,bad⟩
    obtain ⟨b,⟨hb,sub⟩,_⟩ := perm.forward a ha
    exact ⟨b,hb,(F.restriction_change hp hK hc nc h sub scale f y).mpr good,
      (F.competitor_change hp hK room short hc nc h ha hb sub scale G H y D).mpr bad⟩
  · rintro ⟨b,hb,good,bad⟩
    obtain ⟨a,⟨ha,sub⟩,_⟩ := perm.backward b hb
    exact ⟨a,ha,(F.restriction_change hp hK hc nc h sub scale f y).mp good,
      (F.competitor_change hp hK room short hc nc h ha hb sub scale G H y D).mp bad⟩

end WordField

end RivalChange

section ShortMass

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

lemma bit_matrix (P : V → V → Prop) [Relativized.level.DefinableRel P] :
    Graph₂ (fun i j => (truthBit (P i j) : V)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : Relativized.level.DefinablePred (fun z => P (π₁ z) (π₂ z)) := by definability
  apply (definable_pair_lift (bit_defined (fun z => P (π₁ z) (π₂ z)))).of_iff
  intro v
  simp

lemma Brief.transport (l : Brief m) {G : V → V → Prop} (perm : PermutationGraph m G)
    {P Q : V → Prop} (dp : Relativized.level.DefinablePred P)
    (e : ∀ i < m, ∀ j < m, G i j → (P i ↔ Q j)) : tally m P = tally m Q :=
  l.reindex l perm.formula (bit_defined P) perm.forward perm.backward
    (fun i hi j hj h => congrArg _ (propext (e i hi j hj h)))

theorem Brief.symmetry (l : Brief m) (r : Brief n)
    (P : V → V → Prop) [Relativized.level.DefinableRel P] (b : V)
    (eq : ∀ j < n, tally m (fun i => P i j) = b)
    (cap : ∀ i < m, tally n (P i) ≤ a) : n*b ≤ m*a := by
  have dp := bit_matrix P
  have e : total n (fun j => total m (fun i => truthBit (P i j))) = n*b :=
    ((sum_constant n b).congr (fun j hj => (eq j hj).symm)).total_eq
  rw [← e, ← l.swap r dp]
  exact (l.tot (r.family dp)).bound cap

lemma Brief.union_bound (l : Brief m) {P Q : V → Prop} (dp : Relativized.level.DefinablePred P)
    (dq : Relativized.level.DefinablePred Q) : tally m (fun i => P i ∨ Q i) ≤ tally m P + tally m Q := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have du : Relativized.level.DefinablePred (fun i => P i ∨ Q i) := by definability
  apply Sums.mono (l.choose_count _) (Sums.add (l.choose_count P) (l.choose_count Q))
  intro i _
  by_cases a : P i <;> by_cases b : Q i <;> simp [truthBit,a,b]

end ShortMass

section RivalAverage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

include F in
lemma nonzero_point {t : V} (ht : t < p-1) : 1+t < p ∧ 1+t ≠ 0 := by
  constructor
  · rw [add_comm]
    exact (add_lt_add_left ht 1).trans_eq (sub_add_self_of_le F.closed.size.le)
  · exact (pos_iff_one_le.mpr le_self_add).ne'

theorem rival_average (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hK : Exponential (w*n) K) (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (l : Brief (P*P)) (r : Brief (p-1)) (f : V → V) (G H : V → Prop)
    [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H]
    (dr : Relativized.level.DefinableRel (F.Rival f G H w m P K n D y))
    (cap : ∀ q < P*P, tally (p-1) (fun t => F.Rival f G H w m P K n D y q (1+t)) ≤ b) :
    (p-1)*tally (P*P) (fun q => F.Rival f G H w m P K n D y q 1) ≤ P*P*b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : Relativized.level.DefinableRel (fun q t => F.Rival f G H w m P K n D y q (1+t)) := by definability
  apply l.symmetry r (fun q t => F.Rival f G H w m P K n D y q (1+t)) _ _ cap
  intro t ht
  obtain ⟨hc,nc⟩ := F.nonzero_point ht
  apply l.transport (F.rescale_permutation hp hP hc nc) (by definability)
  exact fun _ _ _ _ scale => F.rival_change hp hK room short hc nc scale f G H y D

end WordField

end RivalAverage

section FailureUnion

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem failure_union (hp : Exponential w p) (hP : Exponential (w*m) P)
    (l : Brief (P*P)) (f : V → V) (G H : V → V → Prop)
    (dm : Relativized.level.DefinablePred (F.Miss f (G j) (H j) w m P K n D y))
    (dr : Relativized.level.DefinableRel (F.Rival f (G j) (H j) w m P K n D y)) :
    tally (P*P) (F.Failure f G H w m P K n D j y) ≤
      tally (P*P) (F.Miss f (G j) (H j) w m P K n D y) +
      tally (P*P) (fun q => F.Rival f (G j) (H j) w m P K n D y q 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have perm := F.anchor_permutation hp hP F.closed.size one_ne_zero y
  have de : Relativized.level.DefinablePred (fun q => F.Rival f (G j) (H j) w m P K n D y q 1) := by definability
  apply le_trans _ (l.union_bound dm de)
  apply le_of_eq
  symm
  apply l.transport perm (by definability)
  intro q hq z hz eq
  constructor
  · rintro (⟨a,ha,e,miss⟩ | ⟨a,ha,e,rival⟩)
    · exact ⟨q,hq,eq,a,ha,e,.inl miss⟩
    · exact ⟨q,hq,eq,a,ha,e,.inr rival⟩
  · rintro ⟨v,hv,map,a,ha,e,h⟩
    have := (perm.backward z hz).unique ⟨hv,map⟩ ⟨hq,eq⟩
    subst v
    exact h.imp (fun miss => ⟨a,ha,e,miss⟩) (fun rival => ⟨a,ha,e,rival⟩)

end WordField

end FailureUnion

section RateArithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s h H D R U W T A B : V} {d C : ℕ}

lemma error_coefficient (high : 1 < H) (small : h < H) : 128 + 32*h < H^8 := by
  have two := one_lt_iff_two_le.mp high
  have e : (128 : V) ≤ 64*H :=
    le_trans (show (128 : V) ≤ 64*2 by exact le_of_eq (by grind)) (Arithmetic.mul_le_mul_left two)
  have f : 32*h < 64*H := (mul_lt_mul_of_pos_left small (show (0 : V) < 32 by simpa using (Nat.cast_lt (α := V)).mpr (by decide : 0 < 32))).trans_le
    (Arithmetic.mul_le_mul_right (show (32 : V) ≤ 64 by simpa using (Nat.cast_le (α := V)).mpr (by decide : 32 ≤ 64)))
  have g : (128 : V) ≤ H^7 := le_trans (show (128 : V) ≤ 2^7 by exact le_of_eq (by grind))
    (pow_le_pow_left₀ (Arithmetic.zero_le _) two 7)
  calc
    _ < 64*H + 64*H := add_lt_add_of_le_of_lt e f
    _ = 128*H := by grind
    _ ≤ H^7*H := Arithmetic.mul_le_mul_right g
    _ = H^8 := (pow_succ _ 7).symm

lemma DecoderScale.rate_room (S : DecoderScale X C d s w p K) :
    (log X)^12*(8*(4*(log X)^d)^2+2*curveDegree s*(4*(log X)^d)^2) ≤ p-1 := by
  have pos := zero_lt_one.trans S.high
  have less :
      (log X)^12*(8*(4*(log X)^d)^2+2*curveDegree s*(4*(log X)^d)^2) < p := by
    calc
      _ = ((log X)^d)^2*(log X)^12*(128+32*curveDegree s) := by grind
      _ < ((log X)^d)^2*(log X)^12*(log X)^8 :=
        mul_lt_mul_of_pos_left (error_coefficient S.high S.degree_small)
          (mul_pos (pow_pos (pow_pos pos d) 2) (pow_pos pos 12))
      _ = (log X)^(fieldExponent d) := by
        rw [← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm d]
        rfl
      _ ≤ p := S.lower
  apply (add_le_add_iff_right (1 : V)).mp
  rw [sub_add_self_of_le (pos_iff_one_le.mp S.alphabet.range_pos)]
  exact succ_le_iff_lt.mpr less

lemma combine_errors (nz : 0 < T) (room : H*(A+B) ≤ T) (union : W ≤ U+D)
    (miss : T*U ≤ R*A) (rival : T*D ≤ R*B) : H*W ≤ R := by
  apply (mul_le_mul_iff_right₀ nz).mp
  calc
    _ = H*(T*W) := by ac_rfl
    _ ≤ H*(T*(U+D)) := Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left union)
    _ = H*(T*U+T*D) := by rw [mul_add T]
    _ ≤ H*(R*A+R*B) := Arithmetic.mul_le_mul_left (add_le_add miss rival)
    _ = H*(A+B)*R := by grind
    _ ≤ T*R := Arithmetic.mul_le_mul_right room

end RateArithmetic

section UniqueRestriction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S

lemma point_power : Exponential (w*32) (p^32) := by
  simpa only [Nat.cast_ofNat] using power_scale S.alphabet 32

lemma sample_brief : Brief (p^32*p^32) := by
  rw [← pow_add]
  exact brief_of_bound S.sample_short.2

lemma tail_brief : Brief (p-1) := (brief_of_bound S.field_short).mono (sub_le_self p 1)

lemma degree_lt_field : curveDegree s < p := by
  exact S.degree_small.trans_le (le_trans (by
    simpa using pow_le_pow_right₀ S.high.le
      (show 1 ≤ fieldExponent d by unfold fieldExponent; omega)) S.lower)

theorem restriction_unique {f : V → V} (small : ∀ x < p^32, f x < p)
    (ha : a < K) (hb : b < K)
    (ra : F.Restriction f w 32 (p^32) K (curveDegree s+1) y q a)
    (rb : F.Restriction f w 32 (p^32) K (curveDegree s+1) y q b) : a = b := by
  by_contra ne
  obtain ⟨r,hr,count⟩ := S.agreement F ha hb ne
  have eq : r = p*1 := Sums.unique count ((sum_constant p 1).congr (by
    intro t ht
    obtain ⟨x,hx,cx,va⟩ := ra t ht
    obtain ⟨z,hz,cz,vb⟩ := rb t ht
    have := (F.curve_value S.alphabet S.point_power ht y (q%(p^32)) (q/(p^32))).unique
      ⟨hz,cz⟩ ⟨hx,cx⟩
    subst z
    have e : F.Common w K (curveDegree s+1) a b t := ⟨_,small _ hx,va,vb⟩
    simp [truthBit,e]))
  rw [mul_one] at eq
  exact (hr.trans_lt S.degree_lt_field).ne eq

end DecoderScale

end UniqueRestriction

section LocalBounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

def ListBound (X : V) (d : ℕ) (s w K : V) : Prop :=
  ∀ (G H : V → Prop), Relativized.level.DefinablePred G → Relativized.level.DefinablePred H →
    ∀ y q a, a < K →
    tally (p-1) (fun t => F.Competitor G H w 32 (p^32) K (curveDegree s+1)
      (4*(log X)^d) y q a (1+t)) ≤ 2*curveDegree s*(4*(log X)^d)^2

def MissBound (X : V) (d : ℕ) (s w K : V) : Prop :=
  ∀ (f : V → V), Bounded₁ f → Relativized.level.DefinableFunction₁ f → (∀ x < p^32, f x < p) →
    ∀ (G H : V → Prop), Relativized.level.DefinablePred G → Relativized.level.DefinablePred H →
    Advantage (F.Encoded f (p^32)) G H (p^33) ((log X)^d) 1 →
    ∀ y, (p-1)*tally (p^32*p^32)
      (F.Miss f G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y) ≤
      p^32*p^32*(8*(4*(log X)^d)^2)

end WordField

theorem DecoderScale.rivals (S : DecoderScale X C d s w p K) (F : WordField p)
    (lists : F.ListBound X d s w K) (f : V → V) (small : ∀ x < p^32, f x < p)
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H]
    (dr : Relativized.level.DefinableRel (F.Rival f G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y))
    (existsTrue : ∀ q < p^32*p^32, ∃ a < K, F.Restriction f w 32 (p^32) K (curveDegree s+1) y q a) :
    (p-1)*tally (p^32*p^32) (fun q =>
      F.Rival f G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q 1) ≤
        p^32*p^32*(2*curveDegree s*(4*(log X)^d)^2) := by
  apply F.rival_average S.alphabet S.point_power S.power S.room S.test_short
    S.sample_brief S.tail_brief f G H dr
  intro q hq
  obtain ⟨a,ha,ra⟩ := existsTrue q hq
  apply le_trans _ (lists G H inferInstance inferInstance y q a ha)
  apply le_of_eq
  congr 1
  funext t
  apply propext
  constructor
  · rintro ⟨b,hb,rb,hit⟩
    have := S.restriction_unique F small ha hb ra rb
    subst b
    exact hit
  · exact fun hit => ⟨a,ha,ra,hit⟩

end LocalBounds

section SectionSixBounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s n : V} {d C : ℕ}

lemma tail_positive (hp : 1 < p) : 0 < p-1 := by
  apply (add_lt_add_iff_right (1 : V)).mp
  rwa [zero_add, sub_add_self_of_le hp.le]

theorem DecoderScale.rate (S : DecoderScale X C d s w p K) (F : WordField p)
    (miss : F.MissBound X d s w K) (lists : F.ListBound X d s w K) (loc : V → V) :
    F.RateBound X C d s w K loc := by
  intro f Y bf df table G H dG dH j adv i hi
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let y := loc i
  have g : Relativized.level.DefinablePred (fun x => G j x) := by definability
  have h : Relativized.level.DefinablePred (fun x => H j x) := by definability
  have failed := F.failure_formula S.room S.test_short f G H w 32 (p^32) K
    (curveDegree s+1) (4*(log X)^d)
  have dy : Relativized.level.DefinablePred (fun z =>
      F.Failure f G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) j y z) := by definability
  obtain ⟨dm,dr⟩ := F.parts_defined S.room S.test_short f G H w 32 (p^32) K
    (curveDegree s+1) (4*(log X)^d) y j
  refine ⟨_,S.sample_brief.choose_count (fun z =>
    F.Failure f G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) j y z),?_⟩
  exact combine_errors (tail_positive F.closed.size) S.rate_room
    (F.failure_union S.alphabet S.point_power S.sample_brief f G H dm dr)
    (miss f bf df table.1 _ _ g h adv y)
    (S.rivals F lists f table.1 _ _ dr (table.2.2.2 i hi))

def LocalBounds (X : V) (C d : ℕ) : Prop :=
  ∀ s w p K, DecoderScale X C d s w p K → ∀ F : WordField p,
    F.MissBound X d s w K ∧ F.ListBound X d s w K

theorem LocalBounds.curves (h : LocalBounds X C d) : CurveInputs X C d := by
  intro s w p K S F
  obtain ⟨miss,lists⟩ := h s w p K S F
  exact ⟨gridLocation s p 32,inferInstance,inferInstance,S.interpolation F,S.rate F miss lists _⟩

theorem section_six_from_bounds (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V)*log X) (first : LocalBounds X C (d+10)) (second : LocalBounds X C d) :
    ∃ N D, Exponential n N ∧ N ≤ X^C ∧ 0 < D ∧
      D ≤ (log X)^(d+10+2*firstScale (decoderWidth (d+10))) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D ((log X)^d) r :=
  section_six_from_curves C d hc large length first.curves second.curves

end SectionSixBounds

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
