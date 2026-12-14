import BoundedPrimes.Relativized.Designs
import BoundedPrimes.Quadratic

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

@[elab_as_elim]
theorem order_induction {P : V → Prop} (d : Relativized.level.DefinablePred P)
    (ind : ∀ a, (∀ b < a, P b) → P a) : ∀ a, P a := by
  intro a
  by_contra h
  obtain ⟨b,hb,least⟩ := Relativized.least_number
    (P := fun i => ¬P i) (FunctionGraph.neg d) h
  exact hb (ind b (fun j hj => Classical.byContradiction (least j hj)))

private lemma equal_digit {i j x y : V} (h : digit i x = 1 ↔ digit j y = 1) :
    digit i x = digit j y := by
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with l | l <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j y) with r | r <;>
    simp_all

end

section Pools

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {k Q L A m n c d x : V}

def InPool (k Q n c x : V) : Prop := ∃ i < n, slot k Q c i = x

instance pool_defined (k Q : V) : Relativized.level.DefinableRel₃ (InPool k Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold InPool
  definability

theorem pool_single (k : V) (hx : x < Q) (v : V) :
    InPool k Q 1 x v ↔ x = v := by
  have zero : slot k Q x 0 = x := by
    rw [slot_eq (show Exponential (k*0) (1 : V) by simp), div_one, mod_eq_self_of_lt hx]
  constructor
  · rintro ⟨i, hi, e⟩
    have eq : i = 0 := le_antisymm (lt_succ_iff_le.mp (by simpa using hi : i < 0+1))
      (Arithmetic.zero_le _)
    rwa [eq, zero] at e
  · exact fun eq => ⟨0, zero_lt_one, zero.trans eq⟩

/-- Concatenation is performed by bounded comprehension from the two
old arrays. The same rule works for nonstandard lengths. -/
theorem pool_union (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (le : m+n ≤ L) (c d : V) :
    ∃ z < A, ∀ v, InPool k Q (m+n) z v ↔ InPool k Q m c v ∨ InPool k Q n d v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨B, lb, hb⟩ := place_exists ha le
  let F := fun i y => (i < m ∧ y = slot k Q c i) ∨ (m ≤ i ∧ y = slot k Q d (i-m))
  have df : Relativized.level.DefinableRel F := by unfold F; definability
  have total (i : V) (_ : i < m+n) : ∃ y < Q, F i y := by
    rcases lt_or_ge i m with l | l
    · exact ⟨_, slot_lt hq c i, Or.inl ⟨l, rfl⟩⟩
    · exact ⟨_, slot_lt hq d (i-m), Or.inr ⟨l, rfl⟩⟩
  obtain ⟨z, lz, bits⟩ := slot_pack hq hb total
  refine ⟨z, lt_of_lt_of_le lz lb, ?_⟩
  intro v
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases bits i hi with ⟨h, e⟩ | ⟨h, e⟩
    · exact Or.inl ⟨i, h, e.symm⟩
    · exact Or.inr ⟨i-m, (Arithmetic.tsub_lt_iff_left h).mpr (by rwa [add_comm]), e.symm⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · have l := lt_of_lt_of_le hi (show m ≤ m+n from le_self_add)
      exact ⟨i, l, ((bits i l).resolve_right (fun h => hi.not_ge h.1)).2⟩
    · have l := add_lt_add_right hi m
      have e := ((bits (m+i) l).resolve_left (fun h => h.1.not_ge le_self_add)).2
      exact ⟨m+i, l, by rwa [add_tsub_cancel_left] at e⟩

end Pools

section Certificates

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

abbrev Inference (V : Type*) := (V → Prop) → V → Prop

def PositiveRule (R : Inference V) : Prop :=
  ∀ {P Q : V → Prop}, (∀ x, P x → Q x) → ∀ v, R P v → R Q v

def Stored (k Q A n : V) (P : V → Prop) : Prop :=
  ∃ l ≤ n, ∃ c < A, P = InPool k Q l c

def Justified (R : Inference V) (P : V → Prop) : Prop := ∀ v, P v → R P v

def Supports (R : Inference V) (k Q A n : V) (P : V → Prop) : Prop :=
  ∃ F, Stored k Q A n F ∧ Justified R F ∧ ∀ x, P x → F x

def Certified (R : Inference V) (k Q A n v : V) : Prop :=
  ∃ l ≤ n, ∃ c < A, (∀ i < l, R (InPool k Q l c) (slot k Q c i)) ∧ InPool k Q l c v

variable {k Q A L m n v : V} {P F : V → Prop} {R : Inference V}

theorem certified_iff :
    Certified R k Q A n v ↔ Supports R k Q A n (fun x => v = x) := by
  constructor
  · rintro ⟨l, hl, c, hc, ok, hit⟩
    refine ⟨_, ⟨l, hl, c, hc, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ok i hi
    · rintro _ rfl
      exact hit
  · rintro ⟨_, ⟨l, hl, c, hc, rfl⟩, ok, hit⟩
    exact ⟨l, hl, c, hc, fun i hi => ok _ ⟨i, hi, rfl⟩, hit _ rfl⟩

lemma Stored.union (hp : Stored k Q A m P) (hf : Stored k Q A n F)
    (hq : Exponential k Q) (ha : Exponential (k*L) A) (le : m+n ≤ L) :
    Stored k Q A (m+n) (fun v => P v ∨ F v) := by
  obtain ⟨s, hs, c, _, rfl⟩ := hp
  obtain ⟨t, ht, d, _, rfl⟩ := hf
  have len := add_le_add hs ht
  obtain ⟨z, hz, eq⟩ := pool_union hq ha (len.trans le) c d
  exact ⟨_, len, z, hz, funext (fun x => propext (eq x).symm)⟩

lemma Stored.single (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (le : 1 ≤ L) (hv : v < Q) : Stored k Q A 1 (fun x => v = x) := by
  have l : Q ≤ A := hq.monotone_le ha (le_mul_self_of_pos_right (pos_iff_one_le.mpr le))
  exact ⟨1, le_rfl, v, lt_of_lt_of_le hv l, funext (fun x => propext (pool_single k hv x).symm)⟩

lemma Supports.union (hp : Supports R k Q A m P) (hf : Supports R k Q A n F)
    (mono : PositiveRule R) (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (le : m+n ≤ L) : Supports R k Q A (m+n) (fun v => P v ∨ F v) := by
  obtain ⟨P', sp, lp, cp⟩ := hp
  obtain ⟨F', sf, lf, cf⟩ := hf
  refine ⟨_, sp.union sf hq ha le, ?_, fun x h => h.imp (cp x) (cf x)⟩
  intro x h
  exact h.elim (fun a => mono (fun _ => Or.inl) _ (lp _ a))
    (fun a => mono (fun _ => Or.inr) _ (lf _ a))

lemma Supports.append (hp : Supports R k Q A m P)
    (mono : PositiveRule R) (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (le : m+1 ≤ L) (hv : v < Q) (step : R P v) :
    Certified R k Q A (m+1) v := by
  obtain ⟨F', sf, lf, cf⟩ := hp
  rw [certified_iff]
  refine ⟨_, sf.union (Stored.single hq ha (le_trans le_add_self le) hv) hq ha le,
    ?_, fun _ => Or.inr⟩
  rintro x (h | rfl)
  · exact mono (fun _ => Or.inl) _ (lf _ h)
  · exact mono (fun i a => Or.inl (cf i a)) _ step

theorem Certified.reason (hv : Certified R k Q A n v) (mono : PositiveRule R) :
    R (Certified R k Q A n) v := by
  obtain ⟨l, hl, c, hc, h, i, hi, rfl⟩ := hv
  exact mono (fun _ a => ⟨l, hl, c, hc, h, a⟩) _ (h i hi)

lemma Certified.weaken (h : Certified R k Q A m v) (le : m ≤ n) : Certified R k Q A n v := by
  obtain ⟨l, hl, rest⟩ := h
  exact ⟨l, hl.trans le, rest⟩

end Certificates

section FieldXor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p k i x y : V}

noncomputable def fieldAdd (p x y : V) := xorWord (log p) p x y

theorem field_add_defined : Graph₃ (fieldAdd : V → V → V → V) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel₄ (fun z p x y : V => XorSpec (log p) (p+x) y z) := by
    unfold XorSpec
    definability
  have cap : Graph₃ (fun p x (_ : V) => level (p+x)) := by definability
  obtain ⟨b, hb⟩ := cap.1
  exact ⟨⟨b, fun v => (xor_spec _ _ _).1.le.trans (hb v)⟩,
    d.of_iff (fun _ => xor_graph _ _ _ _)⟩

instance field_add_bounded : Bounded₃ (fieldAdd : V → V → V → V) :=
  field_add_defined.1

instance field_add_definable : Relativized.level.DefinableFunction₃ (fieldAdd : V → V → V → V) :=
  field_add_defined.2

theorem field_add_spec (hp : Exponential k p) (hx : x < p) (y : V) :
    fieldAdd p x y < p ∧ ∀ i < k, (digit i (fieldAdd p x y) = 1 ↔ digit i x ≠ digit i y) := by
  rw [fieldAdd, hp.log_eq_of_exp]
  exact xor_bits hp hx y

lemma digit_mod_field (hp : Exponential k p) (hi : i < k) (x : V) :
    digit i (x%p) = digit i x := by
  obtain ⟨u, ⟨_, hu⟩, _⟩ := power_initial_segment hp hi.le
  have dvd := hu.succ.range_pow2.dvd_of_le hp.range_pow2
    (hu.succ.monotone_le hp (succ_le_iff_lt.mpr hi))
  apply equal_digit
  rw [digit_eq hu, digit_eq hu, ← LenBit.iff_rem, ← LenBit.iff_rem, LenBit.mod dvd]

lemma digit_div_field (hp : Exponential k p) (hi : i < k) (x : V) :
    digit i (x/p) = digit (k+i) x := by
  obtain ⟨u, ⟨_, hu⟩, _⟩ := power_initial_segment hp hi.le
  rw [digit_eq hu, digit_eq (hp.add_mul hu), Arithmetic.div_mul]

theorem field_add_coords (hp : Exponential k p) (hx : x < p*p) (y : V) :
    fieldAdd (p*p) x y % p = fieldAdd p (x%p) (y%p) ∧
    fieldAdd (p*p) x y / p = fieldAdd p (x/p) (y/p) := by
  obtain ⟨lt, bits⟩ := field_add_spec (hp.add_mul hp) hx y
  have lo := field_add_spec hp (mod_lt x hp.range_pos) (y%p)
  have hi := field_add_spec hp (show x/p < p from div_lt_of_lt_mul hx) (y/p)
  constructor
  · apply word_ext hp (mod_lt _ hp.range_pos) lo.1
    intro i l
    rw [digit_mod_field hp l, bits _ (lt_of_lt_of_le l le_self_add), lo.2 _ l,
      digit_mod_field hp l, digit_mod_field hp l]
  · apply word_ext hp (div_lt_of_lt_mul lt) hi.1
    intro i l
    rw [digit_div_field hp l, bits _ (add_lt_add_right l _), hi.2 _ l,
      digit_div_field hp l, digit_div_field hp l]

end FieldXor

section ProductRule

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

noncomputable def claimWord (p x y z : V) := ⟪⟪p,x⟫,⟪y,z⟫⟫

noncomputable def recombine (q a b c d e : V) :=
  fieldAdd q a e + q * fieldAdd q (fieldAdd q b c) d

def Subproducts (P : V → Prop) (q x y z : V) : Prop :=
  ∃ a < q, ∃ b < q, ∃ c < q, ∃ d < q, ∃ e < q,
    P (claimWord q (x%q) (y%q) a) ∧ P (claimWord q (x%q) (y/q) b) ∧
    P (claimWord q (x/q) (y%q) c) ∧ P (claimWord q (x/q) (y/q) d) ∧
    P (claimWord q (q/2) d e) ∧ z = recombine q a b c d e

def ProductStep (P : V → Prop) (p x y z : V) : Prop :=
  (p = 2 ∧ z = x*y) ∨ ∃ q ≤ p, 1 < q ∧ q*q = p ∧ Subproducts P q x y z

def productRule : Inference V := fun P r =>
  ProductStep P (π₁ (π₁ r)) (π₂ (π₁ r)) (π₁ (π₂ r)) (π₂ (π₂ r))

theorem rule_at (P : V → Prop) (p x y z : V) :
    productRule P (claimWord p x y z) ↔ ProductStep P p x y z := by
  simp [productRule, claimWord]

theorem product_positive : PositiveRule (productRule (V := V)) := by
  intro P Q le r h
  unfold productRule ProductStep at *
  rcases h with base | ⟨q, l, pos, sq, a, ha, b, hb, c, hc, d, hd, e, he, u, v, w, s, t, z⟩
  · exact Or.inl base
  · exact Or.inr ⟨q, l, pos, sq, a, ha, b, hb, c, hc, d, hd, e, he,
      le _ u, le _ v, le _ w, le _ s, le _ t, z⟩

lemma pair_fits {B x y : V} (hx : x < B) (hy : y < B) : ⟪x,y⟫ < B^2 := by
  rw [sq]
  rcases lt_or_ge x y with h | h
  · rw [show ⟪x,y⟫ = y*y+x by simp [pair, h]]
    exact lt_of_le_of_lt (add_le_add_left (show y*y ≤ B*y from Arithmetic.mul_le_mul_right hy.le) x)
      (by rw [add_comm]; exact pack_lt hx hy)
  · rw [show ⟪x,y⟫ = x*x+x+y by simp [pair, h.not_gt]]
    have bound : x*x+x ≤ B*x := by
      simpa only [add_mul, one_mul] using
        (show (x+1)*x ≤ B*x from Arithmetic.mul_le_mul_right (succ_le_iff_lt.mpr hx))
    exact lt_of_le_of_lt (add_le_add_left bound y) (by rw [add_comm]; exact pack_lt hy hx)

lemma claim_fits {p x y z B : V} (hp : p < B) (hx : x < B) (hy : y < B) (hz : z < B) :
    claimWord p x y z < B^4 := by
  rw [pow_four_eq_sq_sq]
  exact pair_fits (pair_fits hp hx) (pair_fits hy hz)

end ProductRule

section ProductFormula

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

def Gate (k Q l c q r : V) : Prop :=
  Subproducts (InPool k Q l c) q (π₂ (π₁ r)) (π₁ (π₂ r)) (π₂ (π₂ r))

def Reason (k Q l c r : V) : Prop := productRule (InPool k Q l c) r

def CheckProduct (k Q A n r : V) : Prop := Certified productRule k Q A n r

set_option maxHeartbeats 1500000 in
instance gate_defined (k Q : V) : Relativized.level.DefinableRel₄ (Gate k Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Gate Subproducts claimWord recombine
  definability

instance reason_defined (k Q : V) : Relativized.level.DefinableRel₃ (Reason k Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change Relativized.level.DefinableRel₃ (fun l c r =>
    ((π₁ (π₁ r) = 2 ∧ π₂ (π₂ r) = π₂ (π₁ r) * π₁ (π₂ r)) ∨
    ∃ q ≤ π₁ (π₁ r), 1 < q ∧ q*q = π₁ (π₁ r) ∧ Gate k Q l c q r))
  definability

instance check_product_defined (k Q A : V) : Relativized.level.DefinableRel (CheckProduct k Q A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  change Relativized.level.DefinableRel (fun n v => ∃ l ≤ n, ∃ c < A,
    (∀ i < l, Reason k Q l c (slot k Q c i)) ∧ InPool k Q l c v)
  definability

def ProductAt (k Q A n p x y z : V) : Prop := CheckProduct k Q A n (claimWord p x y z)

instance product_at_defined (k Q A n : V) : Relativized.level.DefinableRel₄ (ProductAt k Q A n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ProductAt claimWord
  definability

end ProductFormula

section ProductUnique

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p q x y z u k Q A n : V}

lemma half_below (h : 0 < q) : q/2 < q :=
  div_lt_of_lt_mul (by rw [mul_comm]; exact lt_mul_of_one_lt_left h one_lt_two)

lemma above_two (h : 1 < q) : 2 < q*q :=
  lt_of_le_of_lt (one_lt_iff_two_le.mp h)
    (lt_mul_of_one_lt_left (zero_lt_one.trans h) h)

def Functional (F : V → V → V → Prop) (q : V) : Prop :=
  ∀ x < q, ∀ y < q, ∀ z < q, ∀ u < q, F x y z → F x y u → z = u

lemma subproducts_unique {P : V → Prop}
    (un : Functional (fun x y z => P (claimWord q x y z)) q)
    (hq : 1 < q) (hx : x < q*q) (hy : y < q*q)
    (hz : Subproducts P q x y z) (hu : Subproducts P q x y u) : z = u := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, i, j, l, m, o, rfl⟩ := hz
  obtain ⟨a', ha', b', hb', c', hc', d', hd', e', he', i', j', l', m', o', rfl⟩ := hu
  have pos := zero_lt_one.trans hq
  have xl := mod_lt x pos
  have yl := mod_lt y pos
  have xr : x/q < q := div_lt_of_lt_mul hx
  have yr : y/q < q := div_lt_of_lt_mul hy
  have eq := un _ xr _ yr _ hd _ hd' m m'
  subst d'
  rw [un _ xl _ yl _ ha _ ha' i i', un _ xl _ yr _ hb _ hb' j j',
    un _ xr _ yl _ hc _ hc' l l', un _ (half_below pos) _ hd _ he _ he' o o']

theorem product_unique (k Q A n p : V) : Functional (ProductAt k Q A n p) p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Functional
  induction p using order_induction
  · definability
  case ind p ih =>
    intro x hx y hy z _ u _ hz hu
    have facts {v : V} (h : ProductAt k Q A n p x y v) :
        ProductStep (Certified productRule k Q A n) p x y v :=
      (rule_at _ _ _ _ _).mp (Certified.reason h product_positive)
    rcases facts hz with ⟨a, eq⟩ | ⟨q, _, hq, sq, step⟩ <;>
      rcases facts hu with ⟨b, eq'⟩ | ⟨q', _, hq', sq', step'⟩
    · exact eq.trans eq'.symm
    · exact ((above_two hq').ne (a.symm.trans sq'.symm)).elim
    · exact ((above_two hq).ne (b.symm.trans sq.symm)).elim
    · have eq : q = q' := le_antisymm (Arithmetic.sq_le_sq.mp (by rw [_root_.sq, _root_.sq, sq, sq']))
        (Arithmetic.sq_le_sq.mp (by rw [_root_.sq, _root_.sq, sq, sq']))
      subst q'
      subst p
      exact subproducts_unique (ih q (lt_mul_of_one_lt_left (zero_lt_one.trans hq) hq))
        hq hx hy step step'

end ProductUnique

section FiveCalls

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {k Q A L m a b c d e v : V} {R : Inference V}

lemma certificate_unit (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (le : 1 ≤ L) (hv : v < Q) (step : R (fun x => v = x) v) :
    Certified R k Q A 1 v := by
  rw [certified_iff]
  exact ⟨_, Stored.single hq ha le hv, fun _ eq => eq ▸ step, fun _ h => h⟩

lemma certificate_five (mono : PositiveRule R) (hq : Exponential k Q)
    (ha : Exponential (k*L) A) {N : V} (le : N ≤ L)
    (fit : m+m+(m+m)+m+1 ≤ N)
    (ua : Certified R k Q A m a) (ub : Certified R k Q A m b)
    (uc : Certified R k Q A m c) (ud : Certified R k Q A m d)
    (ue : Certified R k Q A m e) (hv : v < Q)
    (step : R (fun x => (((a=x ∨ b=x) ∨ (c=x ∨ d=x)) ∨ e=x)) v) :
    Certified R k Q A N v := by
  have lim := fit.trans le
  have h₅ := le_trans le_self_add lim
  have h₄ := le_trans le_self_add h₅
  have h₂ := le_trans le_self_add h₄
  have f := (certified_iff.mp ua).union (certified_iff.mp ub) mono hq ha h₂
  have g := (certified_iff.mp uc).union (certified_iff.mp ud) mono hq ha h₂
  have s := (f.union g mono hq ha h₄).union (certified_iff.mp ue) mono hq ha h₅
  exact (s.append mono hq ha lim hv step).weaken fit

lemma five_calls_fit (pos : 0 < m) :
    m^3+m^3+(m^3+m^3)+m^3+1 ≤ (m+m)^3 := by
  let z := m^3
  have one : 1 ≤ z := pos_iff_one_le.mp (pow_pos pos _)
  have f : (m+m)^3 = z+z+(z+z)+(z+z+(z+z)) := by
    unfold z
    rw [pow_succ (m+m) 2, sq, pow_succ m 2, sq]
    simp only [add_mul, mul_add]
  rw [f, add_assoc (m^3+m^3+(m^3+m^3))]
  exact add_le_add_right ((add_le_add_right one z).trans le_self_add) _

lemma recombine_small {q : V} (hp : Pow2 q) (ha : a < q) (hb : b < q) :
    recombine q a b c d e < q*q := by
  have ex := exponential_of_pow2 hp
  exact pack_lt (field_add_spec ex ha e).1
    (field_add_spec ex (field_add_spec ex hb c).1 d).1

def HasProducts (k Q A n p : V) : Prop :=
  ∀ x < p, ∀ y < p, ∃ z < p, ProductAt k Q A n p x y z

instance has_products_defined (k Q A : V) :
    Relativized.level.DefinableRel (HasProducts k Q A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold HasProducts ProductAt
  definability

end FiveCalls

section ProductTotal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {k Q A L H p x y q w : V}

theorem extend_products (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (pq : Pow2 q) (gt : 1 < q) (h : 0 < w) (le : (w+w)^3 ≤ L)
    (room : ∀ a b c, a < q*q → b < q*q → c < q*q → claimWord (q*q) a b c < Q)
    (prev : HasProducts k Q A (w^3) q) :
    HasProducts k Q A ((w+w)^3) (q*q) := by
  intro x hx y hy
  have xl := mod_lt x pq.pos
  have yl := mod_lt y pq.pos
  have xr : x/q < q := div_lt_of_lt_mul hx
  have yr : y/q < q := div_lt_of_lt_mul hy
  obtain ⟨a, a₀, a₁⟩ := prev _ xl _ yl
  obtain ⟨b, b₀, b₁⟩ := prev _ xl _ yr
  obtain ⟨c, c₀, c₁⟩ := prev _ xr _ yl
  obtain ⟨d, d₀, d₁⟩ := prev _ xr _ yr
  obtain ⟨e, e₀, e₁⟩ := prev _ (half_below pq.pos) _ d₀
  have small := recombine_small (c := c) (d := d) (e := e) pq a₀ b₀
  refine ⟨_, small, certificate_five product_positive hq ha le (five_calls_fit h)
    a₁ b₁ c₁ d₁ e₁ (room x y _ hx hy small) ?_⟩
  rw [rule_at]
  refine Or.inr ⟨q, le_mul_self_of_pos_right pq.pos, gt, rfl, a, a₀, b, b₀, c, c₀, d, d₀, e, e₀,
    Or.inl (Or.inl (Or.inl rfl)), Or.inl (Or.inl (Or.inr rfl)), Or.inl (Or.inr (Or.inl rfl)),
    Or.inl (Or.inr (Or.inr rfl)), Or.inr rfl, rfl⟩

lemma one_bit_product (hx : x < 2) (hy : y < 2) : x*y < 2 := by
  have l : y ≤ 1 := lt_succ_iff_le.mp (by rwa [one_add_one_eq_two])
  exact lt_of_le_of_lt (by simpa using (Arithmetic.mul_le_mul_left (a := x) l) :
    x*y ≤ x) hx

theorem product_total (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (room : ∀ p ≤ H, ∀ x < p, ∀ y < p, ∀ z < p, claimWord p x y z < Q)
    (w : V) (pw : Pow2 w) (le : w^3 ≤ L) :
    ∀ p ≤ H, Exponential w p → HasProducts k Q A (w^3) p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert pw le
  induction w using order_induction
  · definability
  case ind w ih =>
    intro pw le p lp hp
    rcases Pow2.elim'.mp pw with rfl | ⟨_, u, rfl, pu⟩
    · have eq := hp.uniq Exponential.exponential_one_two
      subst p
      rw [one_pow] at le ⊢
      intro x hx y hy
      have l := one_bit_product hx hy
      exact ⟨_, l, certificate_unit hq ha le (room _ lp _ hx _ hy _ l)
        ((rule_at _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩))⟩
    · have lt := lt_mul_of_one_lt_left pu.pos one_lt_two
      have prev := ih u lt pu ((pow_le_pow_left₀ (Arithmetic.zero_le _) lt.le 3).trans le)
      obtain ⟨q, ⟨l, pe⟩, _⟩ := power_initial_segment hp lt.le
      have old := prev _ (l.trans lp) pe
      rw [two_mul] at hp le ⊢
      have eq := hp.uniq (pe.add_mul pe)
      subst p
      exact extend_products hq ha pe.range_pow2 (lt_of_le_of_lt (pos_iff_one_le.mp pu.pos) pe.lt)
        pu.pos le (fun a b c ha hb hc => room _ lp a ha b hb c hc) old

end ProductTotal

section ProductFunction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {k Q A L H p x y z : V}

def Answer (k Q A L z p x y : V) : Prop :=
  (x < p ∧ y < p ∧ z < p ∧ ProductAt k Q A L p x y z) ∨
  (¬(x < p ∧ y < p ∧ ∃ v < p, ProductAt k Q A L p x y v) ∧ z = 0)

lemma answer_unique (k Q A L p x y : V) : ∃! z, Answer k Q A L z p x y := by
  by_cases h : x < p ∧ y < p ∧ ∃ v < p, ProductAt k Q A L p x y v
  · obtain ⟨hx, hy, z, hz, ok⟩ := h
    refine ⟨_, Or.inl ⟨hx, hy, hz, ok⟩, ?_⟩
    rintro u (⟨_, _, hu, hit⟩ | ⟨no, _⟩)
    · exact product_unique k Q A L p _ hx _ hy _ hu _ hz hit ok
    · exact (no ⟨hx, hy, z, hz, ok⟩).elim
  · refine ⟨0, Or.inr ⟨h, rfl⟩, ?_⟩
    rintro u (⟨hx, hy, hu, hit⟩ | ⟨_, eq⟩)
    · exact (h ⟨hx, hy, _, hu, hit⟩).elim
    · exact eq

noncomputable def fieldMul (k Q A L p x y : V) :=
  Classical.choose! (answer_unique k Q A L p x y)

lemma product_graph (k Q A L z p x y : V) :
    z = fieldMul k Q A L p x y ↔ Answer k Q A L z p x y :=
  Classical.choose!_eq_iff_right _

instance field_mul_bounded (k Q A L : V) : Bounded₃ (fieldMul k Q A L) := by
  refine ⟨#0, ?_⟩
  intro v
  rcases (product_graph k Q A L _ (v 0) (v 1) (v 2)).mp rfl with ⟨_, _, lt, _⟩ | ⟨_, eq⟩
  · exact lt.le
  · rw [eq]; exact Arithmetic.zero_le _

instance field_mul_defined (k Q A L : V) : Relativized.level.DefinableFunction₃ (fieldMul k Q A L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel₄ (Answer k Q A L) := by unfold Answer; definability
  exact d.of_iff (fun _ => product_graph _ _ _ _ _ _ _ _)

lemma HasProducts.read (h : HasProducts k Q A L p) (hx : x < p) (hy : y < p) :
    fieldMul k Q A L p x y < p ∧ ProductAt k Q A L p x y (fieldMul k Q A L p x y) := by
  obtain ⟨z, l, hit⟩ := h x hx y hy
  rw [← (product_graph k Q A L z p x y).mpr (Or.inl ⟨hx, hy, l, hit⟩)]
  exact ⟨l, hit⟩

lemma product_base (h : HasProducts k Q A L 2) (hx : x < 2) (hy : y < 2) :
    fieldMul k Q A L 2 x y = x*y := by
  have f := (h.read hx hy).2
  rcases (rule_at _ _ _ _ _).mp (Certified.reason f product_positive)
    with ⟨_, e⟩ | ⟨q, _, hq, eq, _⟩
  · exact e
  · exact ((above_two hq).ne eq.symm).elim

noncomputable def quadProduct (M : V → V → V) (q x y : V) :=
  recombine q (M (x%q) (y%q)) (M (x%q) (y/q)) (M (x/q) (y%q))
    (M (x/q) (y/q)) (M (q/2) (M (x/q) (y/q)))

theorem product_step (h : HasProducts k Q A L (p*p)) (hp : 1 < p)
    (hx : x < p*p) (hy : y < p*p) :
    fieldMul k Q A L (p*p) x y = quadProduct (fieldMul k Q A L p) p x y := by
  have f := (h.read hx hy).2
  rcases (rule_at _ _ _ _ _).mp (Certified.reason f product_positive)
    with ⟨eq, _⟩ | ⟨q, _, _, eq, facts⟩
  · exact ((above_two hp).ne eq.symm).elim
  have same : q = p := le_antisymm (Arithmetic.sq_le_sq.mp (by rw [sq, sq, eq]))
    (Arithmetic.sq_le_sq.mp (by rw [sq, sq, eq]))
  subst q
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, i, j, l, m, o, last⟩ := facts
  have read {r s v : V} (hr : r < p) (hs : s < p) (hv : v < p)
      (hit : ProductAt k Q A L p r s v) : fieldMul k Q A L p r s = v :=
    ((product_graph _ _ _ _ _ _ _ _).mpr (Or.inl ⟨hr, hs, hv, hit⟩)).symm
  have pos := zero_lt_one.trans hp
  have xl := mod_lt x pos
  have yl := mod_lt y pos
  have xr : x/p < p := div_lt_of_lt_mul hx
  have yr : y/p < p := div_lt_of_lt_mul hy
  rw [last, quadProduct, read xl yl ha i, read xl yr hb j, read xr yl hc l, read xr yr hd m,
    read (half_below pos) hd he o]

end ProductFunction

section WordLaws

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

def WordEquations (p : V) (A M : V → V → V) : Prop :=
  (∀ a < p, A a 0 = a) ∧
  (∀ a < p, A a a = 0) ∧
  (∀ a < p, ∀ b < p, A a b = A b a) ∧
  (∀ a < p, ∀ b < p, ∀ d < p, A (A a b) d = A a (A b d)) ∧
  (∀ a < p, M a 0 = 0) ∧
  (∀ a < p, M a 1 = a) ∧
  (∀ a < p, ∀ b < p, M a b = M b a) ∧
  (∀ a < p, ∀ b < p, ∀ d < p, M (M a b) d = M a (M b d)) ∧
  (∀ a < p, ∀ b < p, ∀ d < p, M a (A b d) = A (M a b) (M a d)) ∧
  (∀ a < p, a ≠ 0 → ∃ b < p, M a b = 1) ∧
  ∀ a < p, A (M a a) a ≠ p/2

structure WordRange (p : V) (A M : V → V → V) : Prop where
  size : 1 < p
  add_lt : ∀ a < p, ∀ b < p, A a b < p
  mul_lt : ∀ a < p, ∀ b < p, M a b < p

abbrev FieldWord (p : V) := {x : V // x < p}

variable {p : V} {A M : V → V → V}

namespace WordRange

variable (h : WordRange p A M)

def origin : FieldWord p := ⟨0, zero_lt_one.trans h.size⟩
def unit : FieldWord p := ⟨1, h.size⟩
noncomputable def mark : FieldWord p := ⟨p/2, half_below (zero_lt_one.trans h.size)⟩
def plus (x y : FieldWord p) : FieldWord p := ⟨A x y, h.add_lt _ x.2 _ y.2⟩
def times (x y : FieldWord p) : FieldWord p := ⟨M x y, h.mul_lt _ x.2 _ y.2⟩

theorem equations_iff :
    WordEquations p A M ↔ BinaryLaws h.plus h.times h.origin h.unit h.mark := by
  constructor
  · rintro ⟨z, double, ac, ass, mz, mi, mc, mass, dist, inv, missing⟩
    refine ⟨fun eq => one_ne_zero (congrArg Subtype.val eq),
      fun x => Subtype.ext (z _ x.2), fun x => Subtype.ext (double _ x.2),
      fun x y => Subtype.ext (ac _ x.2 _ y.2),
      fun x y d => Subtype.ext (ass _ x.2 _ y.2 _ d.2),
      fun x => Subtype.ext (mz _ x.2), fun x => Subtype.ext (mi _ x.2),
      fun x y => Subtype.ext (mc _ x.2 _ y.2),
      fun x y d => Subtype.ext (mass _ x.2 _ y.2 _ d.2),
      fun x y d => Subtype.ext (dist _ x.2 _ y.2 _ d.2), ?_, ?_⟩
    · intro a ha
      obtain ⟨b, hb, e⟩ := inv _ a.2 (fun eq => ha (Subtype.ext eq))
      exact ⟨⟨b, hb⟩, Subtype.ext e⟩
    · exact fun a e => missing _ a.2 (congrArg Subtype.val e)
  intro f
  refine ⟨fun x hx => congrArg Subtype.val (f.az ⟨x,hx⟩),
    fun x hx => congrArg Subtype.val (f.aa ⟨x,hx⟩),
    fun x hx y hy => congrArg Subtype.val (f.ac ⟨x,hx⟩ ⟨y,hy⟩),
    fun x hx y hy d hd => congrArg Subtype.val (f.assocA ⟨x,hx⟩ ⟨y,hy⟩ ⟨d,hd⟩),
    fun x hx => congrArg Subtype.val (f.mz ⟨x,hx⟩),
    fun x hx => congrArg Subtype.val (f.mi ⟨x,hx⟩),
    fun x hx y hy => congrArg Subtype.val (f.mc ⟨x,hx⟩ ⟨y,hy⟩),
    fun x hx y hy d hd => congrArg Subtype.val (f.assocM ⟨x,hx⟩ ⟨y,hy⟩ ⟨d,hd⟩),
    fun x hx y hy d hd => congrArg Subtype.val (f.dist ⟨x,hx⟩ ⟨y,hy⟩ ⟨d,hd⟩), ?_, ?_⟩
  · intro a ha ne
    obtain ⟨b, hb⟩ := f.inverse ⟨a,ha⟩ (fun e => ne (congrArg Subtype.val e))
    exact ⟨_, b.2, congrArg Subtype.val hb⟩
  · exact fun a ha eq => f.missing ⟨a,ha⟩ (Subtype.ext eq)

end WordRange

end WordLaws

section FieldCoordinates

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p k Q A L : V} {M M' : V → V → V}

noncomputable def coordinates (hp : 0 < p) (x : FieldWord (p*p)) : FieldWord p × FieldWord p :=
  (⟨x.val%p, mod_lt _ hp⟩, ⟨x.val/p, div_lt_of_lt_mul x.2⟩)

theorem coordinates_injective (hp : 0 < p) : Function.Injective (coordinates hp) := by
  intro x y eq
  have e : x.val%p = y.val%p := congrArg (fun z => z.1.val) eq
  have f : x.val/p = y.val/p := congrArg (fun z => z.2.val) eq
  exact Subtype.ext (by
    calc
      x.val = p*(x.val/p)+x.val%p := (div_add_mod _ _).symm
      _ = y.val := by rw [e, f, div_add_mod])

theorem coordinates_surjective (hp : 0 < p) : Function.Surjective (coordinates hp) := by
  rintro ⟨x,y⟩
  refine ⟨⟨_, pack_lt x.2 y.2⟩, ?_⟩
  apply Prod.ext <;> apply Subtype.ext
  · change (x.val+p*y.val)%p = x.val
    rw [add_comm, mul_comm p, mod_mul_add_of_lt _ _ x.2]
  · change (x.val+p*y.val)/p = y.val
    rw [add_comm, div_mul_add' _ _ x.2]

theorem coordinates_mark (pow : Pow2 p) (gt : 1 < p) :
    (p*p)/2 % p = 0 ∧ (p*p)/2 / p = p/2 := by
  have eq : p*p/2 = p*(p/2) := by
    have e : p*(p/2)*2 = p*p := by rw [mul_assoc, pow.div_two_mul_two gt.ne']
    exact (congrArg (fun z => z/2) e.symm).trans (div_mul_left _ zero_lt_two)
  rw [eq, mod_mul_self_right, div_mul_right _ pow.pos]
  exact ⟨rfl, rfl⟩

theorem WordRange.quadratic (pow : Pow2 p)
    (lo : WordRange p (fieldAdd p) M) (hi : WordRange (p*p) (fieldAdd (p*p)) M')
    (step : ∀ x < p*p, ∀ y < p*p, M' x y = quadProduct M p x y)
    (eq : WordEquations p (fieldAdd p) M) : WordEquations (p*p) (fieldAdd (p*p)) M' := by
  apply hi.equations_iff.mpr
  apply binary_transport (lo.equations_iff.mp eq).quadratic (coordinates pow.pos)
    (coordinates_injective _) (coordinates_surjective _)
  · apply Prod.ext <;> apply Subtype.ext <;> simp [coordinates, origin]
  · apply Prod.ext <;> apply Subtype.ext <;>
      simp [coordinates, unit, origin, mod_eq_self_of_lt lo.size, div_eq_zero_of_lt _ lo.size]
  · have e := coordinates_mark pow lo.size
    exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)
  · intro x y
    have e := field_add_coords (exponential_of_pow2 pow) x.2 y.val
    exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)
  · intro x y
    let a := M (x.val%p) (y.val%p)
    let d := M (x.val/p) (y.val/p)
    have ha : a < p := lo.mul_lt _ (mod_lt _ pow.pos) _ (mod_lt _ pow.pos)
    have hd : d < p := lo.mul_lt _ (div_lt_of_lt_mul x.2) _ (div_lt_of_lt_mul y.2)
    have left := lo.add_lt _ ha _ (lo.mul_lt _ (half_below pow.pos) _ hd)
    apply Prod.ext <;> apply Subtype.ext
    · change M' x.val y.val % p = fieldAdd p a (M (p/2) d)
      rw [step _ x.2 _ y.2, quadProduct, recombine, add_comm, mul_comm p, mod_mul_add_of_lt _ _ left]
    · change M' x.val y.val / p = _
      rw [step _ x.2 _ y.2, quadProduct, recombine, add_comm, div_mul_add' _ _ left]
      rfl

theorem HasProducts.range (h : HasProducts k Q A L p) (pow : Pow2 p) (gt : 1 < p) :
    WordRange p (fieldAdd p) (fieldMul k Q A L p) :=
  ⟨gt, fun _ hx y _ => (field_add_spec (exponential_of_pow2 pow) hx y).1,
    fun _ hx _ hy => (h.read hx hy).1⟩

end FieldCoordinates

section FieldPredicate

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

def FieldInvariant (k Q A L p : V) : Prop :=
  WordEquations p (fieldAdd p) (fieldMul k Q A L p)

set_option maxHeartbeats 1500000 in
instance field_invariant_defined (k Q A L : V) :
    Relativized.level.DefinablePred (FieldInvariant k Q A L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold FieldInvariant WordEquations
  definability

end FieldPredicate

section FieldBase

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {k Q A L a b : V}

lemma is_bit (h : a < 2) : a = 0 ∨ a = 1 :=
  le_one_iff_eq_zero_or_one.mp (lt_succ_iff_le.mp (by rwa [one_add_one_eq_two]))

lemma add_bit (ha : a < 2) (hb : b < 2) :
    fieldAdd (2 : V) a b = 1 ↔ a ≠ b := by
  obtain ⟨le, bits⟩ := field_add_spec Exponential.exponential_one_two ha b
  simpa only [digit_low, mod_eq_self_of_lt le, mod_eq_self_of_lt ha,
    mod_eq_self_of_lt hb] using bits 0 zero_lt_one

lemma equal_bits_add (ha : a < 2) : fieldAdd (2 : V) a a = 0 :=
  (is_bit (field_add_spec Exponential.exponential_one_two ha a).1).resolve_right
    (fun h => (add_bit ha ha).mp h rfl)

theorem base_equations (h : HasProducts k Q A L 2) :
    WordEquations 2 (fieldAdd 2) (fieldMul k Q A L 2) := by
  have a₀ := equal_bits_add (V := V) zero_lt_two
  have a₁ := equal_bits_add (V := V) one_lt_two
  have l := (add_bit (V := V) zero_lt_two one_lt_two).mpr zero_ne_one
  have r := (add_bit (V := V) one_lt_two zero_lt_two).mpr one_ne_zero
  have m₀ := product_base h zero_lt_two zero_lt_two
  have m₁ := product_base h one_lt_two one_lt_two
  have s := product_base h zero_lt_two one_lt_two
  have t := product_base h one_lt_two zero_lt_two
  refine ⟨?_, fun _ ha => equal_bits_add ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; rcases is_bit ha with rfl | rfl <;> assumption
  · intro a ha b hb
    rcases is_bit ha with rfl | rfl <;> rcases is_bit hb with rfl | rfl <;>
      simp only [a₀, a₁, l, r]
  · intro a ha b hb c hc
    rcases is_bit ha with rfl | rfl <;> rcases is_bit hb with rfl | rfl <;>
      rcases is_bit hc with rfl | rfl <;> simp only [a₀, a₁, l, r]
  · intro a ha; rw [product_base h ha zero_lt_two, mul_zero]
  · intro a ha; rw [product_base h ha one_lt_two, mul_one]
  · intro a ha b hb; rw [product_base h ha hb, product_base h hb ha, mul_comm]
  · intro a ha b hb c hc
    rw [product_base h ha hb, product_base h (one_bit_product ha hb) hc,
      product_base h hb hc, product_base h ha (one_bit_product hb hc), mul_assoc]
  · intro a ha b hb c hc
    rcases is_bit ha with rfl | rfl <;> rcases is_bit hb with rfl | rfl <;>
      rcases is_bit hc with rfl | rfl <;> simp only [a₀, a₁, l, r, m₀, m₁, s, t, mul_zero, mul_one]
  · intro a ha ne
    rw [(is_bit ha).resolve_left ne]
    exact ⟨1, one_lt_two, m₁.trans (mul_one _)⟩
  · intro a ha
    rcases is_bit ha with rfl | rfl <;> simp [m₀, m₁, a₀, a₁]

end FieldBase

section Tower

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {k Q A L H w p : V}

theorem products_within (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (room : ∀ p ≤ H, ∀ x < p, ∀ y < p, ∀ z < p, claimWord p x y z < Q)
    (pw : Pow2 w) (le : w^3 ≤ L) (lp : p ≤ H) (hp : Exponential w p) :
    HasProducts k Q A L p := by
  intro x hx y hy
  obtain ⟨z, l, hit⟩ := product_total hq ha room w pw le _ lp hp _ hx _ hy
  exact ⟨_, l, Certified.weaken hit le⟩

theorem tower_laws (hq : Exponential k Q) (ha : Exponential (k*L) A)
    (room : ∀ p ≤ H, ∀ x < p, ∀ y < p, ∀ z < p, claimWord p x y z < Q)
    (w : V) (pw : Pow2 w) (le : w^3 ≤ L) :
    ∀ p ≤ H, Exponential w p → FieldInvariant k Q A L p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  revert pw le
  induction w using order_induction
  · definability
  case ind w ih =>
    intro pw le p lp hp
    have cur := products_within hq ha room pw le lp hp
    rcases Pow2.elim'.mp pw with rfl | ⟨_, u, rfl, pu⟩
    · have eq := hp.uniq Exponential.exponential_one_two
      subst p
      exact base_equations cur
    · have lt := lt_mul_of_one_lt_left pu.pos one_lt_two
      have lim := (pow_le_pow_left₀ (Arithmetic.zero_le _) lt.le 3).trans le
      obtain ⟨q, ⟨l, pe⟩, _⟩ := power_initial_segment hp lt.le
      have prev := ih u lt pu lim q (l.trans lp) pe
      have small := products_within hq ha room pu lim (l.trans lp) pe
      have gt := lt_of_le_of_lt (pos_iff_one_le.mp pu.pos) pe.lt
      rw [two_mul] at hp
      have eq := hp.uniq (pe.add_mul pe)
      subst p
      exact (small.range pe.range_pow2 gt).quadratic pe.range_pow2
        (cur.range hp.range_pow2 (lt_trans one_lt_two (above_two gt)))
        (fun _ hx _ hy => product_step cur gt hx hy) prev

def recordBits (w : V) := (w+1)*(4 : V)
def certBits (w : V) := recordBits w * w^3

lemma records_fit (hp : Exponential w p) :
    Exponential (recordBits w) ((2*p)^4) ∧
    ∀ q ≤ p, ∀ x < q, ∀ y < q, ∀ z < q, claimWord q x y z < (2*p)^4 := by
  refine ⟨by simpa only [recordBits, Nat.cast_ofNat] using power_scale hp.succ 4, ?_⟩
  intro q hq x hx y hy z hz
  have l := lt_of_le_of_lt hq (lt_mul_of_one_lt_left hp.range_pos one_lt_two)
  exact claim_fits l (hx.trans l) (hy.trans l) (hz.trans l)

theorem tower_at (pw : Pow2 w) (hp : Exponential w p) (ha : Exponential (certBits w) A) :
    let M := fieldMul (recordBits w) ((2*p)^4) A (w^3) p
    WordRange p (fieldAdd p) M ∧ WordEquations p (fieldAdd p) M := by
  obtain ⟨hq, room⟩ := records_fit hp
  have ha' : Exponential (recordBits w * w^3) A := ha
  have top := products_within hq ha' room pw le_rfl le_rfl hp
  exact ⟨top.range hp.range_pow2 (lt_of_le_of_lt (pos_iff_one_le.mp pw.pos) hp.lt),
    tower_laws hq ha' room w pw le_rfl _ le_rfl hp⟩

end Tower

section WordField

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

structure WordField (p : V) where
  pow : Pow2 p
  mul : V → V → V
  bounded : Bounded₂ mul
  formula : Relativized.level.DefinableFunction₂ mul
  closed : WordRange p (fieldAdd p) mul
  laws : WordEquations p (fieldAdd p) mul

variable {p w A : V}

theorem binary_field (pw : Pow2 w) (hp : Exponential w p) (ha : Exponential (certBits w) A) :
    Nonempty (WordField p) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨cl, laws⟩ := tower_at pw hp ha
  have d : Graph₂ (fun x y =>
    fieldMul (recordBits w) ((2*p)^4) A (w^3) p x y) := by definability
  exact ⟨⟨hp.range_pow2, _, d.1, d.2, cl, laws⟩⟩

namespace WordField

variable (F : WordField p)

attribute [instance] bounded formula

theorem algebra : BinaryLaws F.closed.plus F.closed.times F.closed.origin
    F.closed.unit F.closed.mark := F.closed.equations_iff.mp F.laws

lemma cancel {a b d : V} (ha : a < p) (hb : b < p) (hd : d < p) (ne : a ≠ 0)
    (eq : F.mul a b = F.mul a d) : b = d :=
  congrArg Subtype.val (F.algebra.cancel (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (d := ⟨d,hd⟩)
    (fun h => ne (congrArg Subtype.val h)) (Subtype.ext eq))

def Inverse (y x : V) : Prop :=
  (x < p ∧ x ≠ 0 ∧ y < p ∧ F.mul x y = 1) ∨ (¬(x < p ∧ x ≠ 0) ∧ y = 0)

lemma inverse_unique (x : V) : ∃! y, F.Inverse y x := by
  by_cases h : x < p ∧ x ≠ 0
  · obtain ⟨y, eq⟩ := F.algebra.inverse ⟨x,h.1⟩ (fun e => h.2 (congrArg Subtype.val e))
    have inv : F.mul x y = 1 := congrArg Subtype.val eq
    refine ⟨_, Or.inl ⟨h.1, h.2, y.2, inv⟩, ?_⟩
    rintro z (⟨_, _, hz, e⟩ | ⟨no, _⟩)
    · exact F.cancel h.1 hz y.2 h.2 (e.trans inv.symm)
    · exact (no h).elim
  · refine ⟨0, Or.inr ⟨h, rfl⟩, ?_⟩
    rintro z (⟨lt, ne, _⟩ | ⟨_, eq⟩)
    · exact (h ⟨lt, ne⟩).elim
    · exact eq

noncomputable def inv (x : V) := Classical.choose! (F.inverse_unique x)

lemma inv_iff (y x : V) : y = F.inv x ↔ F.Inverse y x := Classical.choose!_eq_iff_right _

lemma inv_lt (x : V) : F.inv x < p := by
  rcases (F.inv_iff _ x).mp rfl with ⟨_, _, lt, _⟩ | ⟨_, eq⟩
  · exact lt
  · rw [eq]; exact F.pow.pos

lemma mul_inv {x : V} (hx : x < p) (ne : x ≠ 0) : F.mul x (F.inv x) = 1 :=
  (((F.inv_iff _ x).mp rfl).resolve_right (fun h => h.1 ⟨hx, ne⟩)).2.2.2

instance inv_bounded : Bounded₁ F.inv :=
  ⟨&p, fun v => by simpa using (F.inv_lt (v 0)).le⟩

instance inv_defined : Relativized.level.DefinableFunction₁ F.inv := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel F.Inverse := by unfold Inverse; definability
  exact d.of_iff (fun _ => F.inv_iff _ _)

end WordField

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
