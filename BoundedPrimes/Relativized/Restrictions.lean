import BoundedPrimes.Relativized.Curves
import BoundedPrimes.Relativized.Schedules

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
  congrArg Subtype.val (F.algebra.mz ⟨_,ha⟩)
lemma zero_mul (ha : a < p) : F.mul 0 a = 0 :=
  congrArg Subtype.val ((F.algebra.mc F.closed.origin ⟨_,ha⟩).trans (F.algebra.mz _))
lemma mul_one (ha : a < p) : F.mul a 1 = a :=
  congrArg Subtype.val (F.algebra.mi ⟨_,ha⟩)
lemma one_mul (ha : a < p) : F.mul 1 a = a :=
  congrArg Subtype.val ((F.algebra.mc F.closed.unit ⟨_,ha⟩).trans (F.algebra.mi _))
lemma times_comm (ha : a < p) (hb : b < p) : F.mul a b = F.mul b a :=
  congrArg Subtype.val (F.algebra.mc ⟨_,ha⟩ ⟨_,hb⟩)
lemma distribute (hc : c < p) (ha : a < p) (hb : b < p) :
    F.mul c (fieldAdd p a b) = fieldAdd p (F.mul c a) (F.mul c b) :=
  congrArg Subtype.val (F.algebra.dist ⟨_,hc⟩ ⟨_,ha⟩ ⟨_,hb⟩)
lemma associate (hc : c < p) (ha : a < p) (hb : b < p) :
    F.mul (F.mul c a) b = F.mul c (F.mul a b) :=
  congrArg Subtype.val (F.algebra.assocM ⟨_,hc⟩ ⟨_,ha⟩ ⟨_,hb⟩)
lemma add_swap (ha : a < p) (hb : b < p) (hx : x < p) (hy : y < p) :
    fieldAdd p (fieldAdd p a b) (fieldAdd p x y) =
      fieldAdd p (fieldAdd p a x) (fieldAdd p b y) := by
  let A := F.closed.plus
  have am : Std.Associative A := ⟨F.algebra.assocA⟩
  have cm : Std.Commutative A := ⟨F.algebra.ac⟩
  exact congrArg Subtype.val (show A (A ⟨a,ha⟩ ⟨b,hb⟩) (A ⟨x,hx⟩ ⟨y,hy⟩) =
    A (A ⟨a,ha⟩ ⟨x,hx⟩) (A ⟨b,hb⟩ ⟨y,hy⟩) from by ac_rfl)

end WordField

end FieldRules

section HornerLinear

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h n a b c x y z u v t i d : V}

structure PolySpace (p w K h : V) : Prop where
  hp : Exponential w p
  hk : Exponential (w*(h+1)) K

namespace PolySpace

variable (R : PolySpace p w K h) (F : WordField p)
include R

lemma eval_add (ht : t < p) (ha : F.Evaluates w K (h+1) a t x)
    (hb : F.Evaluates w K (h+1) b t y)
    (sum : ∀ i < h+1, slot w p c i = fieldAdd p (slot w p a i) (slot w p b i)) :
    F.Evaluates w K (h+1) c t (fieldAdd p x y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u, _, hu, rfl⟩ := ha
  obtain ⟨v, _, hv, rfl⟩ := hb
  obtain ⟨z, lz, hz⟩ := F.horner_exists R.hp R.hk le_rfl ht c
  refine ⟨z, lz, hz, ?_⟩
  suffices ∀ i ≤ h+1, slot w p z i = fieldAdd p (slot w p u i) (slot w p v i) from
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

lemma eval_scale (ht : t < p) (hc : c < p) (ha : F.Evaluates w K (h+1) a t x)
    (scale : ∀ i < h+1, slot w p b i = F.mul c (slot w p a i)) :
    F.Evaluates w K (h+1) b t (F.mul c x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u, _, hu, rfl⟩ := ha
  obtain ⟨v, lv, hv⟩ := F.horner_exists R.hp R.hk le_rfl ht b
  refine ⟨v, lv, hv, ?_⟩
  suffices ∀ i ≤ h+1, slot w p v i = F.mul c (slot w p u i) from this _ le_rfl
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
    (last : slot w p a h = c) : F.Evaluates w K (h+1) a t c := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨z,lz,hz⟩ := F.horner_exists R.hp R.hk le_rfl ht a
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

lemma eval_shift (ht : t < p) (ha : F.Evaluates w K (h+1) a t x)
    (first : slot w p a 0 = 0) (step : ∀ i < h, slot w p b i = slot w p a (i+1))
    (last : slot w p b h = 0) : F.Evaluates w K (h+1) b t (F.mul t x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u, _, hu, rfl⟩ := ha
  obtain ⟨v, lv, hv⟩ := F.horner_exists R.hp R.hk le_rfl ht b
  have partialEq (i : V) : i ≤ h → slot w p v i = slot w p u (i+1) := by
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
  ∃ a < K, (∀ i < h, i+d < h → slot w p a i = 0) ∧
    ∀ t < p, F.Evaluates w K (h+1) a t (f t)

variable {F : WordField p} {f g : V → V}

namespace PolyRep

lemma congr (r : PolyRep F w K h d f) (eq : ∀ t < p, f t = g t) :
    PolyRep F w K h d g := by
  obtain ⟨a,la,deg,val⟩ := r
  exact ⟨a,la,deg,fun t ht => by rw [← eq t ht]; exact val t ht⟩

lemma weaken (r : PolyRep F w K h d f) (le : d ≤ n) : PolyRep F w K h n f := by
  obtain ⟨a,la,deg,val⟩ := r
  exact ⟨a,la,fun i hi l => deg i hi (lt_of_le_of_lt (add_le_add_right le _) l),val⟩

lemma constant (R : PolySpace p w K h) (F : WordField p) (d : V) (hc : c < p) :
    PolyRep F w K h d (fun _ => c) := by
  obtain ⟨a, la, last, keep⟩ := slot_replace R.hp R.hk (lt_add_one h) hc 0
  have init (i : V) (hi : i < h) : slot w p a i = 0 :=
    (keep i hi).trans (le_antisymm (slot_le _ _ _ _) (Arithmetic.zero_le _))
  exact ⟨a,la,fun i hi _ => init i hi,fun _ ht => R.eval_constant F ht init last⟩

theorem add (r : PolyRep F w K h d f) (s : PolyRep F w K h d g)
    (R : PolySpace p w K h) : PolyRep F w K h d (fun t => fieldAdd p (f t) (g t)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨a,_,da,va⟩ := r
  obtain ⟨b,_,db,vb⟩ := s
  let G := fun i z => z = fieldAdd p (slot w p a i) (slot w p b i)
  have dg : Relativized.level.DefinableRel G := by unfold G; definability
  obtain ⟨z,lz,e⟩ := slot_pack (F := G) R.hp R.hk (fun i _ =>
    ⟨_,F.closed.add_lt _ (slot_lt R.hp a i) _ (slot_lt R.hp b i),rfl⟩)
  refine ⟨z,lz,?_,fun t ht => R.eval_add F ht (va t ht) (vb t ht) e⟩
  intro i hi l
  exact (e i (lt_succ_iff_le.mpr hi.le)).trans
    (by rw [da i hi l, db i hi l, F.add_zero F.pow.pos])

theorem scale (r : PolyRep F w K h d f) (R : PolySpace p w K h) (hc : c < p) :
    PolyRep F w K h d (fun t => F.mul c (f t)) := by
  obtain ⟨a,_,da,va⟩ := r
  obtain ⟨z,⟨lz,e⟩,_⟩ := F.scale_forward R.hp R.hk hc a
  refine ⟨z,lz,?_,fun t ht => R.eval_scale F ht hc (va t ht) (fun i hi => (e i hi).symm)⟩
  intro i hi l
  rw [← e i (lt_succ_iff_le.mpr hi.le), da i hi l, F.mul_zero hc]

theorem shift (r : PolyRep F w K h d f) (R : PolySpace p w K h) (lt : d < h) :
    PolyRep F w K h (d+1) (fun t => F.mul t (f t)) := by
  obtain ⟨a,_,da,va⟩ := r
  obtain ⟨u,_,eq⟩ := quotient_pack R.hp R.hk (show h ≤ h+1 from le_self_add) a
  obtain ⟨z,lz,last,keep⟩ := slot_replace R.hp R.hk (lt_add_one h) F.pow.pos u
  have top := da 0 (lt_of_le_of_lt (Arithmetic.zero_le _) lt) (by rwa [zero_add])
  have step (i : V) (hi : i < h) := (keep i hi).trans (eq i hi)
  refine ⟨z,lz,?_,fun t ht => R.eval_shift F ht (va t ht) top step last⟩
  intro i hi l
  have b : i+1+d < h := by rwa [add_assoc, add_comm (1 : V) d]
  exact (step i hi).trans (da _ (lt_of_le_of_lt le_self_add b) b)

end PolyRep

end Represents

section CurveFactor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h n a b c x y z u v t i d : V}

variable {F : WordField p} {f : V → V}

lemma PolyRep.range (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (ht : t < p) : f t < p := by
  obtain ⟨_,_,_,val⟩ := r
  obtain ⟨q,_,_,e⟩ := val t ht
  exact e ▸ slot_lt R.hp q (h+1)

lemma WordField.factor_step (F : WordField p) (ha : a < p) (ht : t < p)
    (hb : b < p) (hx : x < p) :
    fieldAdd p (F.mul a x) (F.mul t (F.mul b x)) = F.mul (fieldAdd p a (F.mul t b)) x := by
  have e := congrArg Subtype.val
    (F.algebra.dist' ⟨a,ha⟩ (F.closed.times ⟨t,ht⟩ ⟨b,hb⟩) ⟨x,hx⟩)
  rw [← F.associate ht hb hx]
  exact e.symm

theorem PolyRep.curve (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (hd : d+2 ≤ h) (hy : y < p) (ha : a < p) (hb : b < p) :
    PolyRep F w K h (d+2) (fun t => F.mul (F.curve y t a b) (f t)) := by
  have lim : d+1+1 ≤ h := by rwa [add_assoc, one_add_one_eq_two]
  have lt := succ_le_iff_lt.mp lim
  have le : d ≤ d+1 := le_self_add
  have inner := ((r.scale R ha).weaken le).add
    ((r.scale R hb).shift R (lt_of_le_of_lt le lt)) R
  have outer := ((r.scale R hy).weaken (show d ≤ d+1+1 from le.trans le_self_add)).add
    (inner.shift R lt) R
  rw [← one_add_one_eq_two, ← add_assoc]
  apply outer.congr
  intro t ht
  have hx := r.range R ht
  rw [F.factor_step ha ht hb hx, F.factor_step hy ht
    (F.closed.add_lt _ ha _ (F.closed.mul_lt _ ht _ hb)) hx]
  rfl

theorem PolyRep.factor (r : PolyRep F w K h d f) (R : PolySpace p w K h)
    (hd : d+2 ≤ h) (hy : y < p) (ha : a < p) (hb : b < p) (hc : c < p) :
    PolyRep F w K h (d+2) (fun t => F.mul (fieldAdd p (F.curve y t a b) c) (f t)) := by
  apply ((r.curve R hd hy ha hb).add ((r.scale R hc).weaken le_self_add) R).congr
  intro t ht
  exact congrArg Subtype.val (F.algebra.dist' ⟨_,F.curve_lt hy ht ha hb⟩
    ⟨c,hc⟩ ⟨_,r.range R ht⟩).symm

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
    g.of_iff (fun _ => Classical.choose!_eq_iff_right _),spec⟩

structure BlockValues (p n : V) (init : V → V) (step : V → V → V → V)
    (U : V → V → V) : Prop where
  bound : Bounded₂ U
  formula : Relativized.level.DefinableFunction₂ U
  small : ∀ t i, U t i < p
  start : ∀ t, U t 0 = init t
  next : ∀ t, ∀ i < n, U t (i+1) = step t i (U t i)

theorem uniform_block (hp : Exponential w p) (hK : Exponential (w*n) K)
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
    · exact ⟨_,⟨closed t i h x hx,Or.inl ⟨h,rfl⟩⟩,fun _ e => (e.2.resolve_right (fun k => k.1 h)).2⟩
    · exact ⟨0,⟨hp.range_pos,Or.inr ⟨h,rfl⟩⟩,fun _ e => (e.2.resolve_left (fun k => h k.1)).2⟩
  let I := fun t i y => Block (R t) w p K 0 i (init t) y
  have di : Relativized.level.DefinableRel₃ I := by unfold I Block BlockRun R; definability
  have it (t : V) := one_block (tr t) hp hK
  let D := fun t i y => (i ≤ n ∧ I t i y) ∨ (¬ i ≤ n ∧ y = 0)
  have dd : Relativized.level.DefinableRel₃ D := by unfold D; definability
  have ex (t i : V) : ∃! y, y < p ∧ D t i y := by
    by_cases hi : i ≤ n
    · simpa only [D, hi, true_and, not_true_eq_false, false_and, or_false] using
        (show ∃! y, y < p ∧ I t i y from (it t).total 0 i hi _ (start t))
    · exact ⟨0, ⟨hp.range_pos, Or.inr ⟨hi,rfl⟩⟩,fun _ e => (e.2.resolve_left (fun k => hi k.1)).2⟩
  obtain ⟨U,bu,du,spec⟩ := choose_table ex
  have ok (t i : V) (hi : i ≤ n) : I t i (U t i) := ((spec t i).2.resolve_right (fun k => k.1 hi)).2
  refine ⟨U,bu,du,fun t i => (spec t i).1,?_,?_⟩
  · intro t
    exact ((it t).total 0 0 (Arithmetic.zero_le _) _ (start t)).unique
      ⟨(spec t 0).1,ok _ _ (Arithmetic.zero_le _)⟩ ⟨start t,(it t).zero 0 _ (start t)⟩
  · intro t i hi
    have le := succ_le_iff_lt.mpr hi
    have hu := (spec t i).1
    have e : R t (0+i) (U t i) (step t i (U t i)) := by rw [zero_add]; exact Or.inl ⟨hi,rfl⟩
    exact ((it t).total 0 _ le _ (start t)).unique ⟨(spec t _).1,ok _ _ le⟩
      ⟨closed _ _ hi _ hu, (it t).step 0 _ hi _ (start t) _ hu _ (closed _ _ hi _ hu) (ok t i hi.le) e⟩

end UniformBlock

section OmittedIndex

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

open Classical in
noncomputable def omitDigit (s j i : V) := if i = j then s-1 else i

theorem omit_defined (s : V) : Graph₂ (omitDigit s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have g : Relativized.level.DefinableRel₃ (fun y j i => (i=j ∧ y=s-1) ∨ (i≠j ∧ y=i)) := by definability
  have b : Graph₂ (fun (_ i : V) => s+i) := by definability
  obtain ⟨B,hB⟩ := b.1
  refine ⟨⟨B,fun v => le_trans ?_ (hB v)⟩,g.of_iff ?_⟩
  · change omitDigit s (v 0) (v 1) ≤ s+v 1
    unfold omitDigit
    split
    · exact (sub_le_self _ _).trans le_self_add
    · exact le_add_self
  · intro v
    by_cases h : v 2 = v 1 <;> simp [h, omitDigit]

instance omit_bounded (s : V) : Bounded₂ (omitDigit s) := (omit_defined s).1
instance omit_formula (s : V) : Relativized.level.DefinableFunction₂ (omitDigit s) := (omit_defined s).2

variable {s i j l : V}

lemma pred_below (h : 0 < s) : s-1 < s :=
  succ_le_iff_lt.mp (sub_add_self_of_le (pos_iff_one_le.mp h)).le

lemma omitted_lt (h : 0 < s) (hi : i < s-1) (j : V) :
    omitDigit s j i < s ∧ omitDigit s j i ≠ j := by
  by_cases e : i = j
  · subst j
    rw [omitDigit, ite_eq_left rfl]
    exact ⟨pred_below h,hi.ne'⟩
  · rw [omitDigit, ite_eq_right e]
    exact ⟨hi.trans (pred_below h),e⟩

lemma omitted_hits (hj : j < s) (hl : l < s) (ne : l ≠ j) :
    ∃ i < s-1, omitDigit s j i = l := by
  have pos := pos_iff_one_le.mp (lt_of_le_of_lt (Arithmetic.zero_le _) hj)
  have last (x : V) (lt : x < s) : x ≤ s-1 :=
    (add_le_add_iff_right (1 : V)).mp (by rw [sub_add_self_of_le pos]; exact succ_le_iff_lt.mpr lt)
  rcases (last l hl).eq_or_lt with e | lt
  · exact ⟨j,lt_of_le_of_ne (last j hj) (by rwa [← e, ne_comm]), by simp [omitDigit,e]⟩
  · exact ⟨l,lt,by simp [omitDigit,ne]⟩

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
  have pos : fieldAdd p j l ≠ 0 := fun e => F.algebra.sum_ne (a := ⟨j,hj⟩) (b := ⟨l,hl⟩)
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
    (hd : d+2 ≤ h) (hy : y < p) (ha : a < p) (hb : b < p) (hl : l < p) (j : V) :
    PolyRep F w K h (d+2) (fun t => lagStep F j l (F.curve y t a b) (f t)) :=
  (r.factor R hd hy ha hb hl).scale R (F.inv_lt _)

structure GridRoom (p w K h s : V) : Prop extends PolySpace p w K h where
  positive : 0 < s
  below : s < p
  width : s ≤ h+1

lemma GridRoom.block (R : GridRoom p w K h s) (hi : i ≤ s) :
    ∃ B, Exponential (w*i) B := by
  obtain ⟨B,_,e⟩ := place_exists R.hk (hi.trans R.width)
  exact ⟨B,e⟩

end LagrangeFactor

section LagrangeRun

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}

structure LagrangeRun (F : WordField p) (w s k : V) (g U : V → V → V) : Prop where
  bound : Bounded₂ U
  formula : Relativized.level.DefinableFunction₂ U
  small : ∀ t i, U t i < p
  start : ∀ r x, U ⟪r,x⟫ 0 = g r x
  next : ∀ r x, ∀ i < s-1, U ⟪r,x⟫ (i+1) =
    lagStep F (r%s) (omitDigit s (r%s) i) (slot w p x k) (U ⟪r,x⟫ i)

theorem lagrange_run (R : GridRoom p w K h s) (F : WordField p)
    (k : V) [Bounded₂ g] [Relativized.level.DefinableFunction₂ g] (hg : ∀ r x, g r x < p) :
    ∃ U, LagrangeRun F w s k g U := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let init := fun t => g (π₁ t) (π₂ t)
  let step := fun t i u => lagStep F ((π₁ t)%s)
    (omitDigit s ((π₁ t)%s) i) (slot w p (π₂ t) k) u
  have di : Graph₁ init := by unfold init; definability
  have ds : Graph₃ step := by unfold step lagStep; definability
  have := di.1
  have := di.2
  have := ds.1
  have := ds.2
  obtain ⟨B,hB⟩ := R.block (sub_le_self s 1)
  have closed (t : V) (i : V) (hi : i < s-1) (u : V) (hu : u < p) : step t i u < p :=
    lag_lt F _ ((omitted_lt R.positive hi _).1.trans R.below) (slot_lt R.hp _ _) hu
  obtain ⟨U,run⟩ := uniform_block R.hp hB init step (fun t => hg _ _) closed
  exact ⟨U,run.bound,run.formula,run.small,fun r x => by simpa [init] using run.start ⟪r,x⟫,
    fun r x i hi => by simpa [step] using run.next ⟪r,x⟫ i hi⟩

namespace LagrangeRun

variable (run : LagrangeRun F w s k g U) (R : GridRoom p w K h s)
include run R

theorem at_digit (hit : slot w p x k = r%s) :
    U ⟪r,x⟫ (s-1) = g r x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  suffices ∀ i ≤ s-1, U ⟪r,x⟫ i = U ⟪r,x⟫ 0 by rw [this _ le_rfl,run.start]
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero => exact fun _ => rfl
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    obtain ⟨ls,ne⟩ := omitted_lt R.positive lt (r%s)
    rw [run.next _ _ _ lt, hit, lag_keep F ((mod_lt r R.positive).trans R.below)
      (ls.trans R.below) ne (run.small _ _), ih lt.le]

theorem off_digit (hx : slot w p x k < s) (miss : slot w p x k ≠ r%s) :
    U ⟪r,x⟫ (s-1) = 0 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  obtain ⟨j, hj, eq⟩ := omitted_hits (mod_lt r R.positive) hx miss
  suffices ∀ i ≤ s-1, j < i → U ⟪r,x⟫ i = 0 from this _ le_rfl hj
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
      rw [eq,lag_hit F _ (hx.trans R.below) (run.small _ _)]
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
    (R : GridRoom p w K h s) (cap : d+2*(s-1) ≤ h)
    (hy : y < p) (ha : a < p) (hb : b < p)
    (curve : ∀ t < p, slot w p (path t) k = F.curve y t a b)
    (base : PolyRep F w K h d (fun t => g r (path t))) :
    PolyRep F w K h (d+2*(s-1)) (fun t => U ⟪r,path t⟫ (s-1)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  suffices ∀ i ≤ s-1, PolyRep F w K h (d+2*i) (fun t => U ⟪r,path t⟫ i) from this _ le_rfl
  intro i
  induction i using Relativized.succ_induction
  · unfold PolyRep
    definability
  case zero =>
    intro _
    rw [mul_zero,add_zero]
    exact base.congr (fun t _ => (run.start r (path t)).symm)
  case succ i ih =>
    intro hi
    have lt := succ_le_iff_lt.mp hi
    have hl := (omitted_lt R.positive lt (r%s)).1.trans R.below
    have lim := (add_le_add_right (Arithmetic.mul_le_mul_left hi) d).trans cap
    rw [mul_add,mul_one,← add_assoc] at lim ⊢
    apply ((ih lt.le).lagrange R.toPolySpace lim hy ha hb hl (r%s)).congr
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
  start : ∀ j x, S ⟪j,x⟫ 0 = 0
  next : ∀ j x, ∀ i < s, S ⟪j,x⟫ (i+1) =
    fieldAdd p (S ⟪j,x⟫ i) (U ⟪j*s+i,x⟫ (s-1))

theorem lagrange_sum (R : GridRoom p w K h s) (run : LagrangeRun F w s k g U) :
    ∃ S, LagrangeSum F s U S := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := run.bound
  have := run.formula
  let init := fun _ : V => (0 : V)
  let step := fun t i u => fieldAdd p u (U ⟪π₁ t*s+i,π₂ t⟫ (s-1))
  have di : Graph₁ init := by unfold init; definability
  have ds : Graph₃ step := by unfold step; definability
  have := di.1
  have := di.2
  have := ds.1
  have := ds.2
  obtain ⟨B,hB⟩ := R.block le_rfl
  have closed (t : V) (i : V) (_ : i < s) (u : V) (hu : u < p) : step t i u < p :=
    F.closed.add_lt _ hu _ (run.small _ _)
  obtain ⟨S,sum⟩ := uniform_block R.hp hB init step (fun _ => F.pow.pos) closed
  exact ⟨S,sum.bound,sum.formula,sum.small,fun j x => sum.start ⟪j,x⟫,
    fun j x i hi => by simpa [step] using sum.next ⟪j,x⟫ i hi⟩

namespace LagrangeSum

variable (sum : LagrangeSum F s U S) (R : GridRoom p w K h s)
include sum R

theorem degree {path : V → V} [Bounded₁ path] [Relativized.level.DefinableFunction₁ path]
    (terms : ∀ i < s, PolyRep F w K h d (fun t => U ⟪j*s+i,path t⟫ (s-1))) :
    PolyRep F w K h d (fun t => S ⟪j,path t⟫ s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := sum.bound
  have := sum.formula
  suffices ∀ i ≤ s, PolyRep F w K h d (fun t => S ⟪j,path t⟫ i) from this _ le_rfl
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
    S ⟪j,x⟫ s = g (j*s+slot w p x k) x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := sum.bound
  have := sum.formula
  let l := slot w p x k
  let v := g (j*s+l) x
  have inv (i : V) : i ≤ s →
      (i ≤ l → S ⟪j,x⟫ i = 0) ∧ (l < i → S ⟪j,x⟫ i = v) := by
    induction i using Relativized.succ_induction
    · definability
    case zero => exact fun _ => ⟨fun _ => sum.start _ _,fun h => (h.not_ge (Arithmetic.zero_le _)).elim⟩
    case succ i ih =>
      intro hi
      have lt := succ_le_iff_lt.mp hi
      have eq : (j*s+i)%s = i := mod_mul_add_of_lt _ _ lt
      rw [sum.next _ _ _ lt]
      by_cases e : l = i
      · subst i
        rw [run.at_digit R (show slot w p x k = (j*s+l)%s from eq.symm), (ih lt.le).1 le_rfl,
          F.zero_add (show g (j*s+l) x < p by rw [← run.start]; exact run.small _ _)]
        exact ⟨fun h => ((lt_add_one _).not_ge h).elim,fun _ => rfl⟩
      · rw [run.off_digit R hx (by rwa [eq]),F.add_zero (sum.small _ _)]
        exact ⟨fun h => (ih lt.le).1 (le_trans le_self_add h),
          fun h => (ih lt.le).2 (lt_of_le_of_ne (lt_succ_iff_le.mp h) e)⟩
  exact (inv s le_rfl).2 hx

end LagrangeSum

end LagrangeSum

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
