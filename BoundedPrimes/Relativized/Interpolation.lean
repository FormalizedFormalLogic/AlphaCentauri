import BoundedPrimes.Relativized.Analysis
import BoundedPrimes.Relativized.Restrictions

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section GridLocation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

noncomputable def gridLocation (s p : V) : ℕ → V → V
  | 0, _ => 0
  | k+1, i => gridLocation s p k (i%s^k) + p^k*(i/s^k)

def MatchesGrid (w p s : V) : ℕ → V → V → Prop
  | 0, _, _ => True
  | k+1, i, x => MatchesGrid w p s k (i%s^k) x ∧ slot w p x (k : V) = i/s^k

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
    let B := s^k
    let D := p^k
    change Graph₁ (fun i => gridLocation s p k (i%B) + D*(i/B))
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

lemma grid_digit_lt {k : ℕ} (hi : i < s^(k+1)) : i/s^k < s :=
  div_lt_of_lt_mul (by rwa [mul_comm,← pow_succ])

theorem grid_location (hp : Exponential w p) (pos : 0 < s) (below : s < p)
    (k : ℕ) (hi : i < s^k) : gridLocation s p k i < p^k ∧
      MatchesGrid w p s k i (gridLocation s p k i) := by
  induction k generalizing i with
  | zero => exact ⟨by simp [gridLocation],trivial⟩
  | succ k ih =>
    obtain ⟨lt,e⟩ := ih (mod_lt i (pow_pos pos k))
    obtain ⟨bound,last,keep⟩ := slot_append hp (power_scale hp k) lt ((grid_digit_lt hi).trans below)
    rw [gridLocation,MatchesGrid,pow_succ]
    exact ⟨bound,grid_stable e keep,last⟩

end GridLocation

section TensorStep

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}

noncomputable def tensorDegree (s : V) (k : ℕ) := (k : V)*(2*(s-1))

structure Tensor (F : WordField p) (w K h s m : V) (msg : V → V) (k : ℕ)
    (g : V → V → V) : Prop where
  bound : Bounded₂ g
  formula : Relativized.level.DefinableFunction₂ g
  small : ∀ j x, g j x < p
  grid : ∀ j i x, i < s^k → MatchesGrid w p s k i x → g j x = msg (j*s^k+i)
  degree : ∀ (path : V → V), Bounded₁ path → Relativized.level.DefinableFunction₁ path →
    ∀ y a b, (∀ t < p, F.OnCurve w m y t a b (path t)) →
    ∀ j, PolyRep F w K h (tensorDegree s k) (fun t => g j (path t))

lemma tensor_degree_succ (s : V) (k : ℕ) :
    tensorDegree s (k+1) = tensorDegree s k + 2*(s-1) := by
  rw [tensorDegree,tensorDegree,Nat.cast_succ,add_mul,one_mul]

lemma tensor_index (s i j : V) (k : ℕ) :
    (j*s + i/s^k)*s^k + i%s^k = j*s^(k+1)+i := by
  rw [add_mul, mul_assoc, mul_comm (i/s^k), add_assoc, div_add_mod, pow_succ, mul_comm s (s^k)]

theorem tensor_step {msg : V → V} {k : ℕ} (R : GridRoom p w K h s)
    (T : Tensor F w K h s m msg k g) (km : (k : V) < m)
    (cap : tensorDegree s (k+1) ≤ h) :
    ∃ G, Tensor F w K h s m msg (k+1) G := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := T.bound
  have := T.formula
  obtain ⟨U,run⟩ := lagrange_run R F (k : V) T.small
  obtain ⟨S,sum⟩ := lagrange_sum R run
  have := sum.bound
  have := sum.formula
  let G := fun j x => S ⟪j,x⟫ s
  have dg : Graph₂ G := by unfold G; definability
  refine ⟨G,dg.1,dg.2,fun j x => sum.small _ _,?_,?_⟩
  · intro j i x hi e
    rw [MatchesGrid] at e
    have digit := grid_digit_lt hi
    have small : slot w p x (k : V) < s := e.2.trans_lt digit
    unfold G
    rw [sum.at_grid R run small j,e.2,T.grid _ _ _ (mod_lt _ (pow_pos R.positive k)) e.1,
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
    refine ⟨_,dg.1,dg.2,fun j _ => small j,?_,?_⟩
    · intro j i _ hi _
      rw [pow_zero] at hi
      rw [pow_zero,mul_one]
      have z : i = 0 := le_antisymm (lt_succ_iff_le.mp (by simpa using hi)) (Arithmetic.zero_le i)
      rw [z,add_zero]
    · intro path _ _ _ _ _ _ j
      exact PolyRep.constant R.toPolySpace F _ (small j)
  | succ k ih =>
    rw [Nat.cast_succ] at km
    have lt := succ_le_iff_lt.mp km
    have le : tensorDegree s k ≤ h := le_trans le_self_add
      (show tensorDegree s k + 2*(s-1) ≤ h by rwa [← tensor_degree_succ])
    obtain ⟨_,T⟩ := ih lt.le le
    exact tensor_step R T lt cap

theorem curve_path (F : WordField p) (hp : Exponential w p) (hP : Exponential (w*m) P)
    (y a b : V) : ∃ path : V → V, Bounded₁ path ∧ Relativized.level.DefinableFunction₁ path ∧
      (∀ t, path t < P) ∧ ∀ t < p, F.OnCurve w m y t a b (path t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let D := fun t (_ : V) z => (t < p ∧ F.OnCurve w m y t a b z) ∨ (¬ t < p ∧ z = 0)
  have dd : Relativized.level.DefinableRel₃ D := by unfold D; definability
  have ex (t i : V) : ∃! z, z < P ∧ D t i z := by
    by_cases h : t < p
    · simpa only [D,h,true_and,not_true_eq_false,false_and,or_false] using
        F.curve_value hp hP h y a b
    · exact ⟨0,⟨hP.range_pos, Or.inr ⟨h,rfl⟩⟩,
        fun _ e => (e.2.resolve_left (fun k => h k.1)).2⟩
  obtain ⟨U,bu,du,spec⟩ := choose_table ex
  have d : Graph₁ (fun t => U t 0) := by definability
  exact ⟨_,d.1,d.2,fun t => (spec t 0).1,fun t ht =>
    ((spec t 0).2.resolve_right (fun k => k.1 ht)).2⟩

theorem Tensor.restriction {k : ℕ} (T : Tensor F w K h s m msg k g)
    (hp : Exponential w p) (hP : Exponential (w*m) P) (y q : V) :
    ∃ a < K, F.Restriction (g 0) w m P K (h+1) y q a := by
  obtain ⟨path,bp,dp,range,curve⟩ := curve_path F hp hP y (q%P) (q/P)
  obtain ⟨a,la,_,val⟩ := T.degree path bp dp y (q%P) (q/P) curve 0
  exact ⟨a,la,fun t ht => ⟨_,range t,curve t ht,val t ht⟩⟩

end TensorInterpolation

section GridMessage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p b B : V} {Y : V → V → Prop}

def MsgAt (Y : V → V → Prop) (b B i : V) : Prop :=
  i/b ≤ b ∧ ∃ y < B, Y y (i/b) ∧ digit (i%b) y = 1

instance msg_at_defined (b B : V) [Relativized.level.DefinableRel Y] :
    Relativized.level.DefinablePred (MsgAt Y b B) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold MsgAt
  definability

theorem grid_message (F : WordField p) [Relativized.level.DefinableRel Y] (table : WordTable Y B b) :
    ∃ msg : V → V, Bounded₁ msg ∧ Relativized.level.DefinableFunction₁ msg ∧ (∀ i, msg i < p) ∧
      ∀ i ≤ b, ∀ l < b, ∀ y, Y y i → (msg (i*b+l) = 1 ↔ digit l y = 1) := by
  have d := bit_defined (MsgAt Y b B)
  refine ⟨fun i => (truthBit (MsgAt Y b B i) : V),d.1,d.2,?_,?_⟩
  · intro i
    by_cases h : MsgAt Y b B i
    · simpa [truthBit,h] using F.closed.size
    · simpa [truthBit,h] using F.pow.pos
  · intro i hi l hl y hy
    obtain ⟨z,hz,ez,un⟩ := table i hi
    have eq := un y hy
    subst z
    have ok : MsgAt Y b B (i*b+l) ↔ digit l y = 1 := by
      rw [MsgAt, div_mul_add _ _ hl, mod_mul_add_of_lt _ _ hl]
      exact ⟨fun ⟨_,v,_,hv,h⟩ => by rwa [un v hv] at h,fun h => ⟨hi,y,hz,hy,h⟩⟩
    by_cases h : digit l y = 1 <;> simp [truthBit,ok,h]

end GridMessage

section Interpolation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p X s w K : V} {C d : ℕ}

lemma DecoderScale.grid_room (S : DecoderScale X C d s w p K) :
    GridRoom p w K (curveDegree s) s := by
  refine ⟨⟨S.alphabet,S.power⟩,zero_lt_one.trans S.grid.1,S.grid_small,?_⟩
  have large : (1 : V) ≤ 64 := by simp
  have le : s-1 ≤ curveDegree s := le_mul_of_one_le_left (Arithmetic.zero_le _) large
  exact (sub_add_self_of_le S.grid.1.le).symm.le.trans (add_le_add_left le 1)

lemma tensor_degree_full (s : V) : tensorDegree s 32 = curveDegree s := by
  have e : (32 : V)*2 = 64 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : V)) (by decide : 32*2 = 64)
  rw [tensorDegree, Nat.cast_ofNat, ← mul_assoc, e, curveDegree]

theorem DecoderScale.interpolation (S : DecoderScale X C d s w p K) (F : WordField p) :
    F.Interpolation X C s w K (gridLocation s p 32) := by
  intro B _ Y dY table
  obtain ⟨msg,bmsg,dmsg,lt,bits⟩ := grid_message F table
  obtain ⟨g,T⟩ := tensor_exists (m := (32 : V)) S.grid_room F lt 32
    (by simp) (tensor_degree_full s).le
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := T.bound
  have := T.formula
  have dg : Graph₁ (fun x => g 0 x) := by definability
  have hP : Exponential (w*32) (p^32) := by
    simpa only [Nat.cast_ofNat] using power_scale S.alphabet 32
  have loc {i : V} (hi : i < s^32) := grid_location S.alphabet S.grid_room.positive S.grid_small 32 hi
  refine ⟨g 0,dg.1,dg.2,fun x _ => T.small 0 x,fun _ hi => (loc (hi.trans S.capacity)).1,
    ?_,fun _ _ q _ => T.restriction S.alphabet hP _ q⟩
  intro i hi l hl y hy
  let b := messageLength X C
  have li : i*b+l < (b+1)*b := by
    rw [add_mul,one_mul]
    exact add_lt_add_of_le_of_lt (Arithmetic.mul_le_mul_right hi) hl
  have bound := li.trans S.capacity
  have read := T.grid 0 _ _ bound (loc bound).2
  rw [zero_mul,zero_add] at read
  rw [read]
  exact bits i hi l hl y hy

end Interpolation

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
