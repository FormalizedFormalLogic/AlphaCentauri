import BoundedPrimes.Relativized.Mixing
import BoundedPrimes.Relativized.ColumnsLong

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section IndexedRun

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {U : V → V → V → V → Prop}

def JoinedImage (F : WordField p) (w K h S : V) (U : V → V → V → V → Prop) (z : V) :=
  PointImage F w K h S (U (z/p)) (z%p)

def JoinedUpdate (F : WordField p) (w K h S : V) (U : V → V → V → V → Prop) (z : V) :=
  PointUpdate F w K h S (U (z/p)) (z%p)

theorem joined_image_defined (F : WordField p) (w K h S : V) (d : Relativized.level.DefinableRel₄ U) :
    Relativized.level.DefinableRel₄ (JoinedImage F w K h S U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold JoinedImage PointImage
  definability

theorem joined_update_defined (F : WordField p) (w K h S : V) (d : Relativized.level.DefinableRel₄ U) :
    Relativized.level.DefinableRel₄ (JoinedUpdate F w K h S U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := joined_image_defined F w K h S d
  change Relativized.level.DefinableRel₄ (fun z i a b => JoinedImage F w K h S U z i a b ∨
    (b = 0 ∧ ¬ ∃ v < S*S, JoinedImage F w K h S U z i a v))
  definability

def IndexedRun (F : WordField p) (w K h S r m : V) (U : V → V → V → V → Prop) (z : V) :=
  LongRun F w K h S r m (U z)

theorem indexed_run_defined (F : WordField p) (w K h S r m : V) (d : Relativized.level.DefinableRel₄ U) :
    Relativized.level.DefinableRel₄ (IndexedRun F w K h S r m U) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := small_run_defined (joined_update_defined F w K h S d) w S r m
  have g : Relativized.level.DefinableRel₄ (fun z x i y => ∀ t < p, ∃ a < S*S, ∃ b < S*S,
      ColumnPair F w K h S t x a ∧
      SmallRun (JoinedUpdate F w K h S U) w S r m (t+p*z) i a b ∧
      ColumnPair F w K h S t y b) := by definability
  apply g.of_iff
  intro v
  change IndexedRun F w K h S r m U (v 0) (v 1) (v 2) (v 3) ↔ _
  unfold IndexedRun LongRun ColumnRun
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  unfold SmallRun JoinedUpdate
  rw [low_pack ht,high_pack ht]

end IndexedRun

section PathOperand

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

open Classical in
noncomputable def pathOperand (a o x : V) : V :=
  if o < 4 ∧ a = lane o then distance o else
  if 4 ≤ o ∧ o < 8 ∧ a = across (o-4) then distance (o-4)*(2*x) else 0

lemma distance_cases (o : V) : distance o = 1 ∨ distance o = 2 := by
  rcases mod_two (o/2) with h|h
  · exact .inl (by rw [distance,h,add_zero])
  · exact .inr (by rw [distance,h,one_add_one_eq_two])

lemma path_operand (a o : V) : Operand (pathOperand a o) := by
  unfold pathOperand
  by_cases f : o < 4 ∧ a = lane o
  · exact .inl ⟨_,(distance_range o).2,fun x => ite_eq_left f⟩
  by_cases g : 4 ≤ o ∧ o < 8 ∧ a = across (o-4)
  · rcases distance_cases (o-4) with e|e
    · exact .inr (.inl (fun x => by dsimp only; rw [ite_eq_right f,ite_eq_left g,e,one_mul]))
    · exact .inr (.inr (fun x => by dsimp only; rw [ite_eq_right f,ite_eq_left g,e]))
  exact .inl ⟨0,Arithmetic.zero_le _,fun x => by dsimp only; rw [ite_eq_right f,ite_eq_right g]⟩

theorem path_operand_defined (a : V) : Graph₂ (pathOperand a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let A := fun o => o < 4 ∧ a = lane o
  let B := fun o => 4 ≤ o ∧ o < 8 ∧ a = across (o-4)
  have g : Relativized.level.DefinableRel₃ (fun y o x =>
      (A o ∧ y = distance o) ∨ (¬ A o ∧ ((B o ∧ y = distance (o-4)*(2*x)) ∨ (¬B o ∧ y = 0)))) := by
    unfold A B distance across lane
    definability
  have b : Graph₂ (fun (_ x : V) => 2*(2*(x+1))) := by definability
  obtain ⟨C,hC⟩ := b.1
  refine ⟨⟨C,fun v => le_trans ?_ (hC v)⟩,g.of_iff ?_⟩
  · exact ((path_operand a (v 0)).bound (lt_add_one (v 1))).le
  · intro v
    dsimp only [pathOperand,A,B]
    split <;> first | (split <;> grind only) | grind only

instance path_operand_bounded (a : V) : Bounded₂ (pathOperand a) := (path_operand_defined a).1
instance path_operand_formula (a : V) : Relativized.level.DefinableFunction₂ (pathOperand a) :=
  (path_operand_defined a).2

noncomputable def pathSide (a z i x : V) := pathOperand a (slot 4 16 z i) x

theorem path_plan (z : V) : MovePlan (pathSide 0 z) (pathSide 1 z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  exact ⟨by unfold pathSide; definability,by unfold pathSide; definability,
    fun i => path_operand _ _,fun i => path_operand _ _⟩

end PathOperand

section ReadLanes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

def ReadLanes (l N K x y : V) : Prop :=
  y < N ∧ ∀ i < l, digit (2*i) y = digit i (x%K) ∧ digit (1+2*i) y = digit i (x/K)

instance read_lanes_defined (l N K : V) : Relativized.level.DefinableRel (ReadLanes l N K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReadLanes
  definability

lemma parity_cases (hi : i < 2*l) :
    ∃ j < l, i = 2*j ∨ i = 1+2*j := by
  have lj : i/2 < l := div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  refine ⟨i/2,lj,?_⟩
  have eq := (div_add_mod i 2).symm
  rcases mod_two i with e|e
  · exact .inl (by rwa [e,add_zero] at eq)
  · exact .inr (by rwa [e,add_comm] at eq)

theorem read_lanes (hn : Exponential (2*l) N) (K x : V) :
    ∃! y, ReadLanes l N K x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i => (i%2 = 0 ∧ digit (i/2) (x%K) = 1) ∨ (i%2 = 1 ∧ digit (i/2) (x/K) = 1)
  have d : Relativized.level.DefinablePred P := by unfold P; definability
  obtain ⟨y,⟨hy,bits⟩,_⟩ := bit_comprehension (P := P) hn
  have g : ReadLanes l N K x y := by
    refine ⟨hy,?_⟩
    intro i hi
    have up := pack_lt one_lt_two hi
    constructor
    · apply digit_same
      rw [bits _ (mul_lt_mul_of_pos_left hi zero_lt_two)]
      unfold P
      rw [mod_mul_self_right,div_mul_right _ zero_lt_two]
      simp
    · apply digit_same
      rw [bits _ up]
      unfold P
      rw [low_pack (one_lt_two : (1 : V) < 2),high_pack (one_lt_two : (1 : V) < 2)]
      simp
  refine ⟨y,g,?_⟩
  intro z gz
  apply word_ext hn gz.1 hy
  intro i hi
  obtain ⟨j,hj,e|e⟩ := parity_cases hi
  · rw [e,(gz.2 j hj).1,(g.2 j hj).1]
  · rw [e,(gz.2 j hj).2,(g.2 j hj).2]

theorem load_lanes (hb : Exponential l B) (fit : B ≤ K) (y : V) :
    ∃ x < K*K, DegreeRoom K l 0 x ∧ ∀ i < l,
      digit (2*i) y = digit i (x%K) ∧ digit (1+2*i) y = digit i (x/K) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun i => digit (2*i) y = 1) := by definability
  have e : Relativized.level.DefinablePred (fun i => digit (1+2*i) y = 1) := by definability
  obtain ⟨u,⟨hu,f⟩,_⟩ := bit_comprehension (P := fun i => digit (2*i) y = 1) hb
  obtain ⟨v,⟨hv,g⟩,_⟩ := bit_comprehension (P := fun i => digit (1+2*i) y = 1) hb
  refine ⟨_,pack_lt (hu.trans_le fit) (hv.trans_le fit),?_⟩
  unfold DegreeRoom
  rw [low_pack (hu.trans_le fit),high_pack (hu.trans_le fit),mul_zero,add_zero]
  exact ⟨⟨B,fit,hb,hu,hv⟩,fun i hi => ⟨digit_same (f i hi).symm,digit_same (g i hi).symm⟩⟩

end ReadLanes

section PathTrace

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

def InitialLanes (l N K B y x : V) : Prop :=
  x < K*K ∧ x%K < B ∧ x/K < B ∧ ReadLanes l N K x y

instance initial_lanes_defined (l N K B : V) : Relativized.level.DefinableRel (InitialLanes l N K B) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold InitialLanes
  definability

theorem initial_lanes (hb : Exponential l B) (fit : B ≤ K) (hy : y < N) :
    ∃! x, InitialLanes l N K B y x := by
  obtain ⟨x,hx,⟨C,_,hc,u,v⟩,g⟩ := load_lanes hb fit y
  rw [mul_zero,add_zero] at hc
  rw [hc.uniq hb] at u v
  refine ⟨x,⟨hx,u,v,hy,g⟩,?_⟩
  rintro z ⟨_,a,b,_,f⟩
  have lo := word_ext hb a u (fun i hi => by rw [← (f i hi).1,← (g i hi).1])
  have up := word_ext hb b v (fun i hi => by rw [← (f i hi).2,← (g i hi).2])
  exact (div_add_mod z K).symm.trans (by rw [lo,up,div_add_mod])

def WordMove (K l L z : V) := MoveStep K l L (pathSide 0 z) (pathSide 1 z)

theorem word_move_defined (K l L : V) : Relativized.level.DefinableRel₄ (WordMove K l L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold WordMove MoveStep movePair pathSide
  definability

def PathTrace (K l L N B : V) (A : V → V → V → V → Prop) (z y i v : V) : Prop :=
  ∃ x < K*K, ∃ u < K*K, InitialLanes l N K B y x ∧
    DegreeRoom K l i u ∧ A z x i u ∧ ReadLanes l N K u v ∧ i ≤ L

theorem path_trace_defined (K l L N B : V) (d : Relativized.level.DefinableRel₄ A) :
    Relativized.level.DefinableRel₄ (PathTrace K l L N B A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PathTrace
  definability

structure LaneRuns (K l L N B : V) (A : V → V → V → V → Prop) : Prop where
  hn : Exponential (2*l) N
  hb : Exponential l B
  fit : B ≤ K
  graph : Relativized.level.DefinableRel₄ A
  run : ∀ z, LongIteration K L (DegreeRoom K l) (WordMove K l L z) (A z)

theorem LaneRuns.total (R : LaneRuns K l L N B A) (z : V) (hy : y < N) (hi : i ≤ L) :
    ∃! v, v < N ∧ PathTrace K l L N B A z y i v := by
  obtain ⟨x,ix,ux⟩ := initial_lanes R.hb R.fit hy
  have dx : DegreeRoom K l 0 x := ⟨B,R.fit,by rw [mul_zero,add_zero]; exact R.hb,ix.2.1,ix.2.2.1⟩
  obtain ⟨u,⟨hu,du,gu⟩,_⟩ := (R.run z).total x ix.1 dx i hi
  obtain ⟨v,rv,uv⟩ := read_lanes R.hn K u
  refine ⟨v,⟨rv.1,x,ix.1,u,hu,ix,du,gu,rv,hi⟩,?_⟩
  rintro v' ⟨_,a,_,b,hb,ia,_,ga,rb,_⟩
  rw [ux a ia] at ga
  rw [(R.run z).unique x i hi b hb u hu ga gu] at rb
  exact uv v' rb

theorem LaneRuns.zero (R : LaneRuns K l L N B A) (z : V) (hy : y < N) :
    PathTrace K l L N B A z y 0 y := by
  obtain ⟨x,ix,_⟩ := initial_lanes R.hb R.fit hy
  have dx : DegreeRoom K l 0 x := ⟨B,R.fit,by rw [mul_zero,add_zero]; exact R.hb,ix.2.1,ix.2.2.1⟩
  exact ⟨x,ix.1,x,ix.1,ix,dx,(R.run z).zero x,ix.2.2.2,Arithmetic.zero_le _⟩

theorem ColumnRoom.lanes (R : ColumnRoom n p w K h S r m) (F : WordField p)
    (hn : Exponential (2*l) N) (hb : Exponential l B) (fit : l+2*L ≤ n) :
    LaneRuns K l L N B (IndexedRun F w K h S r m (WordMove K l L)) :=
  ⟨hn,hb,hb.monotone_le R.hk (le_self_add.trans (fit.trans R.length.le)),
    indexed_run_defined F w K h S r m (word_move_defined K l L),
    fun z => (path_plan z).iterate R F fit⟩

end PathTrace

section OperandBits

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

lemma binary_choice (ha : a < 2) : a = 0 ∨ a = 1 :=
  le_one_iff_eq_zero_or_one.mp (lt_succ_iff_le.mp (ha.trans_eq one_add_one_eq_two.symm))

lemma twice_bits (hb : Exponential l B) (hi : i < l) (x : V) :
    digit i (2*x) = 1 ↔ ∃ j < l, i = j+1 ∧ digit j x = 1 := by
  constructor
  · intro eq
    rcases eq_or_lt_of_le (Arithmetic.zero_le i) with e|pos
    · rw [← e,digit_low,mod_mul_self_right] at eq
      exact (zero_ne_one eq).elim
    have r := sub_add_self_of_le (pos_iff_one_le.mp pos)
    have lt := (sub_le_self i 1).trans_lt hi
    refine ⟨i-1,lt,r.symm,?_⟩
    rw [← r,digit_succ (lt.trans_eq hb.log_eq_of_exp.symm),div_mul_right _ zero_lt_two] at eq
    exact eq
  · rintro ⟨j,hj,rfl,e⟩
    rw [digit_succ (hj.trans_eq hb.log_eq_of_exp.symm),div_mul_right _ zero_lt_two,e]

lemma shifted_bits (hb : Exponential l B) (hi : i < l) (o x : V) :
    digit i (distance o*(2*x)) = 1 ↔ ∃ j < l, i = j+distance o ∧ digit j x = 1 := by
  rcases distance_cases o with e|e
  · rw [e,one_mul,twice_bits hb hi]
  rw [e,twice_bits hb hi]
  constructor
  · rintro ⟨u,hu,iu,bit⟩
    obtain ⟨j,hj,uj,bj⟩ := (twice_bits hb hu x).mp bit
    exact ⟨j,hj,by rw [iu,uj,add_assoc,one_add_one_eq_two],bj⟩
  · rintro ⟨j,hj,ij,bj⟩
    rw [← one_add_one_eq_two,← add_assoc] at ij
    have lt : j+1 < l := (lt_add_one _).trans (ij.symm.trans_lt hi)
    exact ⟨j+1,lt,ij,(twice_bits hb lt x).mpr ⟨j,hj,rfl,bj⟩⟩

lemma unit_bit (i : V) : digit i 1 = 1 ↔ i = 0 := by
  rcases eq_or_lt_of_le (Arithmetic.zero_le i) with e|pos
  · rw [← e,digit_low,mod_eq_self_of_lt one_lt_two]
    simp
  rw [digit_above Exponential.exponential_one_two one_lt_two (pos_iff_one_le.mp pos)]
  simp [pos.ne']

lemma flip_bits (hb : Exponential l B) (hi : i < l) (ho : o < 4) :
    digit i (distance o) = 1 ↔ i = o/2 := by
  have small : o/2 < 2 := div_lt_of_lt_mul (ho.trans_eq (by grind only))
  rw [distance,mod_eq_self_of_lt small]
  rcases binary_choice small with eq|eq
  · rw [eq,add_zero,unit_bit]
  rw [eq,one_add_one_eq_two]
  have bit := twice_bits hb hi 1
  rw [mul_one] at bit
  rw [bit]
  constructor
  · rintro ⟨j,_,e,h⟩
    rwa [(unit_bit j).mp h,zero_add] at e
  · intro e
    exact ⟨0,(Arithmetic.zero_le i).trans_lt hi,by rw [zero_add,e],(unit_bit _).mpr rfl⟩

lemma xor_test (hK : Exponential k K) (hx : x < K) (hi : i < k) (y : V) :
    digit i (fieldAdd K x y) = 1 ↔ (digit i x = 1 ↔ ¬digit i y = 1) := by
  rw [(field_add_spec hK hx y).2 i hi]
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i x) with a|a <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with b|b <;>
    simp [a,b]

end OperandBits

section ReverseAxes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

lemma dual_bit (hb : b < 2) : 1-(1-b) = b := by
  rcases binary_choice hb with e|e <;> simp [e]

lemma reverse_axis (hb : b < 2) (hu : u < l) (e : u+1+i = l) :
    axis (2*l) b u = (1-b)+2*i := by
  have small := lt_succ_iff_le.mp (hb.trans_eq one_add_one_eq_two.symm)
  apply add_right_cancel (b := b+2*u+1)
  rw [axis_rank hb hu]
  calc
    _ = 2*(u+1+i) := by rw [e]
    _ = (1-b+b)+2*i+2*u+1 := by rw [sub_add_self_of_le small]; grind only
    _ = _ := by ac_rfl

lemma axis_coordinates (ha : a < 2) (hb : b < 2) (hu : u < l)
    (e : a+2*i = axis (2*l) b u) : a = 1-b ∧ u+1+i = l := by
  have r := sub_add_self_of_le (succ_le_iff_lt.mpr hu)
  have rev : u+1+(l-(u+1)) = l := (add_comm _ _).trans r
  rw [reverse_axis hb hu rev] at e
  have lt : 1-b < 2 := (sub_le_self _ _).trans_lt one_lt_two
  have eq := congrArg (·%2) e
  have eq' := congrArg (·/2) e
  rw [low_pack ha,low_pack lt] at eq
  rw [high_pack ha,high_pack lt] at eq'
  exact ⟨eq,by rw [eq',rev]⟩

lemma reverse_control (ha : a < 2) (hi : i < l) (hb : b < 2) (hc : c < 2) (d y : V) :
    ShiftControl l b c d (a+2*i) y ↔
    a = 1-b ∧ ∃ j < l, i = j+d ∧ digit ((1-c)+2*j) y = 1 := by
  constructor
  · rintro ⟨u,hu,e,top,hit⟩
    obtain ⟨ab,rev⟩ := axis_coordinates ha hb hu e
    have r := sub_add_self_of_le (succ_le_iff_lt.mpr top)
    have rev' : u+d+1+(l-(u+d+1)) = l := (add_comm _ _).trans r
    rw [reverse_axis hc top rev'] at hit
    have eq : i = l-(u+d+1)+d := by
      apply add_left_cancel (a := u+1)
      exact rev.trans (rev'.symm.trans (by ac_rfl))
    exact ⟨ab,_,(le_self_add.trans_eq eq.symm).trans_lt hi,eq,hit⟩
  · rintro ⟨rfl,j,_,rfl,hit⟩
    let u := l-(j+d+1)
    have rev : u+1+(j+d) = l := by
      rw [add_assoc,add_comm 1,sub_add_self_of_le (succ_le_iff_lt.mpr hi)]
    have rev' : u+d+1+j = l := (show u+d+1+j = u+1+(j+d) by ac_rfl).trans rev
    have top := succ_le_iff_lt.mp (le_self_add.trans_eq rev')
    have hu := (le_self_add.trans_lt top : u < l)
    refine ⟨u,hu,(reverse_axis hb hu rev).symm,top,?_⟩
    rw [reverse_axis hc top rev']
    exact hit

end ReverseAxes

section LetterMask

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

open Classical in
def LetterMask (l o y i : V) : Prop :=
  if o < 4 then i = o else
  if o < 8 then ShiftControl l (lane (o-4)) (across (o-4)) (distance (o-4)) i y else False

lemma code_split (ha : a < 2) (i o : V) :
    a+2*i = o ↔ a = lane o ∧ i = o/2 := by
  constructor
  · rintro rfl
    exact ⟨(low_pack ha _).symm,(high_pack ha _).symm⟩
  · rintro ⟨rfl,rfl⟩
    rw [lane,add_comm,div_add_mod]

theorem operand_hit (hb : Exponential l B) (hi : i < l) (ha : a < 2)
    (other : ∀ j < l, digit ((1-a)+2*j) y = digit j x) (o : V) :
    digit i (pathOperand a o x) = 1 ↔ LetterMask l o y (a+2*i) := by
  unfold LetterMask pathOperand
  by_cases lo : o < 4
  · rw [ite_eq_left lo,code_split ha]
    by_cases e : a = lane o
    · rw [ite_eq_left (And.intro lo e),flip_bits hb hi lo]
      simp [e]
    · rw [ite_eq_right (fun h => e h.2),ite_eq_right (fun h => lo.not_ge h.1),digit_zero]
      simp [e]
  have big := le_of_not_gt lo
  rw [ite_eq_right (fun h => lo h.1),ite_eq_right lo]
  by_cases mid : o < 8
  · rw [ite_eq_left mid,reverse_control ha hi (lane_range _) (across_range _)]
    change _ ↔ a = across (o-4) ∧ _
    by_cases e : a = across (o-4)
    · rw [ite_eq_left (And.intro big (And.intro mid e)),shifted_bits hb hi]
      refine ⟨fun ⟨j,hj,eq,g⟩ => ⟨e,j,hj,eq,?_⟩,?_⟩
      · rw [← e,other j hj,g]
      · rintro ⟨_,j,hj,eq,g⟩
        rw [← e,other j hj] at g
        exact ⟨j,hj,eq,g⟩
    · rw [ite_eq_right (fun h => e h.2.2),digit_zero]
      simp [e]
  · rw [ite_eq_right mid,ite_eq_right (fun h => mid h.2.1),digit_zero]
    simp

open Classical in
noncomputable def letter (hn : Exponential (2*l) N) (T : V → V → V) (o y : V) :=
  if o < 4 then flipAt hn o y else if o < 8 then T (o-4) y else y

lemma letter_value (hn : Exponential (2*l) N) (sh : ShiftFamily l N T') (hy : y < N) (o : V) :
    letter hn T' o y < N ∧ ∀ i < 2*l, digit i (letter hn T' o y) = 1 ↔
      (digit i y = 1 ↔ ¬ LetterMask l o y i) := by
  unfold letter LetterMask
  by_cases lo : o < 4
  · simp only [ite_eq_left lo]
    exact flipAt_spec hn o y
  simp only [ite_eq_right lo]
  by_cases mid : o < 8
  · have d := sh.shear (o-4) y hy
    refine ⟨by rw [ite_eq_left mid]; exact d.1,?_⟩
    intro i hi
    rw [ite_eq_left mid,ite_eq_left mid,d.2 i hi]
    simp only [hi,true_and]
  · simp [mid,hy]

end LetterMask

section ReadMove

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

theorem read_move (hn : Exponential (2*l) N) (sh : ShiftFamily l N T')
    (hb : Exponential l B) (hK : Exponential k K) (fit : l ≤ k)
    (hx : x < K*K) (r : ReadLanes l N K x y) (z i : V) :
    ReadLanes l N K (movePair K (pathSide 0 z) (pathSide 1 z) i x)
      (letter hn T' (slot 4 16 z i) y) := by
  let o := slot 4 16 z i
  have lo := mod_lt x hK.range_pos
  have up := div_lt_of_lt_mul hx
  have a := (field_add_spec hK lo (pathOperand 0 o (x/K))).1
  obtain ⟨range,bits⟩ := letter_value hn sh r.1 o
  refine ⟨range,?_⟩
  intro j hj
  unfold movePair pathSide
  rw [low_pack a,high_pack a]
  constructor
  · have other : ∀ u < l, digit ((1-0)+2*u) y = digit u (x/K) := by
      intro u hu
      rw [sub_zero,(r.2 u hu).2]
    have g := operand_hit hb hj zero_lt_two other o
    rw [zero_add] at g
    apply digit_same
    rw [bits _ (mul_lt_mul_of_pos_left hj zero_lt_two),xor_test hK lo (hj.trans_le fit),
      (r.2 j hj).1,g]
  · have other : ∀ u < l, digit ((1-1)+2*u) y = digit u (x%K) := by
      intro u hu
      rw [Arithmetic.sub_self,zero_add,(r.2 u hu).1]
    have g := operand_hit hb hj one_lt_two other o
    apply digit_same
    rw [bits _ (pack_lt one_lt_two hj),xor_test hK up (hj.trans_le fit),
      (r.2 j hj).2,g]

theorem ColumnRoom.trace_step (R : ColumnRoom n p w K h S r m)
    (hn : Exponential (2*l) N) (sh : ShiftFamily l N T') (hb : Exponential l B)
    (fit : l+2*L ≤ n) (runs : LaneRuns K l L N B A)
    (hi : i < L) (g : PathTrace K l L N B A z y i v) :
    PathTrace K l L N B A z y (i+1) (letter hn T' (slot 4 16 z i) v) := by
  obtain ⟨x,hx,u,hu,ix,du,gu,ru,_⟩ := g
  obtain ⟨hs,ds⟩ := (path_plan z).successor R fit hi du
  have next := (runs.run z).step x i hi u hu _ hs gu ⟨hi,du,rfl⟩
  exact ⟨x,hx,_,hs,ix,ds,next,read_move hn sh hb R.hk
    (le_self_add.trans (fit.trans R.length.le)) hu ru z i,succ_le_iff_lt.mpr hi⟩

end ReadMove

section WordPaths

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

structure WordPaths (hn : Exponential (2*l) N) (L : V) (T : V → V → V) (W : V → V → V → V) : Prop where
  graph : Graph₃ W
  range : ∀ z i y, W z i y < N
  zero : ∀ z, ∀ y < N, W z 0 y = y
  step : ∀ z, ∀ i < L, ∀ y < N, W z (i+1) y = letter hn T (slot 4 16 z i) (W z i y)

theorem trace_function (R : LaneRuns K l L N B A) :
    ∃ W : V → V → V → V, Graph₃ W ∧ (∀ z i y, W z i y < N) ∧
      ∀ z, ∀ i ≤ L, ∀ y < N, ∀ v < N, PathTrace K l L N B A z y i v ↔ W z i y = v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := path_trace_defined K l L N B R.graph
  let G := fun z i y v => v < N ∧
    ((i ≤ L ∧ y < N ∧ PathTrace K l L N B A z y i v) ∨ (¬(i ≤ L ∧ y < N) ∧ v = 0))
  have dg : Relativized.level.DefinableRel₄ (fun v z i y => G z i y v) := by
    unfold G
    definability
  have ex (z i y : V) : ∃! v, G z i y v := by
    by_cases h : i ≤ L ∧ y < N
    · obtain ⟨v,⟨hv,g⟩,uv⟩ := R.total z h.2 h.1
      refine ⟨v,⟨hv,.inl ⟨h.1,h.2,g⟩⟩,?_⟩
      rintro u ⟨hu,⟨_,_,e⟩|⟨no,_⟩⟩
      · exact uv u ⟨hu,e⟩
      · exact (no h).elim
    · refine ⟨0,⟨R.hn.range_pos,.inr ⟨h,rfl⟩⟩,?_⟩
      rintro u ⟨_,⟨hi,hy,_⟩|⟨_,e⟩⟩
      · exact (h ⟨hi,hy⟩).elim
      · exact e
  let W := fun z i y => Classical.choose! (ex z i y)
  have eq (v z i y : V) : v = W z i y ↔ G z i y v := Classical.choose!_eq_iff_right _
  have small (z i y : V) := ((eq _ z i y).mp rfl).1
  refine ⟨W,⟨⟨&N,fun v => (small (v 0) (v 1) (v 2)).le⟩,
    dg.of_iff (fun v => eq (v 0) (v 1) (v 2) (v 3))⟩,small,?_⟩
  intro z i hi y hy v hv
  rw [eq_comm,eq]
  simp [G,hv,hi,hy]

theorem prescribed_walks (hn : Exponential (2*l) N) (sh : ShiftFamily l N T')
    (hb : Exponential (4*L) b) : ∃ W, WordPaths hn L T' W := by
  obtain ⟨B,⟨_,hB⟩,_⟩ := power_initial_segment hn (double_le l)
  have small : 2*L ≤ 4*L := Arithmetic.mul_le_mul_right
    (show (2 : V) ≤ 4 from le_self_add.trans_eq (show (2 : V)+2 = 4 by grind only))
  obtain ⟨C,⟨_,hc⟩,_⟩ := power_initial_segment hb small
  obtain ⟨p,w,K,h,S,r,m,R,⟨F⟩⟩ := column_setup (hB.add_mul hc)
  have runs := R.lanes F hn hB le_rfl
  obtain ⟨W,d,range,e⟩ := trace_function runs
  refine ⟨W,d,range,fun z y hy => (e z 0 (Arithmetic.zero_le _) y hy y hy).mp (runs.zero z hy),?_⟩
  intro z i hi y hy
  have g := (e z i hi.le y hy _ (range z i y)).mpr rfl
  have nxt := R.trace_step hn sh hB le_rfl runs hi g
  exact (e z _ (succ_le_iff_lt.mpr hi) y hy _ (letter_value hn sh (range z i y) _).1).mp nxt

end WordPaths

section PathFirst

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

lemma word_radix : Exponential (4 : V) 16 := by
  simpa using (four_bits (V := V))

lemma low_letter (z : V) : slot 4 16 z 0 = z%16 := by
  have h : Exponential ((4 : V)*0) 1 := by rw [mul_zero]; exact Exponential.exponential_zero_one
  rw [slot_eq h,div_one]

lemma word_reduce (hb : Exponential (4*L) b) (hi : i < L) (z : V) :
    slot 4 16 (z%b) i = slot 4 16 z i := by
  obtain ⟨u,_,hu⟩ := place_exists hb hi.le
  have eq : z%b + b*(z/b) = z := (add_comm _ _).trans (div_add_mod z b)
  have h := slot_stable hu.range_pos word_radix.range_pos
    (dvd_mul_of_dvd_left (place_dvd word_radix hu hb hi) (z/b)) (z%b)
  rw [eq] at h
  rw [slot_eq hu,slot_eq hu,h]

lemma word_tail (hb : Exponential (4*L) b) (hi : i ≤ L) (ha : a < 16) (z : V) :
    slot 4 16 (a+16*z) (i+1) = slot 4 16 z i := by
  obtain ⟨u,_,hu⟩ := place_exists hb hi
  have e : Exponential (4*(i+1)) (16*u) := by
    rw [mul_add,mul_one,add_comm]
    exact word_radix.add_mul hu
  rw [slot_eq e,slot_eq hu,Arithmetic.div_mul,high_pack ha]

namespace WordPaths

variable (paths : WordPaths hn L T W)
include paths

theorem reduce (hb : Exponential (4*L) b) (z : V) (hy : y < N) (hi : i ≤ L) :
    W (z%b) i y = W z i y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  revert hi
  induction i using Relativized.succ_induction
  · definability
  case zero => intro _; rw [paths.zero _ _ hy,paths.zero _ _ hy]
  case succ i ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    rw [paths.step _ i lt _ hy,paths.step _ i lt _ hy,ih lt.le,word_reduce hb lt]

theorem first (sh : ShiftFamily l N T) (hb : Exponential (4*L) b) (z : V)
    (ha : a < 16) (hy : y < N) (hi : i < L) :
    W (a+16*z) (i+1) y = W z i (letter hn T a y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  let v := letter hn T a y
  have hv : v < N := (letter_value hn sh hy _).1
  change W _ _ y = W z i v
  revert hi
  induction i using Relativized.succ_induction
  · definability
  case zero =>
    intro h
    rw [paths.step _ _ h _ hy,paths.zero _ _ hy,paths.zero _ _ hv,low_letter,low_pack ha]
  case succ i ih =>
    intro h
    have lt := (lt_add_one i).trans h
    rw [paths.step _ _ h _ hy,paths.step _ _ lt _ hv,ih lt,word_tail hb lt.le ha]

end WordPaths

end PathFirst

section LetterSum

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

lemma brief_sixteen : Brief (16 : V) := by simpa using (standard_brief (V := V) 16)

lemma four_congr (h : ∀ i < 4, f i = g i) : fourSum f = fourSum g := by
  unfold fourSum
  rw [h _ (four_code zero_lt_two zero_lt_two),h _ (four_code zero_lt_two one_lt_two),
    h _ (four_code one_lt_two zero_lt_two),h _ (four_code one_lt_two one_lt_two)]

theorem letter_sum (hn : Exponential (2*l) N) (T : V → V → V) (y : V)
    (dg : Graph₁ g)
    (h : ∀ a < 16, g a = f (letter hn T a y)) :
    total 16 g = 8*f y + (fourMoved T f y + fourMoved (flipAt hn) f y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  have two : Brief (2 : V) := by simpa using (standard_brief (V := V) 2)
  have four : Brief (4 : V) := by simpa using (standard_brief (V := V) 4)
  have eight : Brief (8 : V) := by simpa using (standard_brief (V := V) 8)
  have e : (4 : V)+4 = 8 := by grind only
  have u : (8 : V)+8 = 16 := by grind only
  have a : (4 : V) ≤ 8 := le_self_add.trans_eq e
  have b : (8 : V) ≤ 16 := le_self_add.trans_eq u
  have d : Graph₁ (fun i => g (4+i)) := by definability
  have r : Sums 8 (fun i => g (8+i)) (8*f y) := by
    apply (sum_constant _ _).congr
    intro i hi
    have high : 8 ≤ 8+i := le_self_add
    rw [h _ ((add_lt_add_right hi 8).trans_eq u),letter,ite_eq_right (a.trans high).not_gt,
      ite_eq_right high.not_gt]
  have s := eight.tot dg
  have all := brief_sixteen.tot dg
  have middle := s
  rw [← e] at middle
  have eq := sum_append middle (four.tot dg) (four.tot d)
  rw [e,quad_total two dg,quad_total two d] at eq
  have flips : fourSum g = fourMoved (flipAt hn) f y := by
    apply four_congr
    intro i hi
    rw [h _ (hi.trans_le (a.trans b)),letter,ite_eq_left hi]
    rfl
  have shears : fourSum (fun i => g (4+i)) = fourMoved T f y := by
    apply four_congr
    intro i hi
    have mid := (add_lt_add_right hi 4).trans_eq e
    have low : 4 ≤ 4+i := le_self_add
    rw [h _ (mid.trans_le b),letter,ite_eq_right low.not_gt,ite_eq_left mid,add_sub_self']
    rfl
  rw [← u] at all
  have endpt := sum_append all s r
  rw [u,eq,flips,shears] at endpt
  exact endpt.trans (by ac_rfl)

end LetterSum

section PathCount

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

noncomputable def pathCount (W : V → V → V → V) (b : V) (f : V → V) (i y : V) :=
  total b (fun z => f (W z i y))

namespace WordPaths

variable (paths : WordPaths hn L T W)
include paths

theorem count_defined (lb : Brief b) (df : Graph₁ f) :
    Graph₂ (pathCount W b f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have := df.1
  have := df.2
  exact lb.family₂ (q := fun i y z => f (W z i y)) (by definability)

theorem count_zero (b : V) (f : V → V) (hy : y < N) : pathCount W b f 0 y = b*f y :=
  ((sum_constant b (f y)).congr
    (g := fun z => f (W z 0 y)) (fun z _ => by rw [paths.zero _ _ hy])).total_eq

theorem count_step (sh : ShiftFamily l N T) (hb : Exponential (4*L) b)
    (lb : Brief b) (df : Graph₁ f) (hi : i < L) :
    LazyStep N T (flipAt hn) (pathCount W b f i) (pathCount W b f (i+1)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have := df.1
  have := df.2
  intro y hy
  let g := fun z => f (W z (i+1) y)
  let q := fun z a => g ((a+16*z)%b)
  have dg : Graph₁ g := by unfold g; definability
  have := dg.1
  have := dg.2
  have dq : Graph₂ q := by unfold q; definability
  have ds := lb.family (matrix_flip dq)
  have da : Graph₁ (fun z => g (z%b)) := by definability
  have lr := brief_sixteen (V := V)
  change 16*total b g = _
  rw [← lb.repeat_low lr dg,mul_comm b,lr.unpack lb da dq (fun _ _ _ _ => rfl),lb.swap lr dq]
  apply letter_sum hn T y ds
  intro a ha
  let v := letter hn T a y
  have step (z : V) (_ : z < b) : f (W z i v) = q z a := by
    unfold q g v
    rw [paths.reduce hb _ hy (succ_le_iff_lt.mpr hi),paths.first sh hb z ha hy hi]
  exact lb.identify (f := fun z => f (W z i v)) (by definability) step

theorem test (sh : ShiftFamily l N T) (hb : Exponential (4*L) b)
    (lb : Brief b) (dA : Relativized.level.DefinablePred A) :
    WalkTest N L b T (flipAt hn) (pathCount W b (fun y => truthBit (A y))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  exact ⟨paths.count_defined lb (bit_defined A),by
    intro i _ y _
    have d : Relativized.level.DefinablePred (fun z => A (W z i y)) := by definability
    have lt : pathCount W b (fun y => truthBit (A y)) i y ≤ b*1 :=
      (lb.tot (bit_defined (fun z => A (W z i y)))).bound (fun z _ => by
        dsimp only [truthBit]
        split <;> simp)
    simpa only [mul_one] using lt,
    fun i hi => paths.count_step sh hb lb (bit_defined A) hi⟩

end WordPaths

end PathCount

section PathPermutation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

lemma letter_involution (hn : Exponential (2*l) N) (sh : ShiftFamily l N T) (a : V) (hy : y < N) :
    letter hn T a (letter hn T a y) = y := by
  unfold letter
  by_cases flip : a < 4
  · simp only [ite_eq_left flip]
    apply word_ext hn (flipAt_spec hn _ _).1 hy
    intro i hi
    rw [(flipAt_spec hn _ _).2 i hi,(flipAt_spec hn _ _).2 i hi]
    by_cases eq : i = a <;> simp [eq]
  simp only [ite_eq_right flip]
  by_cases shear : a < 8
  · simp only [ite_eq_left shear]
    have d := shift_block (lane_range (a-4)) (across_range _) (lane_diff _) l (distance (a-4)) N
    have e := sh.shear (a-4) y hy
    exact d.involution hn hy e (sh.shear _ _ e.1)
  simp only [ite_eq_right shear]

lemma letter_reverse (hn : Exponential (2*l) N) (sh : ShiftFamily l N T) (a : V)
    (hx : x < N) (hy : y < N) : letter hn T a x = y ↔ x = letter hn T a y := by
  constructor
  · intro e
    rw [← e,letter_involution hn sh _ hx]
  · intro e
    rw [e,letter_involution hn sh _ hy]

theorem WordPaths.inverse (paths : WordPaths hn L T W) (sh : ShiftFamily l N T)
    (z : V) (hi : i ≤ L) :
    ∀ v < N, ∃ u < N, W z i u = v ∧ ∀ y < N, W z i y = v → y = u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  revert hi
  induction i using Relativized.succ_induction
  · definability
  case zero =>
    intro _ v hv
    refine ⟨v,hv,paths.zero _ _ hv,?_⟩
    intro y hy e
    rwa [paths.zero _ _ hy] at e
  case succ i ih =>
    intro bound v hv
    have lt := succ_le_iff_lt.mp bound
    obtain ⟨u,hu,e,un⟩ := ih lt.le _ (letter_value hn sh hv (slot 4 16 z i)).1
    refine ⟨u,hu,?_,?_⟩
    · rw [paths.step z i lt u hu,letter_reverse hn sh _ (paths.range z i u) hv]
      exact e
    · intro y hy h
      rw [paths.step z i lt y hy,letter_reverse hn sh _ (paths.range z i y) hv] at h
      exact un y hy h

theorem WordPaths.permutation (paths : WordPaths hn L T W) (sh : ShiftFamily l N T)
    (z : V) (hi : i ≤ L) : PermutationGraph N (fun y x => W z i x = y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  refine ⟨by definability,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,e,u⟩ := paths.inverse sh z hi y hy
    exact ⟨x,⟨hx,e⟩,fun v h => u v h.1 h.2⟩
  · exact fun x _ => ⟨_,⟨paths.range z i x,rfl⟩,fun y h => h.2.symm⟩

lemma WordPaths.image (paths : WordPaths hn L T W) (z i : V) (x : V) (A : V → Prop) :
    A (W z i x) ↔ ∃ y < N, A y ∧ W z i x = y := by
  constructor
  · exact fun h => ⟨_,paths.range z i x,h,rfl⟩
  · rintro ⟨_,_,h,rfl⟩
    exact h

end PathPermutation

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
