import BoundedPrimes.Relativized.PathsLong

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section WalkMixing

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

theorem walk_mixing (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (pw : Pow2 J) (power : Exponential J K) (hk : Brief K) :
    let L := 256*J
    ∃ (b : V) (F : WordField b) (T : V → V → V) (W : V → V → V → V) (d e σ ρ : V),
      Exponential (4*L) b ∧ Brief b ∧ ShiftFamily l N T ∧ WordPaths hn L T W ∧
      (∀ z, PermutationGraph N (fun y x => W z L x = y)) ∧
      0 < d ∧ 0 < e ∧ 0 < σ ∧ 0 < ρ ∧ Brief d ∧ Brief e ∧ Brief σ ∧ Brief ρ ∧
      walkPrecision (2*l) K ≤ e ∧ 2*l*K ≤ ρ ∧
      ∀ c < b, ∀ i < c, ∀ j < c, i ≠ j →
      ∀ A C : V → Prop, Relativized.level.DefinablePred A → Relativized.level.DefinablePred C →
      ∃ r s G,
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (A y)) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (C y)) s ∧
        FamilyTree (fun z y => A (W (F.walkWord i z) L y) ∧ C (W (F.walkWord j z) L y))
          (2*l) N (b*b) σ ρ G ∧
        K*(e*d*b)^2*total (b*b) (fun z => G z (2*l) 0) ≤
          σ*(b*b)*(K*r (2*l) 0*s (2*l) 0+(12+2*L)*(e*d*b)^2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨b,F,T,d,e,σ,ρ,hb,lb,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,go⟩ :=
    curve_mixing hn hl pw power hk
  obtain ⟨W,paths⟩ := prescribed_walks hn sh hb
  have := paths.graph.1
  have := paths.graph.2
  refine ⟨b,F,T,W,d,e,σ,ρ,hb,lb,sh,paths,fun z => paths.permutation sh z le_rfl,
    hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,?_⟩
  intro c hc i hi j hj ne A C dA dC
  exact go c hc i hi j hj ne _ _ A C (fun z y => A (W z (256*J) y))
    (fun z y => C (W z (256*J) y))
    (paths.test sh hb lb dA) (paths.test sh hb lb dC)
    (fun _ hy => paths.count_zero _ _ hy) (fun _ hy => paths.count_zero _ _ hy)
    (by definability) (by definability) (fun _ _ => rfl) (fun _ _ => rfl)

end WalkMixing

section ReduceLetter

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {H M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

lemma reduce_control (hm : Exponential (2*r) M) (le : r ≤ l)
    (ha : a < 2) (hi : i < r) (hc : c < 2) (hd : d < 2) (s y : V) :
    ShiftControl r c d s (a+2*i) (y%M) ↔ ShiftControl l c d s (a+2*i) y := by
  rw [reverse_control ha hi hc hd,reverse_control ha (hi.trans_le le) hc hd]
  have bit : 1-d < 2 := (sub_le_self _ _).trans_lt one_lt_two
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨j,hj,eq,g⟩
    rw [digit_mod_field hm (pack_lt bit hj)] at g
    exact ⟨j,hj.trans_le le,eq,g⟩
  · rintro ⟨j,_,eq,g⟩
    have hj : j < r := (le_self_add.trans_eq eq.symm).trans_lt hi
    exact ⟨j,hj,eq,by rw [digit_mod_field hm (pack_lt bit hj),g]⟩

lemma reduce_mask (hm : Exponential (2*r) M) (le : r ≤ l) (hi : i < 2*r) (a y : V) :
    LetterMask r a (y%M) i ↔ LetterMask l a y i := by
  unfold LetterMask
  split
  · exact Iff.rfl
  split
  · obtain ⟨j,hj,eq|eq⟩ := parity_cases hi
    · rw [eq,← zero_add (2*j)]
      exact reduce_control hm le zero_lt_two hj (lane_range _) (across_range _) _ _
    · rw [eq]
      exact reduce_control hm le one_lt_two hj (lane_range _) (across_range _) _ _
  exact Iff.rfl

theorem reduce_letter (hn : Exponential (2*l) N) (hm : Exponential (2*r) M)
    (big : ShiftFamily l N T) (small : ShiftFamily r M U) (le : r ≤ l)
    (a : V) (hy : y < N) : letter hn T a y % M = letter hm U a (y%M) := by
  have left := letter_value hn big hy a
  have right := letter_value hm small (mod_lt y hm.range_pos) a
  apply word_ext hm (mod_lt _ hm.range_pos) right.1
  intro i hi
  rw [digit_mod_field hm hi,left.2 _ (hi.trans_le (Arithmetic.mul_le_mul_left le)),right.2 _ hi,
    digit_mod_field hm hi,reduce_mask hm le hi]

lemma reduce_twice (hm : Exponential (2*r) M) (hn : Exponential (2*l) N) (le : r ≤ l)
    (x : V) : x%N%M = x%M := by
  apply word_ext hm (mod_lt _ hm.range_pos) (mod_lt _ hm.range_pos)
  intro i hi
  rw [digit_mod_field hm hi,digit_mod_field hn (hi.trans_le (Arithmetic.mul_le_mul_left le)),
    digit_mod_field hm hi]

end ReduceLetter

section ReverseSegment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {H M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

def ReverseSlots (s t z a : V) : Prop :=
  ∀ j < s, slot 4 16 z (s*t+j) = slot 4 16 a (s-(j+1))

instance reverse_slots_defined (s : V) : Relativized.level.DefinableRel₃ (ReverseSlots s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ReverseSlots
  definability

lemma reverse_index (hi : i < s) : s-(i+1) < s ∧ s-((s-(i+1))+1) = i ∧
    s-i = (s-(i+1))+1 := by
  have e := sub_add_self_of_le (succ_le_iff_lt.mpr hi)
  have lt : s-(i+1) < s :=
    (lt_add_one _).trans_le ((add_le_add_right le_add_self _).trans_eq e)
  have r : s-i = s-(i+1)+1 := by
    apply add_right_cancel (b := i)
    rw [sub_add_self_of_le hi.le,add_assoc,add_comm 1 i,e]
  rw [← r]
  exact ⟨lt,by
    apply add_right_cancel (b := s-i)
    rw [sub_add_self_of_le (sub_le_self _ _),add_comm,sub_add_self_of_le hi.le],rfl⟩

lemma segment_bound (ht : t < J) (hj : j < s) : s*t+j < s*J := by
  have top : s*(t+1) ≤ s*J := Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr ht)
  rw [mul_add,mul_one] at top
  exact (add_lt_add_right hj _).trans_le top

theorem WordPaths.reverse_segment (paths : WordPaths hn (s*J) T W)
    (part : WordPaths hm s U Y) (big : ShiftFamily l N T) (small : ShiftFamily r M U)
    (le : r ≤ l) (ht : t < J) (hx : x < N) (rev : ReverseSlots s t z a) :
    Y a s (W z (s*(t+1)) x % M) = W z (s*t) x % M := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have := part.graph.1
  have := part.graph.2
  let v := W z (s*(t+1)) x % M
  have hv : v < M := mod_lt _ hm.range_pos
  have walk : ∀ i ≤ s, Y a i v = W z (s*t+(s-i)) x % M := by
    intro i
    induction i using Relativized.succ_induction
    · definability
    case zero =>
      intro _
      rw [part.zero a v hv,sub_zero]
      unfold v
      rw [mul_add,mul_one]
    case succ i ih =>
      intro bound
      have hi := succ_le_iff_lt.mp bound
      obtain ⟨lt,eq,cut⟩ := reverse_index hi
      have e := rev _ lt
      rw [eq] at e
      rw [part.step a i hi v hv,ih hi.le,cut,← add_assoc,
        paths.step z _ (segment_bound ht lt) x hx,e,reduce_letter hn hm big small le _ (paths.range _ _ _),
        letter_involution hm small _ (mod_lt _ hm.range_pos)]
  simpa only [Arithmetic.sub_self,add_zero] using walk s le_rfl

end ReverseSegment

section AppendSegment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {H M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

def Earlier (s t z z' : V) : Prop :=
  ∀ i < s*t, slot 4 16 z i = slot 4 16 z' i

lemma Earlier.shorten (eq : Earlier s t z z') (hi : i ≤ t) :
    Earlier s i z z' := fun j hj => eq j (hj.trans_le (Arithmetic.mul_le_mul_left hi))

lemma Earlier.copy (eq : Earlier s t z z') (hi : i < t) (rev : ReverseSlots s i z a) :
    ReverseSlots s i z' a := by
  intro j hj
  exact (eq _ (segment_bound hi hj)).symm.trans (rev j hj)

theorem append_reverse (hD : Exponential (4*(s*J)) D) (ht : t < J) (z a : V) :
    ∃ z' < D, Earlier s t z z' ∧ ReverseSlots s t z' a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i y => (i < s*t ∧ y = slot 4 16 z i) ∨
    (¬i < s*t ∧ y = slot 4 16 a (s-(i-s*t+1)))
  have d : Relativized.level.DefinableRel P := by unfold P; definability
  have ex (i : V) (_ : i < s*J) : ∃ y < 16, P i y := by
    by_cases e : i < s*t
    · exact ⟨_,slot_lt word_radix z i,.inl ⟨e,rfl⟩⟩
    · exact ⟨_,slot_lt word_radix a _,.inr ⟨e,rfl⟩⟩
  obtain ⟨z',hz',g⟩ := slot_pack word_radix hD ex
  refine ⟨z',hz',?_,?_⟩
  · intro i hi
    have l := hi.trans_le (Arithmetic.mul_le_mul_left ht.le)
    exact ((g i l).resolve_right (fun h => h.1 hi)).2.symm
  · intro j hj
    have e := (g _ (segment_bound ht hj)).resolve_left
      (fun h => (show s*t ≤ s*t+j from le_self_add).not_gt h.1)
    rw [e.2,add_sub_self']

theorem WordPaths.earlier (paths : WordPaths hn (s*J) T W)
    (hx : x < N) (ht : t ≤ J) (eq : Earlier s t z z') :
    W z (s*t) x = W z' (s*t) x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := paths.graph.1
  have := paths.graph.2
  have g : ∀ i ≤ s*t, W z i x = W z' i x := by
    intro i
    induction i using Relativized.succ_induction
    · definability
    case zero => intro _; rw [paths.zero z x hx,paths.zero z' x hx]
    case succ i ih =>
      intro bound
      have hi := succ_le_iff_lt.mp bound
      have top := hi.trans_le (Arithmetic.mul_le_mul_left ht)
      rw [paths.step z _ top x hx,paths.step z' _ top x hx,eq i hi,ih hi.le]
  exact g _ le_rfl

end AppendSegment

section CubeStages

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

noncomputable def stageSize (N u t : V) := dropBits N (2*(u*t))

structure CubeStages (N l u J : V) : Prop where
  power : Exponential (2*l) N
  room : 2+u*J ≤ l

namespace CubeStages

variable (H : CubeStages N l u J)
include H

lemma cut (ht : t ≤ J) : u*t ≤ l :=
  (Arithmetic.mul_le_mul_left ht).trans (le_add_self.trans H.room)

lemma length (ht : t ≤ J) : 2 ≤ l-u*t := by
  have bound : 2+u*t ≤ l := (add_le_add_right (Arithmetic.mul_le_mul_left ht) _).trans H.room
  exact le_of_add_le_add_right (bound.trans_eq (sub_add_self_of_le (H.cut ht)).symm)

theorem size (ht : t ≤ J) : Exponential (2*(l-u*t)) (stageSize N u t) := by
  have fit := H.cut ht
  obtain ⟨x,⟨_,hx⟩,_⟩ := power_initial_segment H.power (Arithmetic.mul_le_mul_left fit)
  obtain ⟨y,⟨_,hy⟩,_⟩ := power_initial_segment H.power
    (Arithmetic.mul_le_mul_left (sub_le_self l (u*t)))
  have e := hx.add_mul hy
  rw [← mul_add,add_comm (u*t),sub_add_self_of_le fit] at e
  unfold stageSize
  rw [drop_eq hx,← e.uniq H.power,div_mul_right _ hx.range_pos]
  exact hy

lemma nested (ht : t < J) : l-u*(t+1) ≤ l-u*t := by
  have a := H.cut ht.le
  have b := H.cut (succ_le_iff_lt.mpr ht)
  have e : l-u*(t+1)+u = l-u*t := by
    apply add_right_cancel (b := u*t)
    rw [sub_add_self_of_le a,add_assoc,add_comm u]
    have eq := sub_add_self_of_le b
    simpa only [mul_add,mul_one] using eq
  exact le_self_add.trans_eq e

theorem ratio (ht : t < J) (hq : Exponential (2*u) q) :
    stageSize N u t = stageSize N u (t+1)*q := by
  have next := (H.size (succ_le_iff_lt.mpr ht)).add_mul hq
  have e : l-u*(t+1)+u = l-u*t := by
    apply add_right_cancel (b := u*t)
    rw [sub_add_self_of_le (H.cut ht.le),add_assoc,add_comm u]
    have eq := sub_add_self_of_le (H.cut (succ_le_iff_lt.mpr ht))
    simpa only [mul_add,mul_one] using eq
  rw [← mul_add,e] at next
  exact (H.size ht.le).uniq next

end CubeStages

lemma initial_size (N u : V) : stageSize N u 0 = N := by
  have h : Exponential (2*(u*0)) 1 := by rw [mul_zero,mul_zero]; exact Exponential.exponential_zero_one
  rw [stageSize,drop_eq h,div_one]

end CubeStages

section Projection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

noncomputable def stageVertex (W : V → V → V → V) (N u s t z x : V) :=
  W z (s*t) x % stageSize N u t

noncomputable def stageLabel (s b α t : V) := slot (4*s+4*s) (b*b) α t

noncomputable def stageWord (F : WordField b) (N u s t α y : V) :=
  F.walkWord (y/stageSize N u (t+1)) (stageLabel s b α t)

def Accepted (F : WordField b) (W : V → V → V → V) (N u s t α x z : V) : Prop :=
  ∀ i < t, ReverseSlots s i z (stageWord F N u s i α (stageVertex W N u s i z x))

def Projection (F : WordField b) (W : V → V → V → V) (N u s D t α x y : V) : Prop :=
  ∃ z < D, Accepted F W N u s t α x z ∧ y = stageVertex W N u s t z x

theorem accepted_defined (F : WordField b) (N u s : V) (dw : Graph₃ W) :
    Relativized.level.DefinableRel₄ (Accepted F W N u s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  have := dw.1
  have := dw.2
  unfold Accepted stageWord stageVertex stageSize stageLabel
  definability

theorem projection_defined (F : WordField b) (N u s D : V) (dw : Graph₃ W) :
    Relativized.level.DefinableRel₄ (Projection F W N u s D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := accepted_defined F N u s dw
  have := dw.1
  have := dw.2
  unfold Projection stageVertex stageSize
  definability

structure Projector (F : WordField b) (N l u J s D : V)
    (T : V → V → V) (W : V → V → V → V) : Prop where
  stages : CubeStages N l u J
  length : Exponential (4*s) b
  space : Exponential (4*(s*J)) D
  shifts : ShiftFamily l N T
  trace : WordPaths stages.power (s*J) T W

theorem build_projector (F : WordField b) (st : CubeStages N l u J)
    (hb : Exponential (4*s) b) (hD : Exponential (4*(s*J)) D) :
    ∃ T W, Projector F N l u J s D T W := by
  obtain ⟨T,sh⟩ := shift_family st.power
  obtain ⟨W,paths⟩ := prescribed_walks st.power sh hD
  exact ⟨T,W,st,hb,hD,sh,paths⟩

end Projection

section ProjectionAppend

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

theorem stage_range (ht : t ≤ J) (x z : V) :
    stageVertex W N u s t z x < stageSize N u t :=
  mod_lt _ (R.stages.size ht).range_pos

theorem visible (ht : t ≤ J) (g : Projection F W N u s D t α x y) :
    y < stageSize N u t := by
  obtain ⟨z,_,_,rfl⟩ := g
  exact R.stage_range ht _ z

lemma stage_agree (ht : t ≤ J) (hx : x < N) (eq : Earlier s t z z') :
    stageVertex W N u s t z x = stageVertex W N u s t z' x := by
  unfold stageVertex
  rw [R.trace.earlier hx ht eq]

lemma accepted_agree (ht : t ≤ J) (hx : x < N) (eq : Earlier s t z z')
    (g : Accepted F W N u s t α x z) : Accepted F W N u s t α x z' := by
  intro i hi
  rw [← R.stage_agree (hi.le.trans ht) hx (eq.shorten hi.le)]
  exact eq.copy hi (g i hi)

theorem extend (ht : t < J) (hx : x < N) (g : Projection F W N u s D t α x y) :
    ∃ z < D, Accepted F W N u s (t+1) α x z ∧ y = stageVertex W N u s t z x := by
  obtain ⟨z,_,run,rfl⟩ := g
  obtain ⟨v,hv,eq,rev⟩ := append_reverse R.space ht z
    (stageWord F N u s t α (stageVertex W N u s t z x))
  have id := R.stage_agree ht.le hx eq
  refine ⟨v,hv,?_,id⟩
  intro i hi
  rcases eq_or_lt_of_le (lt_succ_iff_le.mp hi) with e|l'
  · subst i
    rw [← id]
    exact rev
  · exact R.accepted_agree ht.le hx eq run i l'

theorem label_space : Exponential ((4*s+4*s)*J) (D*D) := by
  rw [add_mul,mul_assoc]
  exact R.space.add_mul R.space

theorem label_extend (ht : t < J) (α : V) (ha : a < b*b) :
    ∃ β < D*D, stageLabel s b β t = a ∧ ∀ i < t, stageLabel s b β i = stageLabel s b α i :=
  slot_replace (R.length.add_mul R.length) R.label_space ht ha α

theorem identity (hx : x < N) (α y : V) : Projection F W N u s D 0 α x y ↔ y = x := by
  have e (z : V) : stageVertex W N u s 0 z x = x := by
    rw [stageVertex,initial_size,mul_zero,R.trace.zero _ _ hx,mod_eq_self_of_lt hx]
  constructor
  · rintro ⟨z,_,_,rfl⟩
    exact e z
  · rintro rfl
    exact ⟨0,R.space.range_pos,fun i hi => ((Arithmetic.zero_le i).not_gt hi).elim,(e 0).symm⟩

end Projector

lemma label_agree (F : WordField b) (W : V → V → V → V) (N u D x y : V)
    (eq : ∀ i < t, stageLabel s b β i = stageLabel s b α i) :
    Projection F W N u s D t β x y ↔ Projection F W N u s D t α x y := by
  unfold Projection Accepted stageWord
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [eq i hi]

end ProjectionAppend

section ProjectionStep

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

def OneBlock (F : WordField b) (Y : V → V → V → V) (M s a x y : V) : Prop :=
  y < M ∧ Y (F.walkWord (x/M) a) s y = x%M

lemma one_block_defined (F : WordField b) (d : Graph₃ Y) (M s : V) :
    Relativized.level.DefinableRel₃ (OneBlock F Y M s) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := d.1
  have := d.2
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  unfold OneBlock
  definability

theorem WordPaths.one_block (paths : WordPaths hm s U Y) (sh : ShiftFamily r M U)
    (F : WordField b) (a x : V) : ∃! y, OneBlock F Y M s a x y :=
  (paths.permutation sh (F.walkWord (x/M) a) le_rfl).forward _ (mod_lt x hm.range_pos)

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

lemma last_block (ht : t < J) (hx : x < N)
    (sh : ShiftFamily (l-u*(t+1)) (stageSize N u (t+1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y)
    (g : Accepted F W N u s (t+1) α x z) :
    OneBlock F Y (stageSize N u (t+1)) s (stageLabel s b α t)
      (stageVertex W N u s t z x) (stageVertex W N u s (t+1) z x) := by
  have step := R.trace.reverse_segment paths R.shifts sh (sub_le_self _ _) ht hx (g t (lt_add_one t))
  refine ⟨R.stage_range (succ_le_iff_lt.mpr ht) x z,?_⟩
  have eq := reduce_twice (R.stages.size (succ_le_iff_lt.mpr ht)) (R.stages.size ht.le)
    (R.stages.nested ht) (W z (s*t) x)
  exact step.trans eq.symm

theorem step (ht : t < J) (hx : x < N)
    (sh : ShiftFamily (l-u*(t+1)) (stageSize N u (t+1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y) (α y : V) :
    Projection F W N u s D (t+1) α x y ↔
      ∃ v < stageSize N u t, Projection F W N u s D t α x v ∧
        OneBlock F Y (stageSize N u (t+1)) s (stageLabel s b α t) v y := by
  constructor
  · rintro ⟨z,hz,g,rfl⟩
    refine ⟨_,R.stage_range ht.le x z,⟨z,hz,?_,rfl⟩,R.last_block ht hx sh paths g⟩
    exact fun i hi => g i (hi.trans (lt_add_one _))
  · rintro ⟨v,_,old,last⟩
    obtain ⟨z,hz,g,rfl⟩ := R.extend ht hx old
    exact ⟨z,hz,g,(paths.one_block sh F _ _).unique last (R.last_block ht hx sh paths g)⟩

theorem append_label (ht : t < J) (α : V) (ha : a < b*b)
    (sh : ShiftFamily (l-u*(t+1)) (stageSize N u (t+1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y) :
    ∃ β < D*D, ∀ x < N, ∀ y,
      Projection F W N u s D (t+1) β x y ↔
        ∃ v < stageSize N u t, Projection F W N u s D t α x v ∧
          OneBlock F Y (stageSize N u (t+1)) s a v y := by
  obtain ⟨β,hβ,last,eq⟩ := R.label_extend ht α ha
  refine ⟨β,hβ,?_⟩
  intro x hx y
  rw [R.step ht hx sh paths,last]
  apply exists_congr
  intro v
  exact and_congr_right (fun _ => and_congr (label_agree F W N u D x v eq) Iff.rfl)

end Projector

end ProjectionStep

section ProjectionTotal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

theorem total (α : V) (hx : x < N) (ht : t ≤ J) :
    ∃! y, Projection F W N u s D t α x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := projection_defined F N u s D R.trace.graph
  have all : ∀ i ≤ J, ∃ y < stageSize N u i, Projection F W N u s D i α x y ∧
      ∀ v < stageSize N u i, Projection F W N u s D i α x v → v = y := by
    intro i
    induction i using Relativized.succ_induction
    · unfold stageSize
      definability
    case zero =>
      intro _
      exact ⟨x,by rwa [initial_size],(R.identity hx α x).mpr rfl,
        fun v _ => (R.identity hx α v).mp⟩
    case succ i ih =>
      intro top
      have hi := succ_le_iff_lt.mp top
      obtain ⟨v,hv,gv,uv⟩ := ih hi.le
      obtain ⟨U,sh⟩ := shift_family (R.stages.size top)
      obtain ⟨Y,paths⟩ := prescribed_walks (R.stages.size top) sh R.length
      obtain ⟨y,gy,uy⟩ := paths.one_block sh F (stageLabel s b α i) v
      refine ⟨y,gy.1,(R.step hi hx sh paths α y).mpr ⟨v,hv,gv,gy⟩,?_⟩
      intro a _ ga
      obtain ⟨w,hw,gw,e⟩ := (R.step hi hx sh paths α a).mp ga
      rw [uv w hw gw] at e
      exact uy a e
  obtain ⟨y,_,g,e⟩ := all t ht
  exact ⟨y,g,fun v h => e v (R.visible ht h) h⟩

end Projector

theorem shrinking_projections (F : WordField b) (hn : Exponential (2*l) N)
    (fit : 2+u*J ≤ l) (hb : Exponential (4*s) b) (hD : Exponential (4*(s*J)) D) :
    ∃ T W, Projector F N l u J s D T W ∧
      Relativized.level.DefinableRel₄ (Projection F W N u s D) ∧
      (∀ α, ∀ x < N, ∀ t ≤ J, ∃! y, Projection F W N u s D t α x y) ∧
      (∀ α, ∀ x < N, ∀ y, Projection F W N u s D 0 α x y ↔ y = x) ∧
      (∀ t < J, ∀ α, ∀ x < N, ∀ y, Projection F W N u s D (t+1) α x y →
        y < stageSize N u (t+1)) := by
  obtain ⟨T,W,R⟩ := build_projector F (show CubeStages N l u J from ⟨hn,fit⟩) hb hD
  exact ⟨T,W,R,projection_defined F N u s D R.trace.graph,fun α _ hx _ ht => R.total α hx ht,
    fun α _ hx y => R.identity hx α y,fun _ ht _ _ _ _ => R.visible (succ_le_iff_lt.mpr ht)⟩

end ProjectionTotal

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
