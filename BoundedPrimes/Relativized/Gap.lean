import BoundedPrimes.Relativized.Supply
import BoundedPrimes.Relativized.Moves

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section MotionFrame

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

structure MotionFrame (l N R D W b B c : V) (f : V → V) (P : V → V → V)
    : Prop extends RevealFrame (2*l) N R D W b P where
  length : 2 ≤ l
  df : Graph₁ f
  hf : ∀ y < N, f y ≤ B
  hc : c ≤ B
  single : b ≤ B
  many : (l-2)*b ≤ B
  brief : Brief (payBound B)
  space : payBound B * (2*l+1) ≤ R

noncomputable def shearFee (n B D : V) :=
  let E := payBound B*D
  fee n E (n*(n*(E+E)))

noncomputable def flipFee (n B D : V) := fee n (payBound B*D) 0

lemma RevealFrame.sibling_bound (h : RevealFrame n N R D W b P) :
    ∀ i < n, ∀ y < N, siblingValues h.power P i y ≤ b :=
  fun i hi y _ => h.bound i hi _ (flipAt_spec h.power i y).1

theorem MotionFrame.shear_group (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T) :
    let Q := siblingValues h.power P
    let a := shearFee (2*l) B D
    MeanLE (2*l) N (W*D) (4*(a+a))
      (fun y => (16*posDot (f y) c (interior l P y) (interior l Q y) + 2*lanesN l P Q y) +
        (8*negDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionN T f y))
      (fun y => (16*negDot (f y) c (interior l P y) (interior l Q y) + 2*lanesP l P Q y) +
        (8*posDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionP T f y)) := by
  have t := (interior_size h.power h.length).2
  have g := sibling_graph h.power h.graph
  apply four_shears (B := B)
  · intro i _
    exact ⟨h.df,lane_defined t h.graph _,lane_defined t g _,h.hc,h.hf,
      fun y hy => (lane_bound t h.graph (lane_range i) h.bound hy).trans h.many,
      fun y hy => (lane_bound t g (lane_range i) h.sibling_bound hy).trans h.many⟩
  · intro i _
    exact shear_cost h.family h.power h.brief h.space
      (shift_block (lane_range i) (across_range i) (lane_diff i) l (distance i) N).stable
      inferInstance (sh.shear i)

theorem MotionFrame.flip_group (h : MotionFrame l N R D W b B c f P) :
    let Q := siblingValues h.power P
    let a := flipFee (2*l) B D
    MeanLE (2*l) N (W*D) (4*(a+a))
      (fun y => 16*posDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (minusSq P Q) y + 2*motionN (flipAt h.power) f y)
      (fun y => 16*negDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (plusSq P Q) y + 2*motionP (flipAt h.power) f y) := by
  have k : 4 ≤ 2*l := le_self_add.trans_eq (interior_partition h.length)
  have room : payBound B ≤ R := by
    have e := h.space
    rw [mul_add,mul_one] at e
    exact le_add_self.trans e
  apply four_boundary (B := B) (interior_size h.power h.length).1 h.graph
    (sibling_graph h.power h.graph)
  · intro i hi
    have lt := hi.trans_le k
    exact ⟨h.df,matrix_row h.graph i,matrix_row (sibling_graph h.power h.graph) i,h.hc,h.hf,
      fun y hy => (h.bound i lt y hy).trans h.single,
      fun y hy => (h.sibling_bound i lt y hy).trans h.single⟩
  · exact fun i hi => flip_cost h.family h.power h.brief room (hi.trans_le k)
  · intro i hi y hy
    have lt := hi.trans_le k
    have e := (h.suffix.reveal h.power lt).odd y hy _ (flipAt_spec h.power i y).1
      (flipAt_axis h.power lt y)
    exact ⟨e.2.symm,e.1.symm⟩

end MotionFrame

section CombinedMoves

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def dirP (hn : Exponential n N) (T : V → V → V) (f : V → V) (y : V) :=
  16*motionP T f y + 2*motionP (flipAt hn) f y

noncomputable def dirN (hn : Exponential n N) (T : V → V → V) (f : V → V) (y : V) :=
  16*motionN T f y + 2*motionN (flipAt hn) f y

noncomputable def motionCost (n B D : V) :=
  4*(shearFee n B D+shearFee n B D)+4*(flipFee n B D+flipFee n B D)

theorem MotionFrame.combined (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (motionCost (2*l) B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        (2*lanesN l P Q y + 4*negNorm (pull l T P y) (pull l T Q y)) +
        8*vectorSum 4 (minusSq P Q) y + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        (2*lanesP l P Q y + 4*posNorm (pull l T P y) (pull l T Q y)) +
        8*vectorSum 4 (plusSq P Q) y + dirP h.power T f y) := by
  apply ((h.shear_group sh).add h.flip_group).weaken
  intro y hy
  rw [split_reveals h.power h.length h.graph,
    split_reveals h.power h.length (sibling_graph h.power h.graph)]
  apply le_of_balance (full_square (f y) c (pull l T P y) (pull l T (siblingValues h.power P) y))
  unfold posDot negDot dirP dirN
  grind only

end CombinedMoves

section NormCosts

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def normFee (n k b D : V) :=
  let E := (b*b+b*b)*D
  fee n (squareLoss k E) (crossLoss n k E)

noncomputable def pullFee (l b D : V) :=
  let k := shiftLength l
  let E := (b*b+b*b)*D
  let J := (l-2)*(b*b+b*b)*D
  let cost := 4*(2*l*(2*l*(J+J))) + 2*l*(4*J+k*E)
  fee (2*l) (k*k*E+4*J) (cost+crossLoss (2*l) k E+cost)

theorem MotionFrame.pull_le (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (pullFee l b D)
      (fun y => posNorm (pull l T P y) (pull l T Q y) + 2*interior l (minusSq P Q) y)
      (fun y => negNorm (pull l T P y) (pull l T Q y) + 2*interior l (plusSq P Q) y) := by
  obtain ⟨_,_,_,_,ha,hs,ht,hu,sa,ss,st,su,eq⟩ :=
    sh.interior_energy h.power h.length h.suffix h.graph h.bound h.family h.small room space
  apply Compared.mean_le
  apply Compared.congr ⟨_,_,ha.add hu,hs.add ht,sa.add su,ss.add st,eq⟩
  · intro y hy
    rw [sh.pull_eq h.power h.length h.graph hy,sh.pull_eq h.power h.length
      (sibling_graph h.power h.graph) hy, mul_add (W*D) (posNorm _ _)]
    rfl
  · intro y hy
    rw [sh.pull_eq h.power h.length h.graph hy,sh.pull_eq h.power h.length
      (sibling_graph h.power h.graph) hy, mul_add (W*D) (negNorm _ _)]
    rfl

theorem NormIdentity.upper (d : NormIdentity n N E a w f g p q) :
    MeanLE n N w (fee n E a) (fun y => posNorm (f y) (g y)+q y)
      (fun y => negNorm (f y) (g y)+p y) := Compared.mean_le d

theorem NormIdentity.lower (d : NormIdentity n N E a w f g p q) :
    MeanLE n N w (fee n E a) (fun y => negNorm (f y) (g y)+p y)
      (fun y => posNorm (f y) (g y)+q y) := Compared.mean_le (Compared.reverse d)

theorem MotionFrame.lanes_le (h : MotionFrame l N R D W b B c f P) :
    let Q := siblingValues h.power P
    let a := normFee (2*l) (l-2) b D
    MeanLE (2*l) N (W*D) (a+a)
      (fun y => lanesP l P Q y + interior l (minusSq P Q) y)
      (fun y => lanesN l P Q y + interior l (plusSq P Q) y) := by
  apply ((h.lane_norm zero_lt_two).upper.add (h.lane_norm one_lt_two).upper).weaken
  intro y _
  unfold lanesP lanesN interior
  dsimp only
  exact le_of_eq (by ac_rfl)

end NormCosts

section GapAssembly

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def assemblyFee (l b B D : V) :=
  let a := normFee (2*l) (l-2) b D
  motionCost (2*l) B D + 2*(a+a) + 4*pullFee l b D

noncomputable def gapFee (l b B D : V) :=
  assemblyFee l b B D + 10*normFee (2*l) (2*l) b D

lemma diag_positive {m : V} (hk : Brief m) (dp : Graph₂ P)
    (dq : Graph₂ Q) (y : V) :
    vectorSum m (minusSq P Q) y ≤ vectorSum m (plusSq P Q) y := by
  obtain ⟨p,q⟩ := square_graphs dp dq
  apply hk.compare (matrix_row (matrix_flip q) y) (matrix_row (matrix_flip p) y)
  intro i _
  unfold plusSq minusSq
  exact le_of_balance (two_mul_le_add_sq (P i y) (Q i y)) (by grind)

theorem MotionFrame.diagonal (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (assemblyFee l b B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        10*interior l (minusSq P Q) y + 8*vectorSum 4 (minusSq P Q) y + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        10*interior l (plusSq P Q) y + 8*vectorSum 4 (plusSq P Q) y + dirP h.power T f y) := by
  apply (((h.combined sh).add (h.lanes_le.scale 2)).add
    ((h.pull_le sh room space).scale 4)).weaken
  intro y _
  exact le_of_eq (by grind only)

theorem MotionFrame.full_diagonal (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (assemblyFee l b B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        10*vectorSum (2*l) (minusSq P Q) y + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        10*vectorSum (2*l) (plusSq P Q) y + dirP h.power T f y) := by
  apply (h.diagonal sh room space).weaken
  intro y _
  have g := sibling_graph h.power h.graph
  obtain ⟨p,q⟩ := square_graphs h.graph g
  have two := (interior_size h.power h.length).1
  have small : Brief (4 : V) := by rw [show (4 : V) = 2*2 by grind]; exact two.mul two
  have pos := diag_positive small h.graph g y
  rw [split_reveals h.power h.length p,split_reveals h.power h.length q]
  apply le_of_balance (add_le_add pos pos)
  grind only

theorem MotionFrame.full_energy (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let Q := siblingValues h.power P
    MeanLE (2*l) N (W*D) (gapFee l b B D)
      (fun y => 16*posDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*negNorm (f y) c +
        10*negNorm (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + dirN h.power T f y)
      (fun y => 16*negDot (f y) c (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + 4*posNorm (f y) c +
        10*posNorm (vectorSum (2*l) P y) (vectorSum (2*l) Q y) + dirP h.power T f y) := by
  apply ((h.full_diagonal sh room space).add ((h.initial le_rfl).lower.scale 10)).weaken
  intro y _
  exact le_of_eq (by grind only)

end GapAssembly

section GapResidual

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

noncomputable def residual (B E : V) := E*(4*B+10*E)

lemma positive_residual (x c z d B E : V) (hx : x ≤ B) (hd : d ≤ E) :
    4*posDot x c (z+d) z + 10*posNorm (z+d) z ≤
    4*negDot x c (z+d) z + 10*negNorm (z+d) z + residual B E := by
  have t : d*(4*x+10*d) ≤ E*(4*B+10*E) :=
    times_le hd (add_le_add (Arithmetic.mul_le_mul_left hx) (Arithmetic.mul_le_mul_left hd))
  have s := t.trans (le_self_add : _ ≤ E*(4*B+10*E) + 4*c*d)
  apply le_of_balance s
  unfold posDot negDot posNorm negNorm residual
  grind only

lemma signed_residual {x : V} (hx : x ≤ B) (hc : c ≤ B) (near : ¬ Apart E u v) :
    4*posDot x c u v + 10*posNorm u v ≤
    4*negDot x c u v + 10*negNorm u v + residual B E := by
  rcases le_total v u with h | h
  · have e := (add_comm v (u-v)).trans (sub_add_self_of_le h)
    have d : u-v ≤ E := (add_le_add_iff_left v).mp
      (e.le.trans (le_of_not_gt fun t => near (.inl t)))
    rw [← e]
    exact positive_residual _ _ _ _ _ _ hx d
  · have e := (add_comm u (v-u)).trans (sub_add_self_of_le h)
    have d : v-u ≤ E := (add_le_add_iff_left u).mp
      (e.le.trans (le_of_not_gt fun t => near (.inr t)))
    rw [← e]
    apply le_of_balance (positive_residual c x u (v-u) B E hc d)
    unfold posDot negDot posNorm negNorm
    grind only

lemma telescope_residual {x : V} (hx : x ≤ B) (hc : c ≤ B)
    (near : ¬ Apart E (u+c) (v+x)) :
    2*posNorm x c + (16*negDot x c u v + 4*posNorm x c + 10*posNorm u v) ≤
    2*negNorm x c + (16*posDot x c u v + 4*negNorm x c + 10*negNorm u v) + residual B E := by
  apply le_of_balance (signed_residual hx hc near)
  unfold posDot negDot posNorm negNorm
  grind only

theorem MeanLE.allowance {p' q' : V → V} (d : MeanLE n N w a p q) (e : V)
    (close : ∀ y < N, p' y + q y ≤ q' y + p y + e) :
    MeanLE n N w (a+w*e) p' q' := by
  have t : MeanLE n N w (w*e) (fun _ => e) (fun _ => 0) := by
    refine ⟨_,w*e,_,_,_,_,constant_tree n N (w*e),constant_tree n N 0,?_,?_,?_⟩ <;> simp
  apply (d.add t).weaken
  intro y hy
  rw [add_zero,← add_assoc]
  exact close y hy

end GapResidual

section GapBound

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

theorem MotionFrame.gap (h : MotionFrame l N R D W b B c f P) (sh : ShiftFamily l N T)
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R)
    (near : ∀ y < N, ¬ Apart E (vectorSum (2*l) P y+c)
      (vectorSum (2*l) (siblingValues h.power P) y+f y)) :
    MeanLE (2*l) N (W*D) (gapFee l b B D+W*D*residual B E)
      (fun y => 2*posNorm (f y) c + dirN h.power T f y)
      (fun y => 2*negNorm (f y) c + dirP h.power T f y) := by
  apply (h.full_energy sh room space).allowance
  intro y hy
  apply le_of_balance (telescope_residual (h.hf y hy) h.hc (near y hy))
  ac_rfl

lemma payBound_short (t : Brief (2 : V)) (s : Brief B) : Brief (payBound B) := by
  have two : Brief (B*B+B*B) := by rw [← two_mul]; exact t.mul (s.mul s)
  have m : (8 : V)+1 ≤ 2*2*(2*2) := by
    exact le_of_eq_of_le (by grind only : (8 : V)+1 = 9)
      (show (9 : V) ≤ 2*2*(2*2) from
        le_self_add.trans_eq (show (9 : V)+7 = 2*2*(2*2) by grind))
  unfold payBound
  rw [show 8*(B*B+B*B)+(B*B+B*B) = (8+1)*(B*B+B*B) by grind]
  exact (((t.mul t).mul (t.mul t)).mono m).mul two

lemma test_room {m : V} (hm : m ≤ 2*n) :
    (b*b+b*b)*(m*m) ≤ payBound (n*b) := by
  have lt : (b*b+b*b)*(m*m) ≤ (b*b+b*b)*(2*n*(2*n)) :=
    Arithmetic.mul_le_mul_left (times_le hm hm)
  apply le_trans lt
  exact le_self_add.trans_eq (show (b*b+b*b)*(2*n*(2*n)) + 5*(n*b*(n*b)+n*b*(n*b))
      = payBound (n*b) by unfold payBound; grind)

end GapBound

section SpectralGap

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

lemma motion_size (hl : 2 ≤ l) :
    2 ≤ 2*l ∧ l-2 ≤ 2*l ∧ shiftLength l ≤ 2*(2*l) := by
  have t : l ≤ 2*l := by rw [two_mul]; exact le_self_add
  exact ⟨hl.trans t,(sub_le_self l 2).trans t,
    Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (sub_le_self l 2))⟩

lemma pay_space (hl : 2 ≤ l) (space : payBound (2*l*b)*(2*l+1) ≤ R) :
    payBound (2*l*b) ≤ R ∧ (l-2)*(b*b+b*b)*(2*l+1) ≤ R := by
  have t := (motion_size hl).2.1
  have h : 2*l ≤ 2*(2*l) := by rw [two_mul (2*l)]; exact le_self_add
  have v := test_room (b := b) h
  have one : 1 ≤ 2*l := one_lt_two.le.trans (motion_size hl).1
  have le : l-2 ≤ 2*l*(2*l) := t.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
  have short : (l-2)*(b*b+b*b) ≤ payBound (2*l*b) := by
    rw [mul_comm (l-2)]
    exact (Arithmetic.mul_le_mul_left le).trans v
  refine ⟨?_,(Arithmetic.mul_le_mul_right short).trans space⟩
  rw [mul_add,mul_one] at space
  exact le_add_self.trans space

theorem MeanTree.motion_frame (tree : MeanTree (2*l) N E f P) (suf : SuffixOnly (2*l) N P)
    (hn : Exponential (2*l) N) (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (small : Brief b) (cap : ∀ i ≤ 2*l, ∀ y < N, P i y ≤ b)
    (space : payBound (2*l*b)*(2*l+1) ≤ R) :
    MotionFrame l N R D W b (2*l*b) (2*P (2*l) 0) (fun y => 2*P 0 y) P := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have t := (motion_size hl).1
  have l₂ := (interior_size hn hl).1
  have ln := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  have lq : Brief (b*b+b*b) := by rw [← two_mul]; exact l₂.mul (small.mul small)
  have h : 2*l ≤ 2*(2*l) := by rw [two_mul (2*l)]; exact le_self_add
  have room := (test_room (b := b) h).trans (pay_space hl space).1
  have := tree.graph.1
  have := tree.graph.2
  exact ⟨⟨hn,fam,lq,room,tree.graph,suf,fun i hi => cap i hi.le⟩,hl,by definability,
    fun y hy => times_le t (cap _ (Arithmetic.zero_le _) y hy),
    times_le t (cap _ le_rfl _ hn.range_pos),
    le_mul_of_one_le_left (Arithmetic.zero_le _) (one_lt_two.le.trans t),
    Arithmetic.mul_le_mul_right (motion_size hl).2.1,payBound_short l₂ (ln.mul small),space⟩

noncomputable def spectralError (l b D W E : V) :=
  gapFee l b (2*l*b) D + W*D*residual (2*l*b) (2*l*(2*E))

theorem spectral_gap (hn : Exponential (2*l) N) (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (tree : MeanTree (2*l) N E f P) (suf : SuffixOnly (2*l) N P)
    (small : Brief b) (cap : ∀ i ≤ 2*l, ∀ y < N, P i y ≤ b)
    (space : payBound (2*l*b)*(2*l+1) ≤ R) (sh : ShiftFamily l N T) :
    let c := 2*P (2*l) 0
    let x := fun y => 2*f y
    MeanLE (2*l) N (W*D) (spectralError l b D W E)
      (fun y => 2*posNorm (x y) c + dirN hn T x y)
      (fun y => 2*negNorm (x y) c + dirP hn T x y) := by
  have h := tree.motion_frame suf hn hl fam small cap space
  have g := h.gap sh ((test_room (motion_size hl).2.2).trans (pay_space hl space).1)
    (pay_space hl space).2 (E := 2*l*(2*E)) (fun y hy => by
      rw [tree.leaf y hy]
      exact tree.telescope suf hn hy)
  apply g.weaken
  intro y hy
  have z (i : V) := tree.leaf _ (sh.shear i y hy).1
  have s (i : V) := tree.leaf _ (flipAt_spec hn i y).1
  simp only [dirP,dirN,motionP,motionN,fourSum,tree.leaf y hy,z,s]
  exact (add_comm _ _).le

end SpectralGap

section WideSupply

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N R D W X K a b : V}

theorem TestSupply.restrict (h : TestSupply n N K D W) (le : R ≤ K) :
    TestSupply n N R D W := by
  intro P dp
  obtain ⟨u,h⟩ := h P dp
  exact ⟨u,h.1,fun t ht => h.2 t (ht.trans_le le)⟩

theorem arbitrary_supply (hn : Exponential n N) (short : Brief a) (R : V) :
    ∃ D W, 0 < D ∧ 0 < W ∧ Brief D ∧ Brief W ∧ a ≤ W ∧ TestSupply n N R D W := by
  obtain ⟨X,d,_,le⟩ := short
  let L : V := ((2^curveThreshold 2 d : ℕ) : V)
  let Y := X+N+2*R+L+2
  have two : (2 : V) ≤ Y := le_add_self
  have xx : X ≤ Y := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have nx : N ≤ Y := le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have rx : 2*R ≤ Y := le_add_self.trans (le_self_add.trans le_self_add)
  have lx : L ≤ Y := le_add_self.trans le_self_add
  have pos : 0 < log Y := pos_iff_one_le.mpr (log_two.ge.trans (log_monotone two))
  have large := (standard_power (V := V) (curveThreshold 2 d)).log_eq_of_exp.ge.trans
    (log_monotone lx)
  have width : n+log Y ≤ ((2 : ℕ) : V)*log Y := by
    rw [Nat.cast_ofNat,two_mul]
    exact add_le_add_left (hn.log_eq_of_exp.ge.trans (log_monotone nx)) _
  obtain ⟨M,K,D,hm,hk,_,dp,bd,s⟩ := uniform_counting 2 d (by decide) large width
  have eq := hm.uniq hn
  subst M
  obtain ⟨k,_,h,e⟩ := log_pos (zero_lt_two.trans_le two)
  have ek := h.uniq hk
  subst k
  have rk : R ≤ K := le_of_not_gt fun t =>
    (rx.trans_lt e).not_ge (Arithmetic.mul_le_mul_left t.le)
  exact ⟨D,(log Y)^d,dp,pow_pos pos _,brief_of_bound bd,
    brief_of_bound (X := Y) (d := d) le_rfl,
    le.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone xx) _),
    TestSupply.restrict s rk⟩

end WideSupply

section SpectralRate

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

lemma gap_polynomial (t b D : V) :
    gapFee (t+2) b (2*(t+2)*b) D ≤ 512*(2*(t+2))^4*b^2*D := by
  let slack := 3584*t^4+21824*t^3+49728*t^2+48192*t+14720
  apply le_trans (le_self_add : _ ≤ gapFee (t+2) b (2*(t+2)*b) D+slack*b^2*D)
  apply le_of_eq
  unfold gapFee assemblyFee motionCost shearFee flipFee pullFee normFee fee squareLoss
    crossLoss payBound shiftLength slack
  have ht : t+2-2 = t := add_right_cancel (sub_add_self_of_le le_add_self)
  simp only [ht]
  grind only

theorem gap_polynomial_bound (hl : 2 ≤ l) :
    gapFee l b (2*l*b) D ≤ 512*(2*l)^4*b^2*D := by
  have t := gap_polynomial (l-2) b D
  rwa [sub_add_self_of_le hl] at t

lemma residual_bound (one : 1 ≤ n) (le : a*E ≤ b) :
    a*residual (n*b) (n*(2*E)) ≤ 48*n^4*b^2 := by
  have he : E ≤ b ∨ a = 0 := by
    rcases (Arithmetic.zero_le a).eq_or_lt with h | h
    · exact .inr h.symm
    · exact .inl ((le_mul_of_one_le_left (Arithmetic.zero_le _) (pos_iff_one_le.mp h)).trans le)
  rcases he with e | e
  · have t : n^2 ≤ n^4 := by
      have n2 : 1 ≤ n^2 := by rw [sq]; exact one.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
      rw [pow_four_eq_sq_sq,sq (n^2)]
      exact le_mul_of_one_le_right (Arithmetic.zero_le _) n2
    calc
      _ = 2*n*(a*E)*(4*(n*b)+10*(n*(2*E))) := by unfold residual; grind only
      _ ≤ 2*n*b*(4*(n*b)+10*(n*(2*b))) :=
        times_le (Arithmetic.mul_le_mul_left le)
          (add_le_add_right (Arithmetic.mul_le_mul_left
            (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left e))) _)
      _ = 48*n^2*b^2 := by grind only
      _ ≤ _ := Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left t)
  · rw [e,zero_mul]
    exact Arithmetic.zero_le _

theorem spectral_error_bound (hl : 2 ≤ l) (le : a*E ≤ b) (prec : a ≤ W) :
    a*spectralError l b D W E ≤ 560*(2*l)^4*b^2*(W*D) := by
  have p := times_le prec (gap_polynomial_bound (b := b) (D := D) hl)
  have q := residual_bound (one_lt_two.le.trans (motion_size hl).1) le
  have t : W*D*(a*residual (2*l*b) (2*l*(2*E))) ≤ W*D*(48*(2*l)^4*b^2) :=
    Arithmetic.mul_le_mul_left q
  apply le_of_balance (add_le_add p t)
  unfold spectralError
  grind only

end SpectralRate

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
