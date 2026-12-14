import BoundedPrimes.Relativized.Gap

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section LazyAlgebra

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

noncomputable def movedRow (T : V → V → V) (f : V → V) (y i : V) := f (T i y)
noncomputable def fourMoved (T : V → V → V) (f : V → V) (y : V) := fourSum (movedRow T f y)

def LazyStep (N : V) (T U : V → V → V) (f g : V → V) : Prop :=
  ∀ y < N, 16*g y = 8*f y + (fourMoved T f y + fourMoved U f y)

lemma LazyStep.scale (d : LazyStep N T U f g) (a : V) :
    LazyStep N T U (fun y => a*f y) (fun y => a*g y) := by
  intro y hy
  dsimp only
  unfold fourMoved
  have t (P : V → V → V) : fourSum (movedRow P (fun z => a*f z) y) = a*fourMoved P f y :=
    four_scale a (movedRow P f y)
  rw [t,t,mul_left_comm 16 a,d y hy]
  grind only

lemma pair_l2 (x y : V) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  apply le_of_balance (two_mul_le_add_sq x y)
  grind only

lemma pair_l2_join (hx : x^2 ≤ a*u) (hy : y^2 ≤ a*v) :
    (x+y)^2 ≤ (2*a)*(u+v) := by
  apply le_trans (pair_l2 x y)
  rw [mul_assoc,mul_add a]
  exact Arithmetic.mul_le_mul_left (add_le_add hx hy)

lemma four_l2 (p : V → V) :
    (fourSum p)^2 ≤ 4 * fourSum (fun i => (p i)^2) := by
  rw [show (4 : V) = 2*2 by grind]
  unfold fourSum
  exact pair_l2_join (pair_l2 _ _) (pair_l2 _ _)

lemma eight_l2 (p q : V → V) :
    (fourSum p+fourSum q)^2 ≤ 8*(fourSum (fun i => (p i)^2)+fourSum (fun i => (q i)^2)) := by
  rw [show (8 : V) = 2*4 by grind]
  exact pair_l2_join (four_l2 p) (four_l2 q)

noncomputable def centerP (c : V) (p : V → V) := fourSum (fun i => posNorm (p i) c)
noncomputable def centerN (c : V) (p : V → V) := fourSum (fun i => negNorm (p i) c)
noncomputable def moveP (x : V) (p : V → V) := fourSum (fun i => posNorm x (p i))
noncomputable def moveN (x : V) (p : V → V) := fourSum (fun i => negNorm x (p i))

lemma four_const (x : V) : fourSum (fun _ => x) = 4*x := by
  unfold fourSum
  grind only

lemma center_expand (c : V) (p : V → V) :
    centerP c p = fourSum (fun i => (p i)^2)+4*c^2 ∧ centerN c p = 2*fourSum p*c ∧
    moveP c p = 4*c^2+fourSum (fun i => (p i)^2) ∧ moveN c p = 2*c*fourSum p := by
  unfold centerP centerN moveP moveN posNorm negNorm
  rw [four_add,four_add,four_const,four_scale (2*c)]
  have e : fourSum (fun i => 2*p i*c) = 2*fourSum p*c := by
    unfold fourSum
    grind only
  exact ⟨rfl,e,rfl,rfl⟩

lemma move_nonneg (x : V) (p : V → V) : moveN x p ≤ moveP x p := by
  unfold moveP moveN fourSum
  exact add_le_add (add_le_add (two_mul_le_add_sq _ _) (two_mul_le_add_sq _ _))
    (add_le_add (two_mul_le_add_sq _ _) (two_mul_le_add_sq _ _))

end LazyAlgebra

section LazyDrop

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

lemma lazy_drop (x y c : V) (p q : V → V) (step : 16*y = 8*x+(fourSum p+fourSum q)) :
    (512*posNorm y c + 510*negNorm x c) +
      (2*negNorm x c + (16*moveP x p + 2*moveP x q) +
        32*((centerN c p+4*posNorm x c)+(centerN c q+4*posNorm x c))) ≤
    (512*negNorm y c + 510*posNorm x c) +
      (2*posNorm x c + (16*moveN x p + 2*moveN x q) +
        32*((centerP c p+4*negNorm x c)+(centerP c q+4*negNorm x c))) := by
  have lp : 512*posNorm y c = 2*posNorm (16*y) (16*c) := by unfold posNorm; grind only
  have ln : 512*negNorm y c = 2*negNorm (16*y) (16*c) := by unfold negNorm; grind only
  have d : 2*(fourSum p+fourSum q)^2 ≤
      2*(8*(fourSum (fun i => (p i)^2)+fourSum (fun i => (q i)^2))) :=
    Arithmetic.mul_le_mul_left (eight_l2 p q)
  have f : 14*moveN x q ≤ 14*moveP x q :=
    Arithmetic.mul_le_mul_left (move_nonneg x q)
  rw [lp,ln,step]
  apply le_of_balance (add_le_add d f)
  obtain ⟨ap,an,_,_⟩ := center_expand c p
  obtain ⟨bp,bn,_,_⟩ := center_expand c q
  obtain ⟨_,_,gp,gn⟩ := center_expand x p
  obtain ⟨_,_,hp,hn⟩ := center_expand x q
  rw [ap,an,bp,bn,gp,gn,hp,hn]
  unfold posNorm negNorm
  grind only

def PreservesSquare (n N w a c : V) (f : V → V) (T : V → V → V) : Prop :=
  MeanLE n N w a
    (fun y => centerP c (movedRow T f y) + 4*negNorm (f y) c)
    (fun y => centerN c (movedRow T f y) + 4*posNorm (f y) c)

theorem lazy_contract (hn : Exponential n N) (step : LazyStep N T (flipAt hn) f g)
    (gap : MeanLE n N w E
      (fun y => 2*posNorm (f y) c + dirN hn T f y)
      (fun y => 2*negNorm (f y) c + dirP hn T f y))
    (sh : PreservesSquare n N w a c f T) (fl : PreservesSquare n N w b c f (flipAt hn)) :
    MeanLE n N w (E+32*(a+b))
      (fun y => 512*posNorm (g y) c + 510*negNorm (f y) c)
      (fun y => 512*negNorm (g y) c + 510*posNorm (f y) c) := by
  unfold PreservesSquare at sh fl
  apply (gap.add ((sh.add fl).scale 32)).weaken
  intro y hy
  exact lazy_drop (f y) (g y) c (movedRow T f y) (movedRow (flipAt hn) f y) (step y hy)

end LazyDrop

section SquareMoves

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

theorem preserve_square (moves : ∀ i < 4, MoveCost n N w a (payBound B) (T i))
    (df : Graph₁ f) (hf : ∀ y < N, f y ≤ B) (hc : c ≤ B) :
    PreservesSquare n N w (4*(a+a)) c f T := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have dp : Graph₁ (fun y => posNorm (f y) c) := by
    unfold posNorm
    simp only [sq]
    definability
  have dq : Graph₁ (fun y => negNorm (f y) c) := by unfold negNorm; definability
  have pos (y : V) (hy : y < N) : posNorm (f y) c ≤ payBound B := by
    unfold posNorm payBound
    rw [sq,sq]
    exact (add_le_add (times_le (hf y hy) (hf y hy)) (times_le hc hc)).trans le_add_self
  have neg (y : V) (hy : y < N) : negNorm (f y) c ≤ payBound B :=
    (two_mul_le_add_sq _ _).trans (pos y hy)
  have e := quad_mean
    (P := fun i y => posNorm (f (T i y)) c + negNorm (f y) c)
    (Q := fun i y => posNorm (f y) c + negNorm (f (T i y)) c)
    (fun i hi => ((moves i hi _ dp pos).2.add (moves i hi _ dq neg).1))
  simp only [four_add,four_const] at e
  apply e.weaken
  intro y _
  unfold centerP centerN movedRow
  exact le_of_eq (by grind only)

theorem shift_square (hn : Exponential (2*l) N) (sh : ShiftFamily l N T)
    (fam : TestSupply (2*l) N R D W) (short : Brief (payBound B))
    (space : payBound B*(2*l+1) ≤ R)
    (df : Graph₁ f) (hf : ∀ y < N, f y ≤ B) (hc : c ≤ B) :
    let a := shearFee (2*l) B D
    PreservesSquare (2*l) N (W*D) (4*(a+a)) c f T := by
  apply preserve_square _ df hf hc
  intro i _
  exact shear_cost fam hn short space
    (shift_block (lane_range i) (across_range i) (lane_diff i) l (distance i) N).stable
    inferInstance (sh.shear i)

theorem flip_square_mean (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2*l) N R D W) (short : Brief (payBound B))
    (space : payBound B ≤ R)
    (df : Graph₁ f) (hf : ∀ y < N, f y ≤ B) (hc : c ≤ B) :
    let a := flipFee (2*l) B D
    PreservesSquare (2*l) N (W*D) (4*(a+a)) c f (flipAt hn) := by
  have k : 4 ≤ 2*l := le_self_add.trans_eq (interior_partition hl)
  exact preserve_square (fun _ hi => flip_cost fam hn short space (hi.trans_le k)) df hf hc

end SquareMoves

section Recenter

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

theorem MeanTree.increase (d : MeanTree n N E f r) (le : E ≤ F) : MeanTree n N F f r :=
  ⟨d.graph,d.leaf,
    fun j hj y hy l hl u hu lo hi => (d.upper j hj y hy l hl u hu lo hi).trans
      (add_le_add_right (Arithmetic.mul_le_mul_left le) _),
    fun j hj y hy l hl u hu lo hi => (d.lower j hj y hy l hl u hu lo hi).trans
      (add_le_add_right (Arithmetic.mul_le_mul_left le) _)⟩

theorem MeanLE.inflate (d : MeanLE n N w a f g) (le : a ≤ b) : MeanLE n N w b f g := by
  obtain ⟨e,z,_,_,_,_,u,v,left,right,rfl⟩ := d
  refine ⟨_,z+(b-(z+n*(e+e))),_,_,_,_,u,v,left,
    right.trans (add_le_add_right le_self_add _),?_⟩
  exact (sub_add_self_of_le le).symm.trans (by ac_rfl)

noncomputable def centerFee (n w E b : V) := (2*b+2*b)*fee n (w*E) 0

theorem MeanTree.center (tree : MeanTree n N E f P) (w : V) (hc : c ≤ b) (hp : P n 0 ≤ b) :
    MeanLE n N w (centerFee n w E b)
      (fun y => posNorm (f y) (P n 0) + negNorm (f y) c)
      (fun y => negNorm (f y) (P n 0) + posNorm (f y) c) := by
  have t := tree.scale w
  have u := (constant_tree n N (w*P n 0)).increase (Arithmetic.zero_le (w*E))
  have left : MeanLE n N w (fee n (w*E) 0) f (fun _ => P n 0) :=
    ⟨_,0,_,_,_,_,t,u,fun y _ => (add_comm _ _).le,by simp,rfl⟩
  have right : MeanLE n N w (fee n (w*E) 0) (fun _ => P n 0) f :=
    ⟨_,0,_,_,_,_,u,t,fun y _ => (add_comm _ _).le,by simp,rfl⟩
  apply ((left.scale (2*c)).add (right.scale (2*P n 0))).inflate _ |>.weaken
  · intro y _
    apply le_of_balance (two_mul_le_add_sq c (P n 0))
    unfold posNorm negNorm
    grind only
  · unfold centerFee
    rw [add_mul]
    exact add_le_add (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hc))
      (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hp))

noncomputable def stepFee (l b D W E : V) :=
  spectralError l b D W E + 32*motionCost (2*l) (2*l*b) D +
    512*centerFee (2*l) (W*D) (2*E) (2*b)

end Recenter

section LazyContraction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

theorem lazy_contraction (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2*l) N R D W)
    (tree : MeanTree (2*l) N E f P) (suf : SuffixOnly (2*l) N P)
    (small : Brief b) (cap : ∀ i ≤ 2*l, ∀ y < N, P i y ≤ b)
    (next : MeanTree (2*l) N E g Q) (cq : Q (2*l) 0 ≤ b)
    (space : payBound (2*l*b)*(2*l+1) ≤ R) (sh : ShiftFamily l N T)
    (step : LazyStep N T (flipAt hn) f g) :
    MeanLE (2*l) N (W*D) (stepFee l b D W E)
      (fun y => 512*posNorm (2*(g y)) (2*Q (2*l) 0) + 510*negNorm (2*(f y)) (2*P (2*l) 0))
      (fun y => 512*negNorm (2*(g y)) (2*Q (2*l) 0) + 510*posNorm (2*(f y)) (2*P (2*l) 0)) := by
  have h := tree.motion_frame suf hn hl fam small cap space
  have fs : LazyStep N T (flipAt hn) (P 0) (Q 0) := by
    intro y hy
    have z (i : V) := tree.leaf _ (sh.shear i y hy).1
    have s (i : V) := tree.leaf _ (flipAt_spec hn i y).1
    simpa only [fourMoved,movedRow,fourSum,tree.leaf y hy,next.leaf y hy,z,s] using step y hy
  have near (y : V) (hy : y < N) : ¬ Apart (2*l*(2*E))
      (vectorSum (2*l) P y + 2*P (2*l) 0)
      (vectorSum (2*l) (siblingValues hn P) y + 2*P 0 y) := by
    rw [tree.leaf y hy]
    exact tree.telescope suf hn hy
  have gap := h.gap sh ((test_room (motion_size hl).2.2).trans (pay_space hl space).1)
    (pay_space hl space).2 near
  have a := shift_square hn sh fam h.brief space h.df h.hf h.hc
  have d := flip_square_mean hn hl fam h.brief (pay_space hl space).1 h.df h.hf h.hc
  have k := lazy_contract hn (fs.scale 2) gap a d
  have c := (next.scale 2).center (W*D) (c := 2*P (2*l) 0) (b := 2*b)
    (Arithmetic.mul_le_mul_left (cap _ le_rfl _ hn.range_pos)) (Arithmetic.mul_le_mul_left cq)
  apply (k.add (c.scale 512)).weaken
  intro y hy
  simp only [tree.leaf y hy,next.leaf y hy]
  exact le_of_eq (by grind only)

end LazyContraction

section LazyRate

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

lemma center_cost_bound (one : 1 ≤ n) (le : a*E ≤ b) :
    a*centerFee n w (2*E) (2*b) ≤ 32*n^4*b^2*w := by
  have t : n ≤ n^4 := by
    have e := le_mul_of_one_le_right (Arithmetic.zero_le n) one
    have g : n ≤ n^2 := by rw [sq]; exact e
    rw [pow_four_eq_sq_sq,sq (n^2)]
    exact g.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) (one.trans g))
  calc
    _ = 32*b*w*(n*(a*E)) := by unfold centerFee fee; grind only
    _ ≤ 32*b*w*(n^4*b) := Arithmetic.mul_le_mul_left (times_le t le)
    _ = _ := by grind only

lemma motion_cost_bound (hl : 2 ≤ l) (prec : a ≤ W) :
    a*motionCost (2*l) (2*l*b) D ≤ 512*(2*l)^4*b^2*(W*D) := by
  have t : motionCost (2*l) (2*l*b) D ≤ gapFee l b (2*l*b) D :=
    le_self_add.trans (le_self_add.trans le_self_add)
  exact (times_le prec (t.trans (gap_polynomial_bound hl))).trans_eq (by grind only)

theorem step_error_bound (hl : 2 ≤ l) (le : a*E ≤ b) (prec : a ≤ W) :
    a*stepFee l b D W E ≤ 33328*(2*l)^4*b^2*(W*D) := by
  have g := spectral_error_bound (D := D) hl le prec
  have t : 32*(a*motionCost (2*l) (2*l*b) D) ≤ 32*(512*(2*l)^4*b^2*(W*D)) :=
    Arithmetic.mul_le_mul_left (motion_cost_bound hl prec)
  have c : 512*(a*centerFee (2*l) (W*D) (2*E) (2*b)) ≤ 512*(32*(2*l)^4*b^2*(W*D)) :=
    Arithmetic.mul_le_mul_left (center_cost_bound (one_lt_two.le.trans (motion_size hl).1) le)
  apply le_of_balance (add_le_add (add_le_add g t) c)
  unfold stepFee
  grind only

end LazyRate

section VarianceStep

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

lemma positive_step {p q r s : V} (h : 512*p+510*s ≤ 512*q+510*r+E) :
    512*(p-q) ≤ 510*(r-s)+E := by
  rcases le_total p q with l | l
  · rw [sub_eq_zero_iff_le.mpr l,mul_zero]
    exact Arithmetic.zero_le _
  have top : r ≤ r-s+s := by
    rcases le_total r s with k | k
    · exact k.trans le_add_self
    · exact (sub_add_self_of_le k).ge
  have t := h.trans (add_le_add_left (add_le_add_right
    (Arithmetic.mul_le_mul_left top) (512*q)) E)
  apply (add_le_add_iff_right (512*q+510*s)).mp
  calc
    _ = 512*(p-q+q)+510*s := by grind only
    _ = 512*p+510*s := by rw [sub_add_self_of_le l]
    _ ≤ _ := t
    _ = _ := by grind only

noncomputable def varianceLoss (n F err : V) :=
  err+n*((512*F+510*F)+(512*F+510*F))

theorem variance_step (hn : Exponential n N)
    (d : MeanLE n N w E
      (fun y => 512*p y+510*k y) (fun y => 512*q y+510*h y))
    (p₁ : MeanTree n N F (fun y => w*p y) P) (q₁ : MeanTree n N F (fun y => w*q y) Q)
    (p₀ : MeanTree n N F (fun y => w*h y) T) (q₀ : MeanTree n N F (fun y => w*k y) U) :
    512*(P n 0-Q n 0) ≤ 510*(T n 0-U n 0)+varianceLoss n F E := by
  have left := (p₁.scale 512).add (q₀.scale 510)
  have right := (q₁.scale 512).add (p₀.scale 510)
  have e := d.bound hn
    ⟨left.graph,fun y hy => (left.leaf y hy).trans (by grind only),left.upper,left.lower⟩
    ⟨right.graph,fun y hy => (right.leaf y hy).trans (by grind only),right.upper,right.lower⟩
  exact positive_step e

end VarianceStep

section DecayBlock

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

lemma block_succ {s t : V} (small : i+1 ≤ 256)
    (ih : (512+2*i)*s ≤ 512*x+2*i*E) (step : 512*t ≤ 510*s+E) :
    (512+2*(i+1))*t ≤ 512*x+2*(i+1)*E := by
  have one : (1 : V) ≤ 512 := le_self_add.trans_eq (show (1 : V)+511 = 512 by grind)
  have m : (512+2*(i+1))*510 ≤ 512*(512+2*i) :=
    le_self_add.trans_eq (show (512+2*(i+1))*510 + (4+4*i) = 512*(512+2*i) by grind only)
  have e : 512+2*(i+1) ≤ 1024 :=
    (add_le_add_right (Arithmetic.mul_le_mul_left small) 512).trans_eq (by grind only)
  apply (mul_le_mul_iff_right₀ (pos_iff_one_le.mpr one)).mp
  calc
    _ = (512+2*(i+1))*(512*t) := by grind only
    _ ≤ (512+2*(i+1))*(510*s+E) := Arithmetic.mul_le_mul_left step
    _ = (512+2*(i+1))*510*s+(512+2*(i+1))*E := by grind only
    _ ≤ 512*(512+2*i)*s+1024*E :=
      add_le_add (Arithmetic.mul_le_mul_right m) (Arithmetic.mul_le_mul_right e)
    _ = 512*((512+2*i)*s)+1024*E := by grind only
    _ ≤ 512*(512*x+2*i*E)+1024*E := add_le_add_left (Arithmetic.mul_le_mul_left ih) _
    _ = _ := by grind only

theorem decay_block (df : Graph₁ f)
    (step : ∀ j < L, 512*f (j+1) ≤ 510*f j+E) (fit : i+256 ≤ L) :
    2*f (i+256) ≤ f i+E := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have aux (j : V) (hj : j ≤ 256) : (512+2*j)*f (i+j) ≤ 512*f i+2*j*E := by
    induction j using Relativized.succ_induction
    · definability
    case zero => simp
    case succ j ih =>
      have lt := succ_le_iff_lt.mp hj
      rw [← add_assoc]
      exact block_succ hj (ih lt.le) (step _ ((add_lt_add_right lt i).trans_le fit))
  have one : (1 : V) ≤ 512 := le_self_add.trans_eq (show (1 : V)+511 = 512 by grind)
  apply (mul_le_mul_iff_right₀ (pos_iff_one_le.mpr one)).mp
  apply le_of_balance (aux _ le_rfl)
  grind only

end DecayBlock

section DyadicDecay

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

theorem dyadic_decay (df : Graph₁ f)
    (step : ∀ j < L, 512*f (j+1) ≤ 510*f j+E) (fit : 256*J ≤ L)
    (hK : Exponential J K) :
    K*f (256*J) ≤ f 0 + K*E := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have aux (i : V) (hi : i ≤ J) :
      ∀ z ≤ K, Exponential i z → z*f (256*i) ≤ f 0 + z*E := by
    induction i using Relativized.succ_induction
    · definability
    case zero =>
      intro z _ h
      rw [Exponential.zero_uniq h,mul_zero,one_mul]
      exact le_self_add
    case succ i ih =>
      intro z hz h
      obtain ⟨v,rfl,hv⟩ := Exponential.exponential_succ.mp h
      have t := ih (succ_le_iff_lt.mp hi).le v (le_trans le_two_mul_left hz) hv
      have bound : 256*i+256 ≤ L := by
        rw [← mul_add_one]
        exact (Arithmetic.mul_le_mul_left hi).trans fit
      have e := decay_block df step bound
      rw [mul_add,mul_one]
      calc
        _ = v*(2*f (256*i+256)) := by grind only
        _ ≤ v*(f (256*i)+E) := Arithmetic.mul_le_mul_left e
        _ = v*f (256*i)+v*E := mul_add _ _ _
        _ ≤ f 0 + v*E + v*E := add_le_add_left t _
        _ = _ := by grind only
  exact aux _ le_rfl _ le_rfl hK

end DyadicDecay

section VarianceRows

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

noncomputable def varianceP (n M : V) (P : V → V → V) (H : V → V → V → V) (i y : V) :=
  posNorm (2*(M*P i y)) (2*H i n 0)
noncomputable def varianceN (n M : V) (P : V → V → V) (H : V → V → V → V) (i y : V) :=
  negNorm (2*(M*P i y)) (2*H i n 0)

noncomputable def varRoot (n : V) (A₁ A₂ : V → V → V → V) (i : V) :=
  A₁ i n 0 - A₂ i n 0

lemma varRoot_graph (h₁ : Graph₃ A₁) (h₂ : Graph₃ A₂)
    (n : V) : Graph₁ (varRoot n A₁ A₂) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h₁.1
  have := h₁.2
  have := h₂.1
  have := h₂.2
  unfold varRoot
  definability

lemma variance_graphs (dp : Graph₂ P) (dh : Graph₃ H)
    (n M : V) :
    Graph₂ (varianceP n M P H) ∧
    Graph₂ (varianceN n M P H) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have := dh.1
  have := dh.2
  unfold varianceP varianceN posNorm negNorm
  simp only [sq]
  constructor <;> definability

lemma variance_cap (hx : x ≤ b) (hc : c ≤ b) :
    posNorm (2*x) (2*c) ≤ 8*b^2 := by
  have e : 2*x ≤ 2*b := Arithmetic.mul_le_mul_left hx
  have g : 2*c ≤ 2*b := Arithmetic.mul_le_mul_left hc
  unfold posNorm
  rw [sq,sq]
  exact (add_le_add (times_le e e) (times_le g g)).trans_eq (by grind only)

theorem variance_rows (hn : Exponential n N) (fam : TestSupply n N R D W)
    (dp : Graph₂ P) (cap : ∀ i < L, ∀ y < N, P i y ≤ b)
    (tree : GridFamily P L n N b d e H)
    (short : Brief (8*(e*d*b)^2)) (space : 8*(e*d*b)^2*L ≤ R) :
    ∃ U V, GridFamily (varianceP n (e*d) P H) L n N (8*(e*d*b)^2) D W U ∧
      GridFamily (varianceN n (e*d) P H) L n N (8*(e*d*b)^2) D W V := by
  obtain ⟨p,q⟩ := variance_graphs dp tree.1 n (e*d)
  have bd (i : V) (hi : i < L) (y : V) (hy : y < N) : varianceP n (e*d) P H i y ≤ 8*(e*d*b)^2 :=
    variance_cap (Arithmetic.mul_le_mul_left (cap i hi y hy))
      ((tree.2 i hi).2.2 _ le_rfl _ hn.range_pos)
  obtain ⟨U,hu⟩ := fam.grid short space p bd
  obtain ⟨V,hv⟩ := fam.grid short space q (fun i hi y hy =>
    (two_mul_le_add_sq _ _).trans (bd i hi y hy))
  exact ⟨U,V,hu,hv⟩

end VarianceRows

section WalkBounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

noncomputable def walkLoss (l b D W E : V) :=
  varianceLoss (2*l) (8*b^2*D) (stepFee l b D W E)

structure WalkRows (L n N b d e D W : V) (P : V → V → V)
    (H A₁ A₂ : V → V → V → V) : Prop where
  means : GridFamily P (L+1) n N b d e H
  plus : GridFamily (varianceP n (e*d) P H) (L+1) n N (8*(e*d*b)^2) D W A₁
  minus : GridFamily (varianceN n (e*d) P H) (L+1) n N (8*(e*d*b)^2) D W A₂

lemma WalkRows.root_bound (h : WalkRows L n N b d e D W P H A₁ A₂)
    (hn : Exponential n N) (hi : i ≤ L) :
    varRoot n A₁ A₂ i ≤ W*D*(8*(e*d*b)^2) :=
  (sub_le_self _ _).trans ((h.plus.2 i (lt_succ_iff_le.mpr hi)).2.2 _ le_rfl _ hn.range_pos)

theorem WalkRows.contract (h : WalkRows L (2*l) N b d e D W P H A₁ A₂)
    (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2*l) N R D W) (short : Brief (e*d*b))
    (space : payBound (2*l*(e*d*b))*(2*l+1) ≤ R)
    (sh : ShiftFamily l N T) (hi : i < L)
    (step : LazyStep N T (flipAt hn) (P i) (P (i+1))) :
    512*varRoot (2*l) A₁ A₂ (i+1) ≤
      510*varRoot (2*l) A₁ A₂ i + walkLoss l (e*d*b) D W (b*d) := by
  have t := lt_succ_iff_le.mpr hi.le
  have u := lt_succ_iff_le.mpr (succ_le_iff_lt.mpr hi)
  obtain ⟨p,s,c⟩ := h.means.2 i t
  obtain ⟨q,_,k⟩ := h.means.2 (i+1) u
  have law := lazy_contraction hn hl fam p s short c q (k _ le_rfl _ hn.range_pos)
    space sh (step.scale (e*d))
  exact variance_step hn (p := varianceP (2*l) (e*d) P H (i+1))
    (q := varianceN (2*l) (e*d) P H (i+1))
    (h := varianceP (2*l) (e*d) P H i)
    (k := varianceN (2*l) (e*d) P H i) law
    (h.plus.2 _ u).1 (h.minus.2 _ u).1 (h.plus.2 _ t).1 (h.minus.2 _ t).1

theorem WalkRows.decay (h : WalkRows L (2*l) N b d e D W P H A₁ A₂)
    (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2*l) N R D W) (short : Brief (e*d*b))
    (space : payBound (2*l*(e*d*b))*(2*l+1) ≤ R)
    (sh : ShiftFamily l N T) (step : ∀ i < L, LazyStep N T (flipAt hn) (P i) (P (i+1)))
    (fit : 256*J ≤ L) (power : Exponential J K) :
    K*varRoot (2*l) A₁ A₂ (256*J) ≤ W*D*(8*(e*d*b)^2) + K*walkLoss l (e*d*b) D W (b*d) :=
  (dyadic_decay (varRoot_graph h.plus.1 h.minus.1 _)
    (fun i hi => h.contract hn hl fam short space sh hi (step i hi)) fit power).trans
    (add_le_add_left (h.root_bound hn (Arithmetic.zero_le _)) _)

end WalkBounds

section WalkRate

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

lemma standard_brief (m : ℕ) : Brief (m : V) := by
  apply brief_of_bound (d := 1) (X := ((2^m : ℕ) : V))
  rw [pow_one,(standard_power (V := V) m).log_eq_of_exp]

noncomputable def walkPrecision (n K : V) := 49680*n^4*K

lemma walk_precision_short (hn : Exponential n N) (hk : Brief K) : Brief (walkPrecision n K) := by
  have t := (tree_height_short hn).mono (le_self_add : n ≤ n+1)
  have c : Brief (49680 : V) := by simpa only [Nat.cast_ofNat] using standard_brief (V := V) 49680
  unfold walkPrecision
  rw [pow_four_eq_sq_sq,sq,sq]
  exact (c.mul ((t.mul t).mul (t.mul t))).mul hk

lemma n_le_fourth (one : 1 ≤ n) : n ≤ n^4 := by
  have e := le_mul_of_one_le_right (Arithmetic.zero_le n) one
  have g : n ≤ n^2 := by rw [sq]; exact e
  rw [pow_four_eq_sq_sq,sq (n^2)]
  exact g.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) (one.trans g))

theorem walk_error_bound (hl : 2 ≤ l) (le : a*E ≤ b) (prec : a ≤ W) :
    a*walkLoss l b D W E ≤ 49680*(2*l)^4*b^2*(W*D) := by
  have t := step_error_bound (D := D) hl le prec
  have n4 := n_le_fourth (one_lt_two.le.trans (motion_size hl).1)
  have r : 16352*(2*l*a)*(b^2*D) ≤ 16352*((2*l)^4*W)*(b^2*D) :=
    Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left (times_le n4 prec))
  apply le_of_balance (add_le_add t r)
  unfold walkLoss varianceLoss
  grind only

theorem walk_error_at_precision (hl : 2 ≤ l)
    (le : walkPrecision (2*l) K * E ≤ b) (prec : walkPrecision (2*l) K ≤ W) :
    K*walkLoss l b D W E ≤ W*D*b^2 := by
  have pos : 0 < (49680 : V) :=
    pos_iff_one_le.mpr (le_self_add.trans_eq (show (1 : V)+49679 = 49680 by grind))
  have posn := zero_lt_two.trans_le (motion_size hl).1
  apply (mul_le_mul_iff_right₀ (mul_pos pos (pow_pos posn 4))).mp
  apply le_of_balance (walk_error_bound (D := D) hl le prec)
  unfold walkPrecision
  grind only

end WalkRate

section MeanMotion

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

def BothMeans (n N w E : V) (f g : V → V) : Prop :=
  MeanLE n N w E f g ∧ MeanLE n N w E g f

lemma BothMeans.add (x : BothMeans n N w E f g) (y : BothMeans n N w F p q) :
    BothMeans n N w (E+F) (fun i => f i+p i) (fun i => g i+q i) :=
  ⟨x.1.add y.1,x.2.add y.2⟩

lemma BothMeans.change (x : BothMeans n N w E f g)
    (e : ∀ i < N, p i + g i = q i + f i) :
    BothMeans n N w E p q :=
  ⟨x.1.weaken (fun i hi => (e i hi).le),x.2.weaken (fun i hi => (e i hi).ge)⟩

theorem motion_mean (moves : ∀ i < 4, MoveCost n N w E b (T i))
    (df : Graph₁ f) (cap : ∀ y < N, f y ≤ b) :
    BothMeans n N w (4*E) (fun y => 4*f y) (fourMoved T f) := by
  have x := quad_mean (P := fun _ y => f y) (Q := fun i y => f (T i y))
    (fun i hi => (moves i hi f df cap).1)
  have z := quad_mean (Q := fun _ y => f y) (P := fun i y => f (T i y))
    (fun i hi => (moves i hi f df cap).2)
  simp only [four_const] at x z
  exact ⟨x,z⟩

theorem step_mean (moves : ∀ i < 4, MoveCost n N w E b (T i))
    (flips : ∀ i < 4, MoveCost n N w F b (U i))
    (df : Graph₁ f) (cap : ∀ y < N, f y ≤ b) (step : LazyStep N T U f g) :
    BothMeans n N w (4*E+4*F) (fun y => 16*f y) (fun y => 16*g y) := by
  apply ((motion_mean moves df cap).add (motion_mean flips df cap)).change
  intro i hi
  rw [step i hi]
  grind only

lemma BothMeans.roots (d : BothMeans n N w a f g) (hn : Exponential n N)
    (u : MeanTree n N E (fun y => w*f y) r) (v : MeanTree n N E (fun y => w*g y) s) :
    ¬ Apart (a+n*(E+E)) (r n 0) (s n 0) :=
  fun bad => bad.elim (d.1.bound hn u v).not_gt (d.2.bound hn v u).not_gt

end MeanMotion

section MeanDrift

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

lemma motion_cancel
    (close : ¬ Apart (4*fee n E (n*(n*(E+E)))+4*fee n E 0+n*(16*E+16*E)) (16*x) (16*y)) :
    ¬ Apart (n*(n+3)*E) x y := by
  let c := 4*fee n E (n*(n*(E+E)))+4*fee n E 0+n*(16*E+16*E)
  have lt : c ≤ 16*(n*(n+3)*E) :=
    le_self_add.trans_eq (show c+8*n*n*E = 16*(n*(n+3)*E) by unfold c fee; grind only)
  have one : (1 : V) ≤ 16 := le_self_add.trans_eq (show (1 : V)+15 = 16 by grind)
  have aux {a b : V} (h : 16*a ≤ 16*b+c) : a ≤ b+n*(n+3)*E := by
    apply (mul_le_mul_iff_right₀ (pos_iff_one_le.mpr one)).mp
    rw [mul_add]
    exact h.trans (add_le_add_right lt _)
  have p := aux (a := x) (b := y) (le_of_not_gt (fun e => close (.inl e)))
  have q := aux (a := y) (b := x) (le_of_not_gt (fun e => close (.inr e)))
  exact fun bad => bad.elim p.not_gt q.not_gt

lemma MeanTree.left_scale (tree : MeanTree n N E (fun y => w*f y) P) (a : V) :
    MeanTree n N (a*E) (fun y => w*(a*f y)) (fun j y => a*P j y) := by
  have t := tree.scale a
  exact ⟨t.graph,fun y hy => (t.leaf y hy).trans (mul_left_comm _ _ _),t.upper,t.lower⟩

theorem mean_drift (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2*l) N R d e) (short : Brief b) (space : b*(2*l+1) ≤ R)
    (sh : ShiftFamily l N T)
    (dp : Graph₂ P) (cap : ∀ i < L+1, ∀ y < N, P i y ≤ b)
    (step : ∀ i < L, LazyStep N T (flipAt hn) (P i) (P (i+1)))
    (tree : GridFamily P (L+1) (2*l) N b d e H) (hj : j ≤ L) :
    ¬ Apart (j*(2*l*(2*l+3)*(b*d))) (H 0 (2*l) 0) (H j (2*l) 0) := by
  have k : 4 ≤ 2*l := le_self_add.trans_eq (interior_partition hl)
  have room : b ≤ R := by rw [mul_add,mul_one] at space; exact le_add_self.trans space
  have shc (i : V) (_ : i < 4) := shear_cost fam hn short space
    (shift_block (lane_range i) (across_range i) (lane_diff i) l (distance i) N).stable
    inferInstance (sh.shear i)
  have flc (i : V) (hi : i < 4) := flip_cost fam hn short room (hi.trans_le k)
  apply apart_chain (k := j) (family_column tree.1 _ _)
  intro i hi
  have lt := hi.trans_le hj
  have t := lt_succ_iff_le.mpr lt.le
  have u := lt_succ_iff_le.mpr (succ_le_iff_lt.mpr lt)
  have law := step_mean shc flc (matrix_row dp i) (cap i t) (step i lt)
  exact motion_cancel (law.roots hn ((tree.2 i t).1.left_scale 16) ((tree.2 (i+1) u).1.left_scale 16))

end MeanDrift

section WalkCounting

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

lemma var_short (h : Brief b) : Brief (8*b^2) := by
  have t : Brief (8 : V) := by simpa only [Nat.cast_ofNat] using standard_brief (V := V) 8
  rw [sq]
  exact t.mul (h.mul h)

theorem walk_counting (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (power : Exponential J K) (hk : Brief K) (small : Brief b) (fit : 256*J ≤ L) :
    ∃ (T : V → V → V) (d e D W : V), ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < D ∧ 0 < W ∧ Brief d ∧ Brief e ∧ Brief D ∧ Brief W ∧
      walkPrecision (2*l) K ≤ e ∧ walkPrecision (2*l) K ≤ W ∧
      ∀ P : V → V → V, Graph₂ P →
      (∀ i < L+1, ∀ y < N, P i y ≤ b) →
      (∀ i < L, LazyStep N T (flipAt hn) (P i) (P (i+1))) →
      ∃ H A₁ A₂, WalkRows L (2*l) N b d e D W P H A₁ A₂ ∧
        Graph₁ (varRoot (2*l) A₁ A₂) ∧
        (∀ j ≤ L, ¬ Apart (j*(2*l*(2*l+3)*(b*d))) (H 0 (2*l) 0) (H j (2*l) 0)) ∧
        K*varRoot (2*l) A₁ A₂ (256*J) ≤ 9*(e*d*b)^2*(W*D) := by
  obtain ⟨T,sh⟩ := shift_family hn
  have prec := walk_precision_short hn hk
  obtain ⟨d,e,hd,he,ld,le,ae,base⟩ := arbitrary_supply hn prec (b*(L+1)+b*(2*l+1))
  let B := e*d*b
  have sb : Brief B := (le.mul ld).mul small
  have be : walkPrecision (2*l) K * (b*d) ≤ B :=
    (Arithmetic.mul_le_mul_right ae :
      walkPrecision (2*l) K * (b*d) ≤ e*(b*d)).trans_eq (by unfold B; ac_rfl)
  let R := payBound (2*l*B)*(2*l+1)+8*B^2*(L+1)
  obtain ⟨D,W,hD,hW,lD,lW,aw,fam⟩ := arbitrary_supply hn prec R
  refine ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,lD,lW,ae,aw,?_⟩
  intro P dp cap step
  obtain ⟨H,tree⟩ := base.grid small le_self_add dp cap
  obtain ⟨A₁,A₂,a₁,a₂⟩ := variance_rows hn fam dp cap tree (var_short sb) le_add_self
  have rows : WalkRows L (2*l) N b d e D W P H A₁ A₂ := ⟨tree,a₁,a₂⟩
  refine ⟨H,A₁,A₂,rows,varRoot_graph a₁.1 a₂.1 _,
    fun _ hj => mean_drift hn hl base small le_add_self sh dp cap step tree hj,?_⟩
  exact (rows.decay hn hl fam sb le_self_add sh step fit power).trans
    ((add_le_add_right (walk_error_at_precision hl be aw) _).trans_eq (by unfold B; grind only))

end WalkCounting

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
