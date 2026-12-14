import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Energy

/-!
# Walk

Walks and curve mixing for relativized counting.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

/-! ## Walk -/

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

/-! ## Mixing -/

section ProductSquare

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

lemma root_pospart (x y : V) : x ≤ y+(x-y) := by
  rcases le_total x y with h | h
  · exact h.trans le_self_add
  · rw [add_comm,sub_add_self_of_le h]

theorem square_mean_le (p₁ : MeanTree n N F (fun y => w*f y) P)
    (p₂ : MeanTree n N F (fun y => w*g y) Q) :
    MeanLE n N w (fee n F (P n 0-Q n 0)) f g :=
  ⟨_,_,_,_,_,_,p₁,p₂,fun _ _ => (add_comm _ _).le,root_pospart _ _,rfl⟩

theorem linear_mean_le (tree : MeanTree n N E f P) (w : V) :
    MeanLE n N w (fee n (w*E) 0) f (fun _ => P n 0) :=
  ⟨_,0,_,_,_,_,tree.scale w,(constant_tree n N (w*P n 0)).increase (Arithmetic.zero_le (w*E)),
    fun _ _ => (add_comm _ _).le,by simp,rfl⟩

lemma product_square (x y u v : V) :
    8*x*y + (negNorm (2*x) (2*u) + negNorm (2*y) (2*v) + 8*v*u + 8*u*v) ≤
    8*u*v + (posNorm (2*x) (2*u) + posNorm (2*y) (2*v) + 8*v*x + 8*u*y) := by
  apply square_transfer (2*x+2*v) (2*y+2*u)
  unfold posNorm negNorm
  grind only

noncomputable def pairFee (n w E F B u v : V) :=
  fee n F u + fee n F v + 8*B*fee n (w*E) 0 + 8*B*fee n (w*E) 0

theorem product_mean_le (t : MeanTree n N E f P) (s : MeanTree n N E g Q)
    (hp : P n 0 ≤ B) (hq : Q n 0 ≤ B)
    (p₁ : MeanLE n N w (fee n F u)
      (fun y => posNorm (2*f y) (2*P n 0)) (fun y => negNorm (2*f y) (2*P n 0)))
    (p₂ : MeanLE n N w (fee n F v)
      (fun y => posNorm (2*g y) (2*Q n 0)) (fun y => negNorm (2*g y) (2*Q n 0))) :
    MeanLE n N w (pairFee n w E F B u v)
      (fun y => 8*f y*g y) (fun _ => 8*P n 0*Q n 0) := by
  have x := ((linear_mean_le t w).scale (8*Q n 0)).inflate
    (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hq) :
      8*Q n 0*fee n (w*E) 0 ≤ 8*B*fee n (w*E) 0)
  have y := ((linear_mean_le s w).scale (8*P n 0)).inflate
    (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hp) :
      8*P n 0*fee n (w*E) 0 ≤ 8*B*fee n (w*E) 0)
  apply (((p₁.add p₂).add x).add y).weaken
  exact fun _ _ => product_square _ _ _ _

end ProductSquare

section ProductBudget

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

lemma mean_product_shift (hx : x ≤ u+δ) (hy : y ≤ v+δ) (hu : u ≤ B) (hb : y ≤ B) :
    8*x*y ≤ 8*u*v + 16*B*δ := by
  have t := times_le (le_refl δ) hb
  have s := times_le hu (le_refl δ)
  calc
    _ = 8*(x*y) := by grind only
    _ ≤ 8*((u+δ)*y) := Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hx)
    _ = 8*(u*y+δ*y) := by grind only
    _ ≤ 8*(u*(v+δ)+δ*B) :=
      Arithmetic.mul_le_mul_left (add_le_add (Arithmetic.mul_le_mul_left hy) t)
    _ = 8*(u*v+u*δ+δ*B) := by grind only
    _ ≤ 8*(u*v+B*δ+δ*B) :=
      Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add_right s _) _)
    _ = _ := by grind only

lemma precision_room (one : 1 ≤ n) (K : V) :
    n*K ≤ n*(n+3)*K ∧ n*(n+3)*K ≤ walkPrecision n K := by
  have e : n+3 ≤ 4*n := by
    have x : 3*1 ≤ 3*n := Arithmetic.mul_le_mul_left one
    exact (show n+3 = n+3*1 by grind only).le.trans
      ((add_le_add_right x n).trans_eq (by grind only))
  have p : n^2 ≤ n^4 := by
    have h : 1 ≤ n^2 := by rw [sq]; exact one.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
    rw [pow_four_eq_sq_sq,sq (n^2)]
    exact le_mul_of_one_le_right (Arithmetic.zero_le _) h
  have t : n*(n+3) ≤ 49680*n^4 := by
    calc
      _ ≤ n*(4*n) := Arithmetic.mul_le_mul_left e
      _ = 4*n^2 := by grind only
      _ ≤ _ := times_le (le_self_add.trans_eq (show (4 : V)+49676 = 49680 by grind)) p
  exact ⟨Arithmetic.mul_le_mul_right
    (le_mul_of_one_le_right (Arithmetic.zero_le _) (one.trans le_self_add)),
    Arithmetic.mul_le_mul_right t⟩

noncomputable def productLoss (n j B E D W u v : V) :=
  pairFee n (W*D) E (8*B^2*D) B u v + W*D*(16*B*(j*(n*(n+3)*E)))

theorem product_rate (one : 1 ≤ n)
    (hu : K*u ≤ 9*B^2*(W*D)) (hv : K*v ≤ 9*B^2*(W*D))
    (p : walkPrecision n K * E ≤ B) (q : walkPrecision n K ≤ W) (j : V) :
    K*productLoss n j B E D W u v ≤ (82+16*j)*B^2*(W*D) := by
  obtain ⟨a,t⟩ := precision_room one K
  have f : n*K*E ≤ B := (Arithmetic.mul_le_mul_right (a.trans t)).trans p
  have g : n*(n+3)*K*E ≤ B := (Arithmetic.mul_le_mul_right t).trans p
  have m : 32*B^2*D*(n*K) ≤ 32*B^2*D*W :=
    Arithmetic.mul_le_mul_left (a.trans (t.trans q))
  have r : 32*B*(W*D)*(n*K*E) ≤ 32*B*(W*D)*B := Arithmetic.mul_le_mul_left f
  have z : 16*B*(W*D)*j*(n*(n+3)*K*E) ≤ 16*B*(W*D)*j*B := Arithmetic.mul_le_mul_left g
  apply le_of_balance (add_le_add (add_le_add (add_le_add (add_le_add hu hv) m) r) z)
  unfold productLoss pairFee fee
  grind only

end ProductBudget

section WalkPair

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

theorem WalkRows.pair (p : WalkRows L n N b d e D W P H A₁ A₂)
    (q : WalkRows L n N b d e D W Q G B₁ B₂) (hn : Exponential n N)
    (j : V) (hj : j ≤ L)
    (hp : ¬ Apart (j*(n*(n+3)*(b*d))) (H 0 n 0) (H j n 0))
    (hq : ¬ Apart (j*(n*(n+3)*(b*d))) (G 0 n 0) (G j n 0)) :
    MeanLE n N (W*D) (productLoss n j (e*d*b) (b*d) D W (varRoot n A₁ A₂ j) (varRoot n B₁ B₂ j))
      (fun y => 8*(e*d*P j y)*(e*d*Q j y)) (fun _ => 8*H 0 n 0*G 0 n 0) := by
  have t := lt_succ_iff_le.mpr hj
  obtain ⟨a,_,c⟩ := p.means.2 j t
  obtain ⟨z,_,w⟩ := q.means.2 j t
  have ep := square_mean_le (p.plus.2 j t).1 (p.minus.2 j t).1
  have eq := square_mean_le (q.plus.2 j t).1 (q.minus.2 j t).1
  have m := product_mean_le a z (c _ le_rfl _ hn.range_pos) (w _ le_rfl _ hn.range_pos) ep eq
  have drift := mean_product_shift
    (le_of_not_gt fun bad => hp (.inr bad)) (le_of_not_gt fun bad => hq (.inr bad))
    ((p.means.2 _ (lt_succ_iff_le.mpr (Arithmetic.zero_le L))).2.2 _ le_rfl _ hn.range_pos)
    (w _ le_rfl _ hn.range_pos)
  apply m.allowance
  intro y _
  exact le_of_balance drift (by ac_rfl)

def WalkTest (N L b : V) (T U P : V → V → V) : Prop :=
  Graph₂ P ∧ (∀ i < L+1, ∀ y < N, P i y ≤ b) ∧
  ∀ i < L, LazyStep N T U (P i) (P (i+1))

theorem mixed_product (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (power : Exponential J K) (hk : Brief K) (small : Brief b) :
    let L := 256*J
    ∃ (T : V → V → V) (d e D W : V), ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < D ∧ 0 < W ∧ Brief d ∧ Brief e ∧ Brief D ∧ Brief W ∧
      walkPrecision (2*l) K ≤ e ∧ walkPrecision (2*l) K ≤ W ∧
      ∀ P Q, WalkTest N L b T (flipAt hn) P → WalkTest N L b T (flipAt hn) Q →
      ∃ r s E,
        MeanTree (2*l) N (b*d) (fun y => e*d*P 0 y) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*Q 0 y) s ∧
        K*E ≤ (82+16*L)*(e*d*b)^2*(W*D) ∧
        MeanLE (2*l) N (W*D) E
          (fun y => 8*(e*d*P L y)*(e*d*Q L y)) (fun _ => 8*r (2*l) 0*s (2*l) 0) := by
  obtain ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,lD,lW,ae,aw,go⟩ :=
    walk_counting hn hl power hk small le_rfl
  refine ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,lD,lW,ae,aw,?_⟩
  intro P Q p q
  obtain ⟨H,A₁,A₂,r,_,a,x⟩ := go P p.1 p.2.1 p.2.2
  obtain ⟨G,B₁,B₂,s,_,c,y⟩ := go Q q.1 q.2.1 q.2.2
  have be : walkPrecision (2*l) K * (b*d) ≤ e*d*b :=
    (Arithmetic.mul_le_mul_right ae :
      walkPrecision (2*l) K * (b*d) ≤ e*(b*d)).trans_eq (by ac_rfl)
  have rate := product_rate (one_lt_two.le.trans (motion_size hl).1) x y be aw (256*J)
  have t := lt_succ_iff_le.mpr (Arithmetic.zero_le (256*J))
  exact ⟨H 0,G 0,_,(r.means.2 _ t).1,(s.means.2 _ t).1,rate,
    r.pair s hn _ le_rfl (a _ le_rfl) (c _ le_rfl)⟩

end WalkPair

section UniformPair

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

structure UniformPair (b m : V) (α β : V → V) : Prop where
  left : Graph₁ α
  right : Graph₁ β
  expose : ∃ Z : V → V → Prop, Relativized.level.DefinableRel Z ∧
    (∀ i < b*b*m, ∃! j, j < b*b*m ∧ Z i j) ∧
    (∀ j < b*b*m, ∃! i, i < b*b*m ∧ Z i j) ∧
    ∀ i < b*b*m, ∀ j < b*b*m, Z i j →
      α i = (j%(b*b))%b ∧ β i = (j%(b*b))/b

lemma Brief.repeat_low (l : Brief b) (t : Brief m) (df : Graph₁ f) :
    total (b*m) (fun z => f (z%b)) = m*total b f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  rw [l.unpack t (f := fun z => f (z%b)) (q := fun _ i => f i)
    (by definability) (by definability) (fun i hi j _ => congrArg f (low_pack hi j))]
  exact (sum_constant _ _).total_eq

theorem UniformPair.product (u : UniformPair b m α β) (lb : Brief b) (lm : Brief m)
    (df : Graph₁ f) (dg : Graph₁ g) :
    total (b*b*m) (fun i => f (α i)*g (β i)) = m*(total b f*total b g) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨Z,dZ,rows,cols,eq⟩ := u.expose
  have := u.left.1
  have := u.left.2
  have := u.right.1
  have := u.right.2
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  have dd : Graph₁ (fun i => f (α i)*g (β i)) := by definability
  have l := (lb.mul lb).mul lm
  rw [← lb.product lb df dg,← (lb.mul lb).repeat_low lm (packed_product_column df dg b)]
  apply l.reindex l dZ dd rows cols
  intro i hi j hj e
  rw [(eq i hi j hj e).1,(eq i hi j hj e).2]

theorem UniformPair.hits (u : UniformPair b m α β) (lb : Brief b) (lm : Brief m)
    (d₁ : Relativized.level.DefinableRel C₁) (d₂ : Relativized.level.DefinableRel C₂) (y : V) :
    tally (b*b*m) (fun i => C₁ (α i) y ∧ C₂ (β i) y) =
      m*(tally b (fun i => C₁ i y)*tally b (fun i => C₂ i y)) := by
  have e := u.product lb lm (matrix_row (matrix_flip (bit_matrix C₁)) y)
    (matrix_row (matrix_flip (bit_matrix C₂)) y)
  refine Eq.trans ?_ e
  apply congrArg (total (b*b*m))
  funext i
  by_cases a : C₁ (α i) y <;> by_cases c : C₂ (β i) y <;> simp [truthBit,a,c]

theorem UniformPair.event (u : UniformPair b m α β)
    (d₁ : Relativized.level.DefinableRel C₁) (d₂ : Relativized.level.DefinableRel C₂) :
    Relativized.level.DefinableRel (fun i y => C₁ (α i) y ∧ C₂ (β i) y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := u.left.1
  have := u.left.2
  have := u.right.1
  have := u.right.2
  definability

end UniformPair

section LabelMean

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

theorem FamilyTree.aggregate (l : Brief R) (dZ : Relativized.level.DefinableRel Z)
    (trees : FamilyTree Z n N R σ ρ G) :
    MeanTree n N (R*σ) (fun y => ρ*σ*tally R (fun i => Z i y))
      (fun j y => ρ*total R (fun i => G i j y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := trees.1.1
  have := trees.1.2
  have du : Graph₃ (fun t j y => ρ*G t j y) := by definability
  have e := l.mean_sum (v := fun t y => ρ*σ*truthBit (Z t y)) du (e := fun _ => σ)
    (by definability) (fun t ht => (trees.2 t ht).1.mean_tree)
  rw [(sum_constant R σ).total_eq] at e
  have h : (fun j y => total R (fun t => ρ*G t j y)) =
      (fun j y => ρ*total R (fun t => G t j y)) := by
    funext j y
    exact l.times (family_column trees.1 j y) ρ
  have f : (fun y => total R (fun t => ρ*σ*truthBit (Z t y))) =
      (fun y => ρ*σ*tally R (fun i => Z i y)) := by
    funext y
    exact l.times (matrix_row (matrix_flip (bit_matrix Z)) y) _
  exact h ▸ f ▸ e

lemma MeanLE.rescale (p : MeanLE n N w E f g) (c : V) :
    MeanLE n N (c*w) (c*E) f g := by
  obtain ⟨_,u,_,_,_,_,t,s,l,h,rfl⟩ := p
  refine ⟨_,c*u,_,_,_,_,t.scale c,s.scale c,?_,?_,?_⟩
  · intro y hy
    rw [mul_assoc c w,mul_assoc c w,← mul_add,← mul_add]
    exact Arithmetic.mul_le_mul_left (l y hy)
  · rw [← mul_add]
    exact Arithmetic.mul_le_mul_left h
  · grind only

theorem label_tree (lb : Brief b) (lm : Brief m) (pair : UniformPair b m α β)
    (d₁ : Relativized.level.DefinableRel C₁) (d₂ : Relativized.level.DefinableRel C₂)
    (trees : FamilyTree (fun i y => C₁ (α i) y ∧ C₂ (β i) y) n N (b*b*m) σ ρ G)
    (pf : ∀ y < N, f y = tally b (fun i => C₁ i y))
    (pg : ∀ y < N, g y = tally b (fun i => C₂ i y)) (w M : V) :
    MeanTree n N (8*w*M^2*(b*b*m*σ))
      (fun y => ρ*σ*m*w*(8*(M*f y)*(M*g y)))
      (fun j y => 8*w*M^2*(ρ*total (b*b*m) (fun i => G i j y))) := by
  have e := (FamilyTree.aggregate ((lb.mul lb).mul lm) (pair.event d₁ d₂) trees).scale (8*w*M^2)
  refine ⟨e.graph,?_,e.upper,e.lower⟩
  intro y hy
  rw [e.leaf y hy,pair.hits lb lm d₁ d₂ y,pf y hy,pg y hy]
  grind only

end LabelMean

section LabelBudget

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

lemma label_budget (pw : 0 < w) (pr : 0 < ρ) (hr : n*K ≤ ρ)
    (rate : K*E ≤ (82+16*L)*(M*b)^2*w)
    (raw : 8*w*M^2*(ρ*z) ≤ ρ*σ*m*w*(8*x*y) +
      (ρ*σ*m*E+n*(8*w*M^2*(b*b*m*σ)+0))) :
    K*(M*b)^2*z ≤ σ*(b*b*m)*(K*x*y+(12+2*L)*(M*b)^2) := by
  have pos : 0 < (8 : V) := pos_iff_one_le.mpr
    (le_self_add.trans_eq (show (1 : V)+7 = 8 by grind))
  have a : K*b^2*(8*w*M^2*(ρ*z)) ≤
      K*b^2*(ρ*σ*m*w*(8*x*y)+(ρ*σ*m*E+n*(8*w*M^2*(b*b*m*σ)+0))) :=
    Arithmetic.mul_le_mul_left raw
  have d : ρ*σ*(b*b*m)*(K*E) ≤ ρ*σ*(b*b*m)*((82+16*L)*(M*b)^2*w) :=
    Arithmetic.mul_le_mul_left rate
  have t : 8*w*(M*b)^2*(b*b*m)*σ*(n*K) ≤ 8*w*(M*b)^2*(b*b*m)*σ*ρ :=
    Arithmetic.mul_le_mul_left hr
  have e := Arithmetic.zero_le (6*w*ρ*σ*(b*b*m)*(M*b)^2)
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos pos pw) pr)).mp
  apply le_of_balance (add_le_add (add_le_add (add_le_add a d) t) e)
  grind only

theorem label_mixing (hn : Exponential n N) (lb : Brief b) (lm : Brief m)
    (pair : UniformPair b m α β) (d₁ : Relativized.level.DefinableRel C₁) (d₂ : Relativized.level.DefinableRel C₂)
    (trees : FamilyTree (fun i y => C₁ (α i) y ∧ C₂ (β i) y) n N (b*b*m) σ ρ G)
    (pf : ∀ y < N, f y = tally b (fun i => C₁ i y))
    (pg : ∀ y < N, g y = tally b (fun i => C₂ i y))
    (pw : 0 < w) (pr : 0 < ρ) (hr : n*K ≤ ρ)
    (rate : K*E ≤ (82+16*L)*(M*b)^2*w)
    (mix : MeanLE n N w E (fun y => 8*(M*f y)*(M*g y)) (fun _ => 8*x*z)) :
    K*(M*b)^2*total (b*b*m) (fun i => G i n 0) ≤
      σ*(b*b*m)*(K*x*z+(12+2*L)*(M*b)^2) := by
  have tree := label_tree lb lm pair d₁ d₂ trees pf pg w M
  exact label_budget pw pr hr rate
    ((mix.rescale (ρ*σ*m)).bound hn tree (constant_tree _ _ _))

end LabelBudget

section IntersectionMixing

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

variable {C : V → Prop}

theorem intersection_mixing (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (power : Exponential J K) (hk : Brief K) (lb : Brief b) (lm : Brief m) :
    let L := 256*J
    ∃ (T : V → V → V) (d e σ ρ : V), ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < σ ∧ 0 < ρ ∧ Brief d ∧ Brief e ∧ Brief σ ∧ Brief ρ ∧
      walkPrecision (2*l) K ≤ e ∧ 2*l*K ≤ ρ ∧
      ∀ α β P Q (A C : V → Prop) (C₁ C₂ : V → V → Prop),
      UniformPair b m α β → WalkTest N L b T (flipAt hn) P → WalkTest N L b T (flipAt hn) Q →
      (∀ y < N, P 0 y = b*truthBit (A y)) → (∀ y < N, Q 0 y = b*truthBit (C y)) →
      Relativized.level.DefinableRel C₁ → Relativized.level.DefinableRel C₂ →
      (∀ y < N, P L y = tally b (fun i => C₁ i y)) →
      (∀ y < N, Q L y = tally b (fun i => C₂ i y)) →
      ∃ r s G,
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (A y)) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (C y)) s ∧
        FamilyTree (fun i y => C₁ (α i) y ∧ C₂ (β i) y) (2*l) N (b*b*m) σ ρ G ∧
        K*(e*d*b)^2*total (b*b*m) (fun i => G i (2*l) 0) ≤
          σ*(b*b*m)*(K*r (2*l) 0*s (2*l) 0+(12+2*L)*(e*d*b)^2) := by
  obtain ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,_,_,ae,_,go⟩ :=
    mixed_product hn hl power hk lb
  have t := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  obtain ⟨σ,ρ,hσ,hρ,lσ,lρ,hr,mk⟩ := arbitrary_supply hn (t.mul hk) (b*b*m)
  refine ⟨T,d,e,σ,ρ,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,?_⟩
  intro α β P Q A C C₁ C₂ pair p q a c d₁ d₂ pf pg
  obtain ⟨r,s,E,u,v,rate,mix⟩ := go P Q p q
  obtain ⟨G,trees⟩ := mk _ (pair.event d₁ d₂)
  refine ⟨r,s,G,⟨u.graph,?_,u.upper,u.lower⟩,⟨v.graph,?_,v.upper,v.lower⟩,trees,?_⟩
  · intro y hy
    rw [u.leaf y hy,a y hy,mul_assoc (e*d)]
  · intro y hy
    rw [v.leaf y hy,c y hy,mul_assoc (e*d)]
  · exact label_mixing hn lb lm pair d₁ d₂ trees pf pg (mul_pos hW hD) hρ hr rate mix

end IntersectionMixing

section CurveLabels

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}

namespace WordField

variable (F : WordField p)

noncomputable def walkWord (c z : V) := F.curve 0 (c+1) (z%p) (z/p)

theorem walk_word_defined : Graph₂ F.walkWord := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold walkWord curve
  definability

theorem walk_word_range (hc : c < p) (hi : i < c) (hz : z < p*p) : F.walkWord i z < p :=
  F.curve_lt F.pow.pos ((succ_le_iff_lt.mpr hi).trans_lt hc) (mod_lt _ F.pow.pos)
    (div_lt_of_lt_mul hz)

theorem word_permutation (hc : c < p) (hi : i < c) (hj : j < c) (ne : i ≠ j) :
    PermutationGraph (p*p) (fun z k => F.walkWord i z = k%p ∧ F.walkWord j z = k/p) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  refine ⟨by definability,?_,?_⟩
  · intro z hz
    exact pair_outputs (R := fun a => F.walkWord i z = a) (T := fun b => F.walkWord j z = b)
      ⟨_,⟨F.walk_word_range hc hi hz,rfl⟩,fun _ e => e.2.symm⟩
      ⟨_,⟨F.walk_word_range hc hj hz,rfl⟩,fun _ e => e.2.symm⟩
  · intro k hk
    have ti := (succ_le_iff_lt.mpr hi).trans_lt hc
    have tj := (succ_le_iff_lt.mpr hj).trans_lt hc
    obtain ⟨a,ha,b,hb,h,g,r⟩ := F.curve_two_points F.pow.pos ti tj
      (pos_iff_one_le.mpr le_add_self).ne'
      (pos_iff_one_le.mpr le_add_self).ne' (fun e => ne (add_right_cancel e))
      (mod_lt k F.pow.pos) (div_lt_of_lt_mul hk)
    exact pair_unique (R := fun a b => F.curve 0 (i+1) a b = k%p ∧ F.curve 0 (j+1) a b = k/p)
      ⟨a,ha,b,hb,⟨h,g⟩,fun u hu v hv e => r u hu v hv e.1 e.2⟩

theorem uniform_walk_words (hc : c < p) (hi : i < c) (hj : j < c) (ne : i ≠ j) :
    UniformPair p 1 (F.walkWord i) (F.walkWord j) := by
  have g := F.word_permutation hc hi hj ne
  refine ⟨matrix_row F.walk_word_defined i,matrix_row F.walk_word_defined j,?_⟩
  rw [_root_.mul_one]
  refine ⟨_,g.formula,g.forward,g.backward,?_⟩
  intro z _ k hk e
  have h : k%(p*p) = k := by simpa using low_pack hk 0
  rwa [h]

end WordField

end CurveLabels

section ShortFields

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}

theorem short_field (pw : Pow2 w) (hp : Exponential w p) (short : Brief p) :
    Nonempty (WordField p) := by
  obtain ⟨X,d,_,top⟩ := short
  let Y := X+((2^fieldThreshold d : ℕ) : V)
  have large := (standard_power (V := V) (fieldThreshold d)).log_eq_of_exp.ge.trans
    (log_monotone (show ((2^fieldThreshold d : ℕ) : V) ≤ Y from le_add_self))
  have l : (2 : V)+((2^fieldFloor d : ℕ) : V) ≤ log Y := by
    simpa only [fieldThreshold,Nat.cast_add,Nat.cast_ofNat] using large
  have h : (2 : V) ≤ log Y := le_trans le_self_add l
  obtain ⟨U,hu,low,cap⟩ := ceiling_spec (one_lt_two.trans_le h)
  have size := ((standard_power (fieldFloor d)).monotone_le_iff hu).mpr
    (le_trans le_add_self (l.trans low))
  have floor : (4 : V)+11*(2*11+4)+2*(d : V) ≤ ceilingLog (log Y) := by
    simpa only [fieldFloor,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using size
  have left := le_trans le_self_add floor
  have four := le_trans le_self_add left
  have poly := (polynomial_lt_power hu 11 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  have dl : (d : V) ≤ ceilingLog (log Y) := le_two_mul_left.trans (le_add_self.trans floor)
  have lx : log X ≤ U := (log_monotone (show X ≤ Y from le_self_add)).trans low
  have bound := (hp.monotone_le_iff (power_scale hu d)).mpr
    (top.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) lx d))
  have width : w ≤ ceilingLog (log Y)^2 := by
    rw [sq]
    exact bound.trans (Arithmetic.mul_le_mul_left dl)
  have pos : 0 < Y := zero_lt_two.trans_le (h.trans (log_le_self _))
  obtain ⟨_,_,hb,_⟩ := log_pos pos
  obtain ⟨A,⟨_,hA⟩,_⟩ := power_initial_segment hb (certificate_size four poly pw width)
  exact binary_field pw hp hA

lemma Brief.pow_nat (h : Brief p) (m : ℕ) : Brief (p^m) := by
  induction m with
  | zero => simpa using (standard_brief (V := V) 1)
  | succ m ih => rw [pow_succ]; exact ih.mul h

theorem walk_word_space (pw : Pow2 j) (hp : Exponential j p) (short : Brief p) :
    ∃ b, Exponential (4*(256*j)) b ∧ Brief b ∧ Nonempty (WordField b) := by
  have ex : Exponential (4*(256*j)) (p^1024) := by
    have e : 4*(256*j) = j*((1024 : ℕ) : V) := by rw [Nat.cast_ofNat]; grind only
    rw [e]
    exact power_scale hp 1024
  have h : Exponential (10 : V) 1024 := by
    simpa only [show (2^10 : ℕ) = 1024 by decide,Nat.cast_ofNat] using (standard_power (V := V) 10)
  have j2 := exponential_of_pow2 pw
  have w : Pow2 (4*(256*j)) := by
    rw [show 4*(256*j) = 1024*j by grind only]
    exact (h.add_mul j2).range_pow2
  exact ⟨_,ex,short.pow_nat _,short_field w ex (short.pow_nat _)⟩

end ShortFields

section CurveMixing

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

theorem curve_mixing (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (pw : Pow2 J) (power : Exponential J K) (hk : Brief K) :
    let L := 256*J
    ∃ (b : V) (F : WordField b) (T : V → V → V) (d e σ ρ : V),
      Exponential (4*L) b ∧ Brief b ∧ ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < σ ∧ 0 < ρ ∧ Brief d ∧ Brief e ∧ Brief σ ∧ Brief ρ ∧
      walkPrecision (2*l) K ≤ e ∧ 2*l*K ≤ ρ ∧
      ∀ c < b, ∀ i < c, ∀ j < c, i ≠ j →
      ∀ P Q (A C : V → Prop) (C₁ C₂ : V → V → Prop),
      WalkTest N L b T (flipAt hn) P → WalkTest N L b T (flipAt hn) Q →
      (∀ y < N, P 0 y = b*truthBit (A y)) → (∀ y < N, Q 0 y = b*truthBit (C y)) →
      Relativized.level.DefinableRel C₁ → Relativized.level.DefinableRel C₂ →
      (∀ y < N, P L y = tally b (fun i => C₁ i y)) →
      (∀ y < N, Q L y = tally b (fun i => C₂ i y)) →
      ∃ r s G,
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (A y)) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (C y)) s ∧
        FamilyTree (fun z y => C₁ (F.walkWord i z) y ∧ C₂ (F.walkWord j z) y)
          (2*l) N (b*b) σ ρ G ∧
        K*(e*d*b)^2*total (b*b) (fun z => G z (2*l) 0) ≤
          σ*(b*b)*(K*r (2*l) 0*s (2*l) 0+(12+2*L)*(e*d*b)^2) := by
  obtain ⟨b,hb,lb,⟨F⟩⟩ := walk_word_space pw power hk
  have one : Brief (1 : V) := by simpa using (standard_brief (V := V) 1)
  obtain ⟨T,d,e,σ,ρ,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,go⟩ :=
    intersection_mixing hn hl power hk lb one
  refine ⟨b,F,T,d,e,σ,ρ,hb,lb,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,?_⟩
  intro c hc i hi j hj ne P Q A C C₁ C₂ p q a g u v x y
  simpa only [mul_one] using
    go _ _ P Q A C C₁ C₂ (F.uniform_walk_words hc hi hj ne) p q a g u v x y

end CurveMixing

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
