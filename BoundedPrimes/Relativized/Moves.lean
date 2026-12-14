import BoundedPrimes.Relativized.Energy

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section ControlledGrid

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

theorem grid_chain (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b*(n+1) ≤ R)
    (stable : StableControls n N M) (dM : Relativized.level.DefinableRel M)
    (df : Graph₁ f) (small : ∀ y < N, f y ≤ b)
    {U : V → V} (act : BlockShear n N M U) :
    ∃ r s, MeanTree n N (b*D) (fun y => W*D*f y) r ∧
      MeanTree n N (b*D) (fun y => W*D*f (U y)) s ∧ SuffixOnly n N r ∧ SuffixOnly n N s ∧
      ¬ Apart (n*(n*(b*D+b*D))) (r n 0) (s n 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨T,dt,run⟩ := prefix_map hn dM
  have := dt.1
  have := dt.2
  have := df.1
  have := df.2
  have dp : Graph₂ (fun i y => f (T i y)) := by definability
  obtain ⟨u,h⟩ := fam.grid l room dp (fun i _ y _ => small _ (run i y).1)
  have e := controlled_mean hn stable run h.1 (f := fun z => W*D*f z)
    (fun t ht => ⟨(h.2 t (lt_succ_iff_le.mpr ht)).1,(h.2 t (lt_succ_iff_le.mpr ht)).2.1⟩)
  obtain ⟨a,hr,_⟩ := h.2 0 (lt_succ_iff_le.mpr (Arithmetic.zero_le n))
  obtain ⟨c,hs,_⟩ := h.2 n (lt_add_one n)
  refine ⟨u 0,u n,⟨a.graph,?_,a.upper,a.lower⟩,⟨c.graph,?_,c.upper,c.lower⟩,hr,hs,e⟩
  · intro y hy
    exact (a.leaf y hy).trans (congrArg (fun z => W*D*f z) ((run 0 y).start hn hy))
  · intro y hy
    have eq : T n y = U y := word_ext hn (run n y).1 (act y hy).1
      (fun i hi => ((run n y).2 i hi).trans ((act y hy).2 i hi).symm)
    exact (c.leaf y hy).trans (congrArg (fun z => W*D*f z) eq)

end ControlledGrid

section Compared

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

def Compared (n N E a : V) (f g : V → V) : Prop :=
  ∃ r s, MeanTree n N E f r ∧ MeanTree n N E g s ∧ SuffixOnly n N r ∧ SuffixOnly n N s ∧
    ¬ Apart a (r n 0) (s n 0)

lemma apart_add {x y u v : V} (h : ¬ Apart a x y) (k : ¬ Apart b u v) :
    ¬ Apart (a+b) (x+u) (y+v) := by
  have t := add_le_add (le_of_not_gt fun e => h (.inl e)) (le_of_not_gt fun e => k (.inl e))
  have w := add_le_add (le_of_not_gt fun e => h (.inr e)) (le_of_not_gt fun e => k (.inr e))
  have left : x+u ≤ y+v+(a+b) := t.trans_eq (by ac_rfl)
  have right : y+v ≤ x+u+(a+b) := w.trans_eq (by ac_rfl)
  exact fun bad => bad.elim left.not_gt right.not_gt

lemma SuffixOnly.add (h : SuffixOnly n N r) (k : SuffixOnly n N s) :
    SuffixOnly n N (fun j y => r j y+s j y) :=
  fun i hi y hy z hz e => congrArg₂ (·+·) (h i hi y hy z hz e) (k i hi y hy z hz e)

lemma Compared.add {p q : V → V} (h : Compared n N E a f g) (k : Compared n N F b p q) :
    Compared n N (E+F) (a+b) (fun y => f y+p y) (fun y => g y+q y) := by
  obtain ⟨_,_,u,v,i,j,e⟩ := h
  obtain ⟨_,_,w,t,l,r,d⟩ := k
  exact ⟨_,_,u.add w,v.add t,i.add l,j.add r,apart_add e d⟩

lemma Compared.congr {p q : V → V} (h : Compared n N E a f g)
    (left : ∀ y < N, f y = p y) (right : ∀ y < N, g y = q y) : Compared n N E a p q := by
  obtain ⟨r,s,u,v,i,j,e⟩ := h
  exact ⟨r,s,⟨u.graph,fun y hy => (u.leaf y hy).trans (left y hy),u.upper,u.lower⟩,
    ⟨v.graph,fun y hy => (v.leaf y hy).trans (right y hy),v.upper,v.lower⟩,i,j,e⟩

theorem Compared.bound (h : Compared n N E a f g) (hn : Exponential n N)
    (u : MeanTree n N F f r) (v : MeanTree n N F g s) :
    ¬ Apart (n*(F+E)+a+n*(E+F)) (r n 0) (s n 0) := by
  obtain ⟨_,_,x,y,_,_,e⟩ := h
  exact apart_join (apart_join (u.compare_exact x hn (fun _ _ => rfl)) e)
    (y.compare_exact v hn (fun _ _ => rfl))

end Compared

section PackFour

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

lemma two_total (l : Brief (2 : V)) (df : Graph₁ f) :
    total 2 f = f 0 + f 1 := by
  obtain ⟨u,h,e⟩ := l.tot df
  have t := h.next 0 zero_lt_two
  rw [zero_add,h.zero,zero_add] at t
  have s := h.next 1 one_lt_two
  rw [one_add_one_eq_two,t] at s
  exact e.symm.trans s

noncomputable def shearCode (b j : V) := b+2*j
noncomputable def shiftCode (b j i : V) := b+2*(j+2*i)

lemma low_lane (hb : b < 2) (j i : V) : lane (shiftCode b j i) = b := low_pack hb _
lemma low_source (hb : b < 2) (hj : j < 2) (i : V) : sourceIndex (shiftCode b j i) = i := by
  rw [sourceIndex,shiftCode,high_pack hb,high_pack hj]
lemma low_distance (hb : b < 2) (hj : j < 2) (i : V) :
    distance (shiftCode b j i) = 1+j := by
  rw [distance,shiftCode,high_pack hb,low_pack hj]

lemma two_columns (s : Brief (2 : V)) (dp : Graph₂ r) (k : V)
    (l : Brief k) :
    total k (fun i => total 2 (r i)) =
    total k (fun i => r i 0) + total k (fun i => r i 1) := by
  rw [l.swap s dp]
  exact two_total s (l.family (matrix_flip dp))

theorem four_groups (s : Brief (2 : V)) (h : Brief (l-2)) (df : Graph₁ f) :
    total (shiftLength l) f =
      (total (l-2) (fun i => f (shiftCode 0 0 i)) + total (l-2) (fun i => f (shiftCode 0 1 i))) +
      (total (l-2) (fun i => f (shiftCode 1 0 i)) + total (l-2) (fun i => f (shiftCode 1 1 i))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have dr (m : V) : Graph₁ (fun x => f (m+2*x)) := by definability
  have dm : Graph₂ (fun i j => f (j+2*i)) := by definability
  have line (m : V) : total (2*(l-2)) (fun x => f (m+2*x)) =
      total (l-2) (fun i => f (shiftCode m 0 i)) + total (l-2) (fun i => f (shiftCode m 1 i)) := by
    have d : Graph₂ (fun i j => f (m+2*(j+2*i))) := by definability
    rw [s.pack h (dr m)]
    exact two_columns s d _ h
  unfold shiftLength
  rw [s.pack (s.mul h) df,two_columns s dm _ (s.mul h),line 0,line 1]

end PackFour

section LaneSums

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

noncomputable def laneSum (l : V) (r : V → V → V) (b y : V) :=
  total (l-2) (fun i => r (axis (2*l) b i) y)

noncomputable def interior (l : V) (r : V → V → V) (y : V) :=
  laneSum l r 0 y+laneSum l r 1 y

theorem lane_defined (h : Brief (l-2)) (dr : Graph₂ r) (b : V) :
    Graph₁ (laneSum l r b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  exact h.family (q := fun y i => r (axis (2*l) b i) y) (by unfold axis; definability)

theorem lane_bound (h : Brief (l-2)) (dr : Graph₂ r) (hb : b < 2)
    (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ a) (hy : y < N) : laneSum l r b y ≤ (l-2)*a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  have d : Graph₁ (fun i => r (axis (2*l) b i) y) := by unfold axis; definability
  exact (h.tot d).bound (fun i hi => cap _ (axis_lt hb (hi.trans_le (sub_le_self _ _))) y hy)

lemma ShiftFamily.at_code (h : ShiftFamily l N T) (hb : b < 2) (hj : j < 2) (i : V) :
    BlockShear (2*l) N (ShiftControl l b (1-b) (1+j)) (T (shiftCode b j i)) := by
  have e := h.shear (shiftCode b j i)
  rwa [across,low_lane hb,low_distance hb hj] at e

lemma ShiftFamily.at_move (h : ShiftFamily l N T) (hb : b < 2) (hj : j < 2) :
    BlockShear (2*l) N (ShiftControl l b (1-b) (1+j)) (T (shearCode b j)) := by
  simpa only [shiftCode,mul_zero,add_zero,shearCode] using h.at_code hb hj 0

lemma ShiftFamily.same_move (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hb : b < 2) (hj : j < 2) (i : V) (hy : y < N) :
    T (shiftCode b j i) y = T (shearCode b j) y := by
  have e := h.at_code hb hj i _ hy
  have m := h.at_move hb hj _ hy
  exact word_ext hn e.1 m.1 (fun t ht => (e.2 t ht).trans (m.2 t ht).symm)

theorem ShiftFamily.group_sum (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hb : b < 2) (hj : j < 2) (hy : y < N) (r : V → V → V) :
    total (l-2) (fun i => moved l T r (shiftCode b j i) y) =
      laneSum l r b (T (shearCode b j) y) := by
  apply congrArg (total (l-2))
  funext i
  rw [moved,sourceAxis,low_lane hb,low_source hb hj,h.same_move hn hb hj i hy]

end LaneSums

section MovedTotal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

lemma interior_size (hn : Exponential (2*l) N) (hl : 2 ≤ l) :
    Brief (2 : V) ∧ Brief (l-2) := by
  have x := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  have s : Brief l := x.mono (by rw [two_mul]; exact le_self_add)
  exact ⟨s.mono hl,s.mono (sub_le_self _ _)⟩

theorem ShiftFamily.moved_total (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (hy : y < N) (dr : Graph₂ r) :
    vectorSum (shiftLength l) (moved l T r) y =
      (laneSum l r 0 (T (shearCode 0 0) y)+laneSum l r 0 (T (shearCode 0 1) y)) +
      (laneSum l r 1 (T (shearCode 1 0) y)+laneSum l r 1 (T (shearCode 1 1) y)) := by
  obtain ⟨s,t⟩ := interior_size hn hl
  have e := four_groups s t (matrix_row (matrix_flip (h.moved_def dr)) y)
  exact e.trans (congrArg₂ (·+·)
    (congrArg₂ (·+·) (h.group_sum hn zero_lt_two zero_lt_two hy r)
      (h.group_sum hn zero_lt_two one_lt_two hy r))
    (congrArg₂ (·+·) (h.group_sum hn one_lt_two zero_lt_two hy r)
      (h.group_sum hn one_lt_two one_lt_two hy r)))

theorem ShiftFamily.total_compare (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (dr : Graph₂ r) (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ a)
    (short : Brief ((l-2)*a)) (room : (l-2)*a*(2*l+1) ≤ R) :
    let E := (l-2)*a*D
    Compared (2*l) N (4*E) (4*(2*l*(2*l*(E+E))))
      (fun y => W*D*(2*interior l r y)) (fun y => W*D*vectorSum (shiftLength l) (moved l T r) y) := by
  have t := (interior_size hn hl).2
  let E := (l-2)*a*D
  have one (b j : V) (hb : b < 2) (hj : j < 2) :
      Compared (2*l) N E (2*l*(2*l*(E+E))) (fun y => W*D*laneSum l r b y)
        (fun y => W*D*laneSum l r b (T (shearCode b j) y)) := by
    have hc : 1-b < 2 := (sub_le_self _ _).trans_lt one_lt_two
    have ne : b ≠ 1-b := by
      rw [← one_add_one_eq_two,lt_succ_iff_le] at hb
      rcases le_one_iff_eq_zero_or_one.mp hb with e | e <;> simp [e]
    exact grid_chain fam hn short room (shift_block hb hc ne l (1+j) N).stable inferInstance
      (lane_defined t dr b) (fun _ hy => lane_bound t dr hb cap hy) (h.at_move hb hj)
  have e := ((one 0 0 zero_lt_two zero_lt_two).add (one 0 1 zero_lt_two one_lt_two)).add
    ((one 1 0 one_lt_two zero_lt_two).add (one 1 1 one_lt_two one_lt_two))
  have four (x : V) : 4*x = x+x+(x+x) := by grind
  change Compared _ _ (4*E) _ _ _
  rw [four E,four (2*l*(2*l*(E+E)))]
  apply e.congr
  · intro y _
    unfold interior
    grind
  · intro y hy
    rw [h.moved_total hn hl hy dr]
    simp only [mul_add]

end MovedTotal

section ShiftDiagonal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

variable {P Q : V → V → V}

noncomputable def plusSq (P Q : V → V → V) (i y : V) := P i y*P i y + Q i y*Q i y
noncomputable def minusSq (P Q : V → V → V) (i y : V) := P i y*Q i y + Q i y*P i y

lemma square_graphs (dp : Graph₂ P) (dq : Graph₂ Q) :
    Graph₂ (plusSq P Q) ∧ Graph₂ (minusSq P Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  unfold plusSq minusSq
  constructor <;> definability

lemma shifted_diagonal (h : ShiftFamily l N T) (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (dp : Graph₂ P) (dq : Graph₂ Q) (y : V) :
    let k := shiftLength l
    diagonalSum k (plusGram k (moved l T P) (moved l T Q)) y =
      vectorSum k (moved l T (plusSq P Q)) y ∧
    diagonalSum k (minusGram k (moved l T P) (moved l T Q)) y =
      vectorSum k (moved l T (minusSq P Q)) y := by
  obtain ⟨s,t⟩ := interior_size hn hl
  have lk : Brief (shiftLength l) := s.mul (s.mul t)
  obtain ⟨da,dc⟩ := square_graphs dp dq
  constructor
  · apply lk.identify (matrix_row (matrix_flip (h.moved_def da)) y)
    intro i hi
    rw [plusGram,low_pack hi,high_pack hi]
    rfl
  · apply lk.identify (matrix_row (matrix_flip (h.moved_def dc)) y)
    intro i hi
    rw [minusGram,low_pack hi,high_pack hi]
    rfl

theorem ShiftFamily.diagonal_compare (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (fam : TestSupply (2*l) N R D W)
    (dp : Graph₂ P) (dq : Graph₂ Q)
    (hp : ∀ i < 2*l, ∀ y < N, P i y ≤ b) (hq : ∀ i < 2*l, ∀ y < N, Q i y ≤ b)
    (short : Brief ((l-2)*(b*b+b*b))) (room : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let E := (l-2)*(b*b+b*b)*D
    let k := shiftLength l
    let cost := 4*(2*l*(2*l*(E+E)))
    Compared (2*l) N (4*E) cost (fun y => W*D*(2*interior l (plusSq P Q) y))
      (fun y => W*D*diagonalSum k (plusGram k (moved l T P) (moved l T Q)) y) ∧
    Compared (2*l) N (4*E) cost (fun y => W*D*(2*interior l (minusSq P Q) y))
      (fun y => W*D*diagonalSum k (minusGram k (moved l T P) (moved l T Q)) y) := by
  obtain ⟨da,dc⟩ := square_graphs dp dq
  have a := h.total_compare hn hl fam da (fun i hi y hy =>
    add_le_add (times_le (hp i hi y hy) (hp i hi y hy))
      (times_le (hq i hi y hy) (hq i hi y hy))) short room
  have c := h.total_compare hn hl fam dc (fun i hi y hy =>
    add_le_add (times_le (hp i hi y hy) (hq i hi y hy))
      (times_le (hq i hi y hy) (hp i hi y hy))) short room
  exact ⟨a.congr (fun _ _ => rfl) (fun y _ => congrArg (W*D*·)
      (shifted_diagonal h hn hl dp dq y).1.symm),
    c.congr (fun _ _ => rfl) (fun y _ => congrArg (W*D*·)
      (shifted_diagonal h hn hl dp dq y).2.symm)⟩

end ShiftDiagonal

section InteriorEnergy

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme] in
lemma apart_reverse {a x y : V} (h : ¬ Apart a x y) : ¬ Apart a y x :=
  fun e => h (Or.symm e)

lemma apart_pad {a x y : V} (z : V) (h : ¬ Apart a x y) : ¬ Apart a (z+x) (z+y) := by
  have t : ¬ Apart (0 : V) z z := by simp [Apart]
  simpa only [zero_add] using apart_add t h

theorem ShiftFamily.interior_energy (h : ShiftFamily l N T) (hn : Exponential (2*l) N)
    (hl : 2 ≤ l) (hr : SuffixOnly (2*l) N r) (dr : Graph₂ r)
    (cap : ∀ i < 2*l, ∀ y < N, r i y ≤ b)
    (fam : TestSupply (2*l) N R D W) (lb : Brief (b*b+b*b))
    (room : (b*b+b*b)*(shiftLength l*shiftLength l) ≤ R)
    (space : (l-2)*(b*b+b*b)*(2*l+1) ≤ R) :
    let k := shiftLength l
    let q := siblingValues hn r
    let P := moved l T r
    let Q := moved l T q
    let E := (b*b+b*b)*D
    let J := (l-2)*(b*b+b*b)*D
    let cost := 4*(2*l*(2*l*(J+J))) + 2*l*(4*J+k*E)
    ∃ a s t u,
      MeanTree (2*l) N (k*k*E) (fun y => W*D*((vectorSum k P y)^2+(vectorSum k Q y)^2)) a ∧
      MeanTree (2*l) N (k*k*E) (fun y => W*D*(2*vectorSum k P y*vectorSum k Q y)) s ∧
      MeanTree (2*l) N (4*J) (fun y => W*D*(2*interior l (plusSq r q) y)) t ∧
      MeanTree (2*l) N (4*J) (fun y => W*D*(2*interior l (minusSq r q) y)) u ∧
      SuffixOnly (2*l) N a ∧ SuffixOnly (2*l) N s ∧
      SuffixOnly (2*l) N t ∧ SuffixOnly (2*l) N u ∧
      ¬ Apart (cost+k*(k*(2*l*(E+E)))+cost)
        (a (2*l) 0 + u (2*l) 0) (s (2*l) 0 + t (2*l) 0) := by
  obtain ⟨a,s,t,u,ha,hs,ht,hu,sa,ss,_,_,eq⟩ := h.energy hn hl hr dr cap fam lb room
  obtain ⟨⟨t',_,ht',vt,st',_,et⟩,⟨u',_,hu',vu,su',_,eu⟩⟩ :=
    h.diagonal_compare hn hl fam dr (sibling_graph hn dr) cap
      (fun i hi y _ => cap i hi _ (flipAt_spec hn i y).1) ((interior_size hn hl).2.mul lb) space
  have left := apart_join eu (vu.compare_exact hu hn (fun _ _ => rfl))
  have right := apart_join et (vt.compare_exact ht hn (fun _ _ => rfl))
  exact ⟨a,s,t',u',ha,hs,ht',hu',sa,ss,st',su',
    apart_join (apart_join (apart_pad _ left) eq) (apart_pad _ (apart_reverse right))⟩

end InteriorEnergy

section VectorEnergy

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {P Q : V → V → V} {U T : V → V → V → V}

noncomputable def posNorm (u v : V) := u^2+v^2
noncomputable def negNorm (u v : V) := 2*u*v

def NormIdentity (n N E c w : V) (p q d e : V → V) : Prop :=
  Compared n N E c (fun y => w*(posNorm (p y) (q y)+e y))
    (fun y => w*(negNorm (p y) (q y)+d y))

theorem vector_energy (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b*b+b*b)) (room : (b*b+b*b)*(k*k) ≤ R)
    (dp : Graph₂ P) (dq : Graph₂ Q)
    (hp : ∀ i < k, ∀ y < N, P i y ≤ b) (hq : ∀ i < k, ∀ y < N, Q i y ≤ b)
    (sep : FlipSeparated n N k P Q) :
    let E := (b*b+b*b)*D
    NormIdentity n N (k*k*E+k*E) (k*(k*(n*(E+E)))) (W*D) (vectorSum k P) (vectorSum k Q)
      (vectorSum k (plusSq P Q)) (vectorSum k (minusSq P Q)) := by
  obtain ⟨_,_,_,_,ha,hs,ht,hu,sa,ss,st,su,eq⟩ := orthogonal_sum hn fam l lb room dp dq hp hq sep
  obtain ⟨dp',dq'⟩ := square_graphs dp dq
  have t : ∀ y, diagonalSum k (plusGram k P Q) y = vectorSum k (plusSq P Q) y := by
    intro y
    apply l.identify (matrix_row (matrix_flip dp') y)
    intro i hi
    rw [plusGram,low_pack hi,high_pack hi]
    rfl
  have u : ∀ y, diagonalSum k (minusGram k P Q) y = vectorSum k (minusSq P Q) y := by
    intro y
    apply l.identify (matrix_row (matrix_flip dq') y)
    intro i hi
    rw [minusGram,low_pack hi,high_pack hi]
    rfl
  exact Compared.congr ⟨_,_,ha.add hu,hs.add ht,sa.add su,ss.add st,eq⟩
    (fun y _ => by rw [u,mul_add (W*D) (posNorm _ _)]; rfl)
    (fun y _ => by rw [t,mul_add (W*D) (negNorm _ _)]; rfl)

theorem subfamily_energy (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b*b+b*b)) (room : (b*b+b*b)*(k*k) ≤ R)
    (dr : Graph₂ r) (hr : SuffixOnly n N r)
    (cap : ∀ i < n, ∀ y < N, r i y ≤ b)
    (df : Graph₁ f) (into : ∀ i < k, f i < n)
    (inj : ∀ i < k, ∀ j < k, f i = f j → i = j) :
    let E := (b*b+b*b)*D
    let q := siblingValues hn r
    let sum := fun (R : V → V → V) => vectorSum k (fun i => R (f i))
    NormIdentity n N (k*k*E+k*E) (k*(k*(n*(E+E)))) (W*D) (sum r) (sum q)
      (sum (plusSq r q)) (sum (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have idx (R : V → V → V) (d : Graph₂ R) :
      Graph₂ (fun i y => R (f i) y) := by
    have := d.1
    have := d.2
    definability
  exact vector_energy hn fam l lb room (idx r dr) (idx _ (sibling_graph hn dr))
    (fun i hi => cap _ (into i hi))
    (fun i hi y _ => cap _ (into i hi) _ (flipAt_spec hn _ y).1)
    (fun i hi j hj ne => reveal_separated hn hr _ (into i hi) _ (into j hj)
      (fun e => ne (inj i hi j hj e)))

end VectorEnergy

section ReverseInterior

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

variable {m n k : V}

lemma reversed_in (hi : i < k) : k-(i+1) < k := by
  apply succ_le_iff_lt.mp
  exact le_trans (add_le_add_right le_add_self _) (sub_add_self_of_le (succ_le_iff_lt.mpr hi)).le

lemma reversed_inj (hi : i < k) (hj : j < k) (e : k-(i+1) = k-(j+1)) : i = j := by
  have t := sub_add_self_of_le (succ_le_iff_lt.mpr hi)
  rw [e] at t
  exact add_right_cancel (add_left_cancel (t.trans (sub_add_self_of_le (succ_le_iff_lt.mpr hj)).symm))

lemma Brief.reverse_append (h : Brief n) (eq : m+k = n) (df : Graph₁ f) :
    total n f = total m f + total k (fun i => f (n-(i+1))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have lm : m ≤ n := le_self_add.trans_eq eq
  have lk : k ≤ n := le_add_self.trans_eq eq
  have s := h.mono lk
  have d : Graph₁ (fun i => f (m+i)) := by definability
  have u : Sums (m+k) f (total n f) := eq.symm ▸ h.tot df
  rw [sum_append u ((h.mono lm).tot df) (s.tot d)]
  apply congrArg (total m f + ·)
  apply s.reindex s (G := fun i j => i+(j+1) = k) (by definability) d
  · intro i hi
    refine ⟨_,⟨reversed_in hi,?_⟩,?_⟩
    · exact (show i + (k-(i+1)+1) = k-(i+1)+(i+1) by ac_rfl).trans
        (sub_add_self_of_le (succ_le_iff_lt.mpr hi))
    · intro j hj
      apply add_right_cancel (b := i+1)
      exact (show j+(i+1) = i+(j+1) by ac_rfl).trans
        (hj.2.trans (sub_add_self_of_le (succ_le_iff_lt.mpr hi)).symm)
  · intro j hj
    have e := sub_add_self_of_le (succ_le_iff_lt.mpr hj)
    exact ⟨_,⟨reversed_in hj,e⟩,fun i hi => add_right_cancel (hi.2.trans e.symm)⟩
  · intro i _ j hj e
    apply congrArg f
    apply add_right_cancel (b := j+1)
    rw [add_assoc,e,eq,sub_add_self_of_le (succ_le_iff_lt.mpr (hj.trans_le lk))]

lemma interior_partition (hl : 2 ≤ l) : 4+2*(l-2) = 2*l := by
  rw [show (4 : V) = 2*2 by grind,← mul_add,add_comm 2 (l-2),sub_add_self_of_le hl]

lemma interior_order (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (dr : Graph₂ r) (y : V) :
    vectorSum (2*(l-2)) (fun i => r (2*l-(i+1))) y = interior l r y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dr.1
  have := dr.2
  obtain ⟨s,t⟩ := interior_size hn hl
  have d : Graph₁ (fun i => r (2*l-(i+1)) y) := by definability
  have g : Graph₂ (fun i j => r (2*l-(j+2*i+1)) y) := by definability
  exact (s.pack t d).trans (two_columns s g _ t)

theorem split_reveals (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (dr : Graph₂ r) (y : V) :
    vectorSum (2*l) r y = vectorSum 4 r y + interior l r y := by
  rw [← interior_order hn hl dr y]
  exact ((tree_height_short hn).mono le_self_add).reverse_append (interior_partition hl)
    (matrix_row (matrix_flip dr) y)

end ReverseInterior

section RevealFrame

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}

variable {k n : V}

noncomputable def squareLoss (k E : V) := k*k*E+k*E
noncomputable def crossLoss (n k E : V) := k*(k*(n*(E+E)))

structure RevealFrame (n N R D W b : V) (r : V → V → V) : Prop where
  power : Exponential n N
  family : TestSupply n N R D W
  small : Brief (b*b+b*b)
  room : (b*b+b*b)*(n*n) ≤ R
  graph : Graph₂ r
  suffix : SuffixOnly n N r
  bound : ∀ i < n, ∀ y < N, r i y ≤ b

lemma RevealFrame.subset (h : RevealFrame n N R D W b r) (hk : k ≤ n)
    (df : Graph₁ f) (into : ∀ i < k, f i < n)
    (inj : ∀ i < k, ∀ j < k, f i = f j → i = j) :
    let E := (b*b+b*b)*D
    let q := siblingValues h.power r
    let sum := fun (R : V → V → V) => vectorSum k (fun i => R (f i))
    NormIdentity n N (squareLoss k E) (crossLoss n k E) (W*D) (sum r) (sum q)
      (sum (plusSq r q)) (sum (minusSq r q)) :=
  subfamily_energy h.power h.family
    ((tree_height_short h.power).mono (hk.trans le_self_add)) h.small
    ((Arithmetic.mul_le_mul_left (times_le hk hk)).trans h.room) h.graph h.suffix h.bound df into inj

theorem RevealFrame.initial (h : RevealFrame n N R D W b r) (hk : k ≤ n) :
    let E := (b*b+b*b)*D
    let q := siblingValues h.power r
    NormIdentity n N (squareLoss k E) (crossLoss n k E) (W*D) (vectorSum k r) (vectorSum k q)
      (vectorSum k (plusSq r q)) (vectorSum k (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  exact h.subset hk (f := fun i => i) (by definability) (fun _ hi => hi.trans_le hk)
    (fun _ _ _ _ e => e)

theorem RevealFrame.lane_norm (h : RevealFrame (2*l) N R D W b r) (ha : a < 2) :
    let E := (b*b+b*b)*D
    let q := siblingValues h.power r
    let sum := fun (R : V → V → V) => laneSum l R a
    NormIdentity (2*l) N (squareLoss (l-2) E) (crossLoss (2*l) (l-2) E) (W*D)
      (sum r) (sum q) (sum (plusSq r q)) (sum (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have lt : l-2 ≤ l := sub_le_self _ _
  have small : l-2 ≤ 2*l := by rw [two_mul]; exact lt.trans le_self_add
  exact h.subset small (f := axis (2*l) a) (by unfold axis; definability)
    (fun _ hi => axis_lt ha (hi.trans_le lt))
    (fun _ hi _ hj e => (axis_inj ha ha (hi.trans_le lt) (hj.trans_le lt) e).2)

theorem RevealFrame.interior_norm (h : RevealFrame (2*l) N R D W b r) (hl : 2 ≤ l) :
    let E := (b*b+b*b)*D
    let k := 2*(l-2)
    let q := siblingValues h.power r
    NormIdentity (2*l) N (squareLoss k E) (crossLoss (2*l) k E) (W*D)
      (interior l r) (interior l q) (interior l (plusSq r q)) (interior l (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hk : 2*(l-2) ≤ 2*l := Arithmetic.mul_le_mul_left (sub_le_self _ _)
  have e := h.subset hk (f := fun i => 2*l-(i+1)) (by definability)
    (fun _ hi => reversed_in (hi.trans_le hk))
    (fun _ hi _ hj => reversed_inj (hi.trans_le hk) (hj.trans_le hk))
  have g := sibling_graph h.power h.graph
  obtain ⟨p,q⟩ := square_graphs h.graph g
  apply Compared.congr e
  · intro y _
    dsimp only
    rw [interior_order h.power hl h.graph,interior_order h.power hl g,interior_order h.power hl q]
  · intro y _
    dsimp only
    rw [interior_order h.power hl h.graph,interior_order h.power hl g,interior_order h.power hl p]

end RevealFrame

section MeanLE

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

def MeanLE (n N w c : V) (p q : V → V) : Prop :=
  ∃ E a f g r s, MeanTree n N E f r ∧ MeanTree n N E g s ∧
    (∀ y < N, w*p y + g y ≤ w*q y + f y) ∧ r n 0 ≤ s n 0 + a ∧ c = a + n*(E+E)

noncomputable def fee (n E a : V) := a+n*(E+E)

theorem Compared.mean_le (d : Compared n N E a (fun y => w*p y) (fun y => w*q y)) :
    MeanLE n N w (fee n E a) p q := by
  obtain ⟨_,_,u,v,_,_,e⟩ := d
  exact ⟨_,_,_,_,_,_,u,v,fun y _ => (add_comm _ _).le,le_of_not_gt fun h => e (.inl h),rfl⟩

lemma Compared.reverse (d : Compared n N E a f g) : Compared n N E a g f := by
  obtain ⟨_,_,u,v,l,r,e⟩ := d
  exact ⟨_,_,v,u,r,l,apart_reverse e⟩

lemma MeanLE.add (d : MeanLE n N w a p q) (e : MeanLE n N w b h k) :
    MeanLE n N w (a+b) (fun y => p y+h y) (fun y => q y+k y) := by
  obtain ⟨_,c,_,_,_,_,u,v,l,r,rfl⟩ := d
  obtain ⟨_,c',_,_,_,_,u',v',l',r',rfl⟩ := e
  refine ⟨_,c+c',_,_,_,_,u.add u',v.add v',?_,?_,?_⟩
  · intro y hy
    simp only [mul_add]
    exact le_of_eq_of_le (by ac_rfl) ((add_le_add (l y hy) (l' y hy)).trans_eq (by ac_rfl))
  · exact (add_le_add r r').trans_eq (by ac_rfl)
  · grind

lemma MeanLE.scale (d : MeanLE n N w a p q) (t : V) :
    MeanLE n N w (t*a) (fun y => t*p y) (fun y => t*q y) := by
  obtain ⟨_,c,_,_,_,_,u,v,l,r,rfl⟩ := d
  refine ⟨_,t*c,_,_,_,_,u.scale t,v.scale t,?_,?_,?_⟩
  · intro y hy
    rw [mul_left_comm w t,mul_left_comm w t,← mul_add,← mul_add]
    exact Arithmetic.mul_le_mul_left (l y hy)
  · rw [← mul_add]
    exact Arithmetic.mul_le_mul_left r
  · grind

theorem MeanLE.weaken (d : MeanLE n N w a p q)
    (e : ∀ y < N, h y + q y ≤ k y + p y) : MeanLE n N w a h k := by
  obtain ⟨_,_,f,g,_,_,u,v,l,r,t⟩ := d
  refine ⟨_,_,_,_,_,_,u,v,?_,r,t⟩
  intro y hy
  apply (add_le_add_iff_left (w*q y)).mp
  calc
    _ = w*(h y+q y)+g y := by rw [mul_add]; ac_rfl
    _ ≤ w*(k y+p y)+g y := add_le_add_left (Arithmetic.mul_le_mul_left (e y hy)) _
    _ = w*k y+(w*p y+g y) := by rw [mul_add,add_assoc]
    _ ≤ w*k y+(w*q y+f y) := add_le_add_right (l y hy) _
    _ = _ := by ac_rfl

theorem MeanLE.bound (d : MeanLE n N w a p q) (hn : Exponential n N)
    (u : MeanTree n N E (fun y => w*p y) r) (v : MeanTree n N F (fun y => w*q y) s) :
    r n 0 ≤ s n 0 + (a+n*(E+F)) := by
  obtain ⟨G,c,_,_,t,z,ut,vz,l,o,rfl⟩ := d
  have comp := (u.add vz).compare (v.add ut) hn
    (a := 0) (fun y hy => by rw [add_zero]; exact l y hy) le_rfl _ hn.range_pos
  apply (add_le_add_iff_left (z n 0)).mp
  calc
    _ = r n 0+z n 0 := add_comm _ _
    _ ≤ _ := comp
    _ ≤ s n 0+(z n 0+c)+(0+n*((E+G)+(F+G))) :=
      add_le_add_left (add_le_add_right o _) _
    _ = _ := by grind

end MeanLE

section GapSquares

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

noncomputable def posDot (x c u v : V) := x*u+c*v
noncomputable def negDot (x c u v : V) := x*v+c*u
noncomputable def payP (x c u v : V) := 8*posDot x c u v + negNorm u v
noncomputable def payN (x c u v : V) := 8*negDot x c u v + posNorm u v

lemma square_transfer {l h : V} (u v : V) (eq : l+posNorm u v = h+negNorm u v) : l ≤ h := by
  apply (add_le_add_iff_right (negNorm u v)).mp
  exact (add_le_add_right (two_mul_le_add_sq u v) _).trans_eq eq

lemma shear_square (x c t u v : V) :
    payP t c u v + (8*negDot x c u v + 16*negNorm x t) ≤
    payN t c u v + (8*posDot x c u v + 16*posNorm x t) := by
  apply square_transfer (4*x+u) (4*t+v)
  unfold payP payN posDot negDot posNorm negNorm
  grind

lemma flip_square (x c t u v : V) :
    16*posDot x c u v + 8*negNorm u v + 2*negNorm x t +
      (8*negDot x c u v + 8*posDot t c v u) ≤
    16*negDot x c u v + 8*posNorm u v + 2*posNorm x t +
      (8*posDot x c u v + 8*negDot t c v u) := by
  have sq := two_mul_le_add_sq (x+2*v) (t+2*u)
  apply (add_le_add_iff_right (2*(2*(x+2*v)*(t+2*u)))).mp
  refine le_trans (add_le_add_right (Arithmetic.mul_le_mul_left sq) _) ?_
  apply le_of_eq
  unfold posDot negDot posNorm negNorm
  grind

lemma full_square (x c u v : V) :
    8*posDot x c u v + 4*negNorm x c + 4*negNorm u v ≤
    8*negDot x c u v + 4*posNorm x c + 4*posNorm u v := by
  have sq := two_mul_le_add_sq (x+v) (c+u)
  apply (add_le_add_iff_right (4*(2*(x+v)*(c+u)))).mp
  refine le_trans (add_le_add_right (Arithmetic.mul_le_mul_left sq) _) ?_
  apply le_of_eq
  unfold posDot negDot posNorm negNorm
  grind

end GapSquares

section MoveCost

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {T : V → V} {M : V → V → Prop}

def MoveCost (n N w a b : V) (T : V → V) : Prop :=
  ∀ p : V → V, Graph₁ p → (∀ y < N, p y ≤ b) →
    MeanLE n N w a p (fun y => p (T y)) ∧ MeanLE n N w a (fun y => p (T y)) p

theorem shear_cost (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b*(n+1) ≤ R)
    (stable : StableControls n N M) (dM : Relativized.level.DefinableRel M)
    (act : BlockShear n N M T) :
    MoveCost n N (W*D) (fee n (b*D) (n*(n*(b*D+b*D)))) b T := by
  intro p dp hp
  have e : Compared n N (b*D) (n*(n*(b*D+b*D))) (fun y => W*D*p y) (fun y => W*D*p (T y)) :=
    grid_chain fam hn l room stable dM dp hp act
  exact ⟨e.mean_le,e.reverse.mean_le⟩

theorem grid_test (fam : TestSupply n N R D W) (l : Brief b) (room : b ≤ R)
    (df : Graph₁ f) (small : ∀ y < N, f y ≤ b) :
    ∃ r, MeanTree n N (b*D) (fun y => W*D*f y) r ∧ SuffixOnly n N r ∧
      ∀ i ≤ n, ∀ y < N, r i y ≤ W*D*b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  obtain ⟨u,h⟩ := fam.grid (v := fun _ y => f y) l (m := 1) (by rwa [mul_one])
    (by definability) (fun _ _ => small)
  exact ⟨_,h.2 _ zero_lt_one⟩

theorem flip_cost (fam : TestSupply n N R D W) (hn : Exponential n N)
    (l : Brief b) (room : b ≤ R) (hj : j < n) :
    MoveCost n N (W*D) (fee n (b*D) 0) b (flipAt hn j) := by
  obtain ⟨a,_,flip⟩ := flipAt_mask hn hj
  intro p dp hp
  obtain ⟨r,h,s,_⟩ := grid_test fam l room dp hp
  have t := h.translate hn a
  have root := s.root hn.range_pos (xor_bits hn hn.range_pos a).1
  constructor
  · refine ⟨_,0,_,_,_,_,h,t,?_,by rw [root,add_zero],rfl⟩
    intro y hy
    dsimp only
    rw [flip y hy,add_comm]
  · refine ⟨_,0,_,_,_,_,t,h,?_,by rw [root,add_zero],rfl⟩
    intro y hy
    dsimp only
    rw [flip y hy,add_comm]

end MoveCost

section PayForms

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {T : V → V} {l B : V}

noncomputable def payBound (b : V) := 8*(b*b+b*b)+(b*b+b*b)

structure PayData (N b c : V) (f p q : V → V) : Prop where
  df : Graph₁ f
  dp : Graph₁ p
  dq : Graph₁ q
  hc : c ≤ b
  hf : ∀ y < N, f y ≤ b
  hp : ∀ y < N, p y ≤ b
  hq : ∀ y < N, q y ≤ b

lemma pay_bounds (ht : t ≤ b) (hc : c ≤ b) (hu : u ≤ b) (hv : v ≤ b) :
    payP t c u v ≤ payBound b ∧ payN t c u v ≤ payBound b := by
  unfold payP payN posDot negDot posNorm negNorm payBound
  rw [two_mul,add_mul,sq,sq]
  exact ⟨add_le_add (Arithmetic.mul_le_mul_left (add_le_add (times_le ht hu) (times_le hc hv)))
    (add_le_add (times_le hu hv) (times_le hu hv)),
    add_le_add (Arithmetic.mul_le_mul_left (add_le_add (times_le ht hv) (times_le hc hu)))
    (add_le_add (times_le hu hu) (times_le hv hv))⟩

lemma le_of_balance {a b x y : V} (h : x ≤ y) (e : a+y = b+x) : a ≤ b := by
  apply (add_le_add_iff_right x).mp
  exact (add_le_add_right h _).trans_eq e

theorem PayData.transfer (d : PayData N b c f p q) (m : MoveCost n N w a (payBound b) T) :
    MeanLE n N w (a+a)
      (fun y => payP (f y) c (p y) (q y) + payN (f (T y)) c (p (T y)) (q (T y)))
      (fun y => payN (f y) c (p y) (q y) + payP (f (T y)) c (p (T y)) (q (T y))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := d.df.1
  have := d.df.2
  have := d.dp.1
  have := d.dp.2
  have := d.dq.1
  have := d.dq.2
  have lim := fun y hy => pay_bounds (d.hf y hy) d.hc (d.hp y hy) (d.hq y hy)
  have dp : Graph₁ (fun y => payP (f y) c (p y) (q y)) := by
    unfold payP posDot negNorm
    definability
  have dq : Graph₁ (fun y => payN (f y) c (p y) (q y)) := by
    unfold payN negDot posNorm
    simp only [sq]
    definability
  apply ((m _ dp (fun y hy => (lim y hy).1)).1.add
    (m _ dq (fun y hy => (lim y hy).2)).2).weaken
  intro y _
  exact le_of_eq (by ac_rfl)

theorem PayData.shear (d : PayData N b c f p q) (m : MoveCost n N w a (payBound b) T) :
    MeanLE n N w (a+a)
      (fun y => payP (f y) c (p y) (q y) + (8*negDot (f y) c (p (T y)) (q (T y)) +
        16*negNorm (f y) (f (T y))))
      (fun y => payN (f y) c (p y) (q y) + (8*posDot (f y) c (p (T y)) (q (T y)) +
        16*posNorm (f y) (f (T y)))) := by
  apply (d.transfer m).weaken
  intro y _
  apply le_of_balance (shear_square (f y) c (f (T y)) (p (T y)) (q (T y)))
  ac_rfl

theorem PayData.flip (d : PayData N b c f p q) (m : MoveCost n N w a (payBound b) T)
    (odd : ∀ y < N, p (T y) = q y ∧ q (T y) = p y) :
    MeanLE n N w (a+a)
      (fun y => 16*posDot (f y) c (p y) (q y) + 8*negNorm (p y) (q y) +
        2*negNorm (f y) (f (T y)))
      (fun y => 16*negDot (f y) c (p y) (q y) + 8*posNorm (p y) (q y) +
        2*posNorm (f y) (f (T y))) := by
  apply (d.transfer m).weaken
  intro y hy
  rw [(odd y hy).1,(odd y hy).2]
  have sq := flip_square (f y) c (f (T y)) (p y) (q y)
  apply le_of_balance sq
  unfold payP payN posNorm negNorm
  grind

end PayForms

section FourMoves

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {T : V → V} {l B : V}

variable {P Q : V → V → V}

noncomputable def fourSum (g : V → V) :=
  (g (shearCode 0 0)+g (shearCode 0 1)) + (g (shearCode 1 0)+g (shearCode 1 1))

lemma four_code {i : V} (hi : i < 2) (hj : j < 2) : shearCode i j < 4 :=
  (pack_lt hi hj).trans_eq (by grind)

theorem quad_mean (d : ∀ i < 4, MeanLE n N w a (P i) (Q i)) :
    MeanLE n N w (4*a) (fun y => fourSum fun i => P i y) (fun y => fourSum fun i => Q i y) := by
  rw [show 4*a = (a+a)+(a+a) by grind]
  exact ((d _ (four_code zero_lt_two zero_lt_two)).add (d _ (four_code zero_lt_two one_lt_two))).add
    ((d _ (four_code one_lt_two zero_lt_two)).add (d _ (four_code one_lt_two one_lt_two)))

theorem quad_total (l : Brief (2 : V)) (dg : Graph₁ g) : total 4 g = fourSum g := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  have dm : Graph₂ (fun i j => g (j+2*i)) := by definability
  have dr (m : V) : Graph₁ (fun x => g (m+2*x)) := by definability
  rw [show (4 : V) = 2*2 by grind,l.pack l dg,two_columns l dm _ l,
    two_total l (dr 0),two_total l (dr 1)]
  rfl

lemma quad_vector (l : Brief (2 : V)) (d : Graph₂ P) (y : V) :
    vectorSum 4 P y = fourSum (fun i => P i y) :=
  quad_total l (matrix_row (matrix_flip d) y)

noncomputable def motionP (T : V → V → V) (f : V → V) (y : V) :=
  fourSum (fun i => posNorm (f y) (f (T i y)))

noncomputable def motionN (T : V → V → V) (f : V → V) (y : V) :=
  fourSum (fun i => negNorm (f y) (f (T i y)))

noncomputable def lanesP (l : V) (P Q : V → V → V) (y : V) :=
  posNorm (laneSum l P 0 y) (laneSum l Q 0 y) + posNorm (laneSum l P 1 y) (laneSum l Q 1 y)

noncomputable def lanesN (l : V) (P Q : V → V → V) (y : V) :=
  negNorm (laneSum l P 0 y) (laneSum l Q 0 y) + negNorm (laneSum l P 1 y) (laneSum l Q 1 y)

noncomputable def pull (l : V) (T P : V → V → V) (y : V) :=
  fourSum (fun i => laneSum l P (lane i) (T i y))

lemma lane_quad (g : V → V) : fourSum (fun i => g (lane i)) = 2*(g 0+g 1) := by
  unfold fourSum shearCode lane
  dsimp only
  rw [low_pack (V := V) zero_lt_two,low_pack (V := V) zero_lt_two,
    low_pack (V := V) one_lt_two,low_pack (V := V) one_lt_two]
  grind

lemma ShiftFamily.pull_eq {T : V → V → V} (h : ShiftFamily l N T)
    (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (d : Graph₂ P) (hy : y < N) :
    vectorSum (shiftLength l) (moved l T P) y = pull l T P y := by
  rw [h.moved_total hn hl hy d]
  unfold pull fourSum lane shearCode
  dsimp only
  rw [low_pack (V := V) zero_lt_two,low_pack (V := V) zero_lt_two,
    low_pack (V := V) one_lt_two,low_pack (V := V) one_lt_two]

end FourMoves

section FourAlgebra

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

lemma four_add (p q : V → V) :
    fourSum (fun i => p i+q i) = fourSum p+fourSum q := by
  unfold fourSum
  dsimp only
  ac_rfl

lemma four_scale (t : V) (p : V → V) :
    fourSum (fun i => t*p i) = t*fourSum p := by simp only [fourSum,mul_add]

lemma four_pos (x c : V) (p q : V → V) :
    fourSum (fun i => posDot x c (p i) (q i)) = posDot x c (fourSum p) (fourSum q) := by
  unfold posDot
  rw [four_add,four_scale,four_scale]

lemma four_neg (x c : V) (p q : V → V) :
    fourSum (fun i => negDot x c (p i) (q i)) = negDot x c (fourSum p) (fourSum q) := by
  unfold negDot
  rw [four_add,four_scale,four_scale]

lemma lane_payP (l x c : V) (P Q : V → V → V) (y : V) :
    fourSum (fun i => payP x c (laneSum l P (lane i) y) (laneSum l Q (lane i) y)) =
    16*posDot x c (interior l P y) (interior l Q y) + 2*lanesN l P Q y := by
  rw [lane_quad (fun i => payP x c (laneSum l P i y) (laneSum l Q i y))]
  unfold payP posDot interior lanesN
  grind

lemma lane_payN (l x c : V) (P Q : V → V → V) (y : V) :
    fourSum (fun i => payN x c (laneSum l P (lane i) y) (laneSum l Q (lane i) y)) =
    16*negDot x c (interior l P y) (interior l Q y) + 2*lanesP l P Q y := by
  rw [lane_quad (fun i => payN x c (laneSum l P i y) (laneSum l Q i y))]
  unfold payN negDot interior lanesP
  grind

lemma plus_quad (hl : Brief (2 : V)) (dp : Graph₂ P)
    (dq : Graph₂ Q) (y : V) :
    fourSum (fun i => posNorm (P i y) (Q i y)) = vectorSum 4 (plusSq P Q) y ∧
    fourSum (fun i => negNorm (P i y) (Q i y)) = vectorSum 4 (minusSq P Q) y := by
  obtain ⟨p,q⟩ := square_graphs dp dq
  rw [quad_vector hl p,quad_vector hl q]
  constructor
  · simp only [posNorm,plusSq,sq]
  · apply congrArg fourSum
    funext i
    unfold negNorm minusSq
    grind

end FourAlgebra

section MoveGroups

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

theorem four_shears
    (data : ∀ i < 4, PayData N B c f (laneSum l P (lane i)) (laneSum l Q (lane i)))
    (moves : ∀ i < 4, MoveCost n N w a (payBound B) (T i)) :
    MeanLE n N w (4*(a+a))
      (fun y => (16*posDot (f y) c (interior l P y) (interior l Q y) + 2*lanesN l P Q y) +
        (8*negDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionN T f y))
      (fun y => (16*negDot (f y) c (interior l P y) (interior l Q y) + 2*lanesP l P Q y) +
        (8*posDot (f y) c (pull l T P y) (pull l T Q y) + 16*motionP T f y)) := by
  have e := quad_mean
    (P := fun i y => payP (f y) c (laneSum l P (lane i) y) (laneSum l Q (lane i) y) +
        (8*negDot (f y) c (laneSum l P (lane i) (T i y)) (laneSum l Q (lane i) (T i y)) +
        16*negNorm (f y) (f (T i y))))
    (Q := fun i y => payN (f y) c (laneSum l P (lane i) y) (laneSum l Q (lane i) y) +
        (8*posDot (f y) c (laneSum l P (lane i) (T i y)) (laneSum l Q (lane i) (T i y)) +
        16*posNorm (f y) (f (T i y))))
    (fun i hi => (data i hi).shear (moves i hi))
  simp only [four_add,lane_payP,lane_payN,four_scale,four_neg,four_pos] at e
  exact e

theorem four_boundary (hl : Brief (2 : V))
    (dp : Graph₂ P) (dq : Graph₂ Q)
    (data : ∀ i < 4, PayData N B c f (P i) (Q i))
    (moves : ∀ i < 4, MoveCost n N w a (payBound B) (T i))
    (odd : ∀ i < 4, ∀ y < N, P i (T i y) = Q i y ∧ Q i (T i y) = P i y) :
    MeanLE n N w (4*(a+a))
      (fun y => 16*posDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (minusSq P Q) y + 2*motionN T f y)
      (fun y => 16*negDot (f y) c (vectorSum 4 P y) (vectorSum 4 Q y) +
        8*vectorSum 4 (plusSq P Q) y + 2*motionP T f y) := by
  have e := quad_mean
    (P := fun i y => 16*posDot (f y) c (P i y) (Q i y) + 8*negNorm (P i y) (Q i y) +
        2*negNorm (f y) (f (T i y)))
    (Q := fun i y => 16*negDot (f y) c (P i y) (Q i y) + 8*posNorm (P i y) (Q i y) +
        2*posNorm (f y) (f (T i y)))
    (fun i hi => (data i hi).flip (moves i hi) (odd i hi))
  have p := fun y => (plus_quad hl dp dq y).1
  have q := fun y => (plus_quad hl dp dq y).2
  simp only [four_add,four_scale,four_neg,four_pos,p,q,← quad_vector hl dp,← quad_vector hl dq] at e
  exact e

end MoveGroups

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
