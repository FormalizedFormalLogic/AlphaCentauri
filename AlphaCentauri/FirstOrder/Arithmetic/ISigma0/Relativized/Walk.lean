module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.Relativized.Energy
/-! # Walk

Walks and curve mixing for relativized counting.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V]
    [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction]

/-! ## Walk -/

section

variable {n N j k y z a b c D W m o : V} {f₁ g₁ : V → V → V}
  {f g : V → V}

variable {w t u v : V} {h₁ f₂ h k : V → V}

variable {l B : V} {g₂ h₂ f₃ : V → V → V}

variable {R : V}

variable {g₃ : V → V → V} {x : V}

noncomputable def movedRow (f₃ : V → V → V) (f : V → V) (y i : V) := f (f₃ i y)
noncomputable def fourMoved (f₃ : V → V → V) (f : V → V) (y : V) := fourSum (movedRow f₃ f y)

def LazyStep (N : V) (f₃ g₃ : V → V → V) (f g : V → V) : Prop :=
  ∀ y < N, 16 * g y = 8 * f y + (fourMoved f₃ f y + fourMoved g₃ f y)

omit [Oracle V] in
lemma LazyStep.scale (d : LazyStep N f₃ g₃ f g) (a : V) :
    LazyStep N f₃ g₃ (fun y ↦ a * f y) (fun y ↦ a * g y) := by
  intro y hy
  dsimp only
  unfold fourMoved
  have t (g₂ : V → V → V) : fourSum (movedRow g₂ (fun z ↦ a * f z) y) = a * fourMoved g₂ f y :=
    four_scale a (movedRow g₂ f y)
  rw [t, t, mul_left_comm 16 a, d y hy]
  grind only

omit [Oracle V] in
lemma pair_l2 (x y : V) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  apply le_of_balance (two_mul_le_add_sq x y)
  grind only

omit [Oracle V] in
lemma pair_l2_join (hx : x ^ 2 ≤ a * u) (hy : y ^ 2 ≤ a * v) :
    (x + y) ^ 2 ≤ (2 * a) * (u + v) := by
  apply le_trans (pair_l2 x y)
  rw [mul_assoc, mul_add a]
  exact Arithmetic.mul_le_mul_left (add_le_add hx hy)

omit [Oracle V] in
lemma four_l2 (h₁ : V → V) :
    (fourSum h₁) ^ 2 ≤ 4 * fourSum (fun i ↦ (h₁ i) ^ 2) := by
  rw [show (4 : V) = 2 * 2 by grind]
  unfold fourSum
  exact pair_l2_join (pair_l2 _ _) (pair_l2 _ _)

omit [Oracle V] in
lemma eight_l2 (h₁ f₂ : V → V) :
    (fourSum h₁ + fourSum f₂) ^ 2 ≤
      8 * (fourSum (fun i ↦ (h₁ i) ^ 2) + fourSum (fun i ↦ (f₂ i) ^ 2)) := by
  rw [show (8 : V) = 2 * 4 by grind]
  exact pair_l2_join (four_l2 h₁) (four_l2 f₂)

noncomputable def plusCenter (c : V) (h₁ : V → V) := fourSum (fun i ↦ plusNorm (h₁ i) c)
noncomputable def minusCenter (c : V) (h₁ : V → V) := fourSum (fun i ↦ minusNorm (h₁ i) c)
noncomputable def plusMove (x : V) (h₁ : V → V) := fourSum (fun i ↦ plusNorm x (h₁ i))
noncomputable def minusMove (x : V) (h₁ : V → V) := fourSum (fun i ↦ minusNorm x (h₁ i))

omit [Oracle V] in
lemma four_const (x : V) : fourSum (fun _ ↦ x) = 4 * x := by
  unfold fourSum
  grind only

omit [Oracle V] in
lemma center_expand (c : V) (h₁ : V → V) :
    plusCenter c h₁ = fourSum (fun i ↦ (h₁ i) ^ 2) + 4 * c ^ 2 ∧ minusCenter c h₁
        = 2 * fourSum h₁ * c ∧
    plusMove c h₁ = 4 * c ^ 2 + fourSum (fun i ↦ (h₁ i) ^ 2) ∧ minusMove c h₁
        = 2 * c * fourSum h₁ := by
  unfold plusCenter minusCenter plusMove minusMove plusNorm minusNorm
  rw [four_add, four_add, four_const, four_scale (2 * c)]
  have e : fourSum (fun i ↦ 2 * h₁ i * c) = 2 * fourSum h₁ * c := by
    unfold fourSum
    grind only
  exact ⟨rfl, e, rfl, rfl⟩

omit [Oracle V] in
lemma move_nonneg (x : V) (h₁ : V → V) : minusMove x h₁ ≤ plusMove x h₁ := by
  unfold plusMove minusMove fourSum
  exact add_le_add (add_le_add (two_mul_le_add_sq _ _) (two_mul_le_add_sq _ _))
    (add_le_add (two_mul_le_add_sq _ _) (two_mul_le_add_sq _ _))

omit [Oracle V] in
lemma lazy_drop (x y c : V) (h₁ f₂ : V → V) (step : 16 * y = 8 * x + (fourSum h₁ + fourSum f₂)) :
    (512 * plusNorm y c + 510 * minusNorm x c) +
      (2 * minusNorm x c + (16 * plusMove x h₁ + 2 * plusMove x f₂) +
        32 * ((minusCenter c h₁ + 4 * plusNorm x c) + (minusCenter c f₂ + 4 * plusNorm x c))) ≤
    (512 * minusNorm y c + 510 * plusNorm x c) +
      (2 * plusNorm x c + (16 * minusMove x h₁ + 2 * minusMove x f₂) +
        32 * ((plusCenter c h₁ + 4 * minusNorm x c) + (plusCenter c f₂ + 4 * minusNorm x c))) := by
  have lp : 512 * plusNorm y c = 2 * plusNorm (16 * y) (16 * c) := by unfold plusNorm; grind only
  have ln : 512 * minusNorm y c = 2 * minusNorm (16 * y) (16 * c) := by unfold minusNorm; grind only
  have d : 2 * (fourSum h₁ + fourSum f₂) ^ 2 ≤
      2 * (8 * (fourSum (fun i ↦ (h₁ i) ^ 2) + fourSum (fun i ↦ (f₂ i) ^ 2))) :=
    Arithmetic.mul_le_mul_left (eight_l2 h₁ f₂)
  have f : 14 * minusMove x f₂ ≤ 14 * plusMove x f₂ :=
    Arithmetic.mul_le_mul_left (move_nonneg x f₂)
  rw [lp, ln, step]
  apply le_of_balance (add_le_add d f)
  obtain ⟨ap, an, _, _⟩ := center_expand c h₁
  obtain ⟨bp, bn, _, _⟩ := center_expand c f₂
  obtain ⟨_, _, gp, gn⟩ := center_expand x h₁
  obtain ⟨_, _, hp, hn⟩ := center_expand x f₂
  rw [ap, an, bp, bn, gp, gn, hp, hn]
  unfold plusNorm minusNorm
  grind only

def PreservesSquare (n N w a c : V) (f : V → V) (f₃ : V → V → V) : Prop :=
  MeanLessEq n N w a
    (fun y ↦ plusCenter c (movedRow f₃ f y) + 4 * minusNorm (f y) c)
    (fun y ↦ minusCenter c (movedRow f₃ f y) + 4 * plusNorm (f y) c)

lemma lazy_contract (hn : Exponential n N) (step : LazyStep N f₃ (flipAt hn) f g)
    (gap : MeanLessEq n N w m
      (fun y ↦ 2 * plusNorm (f y) c + minusDirection hn f₃ f y)
      (fun y ↦ 2 * minusNorm (f y) c + plusDirection hn f₃ f y))
    (sh : PreservesSquare n N w a c f f₃) (fl : PreservesSquare n N w b c f (flipAt hn)) :
    MeanLessEq n N w (m + 32 * (a + b))
      (fun y ↦ 512 * plusNorm (g y) c + 510 * minusNorm (f y) c)
      (fun y ↦ 512 * minusNorm (g y) c + 510 * plusNorm (f y) c) := by
  unfold PreservesSquare at sh fl
  apply (gap.add ((sh.add fl).scale 32)).weaken
  intro y hy
  exact lazy_drop (f y) (g y) c (movedRow f₃ f y) (movedRow (flipAt hn) f y) (step y hy)

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma preserve_square (moves : ∀ i < 4, MoveCost n N w a (payBound B) (f₃ i))
    (df : Graph₁ f) (hf : ∀ y < N, f y ≤ B) (hc : c ≤ B) :
    PreservesSquare n N w (4 * (a + a)) c f f₃ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  have dp : Graph₁ (fun y ↦ plusNorm (f y) c) := by
    unfold plusNorm
    simp only [sq]
    definability
  have dq : Graph₁ (fun y ↦ minusNorm (f y) c) := by unfold minusNorm; definability
  have pos (y : V) (hy : y < N) : plusNorm (f y) c ≤ payBound B := by
    unfold plusNorm payBound
    rw [sq, sq]
    exact (add_le_add (times_le (hf y hy) (hf y hy)) (times_le hc hc)).trans le_add_self
  have neg (y : V) (hy : y < N) : minusNorm (f y) c ≤ payBound B :=
    (two_mul_le_add_sq _ _).trans (pos y hy)
  have e := quad_mean
    (g₁ := fun i y ↦ plusNorm (f (f₃ i y)) c + minusNorm (f y) c)
    (h₁ := fun i y ↦ plusNorm (f y) c + minusNorm (f (f₃ i y)) c)
    (fun i hi ↦ ((moves i hi _ dp pos).2.add (moves i hi _ dq neg).1))
  simp only [four_add, four_const] at e
  apply e.weaken
  intro y _
  unfold plusCenter minusCenter movedRow
  exact le_of_eq (by grind only)

lemma shift_square (hn : Exponential (2 * l) N) (sh : ShiftFamily l N f₃)
    (fam : TestSupply (2 * l) N R D W) (short : Brief (payBound B))
    (space : payBound B * (2 * l + 1) ≤ R)
    (df : Graph₁ f) (hf : ∀ y < N, f y ≤ B) (hc : c ≤ B) :
    let a := shearFee (2 * l) B D
    PreservesSquare (2 * l) N (W * D) (4 * (a + a)) c f f₃ := by
  apply preserve_square _ df hf hc
  intro i _
  exact shear_cost fam hn short space
    (shift_block (lane_range i) (across_range i) (lane_diff i) l (distance i) N).stable
    inferInstance (sh.shear i)

lemma flip_square_mean (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2 * l) N R D W) (short : Brief (payBound B))
    (space : payBound B ≤ R)
    (df : Graph₁ f) (hf : ∀ y < N, f y ≤ B) (hc : c ≤ B) :
    let a := flipFee (2 * l) B D
    PreservesSquare (2 * l) N (W * D) (4 * (a + a)) c f (flipAt hn) := by
  have k : 4 ≤ 2 * l := le_self_add.trans_eq (interior_partition hl)
  exact preserve_square (fun _ hi ↦ flip_cost fam hn short space (hi.trans_le k)) df hf hc

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma MeanTree.increase (d : MeanTree n N m f f₁) (le : m ≤ o) : MeanTree n N o f f₁ :=
  ⟨d.graph, d.leaf,
    fun j hj y hy l hl u hu lo hi ↦ (d.upper j hj y hy l hl u hu lo hi).trans
      (add_le_add_right (Arithmetic.mul_le_mul_left le) _),
    fun j hj y hy l hl u hu lo hi ↦ (d.lower j hj y hy l hl u hu lo hi).trans
      (add_le_add_right (Arithmetic.mul_le_mul_left le) _)⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma MeanLessEq.inflate (d : MeanLessEq n N w a f g) (le : a ≤ b) : MeanLessEq n N w b f g := by
  obtain ⟨e, z, _, _, _, _, u, v, left, right, rfl⟩ := d
  refine ⟨_, z + (b - (z + n * (e + e))), _, _, _, _, u, v, left,
    right.trans (add_le_add_right le_self_add _), ?_⟩
  exact (sub_add_self_of_le le).symm.trans (by ac_rfl)

noncomputable def centerFee (n w m b : V) := (2 * b + 2 * b) * fee n (w * m) 0

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma MeanTree.center (tree : MeanTree n N m f g₂) (w : V) (hc : c ≤ b) (hp : g₂ n 0 ≤ b) :
    MeanLessEq n N w (centerFee n w m b)
      (fun y ↦ plusNorm (f y) (g₂ n 0) + minusNorm (f y) c)
      (fun y ↦ minusNorm (f y) (g₂ n 0) + plusNorm (f y) c) := by
  have t := tree.scale w
  have u := (constant_tree n N (w * g₂ n 0)).increase (Arithmetic.zero_le (w * m))
  have left : MeanLessEq n N w (fee n (w * m) 0) f (fun _ ↦ g₂ n 0) :=
    ⟨_, 0, _, _, _, _, t, u, fun y _ ↦ (add_comm _ _).le, by simp, rfl⟩
  have right : MeanLessEq n N w (fee n (w * m) 0) (fun _ ↦ g₂ n 0) f :=
    ⟨_, 0, _, _, _, _, u, t, fun y _ ↦ (add_comm _ _).le, by simp, rfl⟩
  apply ((left.scale (2 * c)).add (right.scale (2 * g₂ n 0))).inflate _ |>.weaken
  · intro y _
    apply le_of_balance (two_mul_le_add_sq c (g₂ n 0))
    unfold plusNorm minusNorm
    grind only
  · unfold centerFee
    rw [add_mul]
    exact add_le_add (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hc))
      (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hp))

noncomputable def stepFee (l b D W m : V) :=
  spectralError l b D W m + 32 * motionCost (2 * l) (2 * l * b) D +
    512 * centerFee (2 * l) (W * D) (2 * m) (2 * b)

lemma lazy_contraction (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2 * l) N R D W)
    (tree : MeanTree (2 * l) N m f g₂) (suf : SuffixOnly (2 * l) N g₂)
    (small : Brief b) (cap : ∀ i ≤ 2 * l, ∀ y < N, g₂ i y ≤ b)
    (next : MeanTree (2 * l) N m g h₂) (cq : h₂ (2 * l) 0 ≤ b)
    (space : payBound (2 * l * b) * (2 * l + 1) ≤ R) (sh : ShiftFamily l N f₃)
    (step : LazyStep N f₃ (flipAt hn) f g) :
    MeanLessEq (2 * l) N (W * D) (stepFee l b D W m)
      (fun y ↦ 512 * plusNorm (2 * (g y)) (2 * h₂ (2 * l) 0) + 510 *
          minusNorm (2 * (f y)) (2 * g₂ (2 * l) 0))
      (fun y ↦ 512 * minusNorm (2 * (g y)) (2 * h₂ (2 * l) 0) + 510 *
          plusNorm (2 * (f y)) (2 * g₂ (2 * l) 0)) := by
  have h := tree.motion_frame suf hn hl fam small cap space
  have fs : LazyStep N f₃ (flipAt hn) (g₂ 0) (h₂ 0) := by
    intro y hy
    have z (i : V) := tree.leaf _ (sh.shear i y hy).1
    have g₁ (i : V) := tree.leaf _ (flipAt_spec hn i y).1
    simpa only [fourMoved, movedRow, fourSum, tree.leaf y hy, next.leaf y hy, z, g₁] using step y hy
  have near (y : V) (hy : y < N) : ¬ Apart (2 * l * (2 * m))
      (vectorSum (2 * l) g₂ y + 2 * g₂ (2 * l) 0)
      (vectorSum (2 * l) (siblingValues hn g₂) y + 2 * g₂ 0 y) := by
    rw [tree.leaf y hy]
    exact tree.telescope suf hn hy
  have gap := h.gap sh ((test_room (motion_size hl).2.2).trans (pay_space hl space).1)
    (pay_space hl space).2 near
  have a := shift_square hn sh fam h.brief space h.df h.hf h.hc
  have d := flip_square_mean hn hl fam h.brief (pay_space hl space).1 h.df h.hf h.hc
  have k := lazy_contract hn (fs.scale 2) gap a d
  have c := (next.scale 2).center (W * D) (c := 2 * g₂ (2 * l) 0) (b := 2 * b)
    (Arithmetic.mul_le_mul_left (cap _ le_rfl _ hn.range_pos)) (Arithmetic.mul_le_mul_left cq)
  apply (k.add (c.scale 512)).weaken
  intro y hy
  simp only [tree.leaf y hy, next.leaf y hy]
  exact le_of_eq (by grind only)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma center_cost_bound (one : 1 ≤ n) (le : a * m ≤ b) :
    a * centerFee n w (2 * m) (2 * b) ≤ 32 * n ^ 4 * b ^ 2 * w := by
  have t : n ≤ n ^ 4 := by
    have e := le_mul_of_one_le_right (Arithmetic.zero_le n) one
    have g : n ≤ n ^ 2 := by rw [sq]; exact e
    rw [pow_four_eq_sq_sq, sq (n ^ 2)]
    exact g.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) (one.trans g))
  calc
    _ = 32 * b * w * (n * (a * m)) := by unfold centerFee fee; grind only
    _ ≤ 32 * b * w * (n ^ 4 * b) := Arithmetic.mul_le_mul_left (times_le t le)
    _ = _ := by grind only

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma motion_cost_bound (hl : 2 ≤ l) (prec : a ≤ W) :
    a * motionCost (2 * l) (2 * l * b) D ≤ 512 * (2 * l) ^ 4 * b ^ 2 * (W * D) := by
  have t : motionCost (2 * l) (2 * l * b) D ≤ gapFee l b (2 * l * b) D :=
    le_self_add.trans (le_self_add.trans le_self_add)
  exact (times_le prec (t.trans (gap_polynomial_bound hl))).trans_eq (by grind only)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma step_error_bound (hl : 2 ≤ l) (le : a * m ≤ b) (prec : a ≤ W) :
    a * stepFee l b D W m ≤ 33328 * (2 * l) ^ 4 * b ^ 2 * (W * D) := by
  have g := spectral_error_bound (D := D) hl le prec
  have t : 32 * (a * motionCost (2 * l) (2 * l * b) D) ≤ 32 *
      (512 * (2 * l) ^ 4 * b ^ 2 * (W * D)) :=
    Arithmetic.mul_le_mul_left (motion_cost_bound hl prec)
  have c : 512 * (a * centerFee (2 * l) (W * D) (2 * m) (2 * b)) ≤ 512 *
      (32 * (2 * l) ^ 4 * b ^ 2 * (W * D)) :=
    Arithmetic.mul_le_mul_left (center_cost_bound (one_lt_two.le.trans (motion_size hl).1) le)
  apply le_of_balance (add_le_add (add_le_add g t) c)
  unfold stepFee
  grind only

end

section

variable {n N j k K y z a b c D W o a' b' : V} {f₁ g₁ : V → V → V}
  {f g : V → V}

variable {w t u v : V} {f₂ g₂ h k : V → V}

variable {l B : V} {f₃ g₃ h₃ : V → V → V}

variable {R : V}

variable {f₄ : V → V → V} {x m : V}

variable {i c' d' d e e' : V} {g₄ h₄ f₅ : V → V → V → V}

omit [Oracle V] in
lemma positive_step {f₂ g₂ f₁ g₁ : V} (h : 512 * f₂ + 510 * g₁ ≤ 512 * g₂ + 510 * f₁ + o) :
    512 * (f₂ - g₂) ≤ 510 * (f₁ - g₁) + o := by
  rcases le_total f₂ g₂ with l | l
  · rw [sub_eq_zero_iff_le.mpr l, mul_zero]
    exact Arithmetic.zero_le _
  have top : f₁ ≤ f₁ - g₁ + g₁ := by
    rcases le_total f₁ g₁ with k | k
    · exact k.trans le_add_self
    · exact (sub_add_self_of_le k).ge
  have t := h.trans (add_le_add_left (add_le_add_right
    (Arithmetic.mul_le_mul_left top) (512 * g₂)) o)
  apply (add_le_add_iff_right (512 * g₂ + 510 * g₁)).mp
  calc
    _ = 512 * (f₂ - g₂ + g₂) + 510 * g₁ := by grind only
    _ = 512 * f₂ + 510 * g₁ := by rw [sub_add_self_of_le l]
    _ ≤ _ := t
    _ = _ := by grind only

noncomputable def varianceLoss (n a' err : V) :=
  err + n * ((512 * a' + 510 * a') + (512 * a' + 510 * a'))

lemma variance_step (hn : Exponential n N)
    (d : MeanLessEq n N w o
      (fun y ↦ 512 * f₂ y + 510 * k y) (fun y ↦ 512 * g₂ y + 510 * h y))
    (p₁ : MeanTree n N a' (fun y ↦ w * f₂ y) f₃) (q₁ : MeanTree n N a' (fun y ↦ w * g₂ y) g₃)
    (p₀ : MeanTree n N a' (fun y ↦ w * h y) h₃) (q₀ : MeanTree n N a' (fun y ↦ w * k y) f₄) :
    512 * (f₃ n 0 - g₃ n 0) ≤ 510 * (h₃ n 0 - f₄ n 0) + varianceLoss n a' o := by
  have left := (p₁.scale 512).add (q₀.scale 510)
  have right := (q₁.scale 512).add (p₀.scale 510)
  have e := d.bound hn
    ⟨left.graph, fun y hy ↦ (left.leaf y hy).trans (by grind only), left.upper, left.lower⟩
    ⟨right.graph, fun y hy ↦ (right.leaf y hy).trans (by grind only), right.upper, right.lower⟩
  exact positive_step e

omit [Oracle V] in
lemma block_succ {g₁ t : V} (small : i + 1 ≤ 256)
    (ih : (512 + 2 * i) * g₁ ≤ 512 * x + 2 * i * o) (step : 512 * t ≤ 510 * g₁ + o) :
    (512 + 2 * (i + 1)) * t ≤ 512 * x + 2 * (i + 1) * o := by
  have one : (1 : V) ≤ 512 := le_self_add.trans_eq (show (1 : V) + 511 = 512 by grind)
  have m : (512 + 2 * (i + 1)) * 510 ≤ 512 * (512 + 2 * i) :=
    le_self_add.trans_eq (show (512 + 2 * (i + 1)) * 510 + (4 + 4 * i) = 512 *
        (512 + 2 * i) by grind only)
  have e : 512 + 2 * (i + 1) ≤ 1024 :=
    (add_le_add_right (Arithmetic.mul_le_mul_left small) 512).trans_eq (by grind only)
  apply (mul_le_mul_iff_right₀ (pos_iff_one_le.mpr one)).mp
  calc
    _ = (512 + 2 * (i + 1)) * (512 * t) := by grind only
    _ ≤ (512 + 2 * (i + 1)) * (510 * g₁ + o) := Arithmetic.mul_le_mul_left step
    _ = (512 + 2 * (i + 1)) * 510 * g₁ + (512 + 2 * (i + 1)) * o := by grind only
    _ ≤ 512 * (512 + 2 * i) * g₁ + 1024 * o :=
      add_le_add (Arithmetic.mul_le_mul_right m) (Arithmetic.mul_le_mul_right e)
    _ = 512 * ((512 + 2 * i) * g₁) + 1024 * o := by grind only
    _ ≤ 512 * (512 * x + 2 * i * o) + 1024 * o := add_le_add_left (Arithmetic.mul_le_mul_left ih) _
    _ = _ := by grind only

lemma decay_block (df : Graph₁ f)
    (step : ∀ j < c', 512 * f (j + 1) ≤ 510 * f j + o) (fit : i + 256 ≤ c') :
    2 * f (i + 256) ≤ f i + o := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  have aux (j : V) (hj : j ≤ 256) : (512 + 2 * j) * f (i + j) ≤ 512 * f i + 2 * j * o := by
    induction j using Relativized.succ_induction
    · definability
    case zero => simp
    case succ j ih =>
      have lt := succ_le_iff_lt.mp hj
      rw [← add_assoc]
      exact block_succ hj (ih lt.le) (step _ ((add_lt_add_right lt i).trans_le fit))
  have one : (1 : V) ≤ 512 := le_self_add.trans_eq (show (1 : V) + 511 = 512 by grind)
  apply (mul_le_mul_iff_right₀ (pos_iff_one_le.mpr one)).mp
  apply le_of_balance (aux _ le_rfl)
  grind only

lemma dyadic_decay (df : Graph₁ f)
    (step : ∀ j < c', 512 * f (j + 1) ≤ 510 * f j + o) (fit : 256 * d' ≤ c')
    (hK : Exponential d' K) :
    K * f (256 * d') ≤ f 0 + K * o := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  have aux (i : V) (hi : i ≤ d') :
      ∀ z ≤ K, Exponential i z → z * f (256 * i) ≤ f 0 + z * o := by
    induction i using Relativized.succ_induction
    · definability
    case zero =>
      intro z _ h
      rw [Exponential.zero_uniq h, mul_zero, one_mul]
      exact le_self_add
    case succ i ih =>
      intro z hz h
      obtain ⟨v, rfl, hv⟩ := Exponential.exponential_succ.mp h
      have t := ih (succ_le_iff_lt.mp hi).le v (le_trans le_two_mul_left hz) hv
      have bound : 256 * i + 256 ≤ c' := by
        rw [← mul_add_one]
        exact (Arithmetic.mul_le_mul_left hi).trans fit
      have e := decay_block df step bound
      rw [mul_add, mul_one]
      calc
        _ = v * (2 * f (256 * i + 256)) := by grind only
        _ ≤ v * (f (256 * i) + o) := Arithmetic.mul_le_mul_left e
        _ = v * f (256 * i) + v * o := mul_add _ _ _
        _ ≤ f 0 + v * o + v * o := add_le_add_left t _
        _ = _ := by grind only
  exact aux _ le_rfl _ le_rfl hK

noncomputable def plusVariance (n e' : V) (f₃ : V → V → V) (g₄ : V → V → V → V) (i y : V) :=
  plusNorm (2 * (e' * f₃ i y)) (2 * g₄ i n 0)
noncomputable def minusVariance (n e' : V) (f₃ : V → V → V) (g₄ : V → V → V → V) (i y : V) :=
  minusNorm (2 * (e' * f₃ i y)) (2 * g₄ i n 0)

noncomputable def varianceRoot (n : V) (h₄ f₅ : V → V → V → V) (i : V) :=
  h₄ i n 0 - f₅ i n 0

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma varianceRoot_graph (h₁ : Graph₃ h₄) (h₂ : Graph₃ f₅)
    (n : V) : Graph₁ (varianceRoot n h₄ f₅) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h₁.bound
  have := h₁.graph
  have := h₂.bound
  have := h₂.graph
  unfold varianceRoot
  definability

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma variance_graphs (dp : Graph₂ f₃) (dh : Graph₃ g₄)
    (n e' : V) :
    Graph₂ (plusVariance n e' f₃ g₄) ∧
    Graph₂ (minusVariance n e' f₃ g₄) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.bound
  have := dp.graph
  have := dh.bound
  have := dh.graph
  unfold plusVariance minusVariance plusNorm minusNorm
  simp only [sq]
  constructor <;> definability

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma variance_cap (hx : x ≤ b) (hc : c ≤ b) :
    plusNorm (2 * x) (2 * c) ≤ 8 * b ^ 2 := by
  have e : 2 * x ≤ 2 * b := Arithmetic.mul_le_mul_left hx
  have g : 2 * c ≤ 2 * b := Arithmetic.mul_le_mul_left hc
  unfold plusNorm
  rw [sq, sq]
  exact (add_le_add (times_le e e) (times_le g g)).trans_eq (by grind only)

lemma variance_rows (hn : Exponential n N) (fam : TestSupply n N R D W)
    (dp : Graph₂ f₃) (cap : ∀ i < c', ∀ y < N, f₃ i y ≤ b)
    (tree : GridFamily f₃ c' n N b d e g₄)
    (short : Brief (8 * (e * d * b) ^ 2)) (space : 8 * (e * d * b) ^ 2 * c' ≤ R) :
    ∃ f₄ v', GridFamily (plusVariance n (e * d) f₃ g₄) c' n N (8 * (e * d * b) ^ 2) D W f₄ ∧
      GridFamily (minusVariance n (e * d) f₃ g₄) c' n N (8 * (e * d * b) ^ 2) D W v' := by
  obtain ⟨f₂, g₂⟩ := variance_graphs dp tree.1 n (e * d)
  have bd (i : V) (hi : i < c') (y : V) (hy : y < N) : plusVariance n (e * d) f₃ g₄ i y ≤ 8 *
      (e * d * b) ^ 2 :=
    variance_cap (Arithmetic.mul_le_mul_left (cap i hi y hy))
      ((tree.2 i hi).2.2 _ le_rfl _ hn.range_pos)
  obtain ⟨f₄, hu⟩ := fam.grid short space f₂ bd
  obtain ⟨v', hv⟩ := fam.grid short space g₂ (fun i hi y hy ↦
    (two_mul_le_add_sq _ _).trans (bd i hi y hy))
  exact ⟨f₄, v', hu, hv⟩

noncomputable def walkLoss (l b D W o : V) :=
  varianceLoss (2 * l) (8 * b ^ 2 * D) (stepFee l b D W o)

structure WalkRows (c' n N b d e D W : V) (f₃ : V → V → V)
    (g₄ h₄ f₅ : V → V → V → V) : Prop where
  means : GridFamily f₃ (c' + 1) n N b d e g₄
  plus : GridFamily (plusVariance n (e * d) f₃ g₄) (c' + 1) n N (8 * (e * d * b) ^ 2) D W h₄
  minus : GridFamily (minusVariance n (e * d) f₃ g₄) (c' + 1) n N (8 * (e * d * b) ^ 2) D W f₅

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma WalkRows.root_bound (h : WalkRows c' n N b d e D W f₃ g₄ h₄ f₅)
    (hn : Exponential n N) (hi : i ≤ c') :
    varianceRoot n h₄ f₅ i ≤ W * D * (8 * (e * d * b) ^ 2) :=
  (sub_le_self _ _).trans ((h.plus.2 i (lt_succ_iff_le.mpr hi)).2.2 _ le_rfl _ hn.range_pos)

lemma WalkRows.contract (h : WalkRows c' (2 * l) N b d e D W f₃ g₄ h₄ f₅)
    (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2 * l) N R D W) (short : Brief (e * d * b))
    (space : payBound (2 * l * (e * d * b)) * (2 * l + 1) ≤ R)
    (sh : ShiftFamily l N h₃) (hi : i < c')
    (step : LazyStep N h₃ (flipAt hn) (f₃ i) (f₃ (i + 1))) :
    512 * varianceRoot (2 * l) h₄ f₅ (i + 1) ≤
      510 * varianceRoot (2 * l) h₄ f₅ i + walkLoss l (e * d * b) D W (b * d) := by
  have t := lt_succ_iff_le.mpr hi.le
  have u := lt_succ_iff_le.mpr (succ_le_iff_lt.mpr hi)
  obtain ⟨f₂, g₁, c⟩ := h.means.2 i t
  obtain ⟨g₂, _, k⟩ := h.means.2 (i + 1) u
  have law := lazy_contraction hn hl fam f₂ g₁ short c g₂ (k _ le_rfl _ hn.range_pos)
    space sh (step.scale (e * d))
  exact variance_step hn (f₂ := plusVariance (2 * l) (e * d) f₃ g₄ (i + 1))
    (g₂ := minusVariance (2 * l) (e * d) f₃ g₄ (i + 1))
    (h := plusVariance (2 * l) (e * d) f₃ g₄ i)
    (k := minusVariance (2 * l) (e * d) f₃ g₄ i) law
    (h.plus.2 _ u).1 (h.minus.2 _ u).1 (h.plus.2 _ t).1 (h.minus.2 _ t).1

lemma WalkRows.decay (h : WalkRows c' (2 * l) N b d e D W f₃ g₄ h₄ f₅)
    (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2 * l) N R D W) (short : Brief (e * d * b))
    (space : payBound (2 * l * (e * d * b)) * (2 * l + 1) ≤ R)
    (sh : ShiftFamily l N h₃) (step : ∀ i < c', LazyStep N h₃ (flipAt hn) (f₃ i) (f₃ (i + 1)))
    (fit : 256 * d' ≤ c') (power : Exponential d' K) :
    K * varianceRoot (2 * l) h₄ f₅ (256 * d') ≤ W * D * (8 * (e * d * b) ^ 2) + K *
        walkLoss l (e * d * b) D W (b * d) :=
  (dyadic_decay (varianceRoot_graph h.plus.1 h.minus.1 _)
    (fun i hi ↦ h.contract hn hl fam short space sh hi (step i hi)) fit power).trans
    (add_le_add_left (h.root_bound hn (Arithmetic.zero_le _)) _)

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma standard_brief (m : ℕ) : Brief (m : V) := by
  apply brief_of_bound (d := 1) (X := ((2 ^ m : ℕ) : V))
  rw [pow_one, (standard_power (V := V) m).log_eq_of_exp]

noncomputable def walkPrecision (n K : V) := 49680 * n ^ 4 * K

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma walk_precision_short (hn : Exponential n N) (hk : Brief K) : Brief (walkPrecision n K) := by
  have t := (tree_height_short hn).mono (le_self_add : n ≤ n + 1)
  have c : Brief (49680 : V) := by simpa only [Nat.cast_ofNat] using standard_brief (V := V) 49680
  unfold walkPrecision
  rw [pow_four_eq_sq_sq, sq, sq]
  exact (c.mul ((t.mul t).mul (t.mul t))).mul hk

omit [Oracle V] in
lemma n_le_fourth (one : 1 ≤ n) : n ≤ n ^ 4 := by
  have e := le_mul_of_one_le_right (Arithmetic.zero_le n) one
  have g : n ≤ n ^ 2 := by rw [sq]; exact e
  rw [pow_four_eq_sq_sq, sq (n ^ 2)]
  exact g.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) (one.trans g))

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma walk_error_bound (hl : 2 ≤ l) (le : a * o ≤ b) (prec : a ≤ W) :
    a * walkLoss l b D W o ≤ 49680 * (2 * l) ^ 4 * b ^ 2 * (W * D) := by
  have t := step_error_bound (D := D) hl le prec
  have n4 := n_le_fourth (one_lt_two.le.trans (motion_size hl).1)
  have f₁ : 16352 * (2 * l * a) * (b ^ 2 * D) ≤ 16352 * ((2 * l) ^ 4 * W) * (b ^ 2 * D) :=
    Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left (times_le n4 prec))
  apply le_of_balance (add_le_add t f₁)
  unfold walkLoss varianceLoss
  grind only

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma walk_error_at_precision (hl : 2 ≤ l)
    (le : walkPrecision (2 * l) K * o ≤ b) (prec : walkPrecision (2 * l) K ≤ W) :
    K * walkLoss l b D W o ≤ W * D * b ^ 2 := by
  have pos : 0 < (49680 : V) :=
    pos_iff_one_le.mpr (le_self_add.trans_eq (show (1 : V) + 49679 = 49680 by grind))
  have posn := zero_lt_two.trans_le (motion_size hl).1
  apply (mul_le_mul_iff_right₀ (mul_pos pos (pow_pos posn 4))).mp
  apply le_of_balance (walk_error_bound (D := D) hl le prec)
  unfold walkPrecision
  grind only

def BothMeans (n N w o : V) (f g : V → V) : Prop :=
  MeanLessEq n N w o f g ∧ MeanLessEq n N w o g f

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma BothMeans.add (x : BothMeans n N w o f g) (y : BothMeans n N w a' f₂ g₂) :
    BothMeans n N w (o + a') (fun i ↦ f i + f₂ i) (fun i ↦ g i + g₂ i) :=
  ⟨x.1.add y.1, x.2.add y.2⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma BothMeans.change (x : BothMeans n N w o f g)
    (e : ∀ i < N, f₂ i + g i = g₂ i + f i) :
    BothMeans n N w o f₂ g₂ :=
  ⟨x.1.weaken (fun i hi ↦ (e i hi).le), x.2.weaken (fun i hi ↦ (e i hi).ge)⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma motion_mean (moves : ∀ i < 4, MoveCost n N w o b (h₃ i))
    (df : Graph₁ f) (cap : ∀ y < N, f y ≤ b) :
    BothMeans n N w (4 * o) (fun y ↦ 4 * f y) (fourMoved h₃ f) := by
  have x := quad_mean (g₁ := fun _ y ↦ f y) (h₁ := fun i y ↦ f (h₃ i y))
    (fun i hi ↦ (moves i hi f df cap).1)
  have z := quad_mean (h₁ := fun _ y ↦ f y) (g₁ := fun i y ↦ f (h₃ i y))
    (fun i hi ↦ (moves i hi f df cap).2)
  simp only [four_const] at x z
  exact ⟨x, z⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma step_mean (moves : ∀ i < 4, MoveCost n N w o b (h₃ i))
    (flips : ∀ i < 4, MoveCost n N w a' b (f₄ i))
    (df : Graph₁ f) (cap : ∀ y < N, f y ≤ b) (step : LazyStep N h₃ f₄ f g) :
    BothMeans n N w (4 * o + 4 * a') (fun y ↦ 16 * f y) (fun y ↦ 16 * g y) := by
  apply ((motion_mean moves df cap).add (motion_mean flips df cap)).change
  intro i hi
  rw [step i hi]
  grind only

lemma BothMeans.roots (d : BothMeans n N w a f g) (hn : Exponential n N)
    (u : MeanTree n N o (fun y ↦ w * f y) f₁) (v : MeanTree n N o (fun y ↦ w * g y) g₁) :
    ¬ Apart (a + n * (o + o)) (f₁ n 0) (g₁ n 0) :=
  fun bad ↦ bad.elim (d.1.bound hn u v).not_gt (d.2.bound hn v u).not_gt

omit [Oracle V] in
lemma motion_cancel
    (close : ¬ Apart (4 * fee n o (n * (n * (o + o))) + 4 * fee n o 0 + n * (16 * o + 16 * o))
        (16 * x) (16 * y)) :
    ¬ Apart (n * (n + 3) * o) x y := by
  let c := 4 * fee n o (n * (n * (o + o))) + 4 * fee n o 0 + n * (16 * o + 16 * o)
  have lt : c ≤ 16 * (n * (n + 3) * o) :=
    le_self_add.trans_eq (show c + 8 * n * n * o = 16 *
        (n * (n + 3) * o) by unfold c fee; grind only)
  have one : (1 : V) ≤ 16 := le_self_add.trans_eq (show (1 : V) + 15 = 16 by grind)
  have aux {a b : V} (h : 16 * a ≤ 16 * b + c) : a ≤ b + n * (n + 3) * o := by
    apply (mul_le_mul_iff_right₀ (pos_iff_one_le.mpr one)).mp
    rw [mul_add]
    exact h.trans (add_le_add_right lt _)
  have f₂ := aux (a := x) (b := y) (le_of_not_gt (fun e ↦ close (.inl e)))
  have g₂ := aux (a := y) (b := x) (le_of_not_gt (fun e ↦ close (.inr e)))
  exact fun bad ↦ bad.elim f₂.not_gt g₂.not_gt

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma MeanTree.left_scale (tree : MeanTree n N o (fun y ↦ w * f y) f₃) (a : V) :
    MeanTree n N (a * o) (fun y ↦ w * (a * f y)) (fun j y ↦ a * f₃ j y) := by
  have t := tree.scale a
  exact ⟨t.graph, fun y hy ↦ (t.leaf y hy).trans (mul_left_comm _ _ _), t.upper, t.lower⟩

lemma mean_drift (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (fam : TestSupply (2 * l) N R d e) (short : Brief b) (space : b * (2 * l + 1) ≤ R)
    (sh : ShiftFamily l N h₃)
    (dp : Graph₂ f₃) (cap : ∀ i < c' + 1, ∀ y < N, f₃ i y ≤ b)
    (step : ∀ i < c', LazyStep N h₃ (flipAt hn) (f₃ i) (f₃ (i + 1)))
    (tree : GridFamily f₃ (c' + 1) (2 * l) N b d e g₄) (hj : j ≤ c') :
    ¬ Apart (j * (2 * l * (2 * l + 3) * (b * d))) (g₄ 0 (2 * l) 0) (g₄ j (2 * l) 0) := by
  have k : 4 ≤ 2 * l := le_self_add.trans_eq (interior_partition hl)
  have room : b ≤ R := by rw [mul_add, mul_one] at space; exact le_add_self.trans space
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
  exact motion_cancel
    (law.roots hn ((tree.2 i t).1.left_scale 16) ((tree.2 (i + 1) u).1.left_scale 16))

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma var_short (h : Brief b) : Brief (8 * b ^ 2) := by
  have t : Brief (8 : V) := by simpa only [Nat.cast_ofNat] using standard_brief (V := V) 8
  rw [sq]
  exact t.mul (h.mul h)

lemma walk_counting (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (power : Exponential d' K) (hk : Brief K) (small : Brief b) (fit : 256 * d' ≤ c') :
    ∃ (h₃ : V → V → V) (d e D W : V), ShiftFamily l N h₃ ∧
      0 < d ∧ 0 < e ∧ 0 < D ∧ 0 < W ∧ Brief d ∧ Brief e ∧ Brief D ∧ Brief W ∧
      walkPrecision (2 * l) K ≤ e ∧ walkPrecision (2 * l) K ≤ W ∧
      ∀ f₃ : V → V → V, Graph₂ f₃ →
      (∀ i < c' + 1, ∀ y < N, f₃ i y ≤ b) →
      (∀ i < c', LazyStep N h₃ (flipAt hn) (f₃ i) (f₃ (i + 1))) →
      ∃ g₄ h₄ f₅, WalkRows c' (2 * l) N b d e D W f₃ g₄ h₄ f₅ ∧
        Graph₁ (varianceRoot (2 * l) h₄ f₅) ∧
        (∀ j ≤ c', ¬ Apart (j * (2 * l * (2 * l
            + 3) * (b * d))) (g₄ 0 (2 * l) 0) (g₄ j (2 * l) 0)) ∧
        K * varianceRoot (2 * l) h₄ f₅ (256 * d') ≤ 9 * (e * d * b) ^ 2 * (W * D) := by
  obtain ⟨h₃, sh⟩ := shift_family hn
  have prec := walk_precision_short hn hk
  obtain ⟨d, e, hd, he, ld, le, ae, base⟩ :=
    arbitrary_supply hn prec (b * (c' + 1) + b * (2 * l + 1))
  let B := e * d * b
  have sb : Brief B := (le.mul ld).mul small
  have be : walkPrecision (2 * l) K * (b * d) ≤ B :=
    (Arithmetic.mul_le_mul_right ae :
      walkPrecision (2 * l) K * (b * d) ≤ e * (b * d)).trans_eq (by unfold B; ac_rfl)
  let R := payBound (2 * l * B) * (2 * l + 1) + 8 * B ^ 2 * (c' + 1)
  obtain ⟨D, W, hD, hW, lD, lW, aw, fam⟩ := arbitrary_supply hn prec R
  use h₃, d, e, D, W, sh, hd, he, hD, hW, ld, le, lD, lW, ae, aw
  intro f₃ dp cap step
  obtain ⟨g₄, tree⟩ := base.grid small le_self_add dp cap
  obtain ⟨h₄, f₅, a₁, a₂⟩ := variance_rows hn fam dp cap tree (var_short sb) le_add_self
  have rows : WalkRows c' (2 * l) N b d e D W f₃ g₄ h₄ f₅ := ⟨tree, a₁, a₂⟩
  use g₄, h₄, f₅
  refine ⟨rows, varianceRoot_graph a₁.1 a₂.1 _,
    fun _ hj ↦ mean_drift hn hl base small le_add_self sh dp cap step tree hj, ?_⟩
  exact (rows.decay hn hl fam sb le_self_add sh step fit power).trans
    ((add_le_add_right (walk_error_at_precision hl be aw) _).trans_eq (by unfold B; grind only))

end

/-! ## Mixing -/

section

variable {n N j K y z a b c D W k o : V} {f₁ g₁ : V → V → V}
  {f g : V → V}

variable {w t u v : V} {h₁ f₂ h : V → V}

variable {l B : V} {g₂ h₂ f₃ : V → V → V}

variable {R : V}

variable {g₃ : V → V → V} {x m : V}

variable {i a' b' d e : V} {h₃ f₄ g₄ : V → V → V → V}

variable {h₄ f₅ g₅ : V → V → V → V} {δ : V}

omit [Oracle V] in
lemma root_pospart (x y : V) : x ≤ y + (x - y) := by
  rcases le_total x y with h | h
  · exact h.trans le_self_add
  · rw [add_comm, sub_add_self_of_le h]

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma square_mean_le (p₁ : MeanTree n N o (fun y ↦ w * f y) g₂)
    (p₂ : MeanTree n N o (fun y ↦ w * g y) h₂) :
    MeanLessEq n N w (fee n o (g₂ n 0 - h₂ n 0)) f g :=
  ⟨_, _, _, _, _, _, p₁, p₂, fun _ _ ↦ (add_comm _ _).le, root_pospart _ _, rfl⟩

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma linear_mean_le (tree : MeanTree n N k f g₂) (w : V) :
    MeanLessEq n N w (fee n (w * k) 0) f (fun _ ↦ g₂ n 0) :=
  ⟨_, 0, _, _, _, _, tree.scale w,
    (constant_tree n N (w * g₂ n 0)).increase (Arithmetic.zero_le (w * k)),
    fun _ _ ↦ (add_comm _ _).le, by simp, rfl⟩

omit [Oracle V] in
lemma product_square (x y u v : V) :
    8 * x * y + (minusNorm (2 * x) (2 * u) + minusNorm (2 * y) (2 * v) + 8 * v * u + 8 * u * v) ≤
    8 * u * v + (plusNorm (2 * x) (2 * u) + plusNorm (2 * y) (2 * v) + 8 * v * x + 8 * u * y) := by
  apply square_transfer (2 * x + 2 * v) (2 * y + 2 * u)
  unfold plusNorm minusNorm
  grind only

noncomputable def pairFee (n w k o B u v : V) :=
  fee n o u + fee n o v + 8 * B * fee n (w * k) 0 + 8 * B * fee n (w * k) 0

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma product_mean_le (t : MeanTree n N k f g₂) (g₁ : MeanTree n N k g h₂)
    (hp : g₂ n 0 ≤ B) (hq : h₂ n 0 ≤ B)
    (p₁ : MeanLessEq n N w (fee n o u)
      (fun y ↦ plusNorm (2 * f y) (2 * g₂ n 0)) (fun y ↦ minusNorm (2 * f y) (2 * g₂ n 0)))
    (p₂ : MeanLessEq n N w (fee n o v)
      (fun y ↦ plusNorm (2 * g y) (2 * h₂ n 0)) (fun y ↦ minusNorm (2 * g y) (2 * h₂ n 0))) :
    MeanLessEq n N w (pairFee n w k o B u v)
      (fun y ↦ 8 * f y * g y) (fun _ ↦ 8 * g₂ n 0 * h₂ n 0) := by
  have x := ((linear_mean_le t w).scale (8 * h₂ n 0)).inflate
    (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hq) :
      8 * h₂ n 0 * fee n (w * k) 0 ≤ 8 * B * fee n (w * k) 0)
  have y := ((linear_mean_le g₁ w).scale (8 * g₂ n 0)).inflate
    (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hp) :
      8 * g₂ n 0 * fee n (w * k) 0 ≤ 8 * B * fee n (w * k) 0)
  apply (((p₁.add p₂).add x).add y).weaken
  exact fun _ _ ↦ product_square _ _ _ _

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma mean_product_shift (hx : x ≤ u + δ) (hy : y ≤ v + δ) (hu : u ≤ B) (hb : y ≤ B) :
    8 * x * y ≤ 8 * u * v + 16 * B * δ := by
  have t := times_le (le_refl δ) hb
  have g₁ := times_le hu (le_refl δ)
  calc
    _ = 8 * (x * y) := by grind only
    _ ≤ 8 * ((u + δ) * y) := Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hx)
    _ = 8 * (u * y + δ * y) := by grind only
    _ ≤ 8 * (u * (v + δ) + δ * B) :=
      Arithmetic.mul_le_mul_left (add_le_add (Arithmetic.mul_le_mul_left hy) t)
    _ = 8 * (u * v + u * δ + δ * B) := by grind only
    _ ≤ 8 * (u * v + B * δ + δ * B) :=
      Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add_right g₁ _) _)
    _ = _ := by grind only

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma precision_room (one : 1 ≤ n) (K : V) :
    n * K ≤ n * (n + 3) * K ∧ n * (n + 3) * K ≤ walkPrecision n K := by
  have e : n + 3 ≤ 4 * n := by
    have x : 3 * 1 ≤ 3 * n := Arithmetic.mul_le_mul_left one
    exact (show n + 3 = n + 3 * 1 by grind only).le.trans
      ((add_le_add_right x n).trans_eq (by grind only))
  have h₁ : n ^ 2 ≤ n ^ 4 := by
    have h : 1 ≤ n ^ 2 := by
      rw [sq]
      exact one.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
    rw [pow_four_eq_sq_sq, sq (n ^ 2)]
    exact le_mul_of_one_le_right (Arithmetic.zero_le _) h
  have t : n * (n + 3) ≤ 49680 * n ^ 4 := by
    calc
      _ ≤ n * (4 * n) := Arithmetic.mul_le_mul_left e
      _ = 4 * n ^ 2 := by grind only
      _ ≤ _ := times_le (le_self_add.trans_eq (show (4 : V) + 49676 = 49680 by grind)) h₁
  exact ⟨Arithmetic.mul_le_mul_right
    (le_mul_of_one_le_right (Arithmetic.zero_le _) (one.trans le_self_add)),
    Arithmetic.mul_le_mul_right t⟩

noncomputable def productLoss (n j B k D W u v : V) :=
  pairFee n (W * D) k (8 * B ^ 2 * D) B u v + W * D * (16 * B * (j * (n * (n + 3) * k)))

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma product_rate (one : 1 ≤ n)
    (hu : K * u ≤ 9 * B ^ 2 * (W * D)) (hv : K * v ≤ 9 * B ^ 2 * (W * D))
    (h₁ : walkPrecision n K * k ≤ B) (f₂ : walkPrecision n K ≤ W) (j : V) :
    K * productLoss n j B k D W u v ≤ (82 + 16 * j) * B ^ 2 * (W * D) := by
  obtain ⟨a, t⟩ := precision_room one K
  have f : n * K * k ≤ B := (Arithmetic.mul_le_mul_right (a.trans t)).trans h₁
  have g : n * (n + 3) * K * k ≤ B := (Arithmetic.mul_le_mul_right t).trans h₁
  have m : 32 * B ^ 2 * D * (n * K) ≤ 32 * B ^ 2 * D * W :=
    Arithmetic.mul_le_mul_left (a.trans (t.trans f₂))
  have f₁ : 32 * B * (W * D) * (n * K * k) ≤ 32 * B * (W * D) * B := Arithmetic.mul_le_mul_left f
  have z : 16 * B * (W * D) * j * (n * (n + 3) * K * k) ≤ 16 * B * (W * D) * j * B :=
      Arithmetic.mul_le_mul_left g
  apply le_of_balance (add_le_add (add_le_add (add_le_add (add_le_add hu hv) m) f₁) z)
  unfold productLoss pairFee fee
  grind only

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma WalkRows.pair (h₁ : WalkRows a' n N b d e D W g₂ h₃ f₄ g₄)
    (f₂ : WalkRows a' n N b d e D W h₂ h₄ f₅ g₅) (hn : Exponential n N)
    (j : V) (hj : j ≤ a')
    (hp : ¬ Apart (j * (n * (n + 3) * (b * d))) (h₃ 0 n 0) (h₃ j n 0))
    (hq : ¬ Apart (j * (n * (n + 3) * (b * d))) (h₄ 0 n 0) (h₄ j n 0)) :
    MeanLessEq n N (W * D)
      (productLoss n j (e * d * b) (b * d) D W (varianceRoot n f₄ g₄ j) (varianceRoot n f₅ g₅ j))
      (fun y ↦ 8 * (e * d * g₂ j y) * (e * d * h₂ j y)) (fun _ ↦ 8 * h₃ 0 n 0 * h₄ 0 n 0) := by
  have t := lt_succ_iff_le.mpr hj
  obtain ⟨a, _, c⟩ := h₁.means.2 j t
  obtain ⟨z, _, w⟩ := f₂.means.2 j t
  have ep := square_mean_le (h₁.plus.2 j t).1 (h₁.minus.2 j t).1
  have eq := square_mean_le (f₂.plus.2 j t).1 (f₂.minus.2 j t).1
  have m := product_mean_le a z (c _ le_rfl _ hn.range_pos) (w _ le_rfl _ hn.range_pos) ep eq
  have drift := mean_product_shift
    (le_of_not_gt fun bad ↦ hp (.inr bad)) (le_of_not_gt fun bad ↦ hq (.inr bad))
    ((h₁.means.2 _ (lt_succ_iff_le.mpr (Arithmetic.zero_le a'))).2.2 _ le_rfl _ hn.range_pos)
    (w _ le_rfl _ hn.range_pos)
  apply m.allowance
  intro y _
  exact le_of_balance drift (by ac_rfl)

def WalkTest (N a' b : V) (f₃ g₃ g₂ : V → V → V) : Prop :=
  Graph₂ g₂ ∧ (∀ i < a' + 1, ∀ y < N, g₂ i y ≤ b) ∧
  ∀ i < a', LazyStep N f₃ g₃ (g₂ i) (g₂ (i + 1))

lemma mixed_product (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (power : Exponential b' K) (hk : Brief K) (small : Brief b) :
    let a' := 256 * b'
    ∃ (f₃ : V → V → V) (d e D W : V), ShiftFamily l N f₃ ∧
      0 < d ∧ 0 < e ∧ 0 < D ∧ 0 < W ∧ Brief d ∧ Brief e ∧ Brief D ∧ Brief W ∧
      walkPrecision (2 * l) K ≤ e ∧ walkPrecision (2 * l) K ≤ W ∧
      ∀ g₂ h₂, WalkTest N a' b f₃ (flipAt hn) g₂ → WalkTest N a' b f₃ (flipAt hn) h₂ →
      ∃ f₁ g₁ k,
        MeanTree (2 * l) N (b * d) (fun y ↦ e * d * g₂ 0 y) f₁ ∧
        MeanTree (2 * l) N (b * d) (fun y ↦ e * d * h₂ 0 y) g₁ ∧
        K * k ≤ (82 + 16 * a') * (e * d * b) ^ 2 * (W * D) ∧
        MeanLessEq (2 * l) N (W * D) k
          (fun y ↦ 8 * (e * d * g₂ a' y) * (e * d * h₂ a' y))
            (fun _ ↦ 8 * f₁ (2 * l) 0 * g₁ (2 * l) 0) := by
  obtain ⟨f₃, d, e, D, W, sh, hd, he, hD, hW, ld, le, lD, lW, ae, aw, go⟩ :=
    walk_counting hn hl power hk small le_rfl
  use f₃, d, e, D, W, sh, hd, he, hD, hW, ld, le, lD, lW, ae, aw
  intro g₂ h₂ h₁ f₂
  obtain ⟨h₃, f₄, g₄, f₁, _, a, x⟩ := go g₂ h₁.1 h₁.2.1 h₁.2.2
  obtain ⟨h₄, f₅, g₅, g₁, _, c, y⟩ := go h₂ f₂.1 f₂.2.1 f₂.2.2
  have be : walkPrecision (2 * l) K * (b * d) ≤ e * d * b :=
    (Arithmetic.mul_le_mul_right ae :
      walkPrecision (2 * l) K * (b * d) ≤ e * (b * d)).trans_eq (by ac_rfl)
  have rate := product_rate (one_lt_two.le.trans (motion_size hl).1) x y be aw (256 * b')
  have t := lt_succ_iff_le.mpr (Arithmetic.zero_le (256 * b'))
  exact ⟨h₃ 0, h₄ 0, _, (f₁.means.2 _ t).1, (g₁.means.2 _ t).1, rate,
    f₁.pair g₁ hn _ le_rfl (a _ le_rfl) (c _ le_rfl)⟩

end

section

variable {n N j K y z a b c k : V} {f₁ : V → V → V}
  {f g : V → V}

variable {w t u v : V} {g₁ h₁ h : V → V}

variable {l : V}

variable {R : V}

variable {x m : V}

variable {i r d e o : V}

variable {f₂ : V → V → V → V}

variable {P Q P₁ : V → V → Prop} {g₂ h₂ : V → V} {σ ρ : V}

structure UniformPair (b m : V) (g₂ h₂ : V → V) : Prop where
  left : Graph₁ g₂
  right : Graph₁ h₂
  expose : ∃ P₁ : V → V → Prop, 𝚺ᴿ₀.DefinableRel P₁ ∧
    (∀ i < b * b * m, ∃! j, j < b * b * m ∧ P₁ i j) ∧
    (∀ j < b * b * m, ∃! i, i < b * b * m ∧ P₁ i j) ∧
    ∀ i < b * b * m, ∀ j < b * b * m, P₁ i j →
      g₂ i = (j % (b * b)) % b ∧ h₂ i = (j % (b * b)) / b

lemma Brief.repeat_low (l : Brief b) (t : Brief m) (df : Graph₁ f) :
    total (b * m) (fun z ↦ f (z % b)) = m * total b f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.bound
  have := df.graph
  rw [l.unpack t (f := fun z ↦ f (z % b)) (q := fun _ i ↦ f i)
    (by definability) (by definability) (fun i hi j _ ↦ congrArg f (low_pack hi j))]
  exact (sum_constant _ _).total_eq

lemma UniformPair.product (u : UniformPair b m g₂ h₂) (lb : Brief b) (lm : Brief m)
    (df : Graph₁ f) (dg : Graph₁ g) :
    total (b * b * m) (fun i ↦ f (g₂ i) * g (h₂ i)) = m * (total b f * total b g) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨P₁, dZ, rows, cols, eq⟩ := u.expose
  have := u.left.bound
  have := u.left.graph
  have := u.right.bound
  have := u.right.graph
  have := df.bound
  have := df.graph
  have := dg.bound
  have := dg.graph
  have dd : Graph₁ (fun i ↦ f (g₂ i) * g (h₂ i)) := by definability
  have l := (lb.mul lb).mul lm
  rw [← lb.product lb df dg, ← (lb.mul lb).repeat_low lm (packed_product_column df dg b)]
  apply l.reindex l dZ dd rows cols
  intro i hi j hj e
  rw [(eq i hi j hj e).1, (eq i hi j hj e).2]

lemma UniformPair.hits (u : UniformPair b m g₂ h₂) (lb : Brief b) (lm : Brief m)
    (d₁ : 𝚺ᴿ₀.DefinableRel P) (d₂ : 𝚺ᴿ₀.DefinableRel Q) (y : V) :
    tally (b * b * m) (fun i ↦ P (g₂ i) y ∧ Q (h₂ i) y) =
      m * (tally b (fun i ↦ P i y) * tally b (fun i ↦ Q i y)) := by
  have e := u.product lb lm (matrix_row (matrix_flip (bit_matrix P)) y)
    (matrix_row (matrix_flip (bit_matrix Q)) y)
  refine Eq.trans ?_ e
  apply congrArg (total (b * b * m))
  funext i
  by_cases a : P (g₂ i) y <;> by_cases c : Q (h₂ i) y <;> simp [truthBit, a, c]

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma UniformPair.event (u : UniformPair b m g₂ h₂)
    (d₁ : 𝚺ᴿ₀.DefinableRel P) (d₂ : 𝚺ᴿ₀.DefinableRel Q) :
    𝚺ᴿ₀.DefinableRel (fun i y ↦ P (g₂ i) y ∧ Q (h₂ i) y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := u.left.bound
  have := u.left.graph
  have := u.right.bound
  have := u.right.graph
  definability

lemma FamilyTree.aggregate (l : Brief R) (dZ : 𝚺ᴿ₀.DefinableRel P₁)
    (trees : FamilyTree P₁ n N R σ ρ f₂) :
    MeanTree n N (R * σ) (fun y ↦ ρ * σ * tally R (fun i ↦ P₁ i y))
      (fun j y ↦ ρ * total R (fun i ↦ f₂ i j y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := trees.1.bound
  have := trees.1.graph
  have du : Graph₃ (fun t j y ↦ ρ * f₂ t j y) := by definability
  have e := l.mean_sum (v := fun t y ↦ ρ * σ * truthBit (P₁ t y)) du (e := fun _ ↦ σ)
    (by definability) (fun t ht ↦ (trees.2 t ht).1.mean_tree)
  rw [(sum_constant R σ).total_eq] at e
  have h : (fun j y ↦ total R (fun t ↦ ρ * f₂ t j y)) =
      (fun j y ↦ ρ * total R (fun t ↦ f₂ t j y)) := by
    funext j y
    exact l.times (family_column trees.1 j y) ρ
  have f : (fun y ↦ total R (fun t ↦ ρ * σ * truthBit (P₁ t y))) =
      (fun y ↦ ρ * σ * tally R (fun i ↦ P₁ i y)) := by
    funext y
    exact l.times (matrix_row (matrix_flip (bit_matrix P₁)) y) _
  exact h ▸ f ▸ e

omit [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma MeanLessEq.rescale (g₁ : MeanLessEq n N w k f g) (c : V) :
    MeanLessEq n N (c * w) (c * k) f g := by
  obtain ⟨_, u, _, _, _, _, t, f₁, l, h, rfl⟩ := g₁
  refine ⟨_, c * u, _, _, _, _, t.scale c, f₁.scale c, ?_, ?_, ?_⟩
  · intro y hy
    rw [mul_assoc c w, mul_assoc c w, ← mul_add, ← mul_add]
    exact Arithmetic.mul_le_mul_left (l y hy)
  · rw [← mul_add]
    exact Arithmetic.mul_le_mul_left h
  · grind only

lemma label_tree (lb : Brief b) (lm : Brief m) (pair : UniformPair b m g₂ h₂)
    (d₁ : 𝚺ᴿ₀.DefinableRel P) (d₂ : 𝚺ᴿ₀.DefinableRel Q)
    (trees : FamilyTree (fun i y ↦ P (g₂ i) y ∧ Q (h₂ i) y) n N (b * b * m) σ ρ f₂)
    (pf : ∀ y < N, f y = tally b (fun i ↦ P i y))
    (pg : ∀ y < N, g y = tally b (fun i ↦ Q i y)) (w o : V) :
    MeanTree n N (8 * w * o ^ 2 * (b * b * m * σ))
      (fun y ↦ ρ * σ * m * w * (8 * (o * f y) * (o * g y)))
      (fun j y ↦ 8 * w * o ^ 2 * (ρ * total (b * b * m) (fun i ↦ f₂ i j y))) := by
  have e := (FamilyTree.aggregate ((lb.mul lb).mul lm) (pair.event d₁ d₂) trees).scale
      (8 * w * o ^ 2)
  refine ⟨e.graph, ?_, e.upper, e.lower⟩
  intro y hy
  rw [e.leaf y hy, pair.hits lb lm d₁ d₂ y, pf y hy, pg y hy]
  grind only

omit [Oracle V] in
lemma label_budget (pw : 0 < w) (pr : 0 < ρ) (hr : n * K ≤ ρ)
    (rate : K * k ≤ (82 + 16 * r) * (o * b) ^ 2 * w)
    (raw : 8 * w * o ^ 2 * (ρ * z) ≤ ρ * σ * m * w * (8 * x * y) +
      (ρ * σ * m * k + n * (8 * w * o ^ 2 * (b * b * m * σ) + 0))) :
    K * (o * b) ^ 2 * z ≤ σ * (b * b * m) * (K * x * y + (12 + 2 * r) * (o * b) ^ 2) := by
  have pos : 0 < (8 : V) := pos_iff_one_le.mpr
    (le_self_add.trans_eq (show (1 : V) + 7 = 8 by grind))
  have a : K * b ^ 2 * (8 * w * o ^ 2 * (ρ * z)) ≤
      K * b ^ 2 * (ρ * σ * m * w * (8 * x * y) +
          (ρ * σ * m * k + n * (8 * w * o ^ 2 * (b * b * m * σ) + 0))) :=
    Arithmetic.mul_le_mul_left raw
  have d : ρ * σ * (b * b * m) * (K * k) ≤ ρ * σ * (b * b * m) *
      ((82 + 16 * r) * (o * b) ^ 2 * w) :=
    Arithmetic.mul_le_mul_left rate
  have t : 8 * w * (o * b) ^ 2 * (b * b * m) * σ * (n * K) ≤ 8 * w * (o * b) ^ 2 * (b * b * m) * σ *
      ρ :=
    Arithmetic.mul_le_mul_left hr
  have e := Arithmetic.zero_le (6 * w * ρ * σ * (b * b * m) * (o * b) ^ 2)
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos pos pw) pr)).mp
  apply le_of_balance (add_le_add (add_le_add (add_le_add a d) t) e)
  grind only

lemma label_mixing (hn : Exponential n N) (lb : Brief b) (lm : Brief m)
    (pair : UniformPair b m g₂ h₂) (d₁ : 𝚺ᴿ₀.DefinableRel P)
    (d₂ : 𝚺ᴿ₀.DefinableRel Q)
    (trees : FamilyTree (fun i y ↦ P (g₂ i) y ∧ Q (h₂ i) y) n N (b * b * m) σ ρ f₂)
    (pf : ∀ y < N, f y = tally b (fun i ↦ P i y))
    (pg : ∀ y < N, g y = tally b (fun i ↦ Q i y))
    (pw : 0 < w) (pr : 0 < ρ) (hr : n * K ≤ ρ)
    (rate : K * k ≤ (82 + 16 * r) * (o * b) ^ 2 * w)
    (mix : MeanLessEq n N w k (fun y ↦ 8 * (o * f y) * (o * g y)) (fun _ ↦ 8 * x * z)) :
    K * (o * b) ^ 2 * total (b * b * m) (fun i ↦ f₂ i n 0) ≤
      σ * (b * b * m) * (K * x * z + (12 + 2 * r) * (o * b) ^ 2) := by
  have tree := label_tree lb lm pair d₁ d₂ trees pf pg w o
  exact label_budget pw pr hr rate
    ((mix.rescale (ρ * σ * m)).bound hn tree (constant_tree _ _ _))

end

section IntersectionMixing

variable {N K y a b c D W x : V} {P₁ : V → Prop} {h f₁ : V → V → V}
  {f g : V → V}

variable {t u v : V} {g₁ h₁ : V → V}

variable {l : V} {f₂ g₂ h₂ : V → V → V}

variable {m : V}

variable {i z j d e : V}

variable {f₃ : V → V → V → V}

variable {Q₁ P₂ : V → V → Prop} {g₃ h₃ : V → V} {σ ρ : V}

variable {Q₂ : V → Prop}

lemma intersection_mixing (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (power : Exponential j K) (hk : Brief K) (lb : Brief b) (lm : Brief m) :
    let z := 256 * j
    ∃ (h₂ : V → V → V) (d e σ ρ : V), ShiftFamily l N h₂ ∧
      0 < d ∧ 0 < e ∧ 0 < σ ∧ 0 < ρ ∧ Brief d ∧ Brief e ∧ Brief σ ∧ Brief ρ ∧
      walkPrecision (2 * l) K ≤ e ∧ 2 * l * K ≤ ρ ∧
      ∀ g₃ h₃ f₂ g₂ (P₁ Q₂ : V → Prop) (Q₁ P₂ : V → V → Prop),
      UniformPair b m g₃ h₃ → WalkTest N z b h₂ (flipAt hn) f₂ → WalkTest N z b h₂ (flipAt hn) g₂ →
      (∀ y < N, f₂ 0 y = b * truthBit (P₁ y)) → (∀ y < N, g₂ 0 y = b * truthBit (Q₂ y)) →
      𝚺ᴿ₀.DefinableRel Q₁ → 𝚺ᴿ₀.DefinableRel P₂ →
      (∀ y < N, f₂ z y = tally b (fun i ↦ Q₁ i y)) →
      (∀ y < N, g₂ z y = tally b (fun i ↦ P₂ i y)) →
      ∃ h f₁ f₃,
        MeanTree (2 * l) N (b * d) (fun y ↦ e * d * b * truthBit (P₁ y)) h ∧
        MeanTree (2 * l) N (b * d) (fun y ↦ e * d * b * truthBit (Q₂ y)) f₁ ∧
        FamilyTree (fun i y ↦ Q₁ (g₃ i) y ∧ P₂ (h₃ i) y) (2 * l) N (b * b * m) σ ρ f₃ ∧
        K * (e * d * b) ^ 2 * total (b * b * m) (fun i ↦ f₃ i (2 * l) 0) ≤
          σ * (b * b * m) * (K * h (2 * l) 0 * f₁ (2 * l) 0 + (12 + 2 * z) * (e * d * b) ^ 2) := by
  obtain ⟨h₂, d, e, D, W, sh, hd, he, hD, hW, ld, le, _, _, ae, _, go⟩ :=
    mixed_product hn hl power hk lb
  have t := (tree_height_short hn).mono (le_self_add : 2 * l ≤ 2 * l + 1)
  obtain ⟨σ, ρ, hσ, hρ, lσ, lρ, hr, mk⟩ := arbitrary_supply hn (t.mul hk) (b * b * m)
  use h₂, d, e, σ, ρ, sh, hd, he, hσ, hρ, ld, le, lσ, lρ, ae, hr
  intro g₃ h₃ f₂ g₂ P₁ Q₂ Q₁ P₂ pair g₁ h₁ a c d₁ d₂ pf pg
  obtain ⟨h, f₁, x, u, v, rate, mix⟩ := go f₂ g₂ g₁ h₁
  obtain ⟨f₃, trees⟩ := mk _ (pair.event d₁ d₂)
  refine ⟨h, f₁, f₃, ⟨u.graph, ?_, u.upper, u.lower⟩, ⟨v.graph, ?_, v.upper, v.lower⟩, trees, ?_⟩
  · intro y hy
    rw [u.leaf y hy, a y hy, mul_assoc (e * d)]
  · intro y hy
    rw [v.leaf y hy, c y hy, mul_assoc (e * d)]
  · exact label_mixing hn lb lm pair d₁ d₂ trees pf pg (mul_pos hW hD) hρ hr rate mix

end IntersectionMixing

section CurveLabels

variable {p i j a b z u v c : V}

namespace WordField

variable (F : WordField p)

noncomputable def walkWord (c z : V) := F.curve 0 (c + 1) (z % p) (z / p)

lemma walk_word_defined : Graph₂ F.walkWord := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold walkWord curve
  definability

lemma walk_word_range (hc : c < p) (hi : i < c) (hz : z < p * p) : F.walkWord i z < p :=
  F.curve_lt F.pow.pos ((succ_le_iff_lt.mpr hi).trans_lt hc) (mod_lt _ F.pow.pos)
    (div_lt_of_lt_mul hz)

lemma word_permutation (hc : c < p) (hi : i < c) (hj : j < c) (ne : i ≠ j) :
    PermutationGraph (p * p) (fun z k ↦ F.walkWord i z = k % p ∧ F.walkWord j z = k / p) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := F.walk_word_defined.bound
  have := F.walk_word_defined.graph
  refine ⟨by definability, ?_, ?_⟩
  · intro z hz
    exact pair_outputs (R := fun a ↦ F.walkWord i z = a) (T := fun b ↦ F.walkWord j z = b)
      ⟨_, ⟨F.walk_word_range hc hi hz, rfl⟩, fun _ e ↦ e.2.symm⟩
      ⟨_, ⟨F.walk_word_range hc hj hz, rfl⟩, fun _ e ↦ e.2.symm⟩
  · intro k hk
    have ti := (succ_le_iff_lt.mpr hi).trans_lt hc
    have tj := (succ_le_iff_lt.mpr hj).trans_lt hc
    obtain ⟨a, ha, b, hb, h, g, r⟩ := F.curve_two_points F.pow.pos ti tj
      (pos_iff_one_le.mpr le_add_self).ne'
      (pos_iff_one_le.mpr le_add_self).ne' (fun e ↦ ne (add_right_cancel e))
      (mod_lt k F.pow.pos) (div_lt_of_lt_mul hk)
    exact pair_unique (R := fun a b ↦ F.curve 0 (i + 1) a b = k % p ∧ F.curve 0 (j + 1) a b = k / p)
      ⟨a, ha, b, hb, ⟨h, g⟩, fun u hu v hv e ↦ r u hu v hv e.1 e.2⟩

lemma uniform_walk_words (hc : c < p) (hi : i < c) (hj : j < c) (ne : i ≠ j) :
    UniformPair p 1 (F.walkWord i) (F.walkWord j) := by
  have g := F.word_permutation hc hi hj ne
  use matrix_row F.walk_word_defined i, matrix_row F.walk_word_defined j
  rw [_root_.mul_one]
  refine ⟨_, g.formula, g.forward, g.backward, ?_⟩
  intro z _ k hk e
  have h : k % (p * p) = k := by simpa using low_pack hk 0
  rwa [h]

end WordField

end CurveLabels

section ShortFields

variable {p w j b : V}

lemma short_field (pw : Pow2 w) (hp : Exponential w p) (short : Brief p) :
    Nonempty (WordField p) := by
  obtain ⟨X, d, _, top⟩ := short
  let Y := X + ((2 ^ fieldThreshold d : ℕ) : V)
  have large := (standard_power (V := V) (fieldThreshold d)).log_eq_of_exp.ge.trans
    (log_monotone (show ((2 ^ fieldThreshold d : ℕ) : V) ≤ Y from le_add_self))
  have l : (2 : V) + ((2 ^ fieldFloor d : ℕ) : V) ≤ log Y := by
    simpa only [fieldThreshold, Nat.cast_add, Nat.cast_ofNat] using large
  have h : (2 : V) ≤ log Y := le_trans le_self_add l
  obtain ⟨U, hu, low, cap⟩ := ceiling_spec (one_lt_two.trans_le h)
  have size := ((standard_power (fieldFloor d)).monotone_le_iff hu).mpr
    (le_trans le_add_self (l.trans low))
  have floor : (4 : V) + 11 * (2 * 11 + 4) + 2 * (d : V) ≤ ceilingLog (log Y) := by
    simpa only [fieldFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using size
  have left := le_trans le_self_add floor
  have four := le_trans le_self_add left
  have poly := (polynomial_lt_power hu 11 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  have dl : (d : V) ≤ ceilingLog (log Y) := le_two_mul_left.trans (le_add_self.trans floor)
  have lx : log X ≤ U := (log_monotone (show X ≤ Y from le_self_add)).trans low
  have bound := (hp.monotone_le_iff (power_scale hu d)).mpr
    (top.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) lx d))
  have width : w ≤ ceilingLog (log Y) ^ 2 := by
    rw [sq]
    exact bound.trans (Arithmetic.mul_le_mul_left dl)
  have pos : 0 < Y := zero_lt_two.trans_le (h.trans (log_le_self _))
  obtain ⟨_, _, hb, _⟩ := log_pos pos
  obtain ⟨A, ⟨_, hA⟩, _⟩ := power_initial_segment hb (certificate_size four poly pw width)
  exact binary_field pw hp hA

omit [Oracle V] [V↓[ℒₒᵣ(R)] ⊧* oracleBoundedInduction] in
lemma Brief.pow_nat (h : Brief p) (m : ℕ) : Brief (p ^ m) := by
  induction m with
  | zero => simpa using (standard_brief (V := V) 1)
  | succ m ih => rw [pow_succ]; exact ih.mul h

lemma walk_word_space (pw : Pow2 j) (hp : Exponential j p) (short : Brief p) :
    ∃ b, Exponential (4 * (256 * j)) b ∧ Brief b ∧ Nonempty (WordField b) := by
  have ex : Exponential (4 * (256 * j)) (p ^ 1024) := by
    have e : 4 * (256 * j) = j * ((1024 : ℕ) : V) := by rw [Nat.cast_ofNat]; grind only
    rw [e]
    exact power_scale hp 1024
  have h : Exponential (10 : V) 1024 := by
    simpa only [show (2 ^ 10 : ℕ) = 1024 by decide, Nat.cast_ofNat] using
        (standard_power (V := V) 10)
  have j2 := exponential_of_pow2 pw
  have w : Pow2 (4 * (256 * j)) := by
    rw [show 4 * (256 * j) = 1024 * j by grind only]
    exact (h.add_mul j2).range_pow2
  exact ⟨_, ex, short.pow_nat _, short_field w ex (short.pow_nat _)⟩

end ShortFields

end FFL.FirstOrder.Arithmetic.Relativized
