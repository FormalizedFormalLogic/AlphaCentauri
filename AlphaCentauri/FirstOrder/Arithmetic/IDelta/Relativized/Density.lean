import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Projections

/-!
# Density

Density steps and the interval conclusion for relativized counting.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

/-! ## Density -/

section ScaleTransfer

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

lemma scaled_loss (lo : n * K * E ≤ c * B) (hi : n * K * e ≤ c * D) :
    K*(n*(D*E+B*e)) ≤ 2*c*B*D := by
  apply le_of_balance (add_le_add
    (show D*(n*K*E) ≤ D*(c*B) from Arithmetic.mul_le_mul_left lo)
    (show B*(n*K*e) ≤ B*(c*D) from Arithmetic.mul_le_mul_left hi))
  grind only

theorem MeanTree.transfer (hn : Exponential n N)
    (left : MeanTree n N E f P) (right : MeanTree n N e g Q)
    (lo : n * K * E ≤ c * B) (hi : n * K * e ≤ c * D) (base : ∀ x < N, D * f x ≤ B * g x) :
    K*D*P n 0 ≤ K*B*Q n 0 + 2*c*B*D := by
  have t := (left.scale D).compare (right.scale B) hn
    (a := 0) (fun x hx => (base x hx).trans_eq (add_zero _).symm) le_rfl _ hn.range_pos
  rw [zero_add] at t
  have u : K*(D*P n 0) ≤ K*(B*Q n 0+n*(D*E+B*e)) := Arithmetic.mul_le_mul_left t
  rw [← mul_assoc,mul_add,← mul_assoc] at u
  exact u.trans (add_le_add_right (scaled_loss lo hi) _)

theorem MeanTree.to_estimate (hn : Exponential n N)
    (left : MeanTree n N E (fun x => B * truthBit (A x)) P)
    (right : Estimates C n N D W Q) (lo : n * K * E ≤ B) (hi : n * K ≤ W)
    (pos : 0 < W) (inc : ∀ x < N, A x → C x) :
    K*D*P n 0 ≤ B*(K*Q n 0 + 2*D) := by
  have u := left.transfer hn right.mean_tree (c := 1) (B := B) (D := W*D)
    (by rw [one_mul]; exact lo) (by rw [one_mul]; exact Arithmetic.mul_le_mul_right hi)
  have e := u (by
    intro x hx
    have bit : (truthBit (A x) : V) ≤ truthBit (C x) := by
      by_cases a : A x
      · simp [truthBit,a,inc x hx a]
      · simp [truthBit,a]
    rw [mul_left_comm]
    exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left bit))
  apply (mul_le_mul_iff_right₀ pos).mp
  exact le_of_balance e (by grind only)

theorem FamilyTree.transfer (hn : Exponential n N) (lc : Brief c)
    (left : FamilyTree X n N c D W G) (right : FamilyTree Y n N c σ ρ G')
    (dx : Relativized.level.DefinableRel X) (dy : Relativized.level.DefinableRel Y)
    (lo : n * K ≤ W) (hi : n * K ≤ ρ) (pw : 0 < W) (pr : 0 < ρ)
    (inc : ∀ i < c, ∀ x < N, X i x → Y i x) :
    K*σ*total c (fun i => G i n 0) ≤
      K*D*total c (fun i => G' i n 0) + 2*c*D*σ := by
  have u : n*K*(c*D) ≤ c*(W*D) := by
    rw [mul_left_comm]
    exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right lo)
  have v : n*K*(c*σ) ≤ c*(ρ*σ) := by
    rw [mul_left_comm]
    exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hi)
  have e := (left.aggregate lc dx).transfer hn (right.aggregate lc dy) u v (by
    intro x hx
    have h : tally c (fun i => X i x) ≤ tally c (fun i => Y i x) := by
      have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
      have : Relativized.level.DefinablePred (fun i => X i x) := by definability
      have : Relativized.level.DefinablePred (fun i => Y i x) := by definability
      apply (lc.tot (bit_defined (fun i => X i x))).mono (lc.tot (bit_defined (fun i => Y i x)))
      intro i h
      by_cases a : X i x
      · simp [truthBit,a,inc i h x hx a]
      · simp [truthBit,a]
    rw [mul_left_comm]
    exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left h))
  apply (mul_le_mul_iff_right₀ (mul_pos pw pr)).mp
  exact le_of_balance e (by grind only)

end ScaleTransfer

section CommonScale

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

lemma rate_product (pos : 0 < K) (ar : r ≤ D) (as' : s ≤ D)
    (hr : K * D * x ≤ B * (K * r + 2 * D)) (hs : K * D * y ≤ B * (K * s + 2 * D)) :
    K*D^2*x*y ≤ B^2*(K*r*s+8*D^2) := by
  have e : (K*r+2*D)*(K*s+2*D) ≤ K*(K*r*s+8*D^2) := by
    have u : K*r*(2*D) ≤ K*D*(2*D) := times_le (Arithmetic.mul_le_mul_left ar) le_rfl
    have v : K*s*(2*D) ≤ K*D*(2*D) := times_le (Arithmetic.mul_le_mul_left as') le_rfl
    have z : 4*D^2 ≤ K*(4*D^2) := le_mul_of_one_le_left (Arithmetic.zero_le _)
      (pos_iff_one_le.mp pos)
    exact le_of_balance (add_le_add (add_le_add u v) z) (by grind only)
  have m := times_le hr hs
  rw [mul_mul_mul_comm B,← sq] at m
  apply (mul_le_mul_iff_right₀ pos).mp
  exact le_of_balance (m.trans (Arithmetic.mul_le_mul_left e)) (by grind only)

lemma rate_change (pB : 0 < B) (pσ : 0 < σ)
    (prod : K * D ^ 2 * x * y ≤ B ^ 2 * (K * r * s + 8 * D ^ 2))
    (agg : K * σ * u ≤ K * D * v + 2 * c * D * σ)
    (mix : K * B ^ 2 * v ≤ σ * c * (K * x * y + H * B ^ 2)) :
    K*D*u ≤ c*(K*r*s+(H+10)*D^2) := by
  have e : σ*c*(K*D^2*x*y) ≤ σ*c*(B^2*(K*r*s+8*D^2)) :=
    Arithmetic.mul_le_mul_left prod
  have g : D^2*(K*B^2*v) ≤ D^2*(σ*c*(K*x*y+H*B^2)) := Arithmetic.mul_le_mul_left mix
  have h : D*B^2*(K*σ*u) ≤ D*B^2*(K*D*v+2*c*D*σ) := Arithmetic.mul_le_mul_left agg
  apply (mul_le_mul_iff_right₀ (mul_pos pσ (pow_pos pB 2))).mp
  exact le_of_balance (add_le_add (add_le_add h g) e) (by grind only)

theorem common_intersection (hn : Exponential n N) (lc : Brief c)
    (pB : 0 < B) (pσ : 0 < σ) (pw : 0 < W) (pr : 0 < ρ) (pk : 0 < K)
    (base : n * K * E ≤ B) (lo : n * K ≤ W) (hi : n * K ≤ ρ)
    (dx : Relativized.level.DefinableRel X) (dy : Relativized.level.DefinableRel Y)
    (inc : ∀ i < c, ∀ x < N, X i x → Y i x)
    (left : Estimates A n N D W P) (right : Estimates C n N D W Q)
    (images : FamilyTree X n N c D W G)
    {R S : V → V → V}
    (l₀ : MeanTree n N E (fun y => B * truthBit (A y)) R)
    (r₀ : MeanTree n N E (fun y => B * truthBit (C y)) S)
    (g₀ : FamilyTree Y n N c σ ρ G')
    (mix : K * B ^ 2 * total c (fun i => G' i n 0) ≤
      σ * c * (K * R n 0 * S n 0 + H * B ^ 2)) :
    K*D*total c (fun i => G i n 0) ≤ c*(K*P n 0*Q n 0+(H+10)*D^2) := by
  have a := l₀.to_estimate hn left base lo pw (fun _ _ => id)
  have b := r₀.to_estimate hn right base lo pw (fun _ _ => id)
  have u := rate_product pk (left.range _ le_rfl _ hn.range_pos)
    (right.range _ le_rfl _ hn.range_pos) a b
  exact rate_change pB pσ u (images.transfer hn lc g₀ dx dy lo hi pw pr inc) mix

end CommonScale

section SharedMixing

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {F : WordField b} {Z₀ : V → V → V → V}

def PairMix (n N K H q R : V) (Z : V → V → V → V) : Prop :=
  ∀ i < q, ∀ j < q, i ≠ j → ∀ D W, 0 < W → n*K ≤ W →
    ∀ A C : V → Prop, Relativized.level.DefinablePred A → Relativized.level.DefinablePred C →
    ∀ P Q G, Estimates A n N D W P → Estimates C n N D W Q →
    FamilyTree (fun a y => A (Z i a y) ∧ C (Z j a y)) n N R D W G →
      K*D*total R (fun a => G a n 0) ≤ R*(K*P n 0*Q n 0+H*D^2)

noncomputable def sectionWalk (F : WordField b) (Y : V → V → V → V) (L i a y : V) :=
  Y (F.walkWord i a) L y

theorem section_walk_defined (F : WordField b) (dY : Graph₃ Z₀) (L : V) :
    Graph₃ (sectionWalk F Z₀ L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dY.1
  have := dY.2
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  unfold sectionWalk
  definability

lemma precision_floor (hn : 1 ≤ n) (K : V) : n*K ≤ walkPrecision n K := by
  have hi : (1 : V) ≤ 49680 := le_self_add.trans_eq (show (1 : V)+49679 = 49680 by grind only)
  exact Arithmetic.mul_le_mul_right
    ((n_le_fourth hn).trans (le_mul_of_one_le_left (Arithmetic.zero_le _) hi))

lemma walk_predicate (dg : Graph₃ Z₀) (dA : Relativized.level.DefinablePred A) (L : V) :
    Relativized.level.DefinableRel (fun z y => A (Z₀ z L y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  definability

lemma pair_predicate (dg : Graph₃ Z₀) (dA : Relativized.level.DefinablePred A)
    (dC : Relativized.level.DefinablePred C) (i j : V) :
    Relativized.level.DefinableRel (fun a y => A (Z₀ i a y) ∧ C (Z₀ j a y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  definability

theorem shared_mixing (hn : Exponential (2 * l) N) (hl : 2 ≤ l)
    (power : Exponential J K) (hk : Brief K) (F : WordField b) (lb : Brief b)
    (hb : Exponential (4 * (256 * J)) b) (hq : q < b) :
    let L := 256*J
    ∃ T Y, ShiftFamily l N T ∧ WordPaths hn L T Y ∧
      PairMix (2*l) N K (12+2*L+10) q (b*b) (sectionWalk F Y L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have one : Brief (1 : V) := by simpa using (standard_brief (V := V) 1)
  obtain ⟨T,d,e,σ,ρ,sh,hd,he,hσ,hρ,_,_,_,_,ae,hr,go⟩ :=
    intersection_mixing hn hl power hk lb one
  obtain ⟨Y,paths⟩ := prescribed_walks hn sh hb
  refine ⟨T,Y,sh,paths,?_⟩
  intro i hi j hj ne D W pw lw A C dA dC P Q G left right pairs
  have pair := F.uniform_walk_words hq hi hj ne
  obtain ⟨r,s,g,rt,st,gt,mix⟩ := go _ _ _ _ A C
    (fun z y => A (Y z (256*J) y)) (fun z y => C (Y z (256*J) y)) pair
    (paths.test sh hb lb dA) (paths.test sh hb lb dC)
    (fun _ hy => paths.count_zero _ _ hy) (fun _ hy => paths.count_zero _ _ hy)
    (walk_predicate paths.graph dA _) (walk_predicate paths.graph dC _)
    (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [mul_one] at gt mix
  have low := (precision_floor ((one_lt_two.le.trans hl).trans (double_le l)) K).trans ae
  have base : 2*l*K*(b*d) ≤ e*d*b :=
    (show 2*l*K*(b*d) ≤ e*(b*d) from Arithmetic.mul_le_mul_right low).trans_eq (by ac_rfl)
  have hX := pair_predicate (section_walk_defined F paths.graph (256*J)) dA dC i j
  exact common_intersection hn (lb.mul lb) (mul_pos (mul_pos he hd) hb.range_pos) hσ pw hρ
    power.range_pos base lw hr hX hX (fun _ _ _ _ => id) left right pairs rt st gt mix

end SharedMixing

section ComplementTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

lemma apart_complement (eq : x + u = y + v) (h : ¬ Apart d x y) : ¬ Apart d u v := by
  have g : x ≤ y+d := le_of_not_gt fun bad => h (.inl bad)
  have f : y ≤ x+d := le_of_not_gt fun bad => h (.inr bad)
  have l : u ≤ v+d := le_of_balance f (by
    calc
      _ = x+u+d := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl)
  have r : v ≤ u+d := le_of_balance g (by
    calc
      _ = y+v+d := by ac_rfl
      _ = _ := by rw [← eq]; ac_rfl)
  exact fun bad => bad.elim l.not_gt r.not_gt

theorem Estimates.relabel (h : Estimates A n N D W P)
    (eq : ∀ y < N, A y ↔ C y) : Estimates C n N D W P :=
  ⟨h.bounded,h.formula,h.range,fun y hy => by rw [h.leaves _ hy,eq y hy],h.step⟩

theorem Estimates.complement (h : Estimates A n N D W P) :
    Estimates (fun y => ¬ A y) n N D W (fun j y => D-P j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  have g : Graph₂ (fun j y => D-P j y) := by definability
  refine ⟨g.1,g.2,fun _ _ _ _ => sub_le_self _ _,?_,?_⟩
  · intro y hy
    by_cases a : A y <;> simp [h.leaves _ hy,truthBit,a]
  intro j hj y hy a ha b hb u v
  have e (i : V) (hi : i ≤ n) (x : V) (hx : x < N) :
      W*P i x + W*(D-P i x) = W*D := by
    rw [← mul_add,add_comm,sub_add_self_of_le (h.range i hi x hx)]
  apply apart_complement _ (h.step j hj y hy a ha b hb u v)
  rw [← mul_add,e _ (succ_le_iff_lt.mpr hj) _ hy,two_mul,add_add_add_comm (W*P j a),
    e j hj.le a ha,e j hj.le b hb]

theorem full_tree (n N D W : V) : Estimates (fun _ => True) n N D W (fun _ _ => D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have g : Graph₂ (fun (_ _ : V) => D) := by definability
  refine ⟨g.1,g.2,fun _ _ _ _ => le_rfl,by simp [truthBit],?_⟩
  intro j _ y _ a _ b _ _ _
  rw [two_mul (W*D)]
  exact fun bad => bad.elim le_self_add.not_gt le_self_add.not_gt

theorem FamilyTree.complement (h : FamilyTree X n N c D W G)
    (eq : ∀ i < c, ∀ y < N, (¬X i y) ↔ Y i y) :
    FamilyTree Y n N c D W (fun i j y => D-G i j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.1.1
  have := h.1.2
  refine ⟨by definability,?_⟩
  intro i hi
  exact ⟨(h.2 i hi).1.complement.relabel (eq i hi),
    fun j hj y hy z hz e => congrArg (D-·) ((h.2 i hi).2 j hj y hy z hz e)⟩

end ComplementTree

section Marginal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

lemma complement_sum (lc : Brief c) (df : Graph₁ f)
    (bound : ∀ i < c, f i ≤ D) :
    total c f + total c (fun i => D-f i) = c*D := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have dg : Graph₁ (fun i => D-f i) := by definability
  apply ((lc.tot df).add (lc.tot dg)).unique
  apply (sum_constant c D).congr
  intro i hi
  exact ((add_comm _ _).trans (sub_add_self_of_le (bound i hi))).symm

lemma complement_rate (pD : 0 < D) (pr : r ≤ D) (tot : u + v = c * D)
    (mix : K * D * v ≤ c * (K * (D - r) * D + H * D ^ 2)) :
    K*c*r ≤ K*u+c*H*D := by
  apply (mul_le_mul_iff_right₀ pD).mp
  apply le_of_balance mix
  calc
    _ = c*K*D*(D-r+r) + c*H*D^2 := by grind only
    _ = K*D*(u+v) + c*H*D^2 := by rw [sub_add_self_of_le pr,tot]; grind only
    _ = _ := by grind only

theorem PairMix.marginal (mix : PairMix n N K H q c Z₀) (hn : Exponential n N)
    (lc : Brief c) (many : 2 ≤ q) (hi : i < q)
    (pD : 0 < D) (pw : 0 < W) (prec : n * K ≤ W)
    (dA : Relativized.level.DefinablePred A) (left : Estimates A n N D W P)
    (images : FamilyTree (fun a y => A (Z₀ i a y)) n N c D W G) :
    K*c*P n 0 ≤ K*total c (fun a => G a n 0) + c*H*D := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have other : ∃ j < q, i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1,one_lt_two.trans_le many,by rw [e]; exact zero_ne_one⟩
    · exact ⟨0,zero_lt_two.trans_le many,e⟩
  obtain ⟨j,hj,ne⟩ := other
  have notA : Relativized.level.DefinablePred (fun y => ¬A y) := by definability
  have all : Relativized.level.DefinablePred (fun _ : V => True) := by definability
  have comp := images.complement
    (Y := fun a y => (¬ A (Z₀ i a y)) ∧ (fun _ : V => True) (Z₀ j a y))
    (fun _ _ _ _ => ⟨fun e => ⟨e,trivial⟩,fun e => e.1⟩)
  have m := mix i hi j hj ne D W pw prec _ _ notA all _ _ _
    left.complement (full_tree n N D W) comp
  have eq := complement_sum lc (family_column images.1 n 0)
    (D := D) (fun a ha => (images.2 a ha).1.range n le_rfl 0 hn.range_pos)
  exact complement_rate pD (left.range n le_rfl 0 hn.range_pos) eq m

end Marginal

section UnionCorrection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

def DoubleHit (q : V) (A : V → Prop) (p : V) : Prop :=
  p%q ≠ p/q ∧ A (p%q) ∧ A (p/q)

lemma double_hit_defined (q : V) (dA : Relativized.level.DefinablePred A) :
    Relativized.level.DefinablePred (DoubleHit q A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold DoubleHit
  definability

theorem Brief.bonferroni (lq : Brief q) (dA : Relativized.level.DefinablePred A)
    (B : Prop) (into : ∀ i < q, A i → B) :
    tally q A ≤ truthBit B + tally (q*q) (DoubleHit q A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  by_cases hit : ∃ j < q, A j
  · obtain ⟨j,hj,h⟩ := hit
    have d := double_hit_defined q dA
    have df := bit_defined (DoubleHit q A)
    let f := fun j i => (truthBit (DoubleHit q A (i+q*j)) : V)
    have dP : Relativized.level.DefinableRel (fun j i => DoubleHit q A (i+q*j)) := by definability
    have dm : Graph₂ f := bit_matrix _
    have e := lq.unpack lq df dm (fun _ _ _ _ => rfl)
    have g : total q (f j) ≤ tally (q*q) (DoubleHit q A) := by
      unfold tally
      rw [e]
      exact (lq.tot (lq.family dm)).entry_le hj
    have t : tally q A ≤ 1 + total q (f j) := by
      apply (lq.choose_count A).mono ((count_singleton hj).add (lq.tot (matrix_row dm j)))
      intro i hi
      by_cases eq : i = j
      · subst i
        simp [truthBit,h]
      · by_cases a : A i
        · simp only [f,DoubleHit,low_pack hi,high_pack hi]
          simp [truthBit,eq,a,h]
        · simp [truthBit,a]
    rw [show (truthBit B : V) = 1 by simp [truthBit,into j hj h]]
    exact t.trans (add_le_add_right g _)
  · have miss : ∀ i < q, ¬ A i := fun i hi h => hit ⟨i,hi,h⟩
    have e : tally q A = 0 := (count_none miss).total_eq
    rw [e]
    exact Arithmetic.zero_le _

lemma root_precision (pw : 0 < W) (prec : n * K ≤ W)
    (h : W * x ≤ W * y + n * (c * D)) : K*x ≤ K*y+c*D := by
  have a : K*(W*x) ≤ K*(W*y+n*(c*D)) := Arithmetic.mul_le_mul_left h
  have g : n*K*(c*D) ≤ W*(c*D) := Arithmetic.mul_le_mul_right prec
  apply (mul_le_mul_iff_right₀ pw).mp
  exact le_of_balance (add_le_add a g) (by grind only)

theorem root_union (hn : Exponential n N) (lq : Brief q) (pw : 0 < W) (prec : n * K ≤ W)
    (dx : Relativized.level.DefinableRel X) (into : ∀ i < q, ∀ y < N, X i y → A y)
    (cover : Estimates A n N D W P) (hits : FamilyTree X n N q D W G)
    (pairs : FamilyTree (fun p y => DoubleHit q (fun i => X i y) p) n N (q * q) D W G') :
    K*total q (fun i => G i n 0) ≤
      K*(P n 0+total (q*q) (fun p => G' p n 0))+(q+(1+q*q))*D := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : Relativized.level.DefinableRel (fun p y => DoubleHit q (fun i => X i y) p) := by
    unfold DoubleHit
    definability
  have rhs := cover.mean_tree.add (pairs.aggregate (lq.mul lq) dp)
  have e := (hits.aggregate lq dx).compare rhs hn (a := 0) (by
    intro y hy
    have dA : Relativized.level.DefinablePred (fun i => X i y) := by definability
    have base := lq.bonferroni dA (A y) (fun i hi => into i hi y hy)
    rw [add_zero,← mul_add]
    exact Arithmetic.mul_le_mul_left base) le_rfl _ hn.range_pos
  rw [zero_add,← mul_add] at e
  apply root_precision pw prec
  rwa [show (q+(1+q*q))*D = q*D+(D+q*q*D) by grind only]

end UnionCorrection

section RectangleTrees

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

variable {R : V → V → V → Prop}

structure RectangleTrees (R : V → V → V → Prop) (n N q c D W : V)
    (G : V → V → V → V) : Prop where
  graph : Graph₃ G
  tree : ∀ i < q, ∀ a < c, Estimates (R i a) n N D W (G (a+c*i)) ∧ SuffixOnly n N (G (a+c*i))

theorem TestSupply.rectangle (fam : TestSupply n N (c * q) D W)
    (dr : Relativized.level.DefinableRel₃ R) : ∃ G, RectangleTrees R n N q c D W G := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun t y => R (t/c) (t%c) y) := by definability
  obtain ⟨G,g⟩ := fam _ d
  refine ⟨G,g.1,?_⟩
  intro i hi a ha
  have e := g.2 _ (pack_lt ha hi)
  simpa only [low_pack ha,high_pack ha] using e

noncomputable def tableRoot (G : V → V → V → V) (n c i a : V) := G (a+c*i) n 0

namespace RectangleTrees

variable (h : RectangleTrees R n N q c D W G)
include h

lemma row (hi : i < q) : FamilyTree (R i) n N c D W (fun a => G (a+c*i)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  exact ⟨by definability,h.tree i hi⟩

lemma column (ha : a < c) :
    FamilyTree (fun i => R i a) n N q D W (fun i => G (a+c*i)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  exact ⟨by definability,fun i hi => h.tree i hi a ha⟩

lemma roots : Graph₂ (tableRoot G n c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  unfold tableRoot
  definability

end RectangleTrees

def MovedEvent (X : V → V → Prop) (Z : V → V → V → V) (i a y : V) : Prop :=
  X i (Z i a y)

def Collide (X : V → V → Prop) (Z : V → V → V → V) (q p a y : V) : Prop :=
  DoubleHit q (fun i => MovedEvent X Z i a y) p

theorem moved_event_defined (dx : Relativized.level.DefinableRel X) (dz : Graph₃ Z₀) :
    Relativized.level.DefinableRel₃ (MovedEvent X Z₀) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dz.1
  have := dz.2
  unfold MovedEvent
  definability

theorem collide_defined (dx : Relativized.level.DefinableRel X) (dz : Graph₃ Z₀) (q : V) :
    Relativized.level.DefinableRel₃ (Collide X Z₀ q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dz.1
  have := dz.2
  unfold Collide DoubleHit MovedEvent
  definability

end RectangleTrees

section MovedBounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

lemma Brief.linear_bound (lc : Brief c) (df : Graph₁ f)
    (dg : Graph₁ g) (h : ∀ a < c, x * f a ≤ y * g a + t) :
    x*total c f ≤ y*total c g+c*t :=
  ((lc.tot df).scale x).mono (((lc.tot dg).scale y).add (sum_constant _ _)) h

lemma Brief.scale_bound (lc : Brief c) (df : Graph₁ f)
    (h : ∀ a < c, x * f a ≤ t) :
    x*total c f ≤ c*t := ((lc.tot df).scale x).bound h

def ImageBound (X : V → V → Prop) (Z : V → V → V → V) (n N D W q c t : V) : Prop :=
  ∀ a < c, ∃ (A : V → Prop) (P : V → V → V), Estimates A n N D W P ∧ P n 0 ≤ t ∧
    ∀ i < q, ∀ y < N, MovedEvent X Z i a y → A y

theorem ImageBound.moved (bound : ImageBound X Z₀ n N D W q c t) (hn : Exponential n N)
    (pw : 0 < W) (prec : n * K ≤ W) (hits : RectangleTrees (MovedEvent X Z₀) n N q c D W G)
    (hi : i < q) (ha : a < c) :
    K*tableRoot G n c i a ≤ K*t+2*D := by
  obtain ⟨_,_,tree,lt,inc⟩ := bound a ha
  have e := (hits.tree i hi a ha).1.monotone tree hn (inc i hi) le_rfl hn.range_pos
  rw [← two_mul] at e
  exact (root_precision pw prec e).trans (add_le_add_left (Arithmetic.mul_le_mul_left lt) _)

theorem ImageBound.section_bound (bound : ImageBound X Z₀ n N D W q c t)
    (mix : PairMix n N K H q c Z₀) (hn : Exponential n N) (lc : Brief c)
    (pc : 0 < c) (many : 2 ≤ q) (pD : 0 < D) (pw : 0 < W) (prec : n * K ≤ W)
    (dx : Relativized.level.DefinableRel X) (rows : FamilyTree X n N q D W G')
    (hits : RectangleTrees (MovedEvent X Z₀) n N q c D W G) (hi : i < q) :
    K*G' i n 0 ≤ K*t+(H+2)*D := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (X i) := by definability
  have r := mix.marginal hn lc many hi pD pw prec d (rows.2 i hi).1 (hits.row hi)
  have v := lc.scale_bound (matrix_row hits.roots i)
    (fun a ha => bound.moved hn pw prec hits hi ha)
  apply (mul_le_mul_iff_right₀ pc).mp
  have e := r.trans (add_le_add_left v _)
  exact le_of_balance e (by grind only)

lemma section_product (hx : x ≤ D) (hy : y ≤ D)
    (u : K * x ≤ K * t + (H + 2) * D) (v : K * y ≤ K * t + (H + 2) * D) :
    K*x*y ≤ K*t^2+2*(H+2)*D^2 := by
  rcases le_total t D with e|e
  · have u' : K*x*y ≤ (K*t+(H+2)*D)*y := Arithmetic.mul_le_mul_right u
    have v' : t*(K*y) ≤ t*(K*t+(H+2)*D) := Arithmetic.mul_le_mul_left v
    have a : (H+2)*D*y ≤ (H+2)*D*D := Arithmetic.mul_le_mul_left hy
    have b : (H+2)*D*t ≤ (H+2)*D*D := Arithmetic.mul_le_mul_left e
    exact le_of_balance (add_le_add (add_le_add u' v') (add_le_add a b)) (by grind only)
  · rw [mul_assoc,sq]
    exact (Arithmetic.mul_le_mul_left (times_le (hx.trans e) (hy.trans e))).trans le_self_add

end MovedBounds

section CollisionBound

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

lemma empty_tree (n N D W : V) :
    Estimates (fun _ => False) n N D W (fun _ _ => 0) := by
  have e := (full_tree n N D W).complement
  simpa only [not_true,Arithmetic.sub_self] using e

lemma Estimates.miss (tree : Estimates A n N D W P)
    (hn : Exponential n N) (pw : 0 < W) (prec : n * K ≤ W) (miss : ∀ y < N, ¬A y) :
    K*P n 0 ≤ 2*D := by
  have e := tree.monotone (empty_tree n N D W) hn miss le_rfl hn.range_pos
  rw [← two_mul] at e
  simpa only [mul_zero,zero_add] using root_precision pw prec e

theorem PairMix.collision (mix : PairMix n N K H q c Z₀)
    (hn : Exponential n N) (lc : Brief c) (many : 2 ≤ q) (pw : 0 < W) (prec : n * K ≤ W)
    (dx : Relativized.level.DefinableRel X) (rows : FamilyTree X n N q D W G)
    (small : ∀ i < q, K * G i n 0 ≤ K * t + (H + 2) * D)
    (pairs : RectangleTrees (Collide X Z₀ q) n N (q * q) c D W G') (hi : i < q * q) :
    K*D*total c (tableRoot G' n c i) ≤ c*(K*t^2+(3*H+6)*D^2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have lo := mod_lt i (zero_lt_two.trans_le many)
  have up := div_lt_of_lt_mul hi
  by_cases e : i%q = i/q
  · apply lc.scale_bound (matrix_row pairs.roots i)
    intro a ha
    have u := (pairs.tree i hi a ha).1.miss hn pw prec (by
      intro y _ h
      exact h.1 e)
    have v : D*(K*G' (a+c*i) n 0) ≤ D*(2*D) := Arithmetic.mul_le_mul_left u
    change K*D*G' (a+c*i) n 0 ≤ _
    rw [mul_comm K D,mul_assoc]
    exact v.trans (le_self_add.trans_eq
      (show D*(2*D)+(K*t^2+(3*H+4)*D^2) = K*t^2+(3*H+6)*D^2 by grind only))
  have grp : FamilyTree (fun a y => X (i%q) (Z₀ (i%q) a y) ∧ X (i/q) (Z₀ (i/q) a y))
      n N c D W (fun a => G' (a+c*i)) := by
    refine ⟨(pairs.row hi).1,?_⟩
    intro a ha
    obtain ⟨g,h⟩ := pairs.tree i hi a ha
    exact ⟨g.relabel (fun _ _ => ⟨fun v => v.2,fun v => ⟨e,v⟩⟩),h⟩
  have dl : Relativized.level.DefinablePred (X (i%q)) := by definability
  have dr : Relativized.level.DefinablePred (X (i/q)) := by definability
  have left := (rows.2 _ lo).1
  have right := (rows.2 _ up).1
  have raw := mix _ lo _ up e D W pw prec _ _ dl dr _ _ _ left right grp
  have bound := section_product (left.range _ le_rfl _ hn.range_pos)
    (right.range _ le_rfl _ hn.range_pos) (small _ lo) (small _ up)
  refine raw.trans (Arithmetic.mul_le_mul_left ?_)
  exact (add_le_add_left bound _).trans (le_self_add.trans_eq
    (show K*t^2+2*(H+2)*D^2+H*D^2+2*D^2 = K*t^2+(3*H+6)*D^2 by grind only))

end CollisionBound

section LabelUnion

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

variable {G₀ : V → V → V → V}

theorem PairMix.all_marginals (mix : PairMix n N K H q c Z₀)
    (hn : Exponential n N) (lq : Brief q) (lc : Brief c) (many : 2 ≤ q)
    (pD : 0 < D) (pw : 0 < W) (prec : n * K ≤ W) (dx : Relativized.level.DefinableRel X)
    (rows : FamilyTree X n N q D W G) (hits : RectangleTrees (MovedEvent X Z₀) n N q c D W G₀) :
    K*c*total q (fun i => G i n 0) ≤
      K*total c (fun a => total q (fun i => tableRoot G₀ n c i a)) + q*(c*H*D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  rw [← lq.swap lc hits.roots]
  apply lq.linear_bound (family_column rows.1 n 0) (lc.family hits.roots)
  intro i hi
  have d : Relativized.level.DefinablePred (X i) := by definability
  exact mix.marginal hn lc many hi pD pw prec d (rows.2 i hi).1 (hits.row hi)

theorem ImageBound.all_unions (bound : ImageBound X Z₀ n N D W q c t) (hn : Exponential n N)
    (lq : Brief q) (lc : Brief c) (pw : 0 < W) (prec : n * K ≤ W)
    (dx : Relativized.level.DefinableRel X) (dz : Graph₃ Z₀)
    (hits : RectangleTrees (MovedEvent X Z₀) n N q c D W G₀)
    (pairs : RectangleTrees (Collide X Z₀ q) n N (q * q) c D W G') :
    K*total c (fun a => total q (fun i => tableRoot G₀ n c i a)) ≤
      K*total (q*q) (fun p => total c (tableRoot G' n c p)) + c*(K*t+(q+(1+q*q))*D) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dz.1
  have := dz.2
  rw [(lq.mul lq).swap lc pairs.roots]
  apply lc.linear_bound (lq.family (matrix_flip hits.roots))
    ((lq.mul lq).family (matrix_flip pairs.roots))
  intro a ha
  obtain ⟨A,P,tree,lt,inc⟩ := bound a ha
  have d : Relativized.level.DefinableRel (fun i y => MovedEvent X Z₀ i a y) := by
    unfold MovedEvent
    definability
  have e := root_union hn lq pw prec d inc tree (hits.column ha) (pairs.column ha)
  rw [mul_add] at e
  unfold tableRoot
  exact e.trans ((add_le_add_left (add_le_add_left
    (show K*P n 0 ≤ K*t from Arithmetic.mul_le_mul_left lt) _) _).trans_eq (by ac_rfl))

noncomputable def unionLoss (q H : V) :=
  q*H+(q+(1+q*q))+q*q*(3*H+6)

lemma cancel_labels (pc : 0 < c)
    (single : K * c * r ≤ K * x + q * (c * H * D))
    (cover : K * x ≤ K * y + c * (K * t + (q + (1 + q * q)) * D))
    (pair : K * D * y ≤ q * q * (c * (K * t ^ 2 + (3 * H + 6) * D ^ 2))) :
    K*D*r ≤ K*D*t + K*(q*q)*t^2 + unionLoss q H*D^2 := by
  have e := single.trans (add_le_add_left cover _)
  apply (mul_le_mul_iff_right₀ pc).mp
  have u : D*(K*c*r) ≤ D*(K*y+c*(K*t+(q+(1+q*q))*D)+q*(c*H*D)) :=
    Arithmetic.mul_le_mul_left e
  unfold unionLoss
  exact le_of_balance (add_le_add u pair) (by grind only)

theorem ImageBound.sum_sections (bound : ImageBound X Z₀ n N D W q c t)
    (mix : PairMix n N K H q c Z₀) (hn : Exponential n N)
    (lq : Brief q) (lc : Brief c) (pc : 0 < c) (many : 2 ≤ q)
    (pD : 0 < D) (pw : 0 < W) (prec : n * K ≤ W)
    (dx : Relativized.level.DefinableRel X) (dz : Graph₃ Z₀)
    (rows : FamilyTree X n N q D W G)
    (fam : TestSupply n N (c * (q * q)) D W) :
    K*D*total q (fun i => G i n 0) ≤ K*D*t + K*(q*q)*t^2 + unionLoss q H*D^2 := by
  have le : q ≤ q*q := le_mul_of_one_le_left (Arithmetic.zero_le _) (one_lt_two.le.trans many)
  obtain ⟨_,hits⟩ := (fam.restrict (Arithmetic.mul_le_mul_left le)).rectangle
    (moved_event_defined dx dz)
  obtain ⟨_,pairs⟩ := fam.rectangle (collide_defined dx dz q)
  have small (i : V) (hi : i < q) :=
    bound.section_bound mix hn lc pc many pD pw prec dx rows hits hi
  apply cancel_labels pc (mix.all_marginals hn lq lc many pD pw prec dx rows hits)
    (bound.all_unions hn lq lc pw prec dx dz hits pairs)
  exact (lq.mul lq).scale_bound (lc.family pairs.roots)
    (fun _ hi => mix.collision hn lc many pw prec dx rows small pairs hi)

end LabelUnion

section HighTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

lemma high_force (hn : Exponential n N) (hk : Exponential k q)
    {b : Prop} (g : Force k j x y b) :
    Force (n+k) (n+j) (0+N*x) (0+N*y) b := by
  intro i hi
  rcases lt_or_ge i n with low|low
  · have ne : i ≠ n+j := (low.trans_le le_self_add).ne
    rw [low_digit hn hn.range_pos low,low_digit hn hn.range_pos low]
    simp [ne]
  have eq : n+(i-n) = i := (add_comm _ _).trans (sub_add_self_of_le low)
  have lt : i-n < k := (add_lt_add_iff_left n).mp (eq.trans_lt hi)
  have ife : i = n+j ↔ i-n = j := by
    constructor
    · intro h
      exact add_left_cancel (eq.trans h)
    · intro h
      rw [← h,eq]
  rw [high_digit hn hk hn.range_pos low hi,high_digit hn hk hn.range_pos low hi,g _ lt]
  simp only [ne_eq,ife]

noncomputable def highPart (N n : V) (P : V → V → V) (j y : V) :=
  P (n+j) (0+N*y)

theorem high_average (hn : Exponential n N) (hk : Exponential k q)
    (tree : Estimates A (n + k) (N * q) D W P) :
    AverageTree q D (asTree hk W (highPart N n P)) := by
  let f := asTree hk W (highPart N n P)
  have step (z : V) (hz : 0 < z) (lt : z < q) :
      ¬ Apart (2*D) (2*f z) (f (2*z)+f (2*z+1)) := by
    obtain ⟨j,hj,eq,a,b,u,v⟩ := node_children hk hz lt
    unfold f asTree highPart
    rw [eq,a,b,← add_assoc]
    exact tree.step (n+j) (add_lt_add_right hj _)
      _ (pack_lt hn.range_pos (padded_spec hk _).1)
      _ (pack_lt hn.range_pos (padded_spec hk _).1)
      _ (pack_lt hn.range_pos (padded_spec hk _).1)
      (high_force hn hk u) (high_force hn hk v)
  constructor
  · intro z hz lt
    simpa only [add_zero,zero_add,mul_zero] using
      (le_of_not_gt (fun b => step z hz lt (Or.inl b)) :
        2*f z ≤ f (2*z)+f (2*z+1)+2*D)
  · intro z hz lt
    simpa only [add_zero,zero_add,mul_zero] using
      (le_of_not_gt (fun b => step z hz lt (Or.inr b)) :
        f (2*z)+f (2*z+1) ≤ 2*f z+2*D)

theorem high_compare (hn : Exponential n N) (hk : Exponential k q) (lq : Brief q)
    (tree : Estimates A (n + k) (N * q) D W P) (hr : SuffixOnly (n + k) (N * q) P) :
    ¬ Apart (k*(q*D)) (q*(W*P (n+k) 0)) (W*total q (fun i => P n (0+N*i))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := tree.bounded
  have := tree.formula
  have d : Graph₁ (fun i => P n (0+N*i)) := by definability
  obtain ⟨R,run,e⟩ := lq.tot d
  have := run.bounded
  have := run.formula
  have dn := node_defined (R := R) q
  have dr : Graph₁ (asTree hk W (highPart N n P)) := by
    unfold asTree highPart
    definability
  have ex : AverageTree q 0 (node q R) := by
    constructor <;> intro z hz lz <;> simp [node_step hk.range_pow2 run hz lz]
  have comp := AverageTree.bound hk (tree_scale_def dr q) (tree_scale_def dn W)
    ((high_average hn hk tree).times q) (times_exact ex W) (fun i hi => by
      obtain ⟨a,b⟩ := node_leaf_word hk hi
      rw [asTree,highPart,a,b,add_zero,node_leaf hk.range_pow2 run hi]
      ac_rfl)
  have root : asTree hk W (highPart N n P) 1 = W*P (n+k) 0 := by
    rw [asTree,highPart,log_one,sub_zero,
      hr.root (pack_lt hn.range_pos (padded_spec hk 1).1) (mul_pos hn.range_pos hk.range_pos)]
  rwa [add_zero,root,node_root run,e] at comp

end HighTree

section ProjectionDensity

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

variable {G₀ : V → V → V → V}

noncomputable def densityLoss (q H : V) := unionLoss q H + q

lemma section_price (hn : Exponential n N) (hk : Exponential k q) (lq : Brief q)
    (tree : Estimates A (n + k) (N * q) D W P) (hr : SuffixOnly (n + k) (N * q) P)
    (pw : 0 < W) (prec : k * K ≤ W) :
    K*(q*P (n+k) 0) ≤ K*total q (fun i => P n (0+N*i)) + q*D := by
  have a := high_compare hn hk lq tree hr
  apply root_precision pw prec
  rw [mul_left_comm W q]
  exact le_of_not_gt (fun bad => a (.inl bad))

theorem one_block_density (hn : Exponential n N) (hk : Exponential k q)
    (lq : Brief q) (lc : Brief c) (pc : 0 < c) (many : 2 ≤ q)
    (mix : PairMix n N K H q c Z₀) (dz : Graph₃ Z₀)
    (pD : 0 < D) (pw : 0 < W) (prec : (n + k) * K ≤ W)
    (fam : TestSupply n N (c * (q * q)) D W)
    (dA : Relativized.level.DefinablePred A) (tree : Estimates A (n + k) (N * q) D W P)
    (hr : SuffixOnly (n + k) (N * q) P)
    (bound : ImageBound (fun i y => A (y + N * i)) Z₀ n N D W q c t) :
    K*D*(q*P (n+k) 0) ≤ K*D*t + K*(q*q)*t^2 + densityLoss q H*D^2 := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dX : Relativized.level.DefinableRel (fun i y => A (y+N*i)) := by definability
  have sec := slice_tree (A := fun i y => A (y+N*i)) hn hk
    (tree.relabel (fun y _ => by
      rw [add_comm,div_add_mod])) hr
  have u := bound.sum_sections mix hn lq lc pc many pD pw
    ((Arithmetic.mul_le_mul_right le_self_add).trans prec) dX dz sec fam
  have v := section_price hn hk lq tree hr pw ((Arithmetic.mul_le_mul_right le_add_self).trans prec)
  have low : D*(K*(q*P (n+k) 0)) ≤
      D*(K*total q (fun i => P n (0+N*i)) + q*D) := Arithmetic.mul_le_mul_left v
  unfold densityLoss
  exact le_of_balance (add_le_add u low) (by grind only)

variable {F : WordField b} {Y₀ : V → V → V → V} {hm : Exponential (2 * l) N}

def ProjectBound (F : WordField b) (Y : V → V → V → V) (s l N q D W t : V)
    (A : V → Prop) : Prop :=
  ∀ a < b*b, ∃ (C : V → Prop) (P : V → V → V),
    Estimates C (2*l) N D W P ∧ P (2*l) 0 ≤ t ∧
      ∀ x < N*q, ∀ y, A x → OneBlock F Y N s a x y → C y

theorem ProjectBound.sections {T : V → V → V} (paths : WordPaths hm s T Y₀)
    (bound : ProjectBound F Y₀ s l N q D W t A) :
    ImageBound (fun i y => A (y+N*i)) (sectionWalk F Y₀ s) (2*l) N D W q (b*b) t := by
  intro a ha
  obtain ⟨C,P,tree,lt,inc⟩ := bound a ha
  refine ⟨C,P,tree,lt,?_⟩
  intro i hi y hy g
  have range : sectionWalk F Y₀ s i a y < N := paths.range _ _ _
  apply inc _ (pack_lt range hi) y g
  unfold OneBlock
  rw [high_pack range,low_pack range]
  exact ⟨hy,rfl⟩

end ProjectionDensity

section DensityBudget

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

variable {Z₀ : V → V → V → V}

variable {G₀ : V → V → V → V}

structure DensityBudget (K H q M Z : V) : Prop where
  pk : 0 < K
  pm : 0 < M
  pz : 0 < Z
  quadratic : 8*Z*(q*q) ≤ M^2
  linear : 2*Z*densityLoss q H ≤ K

theorem DensityBudget.quadratic_fee (h : DensityBudget K H q M Z) (ht : M * t ≤ 2 * D) :
    2*Z*(K*(q*q)*t^2) ≤ K*D^2 := by
  have top := times_le ht ht
  have low : 8*Z*(q*q)*(t*t) ≤ M^2*(t*t) := Arithmetic.mul_le_mul_right h.quadratic
  have mid : M^2*(t*t) = M*t*(M*t) := by grind only
  have e : K*(8*Z*(q*q)*(t*t)) ≤ K*(2*D*(2*D)) :=
    Arithmetic.mul_le_mul_left ((low.trans_eq mid).trans top)
  have pos : (0 : V) < 4 := zero_lt_two.trans_le
    (le_self_add.trans_eq (show (2 : V)+2 = 4 by grind only))
  apply (mul_le_mul_iff_right₀ pos).mp
  exact le_of_balance e (by grind only)

theorem DensityBudget.simplify (h : DensityBudget K H q M Z) (pd : 0 < D) (de : D = Z * E)
    (ht : M * t ≤ 2 * D)
    (raw : K * D * x ≤ K * D * t + K * (q * q) * t ^ 2 + densityLoss q H * D ^ 2) :
    x ≤ t+E := by
  have a := h.quadratic_fee ht
  have b : 2*Z*densityLoss q H*D^2 ≤ K*D^2 := Arithmetic.mul_le_mul_right h.linear
  have bound : K*(q*q)*t^2 + densityLoss q H*D^2 ≤ K*D*E := by
    apply (mul_le_mul_iff_right₀ (mul_pos zero_lt_two h.pz)).mp
    apply le_of_balance (add_le_add a b)
    rw [de]
    grind only
  apply (mul_le_mul_iff_right₀ (mul_pos h.pk pd)).mp
  rw [mul_add]
  rw [add_assoc] at raw
  exact raw.trans (add_le_add_right bound _)

theorem density_inequality (hn : Exponential n N) (hk : Exponential k q)
    (lq : Brief q) (lc : Brief c) (pc : 0 < c) (many : 2 ≤ q)
    (mix : PairMix n N K H q c Z₀) (dz : Graph₃ Z₀)
    (pD : 0 < D) (pw : 0 < W) (prec : (n + k) * K ≤ W)
    (fam : TestSupply n N (c * (q * q)) D W)
    (dA : Relativized.level.DefinablePred A) (tree : Estimates A (n + k) (N * q) D W P)
    (hr : SuffixOnly (n + k) (N * q) P)
    (bound : ImageBound (fun i y => A (y + N * i)) Z₀ n N D W q c t)
    (budget : DensityBudget K H q M Z) (de : D = Z * E) (ht : M * t ≤ 2 * D) :
    q*P (n+k) 0 ≤ t+E :=
  budget.simplify pD de ht
    (one_block_density hn hk lq lc pc many mix dz pD pw prec fam dA tree hr bound)

end DensityBudget

section CommonTrees

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N l k J K L b B c d D e E W σ ρ a i j x y r s t u v m q Z H M U V₀ : V}
variable {f g : V → V} {P Q : V → V → V} {G G' : V → V → V → V}
variable {A C : V → Prop} {X Y : V → V → Prop}

theorem Estimates.low_cube (hn : Exponential n N) (hk : Exponential k K) (fit : k ≤ n)
    (tree : Estimates A n N D W P) : Estimates A k K D W P := by
  have size := hk.monotone_le hn fit
  refine ⟨tree.bounded,tree.formula,fun _ hj _ hi =>
    tree.range _ (hj.trans fit) _ (hi.trans_le size),
    fun _ hi => tree.leaves _ (hi.trans_le size),?_⟩
  intro j hj y hy x hx z hz u v
  have lift {a : V} {p : Prop} (ha : a < K) (f : Force k j y a p) : Force n j y a p := by
    intro i _
    rcases lt_or_ge i k with hi|hi
    · exact f i hi
    · rw [digit_above hk ha hi,digit_above hk hy hi]
      simp [(hj.trans_le hi).ne']
  exact tree.step j (hj.trans_le fit) _ (hy.trans_le size) _ (hx.trans_le size)
    _ (hz.trans_le size) (lift hx u) (lift hz v)

theorem SuffixOnly.low_cube (hn : Exponential n N) (hk : Exponential k K) (fit : k ≤ n)
    (h : SuffixOnly n N P) : SuffixOnly k K P := by
  have size := hk.monotone_le hn fit
  intro j hj y hy z hz e
  apply h j (hj.trans fit) y (hy.trans_le size) z (hz.trans_le size)
  intro i _ lt
  rcases lt_or_ge i k with hi|hi
  · exact e i hi lt
  · rw [digit_above hk hy hi,digit_above hk hz hi]

theorem TestSupply.low_cube (hn : Exponential n N) (hk : Exponential k K) (fit : k ≤ n)
    (fam : TestSupply n N c D W) : TestSupply k K c D W := by
  intro X dx
  obtain ⟨G,d,u⟩ := fam X dx
  exact ⟨G,d,fun i hi =>
    ⟨(u i hi).1.low_cube hn hk fit,(u i hi).2.low_cube hn hk fit⟩⟩

lemma apart_scale (a : V) (h : ¬ Apart d x y) : ¬ Apart (a*d) (a*x) (a*y) := by
  have lo : x ≤ y+d := le_of_not_gt (fun bad => h (.inl bad))
  have up : y ≤ x+d := le_of_not_gt (fun bad => h (.inr bad))
  unfold Apart
  rw [← mul_add,← mul_add]
  exact fun bad => bad.elim (Arithmetic.mul_le_mul_left lo).not_gt
    (Arithmetic.mul_le_mul_left up).not_gt

theorem Estimates.enlarge (h : Estimates A n N D W P) (a : V) :
    Estimates A n N (a*D) W (fun j y => a*P j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.bounded
  have := h.formula
  have d : Graph₂ (fun j y => a*P j y) := by definability
  refine ⟨d.1,d.2,fun _ hj _ hy => Arithmetic.mul_le_mul_left (h.range _ hj _ hy),
    fun y hy => by rw [h.leaves y hy,mul_assoc],?_⟩
  intro j hj y hy x hx z hz u v
  have e := apart_scale a (h.step j hj y hy x hx z hz u v)
  rw [mul_left_comm a 2,mul_left_comm a 2,mul_left_comm a W,mul_add a,
    mul_left_comm a W,mul_left_comm a W] at e
  exact e

theorem TestSupply.enlarge (h : TestSupply n N c D W) (a : V) : TestSupply n N c (a*D) W := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro X dx
  obtain ⟨G,d,u⟩ := h X dx
  have := d.1
  have := d.2
  refine ⟨fun i j y => a*G i j y,by definability,?_⟩
  exact fun i hi => ⟨(u i hi).1.enlarge a,fun _ hj _ hy _ hz e =>
    congrArg (a*·) ((u i hi).2 _ hj _ hy _ hz e)⟩

end CommonTrees

section ProjectedImage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

noncomputable def cubeBits (l u t : V) := 2*(l-u*t)

def Projected (F : WordField b) (W : V → V → V → V) (N u s D t α : V) (A : V → Prop) (y : V) :
    Prop := ∃ x < N, A x ∧ Projection F W N u s D t α x y

def UpperImage (F : WordField b) (W : V → V → V → V) (N l u s D E ω t α : V)
    (A : V → Prop) (a : V) : Prop :=
  ∃ P, Estimates (Projected F W N u s D t α A) (cubeBits l u t) (stageSize N u t) E ω P ∧
    P (cubeBits l u t) 0 ≤ a

theorem CubeStages.bits (st : CubeStages N l u J) (ht : t < J) :
    cubeBits l u t = cubeBits l u (t+1) + 2*u := by
  have e : l-u*(t+1)+u = l-u*t := by
    apply add_right_cancel (b := u*t)
    rw [sub_add_self_of_le (st.cut ht.le),add_assoc,add_comm u]
    simpa only [mul_add,mul_one] using sub_add_self_of_le (st.cut (succ_le_iff_lt.mpr ht))
  rw [cubeBits,cubeBits,← mul_add,e]

namespace Projector

variable (R : Projector F N l u J s D T W)
include R

theorem projected_defined (t α : V) (dA : Relativized.level.DefinablePred A) :
    Relativized.level.DefinablePred (Projected F W N u s D t α A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := projection_defined F N u s D R.trace.graph
  unfold Projected
  definability

theorem project_bound (ht : t < J) (hq : Exponential (2 * u) q)
    (sh : ShiftFamily (l - u * (t + 1)) (stageSize N u (t + 1)) U)
    (paths : WordPaths (R.stages.size (succ_le_iff_lt.mpr ht)) s U Y)
    (bound : ∀ β < D * D, UpperImage F W N l u s D E ω (t + 1) β A a) (α : V) :
    ProjectBound F Y s (l-u*(t+1)) (stageSize N u (t+1)) q E ω a
      (Projected F W N u s D t α A) := by
  intro label hlabel
  obtain ⟨β,hβ,eq⟩ := R.append_label ht α hlabel sh paths
  obtain ⟨P,tree,lt⟩ := bound β hβ
  refine ⟨_,P,tree,lt,?_⟩
  rintro v hv y ⟨x,hx,ax,g⟩ step
  rw [← R.stages.ratio ht hq] at hv
  exact ⟨x,hx,ax,(eq x hx y).mpr ⟨v,hv,g,step⟩⟩

end Projector

end ProjectedImage

section DensityStep

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

structure DensityData (F : WordField b) (N l u J h D : V) (T : V → V → V)
    (W : V → V → V → V) (q K M Z B E ω : V) : Prop where
  proj : Projector F N l u J (256*h) D T W
  rate : Exponential h K
  short : Brief K
  labels : Brief b
  blocks : Exponential (2*u) q
  many : 2 ≤ q
  small : q < b
  budget : DensityBudget K (12+2*(256*h)+10) q M Z
  denom : 0 < B
  unit : B = Z*E
  pos : 0 < ω
  prec : 2*l*K ≤ ω
  supply : TestSupply (2*l) N (b*b*(q*q)) B ω

namespace DensityData

variable (R : DensityData F N l u J h D T W q K M Z B E ω)
include R

lemma local_supply (ht : t ≤ J) :
    TestSupply (cubeBits l u t) (stageSize N u t) (b*b*(q*q)) B ω :=
  R.supply.low_cube R.proj.stages.power (R.proj.stages.size ht)
    (Arithmetic.mul_le_mul_left (sub_le_self _ _))

lemma local_precision (t : V) : cubeBits l u t*K ≤ ω :=
  (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left (sub_le_self _ _))).trans R.prec

theorem density_step (ht : t < J) (dA : Relativized.level.DefinablePred A)
    (tree : Estimates (Projected F W N u (256 * h) D t α A)
      (cubeBits l u t) (stageSize N u t) B ω P)
    (suf : SuffixOnly (cubeBits l u t) (stageSize N u t) P)
    (bound : ∀ β < D * D, UpperImage F W N l u (256 * h) D B ω (t + 1) β A a)
    (low : M * a ≤ 2 * B) :
    q*P (cubeBits l u t) 0 ≤ a+E := by
  have st := R.proj.stages
  have next := succ_le_iff_lt.mpr ht
  obtain ⟨U,Y,sh,paths,mix⟩ := shared_mixing (st.size next) (st.length next)
    R.rate R.short F R.labels R.proj.length R.small
  have images := (R.proj.project_bound ht R.blocks sh paths bound α).sections paths
  have hp := R.local_precision t
  rw [st.bits ht] at hp
  rw [st.bits ht,st.ratio ht R.blocks] at tree suf
  rw [st.bits ht]
  have lq := R.labels.mono R.small.le
  have pc := mul_pos R.proj.length.range_pos R.proj.length.range_pos
  exact density_inequality (st.size next) R.blocks lq (R.labels.mul R.labels) pc R.many
    mix (section_walk_defined F paths.graph _) R.denom R.pos hp (R.local_supply next)
    (R.proj.projected_defined t α dA) tree suf images R.budget R.unit low

end DensityData

end DensityStep

/-! ## Intervals -/

section IntervalSplit

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

noncomputable def partStart (w k i : V) := min (k*i) w
noncomputable def partWidth (w k i : V) := partStart w k (i+1) - partStart w k i

theorem part_start_defined (w k : V) : Graph₁ (partStart w k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun z i => (k*i ≤ w ∧ z=k*i) ∨ (w<k*i ∧ z=w)) := by
    definability
  refine ⟨⟨&w,fun _ => min_le_right _ _⟩,d.of_iff ?_⟩
  intro v
  rcases le_or_gt (k*v 1) w with l|l
  · simp [partStart,l,l.not_gt]
  · simp [partStart,l,l.not_ge,min_eq_right l.le]

instance part_start_bound (w k : V) : Bounded₁ (partStart w k) := (part_start_defined w k).1
instance part_start_formula (w k : V) : Relativized.level.DefinableFunction₁ (partStart w k) :=
  (part_start_defined w k).2

lemma part_end (w k i : V) :
    partStart w k i + partWidth w k i = partStart w k (i+1) := by
  have e : partStart w k i ≤ partStart w k (i+1) :=
    min_le_min (Arithmetic.mul_le_mul_left le_self_add) le_rfl
  exact (add_comm _ _).trans (sub_add_self_of_le e)

lemma part_fit (hw : a + w ≤ p) (k i : V) :
    a+partStart w k i + partWidth w k i ≤ p := by
  rw [add_assoc,part_end]
  exact (add_le_add_right (min_le_right _ _) a).trans hw

lemma part_small (w k i : V) : partWidth w k i ≤ k := by
  apply le_of_add_le_add_left (a := partStart w k i)
  rw [part_end,partStart,partStart,mul_add,mul_one]
  rcases le_total (k*i) w with e|e
  · rw [min_eq_left e]
    exact min_le_left _ _
  · rw [min_eq_right e]
    exact (min_le_right _ _).trans le_self_add

theorem parts_sum (hw : w ≤ k * q) : Sums q (partWidth w k) w := by
  refine ⟨partStart w k,⟨inferInstance,inferInstance,?_,fun i _ => (part_end w k i).symm⟩,
    min_eq_right hw⟩
  simp [partStart]

theorem parts_cover (pk : 0 < k) (hw : w ≤ k * q) (low : a ≤ y) (high : y < a + w) :
    ∃ i < q, a+partStart w k i ≤ y ∧ y < a+partStart w k i+partWidth w k i := by
  have e : a+(y-a) = y := (add_comm _ _).trans (sub_add_self_of_le low)
  have cut := (add_lt_add_iff_left a).mp (e.trans_lt high)
  have li : (y-a)/k < q := div_lt_of_lt_mul ((cut.trans_le hw).trans_eq (mul_comm _ _))
  refine ⟨_,li,(add_le_add_right ((min_le_left _ _).trans (mul_div_le _ _)) a).trans_eq e,?_⟩
  rw [add_assoc,part_end]
  exact e.symm.trans_lt (add_lt_add_right (lt_min (lt_mul_div _ pk) cut) _)

end IntervalSplit

section IntervalBook

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

structure Compression (m p : V) (f : V → V) : Prop where
  graph : Graph₁ f
  range : ∀ x < m, f x < p
  inj : ∀ x < m, ∀ y < m, f x = f y → x = y

def PreInterval (f : V → V) (m a w x : V) : Prop :=
  x < m ∧ a ≤ f x ∧ f x < a+w

lemma Compression.pre (cf : Compression m p f) (a w : V) :
    Relativized.level.DefinablePred (PreInterval f m a w) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := cf.graph.1
  have := cf.graph.2
  unfold PreInterval
  definability

noncomputable def bookSize (J D p : V) := (J+D*D+p+1)^4

lemma book_fit (ht : t ≤ J) (hα : α < D * D) (hp : a + w ≤ p) :
    claimWord t α a w < bookSize J D p := by
  apply claim_fits
  · exact lt_succ_iff_le.mpr (ht.trans (le_self_add.trans le_self_add))
  · exact hα.trans_le (le_add_self.trans (le_self_add.trans le_self_add))
  · exact lt_succ_iff_le.mpr ((le_self_add.trans hp).trans le_add_self)
  · exact lt_succ_iff_le.mpr ((le_add_self.trans hp).trans le_add_self)

def BookEvent (F : WordField b) (W : V → V → V → V) (N u s D m : V)
    (f : V → V) (z : V) : V → Prop :=
  Projected F W N u s D (π₁ (π₁ z)) (π₂ (π₁ z))
    (PreInterval f m (π₁ (π₂ z)) (π₂ (π₂ z)))

def IntervalBook (F : WordField b) (W : V → V → V → V) (N l u s D J m p B ω : V)
    (f : V → V) (G : V → V → V → V) : Prop :=
  FamilyTree (BookEvent F W N u s D m f) (2*l) N (bookSize J D p) B ω G

theorem Projector.book (R : Projector F N l u J s D T W) (cf : Compression m p f)
    (fam : TestSupply (2 * l) N (bookSize J D p) B ω) :
    ∃ G, IntervalBook F W N l u s D J m p B ω f G := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := projection_defined F N u s D R.trace.graph
  have := cf.graph.1
  have := cf.graph.2
  apply fam
  unfold BookEvent Projected PreInterval
  definability

theorem IntervalBook.read (book : IntervalBook F W N l u s D J m p B ω f G)
    (st : CubeStages N l u J) (ht : t ≤ J) (hα : α < D * D) (hp : a + w ≤ p) :
    Estimates (Projected F W N u s D t α (PreInterval f m a w))
      (cubeBits l u t) (stageSize N u t) B ω (G (claimWord t α a w)) ∧
    SuffixOnly (cubeBits l u t) (stageSize N u t) (G (claimWord t α a w)) := by
  have fits : cubeBits l u t ≤ 2*l := Arithmetic.mul_le_mul_left (sub_le_self _ _)
  obtain ⟨e,r⟩ := book.2 _ (book_fit ht hα hp)
  refine ⟨?_,r.low_cube st.power (st.size ht) fits⟩
  apply (e.low_cube st.power (st.size ht) fits).relabel
  intro y _
  simp [BookEvent,claimWord]

noncomputable def bookRoot (G : V → V → V → V) (l u t α a w : V) :=
  G (claimWord t α a w) (cubeBits l u t) 0

end IntervalBook

section IntervalUnion

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

theorem short_union_root (hn : Exponential n N) (lq : Brief q)
    (pw : 0 < ω) (prec : n * K ≤ ω) (pk : 0 < K)
    (de : B = Z * E) (price : (1 + q) * Z ≤ K)
    {X : V → V → Prop} (dx : Relativized.level.DefinableRel X)
    (tree : Estimates A n N B ω P) (trees : FamilyTree X n N q B ω G)
    (cover : ∀ y < N, A y → ∃ i < q, X i y) :
    P n 0 ≤ total q (fun i => G i n 0)+E := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have e := tree.mean_tree.compare (trees.aggregate lq dx) hn (a := 0) (by
    intro y hy
    rw [add_zero]
    apply Arithmetic.mul_le_mul_left
    by_cases h : A y
    · obtain ⟨i,hi,g⟩ := cover y hy h
      have : Relativized.level.DefinablePred (fun i => X i y) := by definability
      have v := (lq.choose_count (fun i => X i y)).entry_le hi
      change (truthBit (A y) : V) ≤ total q _
      rw [show (truthBit (A y) : V) = truthBit (X i y) by simp [truthBit,h,g]]
      exact v
    · simp [truthBit,h]) le_rfl 0 hn.range_pos
  rw [zero_add,show B+q*B = (1+q)*B by rw [add_mul,one_mul]] at e
  have h := root_precision pw prec e
  apply (mul_le_mul_iff_right₀ pk).mp
  rw [mul_add]
  apply h.trans
  apply add_le_add_right
  rw [de,← mul_assoc]
  exact Arithmetic.mul_le_mul_right price

def PartEvent (F : WordField b) (W : V → V → V → V) (N u s D t α m : V)
    (f : V → V) (a w k i : V) :=
  Projected F W N u s D t α
    (PreInterval f m (a+partStart w k i) (partWidth w k i))

noncomputable def partColumn (G : V → V → V → V) (t α a w k i : V) :=
  G (claimWord t α (a+partStart w k i) (partWidth w k i))

lemma interval_cover (pk : 0 < k) (hw : w ≤ k * q)
    (g : Projected F W N u s D t α (PreInterval f m a w) y) :
    ∃ i < q, PartEvent F W N u s D t α m f a w k i y := by
  obtain ⟨x,hx,⟨xm,lo,hi⟩,px⟩ := g
  obtain ⟨i,lt,left,right⟩ := parts_cover pk hw lo hi
  exact ⟨i,lt,x,hx,⟨xm,left,right⟩,px⟩

lemma Projector.parts_defined (R : Projector F N l u J s D T W) (cf : Compression m p f)
    (t α a w k : V) : Relativized.level.DefinableRel (PartEvent F W N u s D t α m f a w k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := projection_defined F N u s D R.trace.graph
  have := cf.graph.1
  have := cf.graph.2
  unfold PartEvent Projected PreInterval partWidth
  definability

theorem IntervalBook.parts (book : IntervalBook F W N l u s D J m p B ω f G)
    (st : CubeStages N l u J) (ht : t ≤ J) (hα : α < D * D) (hp : a + w ≤ p) (k q : V) :
    FamilyTree (PartEvent F W N u s D t α m f a w k) (cubeBits l u t) (stageSize N u t) q B ω
      (partColumn G t α a w k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := book.1.1
  have := book.1.2
  refine ⟨?_,fun i _ => book.read st ht hα (part_fit hp k i)⟩
  unfold partColumn claimWord partWidth
  definability

end IntervalUnion

section IntervalPrices

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

noncomputable def intervalError (J t E : V) := (2*(J-t)+1)*E

lemma error_next (ht : t < J) (E : V) :
    intervalError J t E = intervalError J (t+1) E + E + E := by
  have eq := (reverse_index ht).2.2
  unfold intervalError
  rw [eq]
  grind only

lemma error_fits (room : M * (2 * J + 1) ≤ Z) (de : B = Z * E) (t : V) :
    M*intervalError J t E ≤ B := by
  rw [intervalError,← mul_assoc,de]
  have e : 2*(J-t)+1 ≤ 2*J+1 :=
    add_le_add_left (Arithmetic.mul_le_mul_left (sub_le_self J t)) _
  exact Arithmetic.mul_le_mul_right ((Arithmetic.mul_le_mul_left e).trans room)

lemma root_floor (pN : 0 < N) (h : N * x ≤ B * w + N * E) : x ≤ B*w/N+E := by
  have e := div_monotone h N
  rwa [div_mul_right _ pN,div_add_mul_self' _ _ pN] at e

lemma threshold_fits (pN : 0 < N) (low : M * w ≤ N) (fee : M * E ≤ B) :
    M*(B*w/N+E) ≤ 2*B := by
  rw [mul_add,two_mul]
  apply add_le_add _ fee
  apply (mul_le_mul_iff_right₀ pN).mp
  calc
    _ = M*(N*(B*w/N)) := by ac_rfl
    _ ≤ M*(B*w) := Arithmetic.mul_le_mul_left (mul_div_le _ _)
    _ = B*(M*w) := by ac_rfl
    _ ≤ B*N := Arithmetic.mul_le_mul_left low
    _ = _ := mul_comm _ _

theorem add_child_prices (ht : t < J) (hw : w ≤ k * q)
    (run : Sums q g r)
    (root : x ≤ r + E)
    (child : ∀ i < q, q * g i ≤ B * partWidth w k i / N + intervalError J (t + 1) E + E) :
    N*q*x ≤ B*w+N*q*intervalError J t E := by
  have h := ((parts_sum hw).scale B).add
    (sum_constant q (N*(intervalError J (t+1) E + E)))
  have bound : N*q*r ≤ B*w+q*(N*(intervalError J (t+1) E + E)) := by
    apply (run.scale (N*q)).mono h
    intro i hi
    rw [mul_assoc N q]
    have le := child i hi
    rw [add_assoc] at le
    exact (Arithmetic.mul_le_mul_left le).trans (by
      rw [mul_add]
      exact add_le_add_left (mul_div_le _ _) _)
  rw [error_next ht]
  have e : N*q*x ≤ N*q*(r+E) := Arithmetic.mul_le_mul_left root
  rw [mul_add] at e
  exact e.trans ((add_le_add_left bound _).trans_eq (by grind only))

def IntervalStatement (G : V → V → V → V) (N l u J D p M B E t : V) : Prop :=
  ∀ α < D*D, ∀ a ≤ p, ∀ w ≤ p, a+w ≤ p → M*w ≤ stageSize N u t →
    stageSize N u t * bookRoot G l u t α a w ≤
      B*w + stageSize N u t * intervalError J t E

theorem interval_statement_defined (dg : Graph₃ G) (N l u J D p M B E : V) :
    Relativized.level.DefinablePred (IntervalStatement G N l u J D p M B E) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dg.1
  have := dg.2
  unfold IntervalStatement stageSize bookRoot intervalError cubeBits claimWord
  definability

end IntervalPrices

section IntervalFrame

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

structure IntervalFrame (F : WordField b) (N l u J h D : V) (T : V → V → V)
    (W : V → V → V → V) (q K M Z B E ω m p : V) (f : V → V)
    (G : V → V → V → V) : Prop where
  data : DensityData F N l u J h D T W q K M Z B E ω
  inject : Compression m p f
  book : IntervalBook F W N l u (256*h) D J m p B ω f G
  last : stageSize N u J = M
  room : M*(2*J+1) ≤ Z
  fee : (1+q)*Z ≤ K

lemma Compression.single (cf : Compression m p f) (hw : w ≤ 1)
    (hx : PreInterval f m a w x) (hy : PreInterval f m a w y) : x = y := by
  have eq (v : V) (hv : PreInterval f m a w v) : f v = a :=
    le_antisymm (lt_succ_iff_le.mp (hv.2.2.trans_le (add_le_add_right hw a))) hv.2.1
  exact cf.inj x hx.1 y hy.1 ((eq x hx).trans (eq y hy).symm)

lemma root_allowance (pos : 0 < K) (pz : Z ≤ K) (eq : B = Z * E)
    (h : K * x ≤ K * y + N * B) : x ≤ y+N*E := by
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_add,mul_left_comm K N]
  apply h.trans
  rw [eq]
  exact add_le_add_right (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right pz)) _

namespace IntervalFrame

variable (R : IntervalFrame F N l u J h D T W q K M Z B E ω m p f G)
include R

lemma cheap : Z ≤ K :=
  (le_mul_of_one_le_left (Arithmetic.zero_le _) le_self_add).trans R.fee

lemma unit_allowance : 2*B ≤ K*E := by
  have lo : (2 : V) ≤ 1+q := by
    rw [← one_add_one_eq_two]
    exact add_le_add_right (one_lt_two.le.trans R.data.many) _
  rw [R.data.unit,← mul_assoc]
  exact Arithmetic.mul_le_mul_right ((Arithmetic.mul_le_mul_right lo).trans R.fee)

lemma thin (hw : w ≤ 1) (α : V) :
    ∀ x < stageSize N u J, ∀ y < stageSize N u J,
      Projected F W N u (256*h) D J α (PreInterval f m a w) x →
      Projected F W N u (256*h) D J α (PreInterval f m a w) y → x = y := by
  rintro x _ y _ ⟨i,hi,a,g⟩ ⟨j,hj,c,d⟩
  have eq := R.inject.single hw a c
  subst j
  exact (R.data.proj.total α hi le_rfl).unique g d

theorem base : IntervalStatement G N l u J D p M B E J := by
  intro α hα a _ w _ hp hw
  have st := R.data.proj.stages
  obtain ⟨tree,suf⟩ := R.book.read st le_rfl hα hp
  have hn := st.size (t := J) le_rfl
  have prec := R.data.local_precision J
  have pk := R.data.budget.pk
  rw [intervalError,Arithmetic.sub_self,mul_zero,zero_add,one_mul]
  unfold bookRoot
  rcases eq_or_lt_of_le (Arithmetic.zero_le w) with e|pos
  · have miss : ∀ y < stageSize N u J,
        ¬Projected F W N u (256*h) D J α (PreInterval f m a w) y := by
      rintro _ _ ⟨x,_,f',_⟩
      exact f'.2.1.not_gt (by simpa only [← e,add_zero] using f'.2.2)
    have b := (tree.miss hn R.data.pos prec miss).trans R.unit_allowance
    rw [show B*w = 0 by rw [← e,mul_zero],zero_add]
    exact Arithmetic.mul_le_mul_left ((mul_le_mul_iff_right₀ pk).mp b)
  · have unit : w ≤ 1 := by
      apply (mul_le_mul_iff_right₀ R.data.budget.pm).mp
      rw [mul_one]
      exact hw.trans_eq R.last
    have z := subsingleton_density hn tree suf (R.thin unit α)
    rw [mul_left_comm] at z
    have b := root_allowance pk R.cheap R.data.unit
      (root_precision R.data.pos prec z)
    exact b.trans (add_le_add_left (le_mul_of_one_le_right (Arithmetic.zero_le _)
      (pos_iff_one_le.mp pos)) _)

end IntervalFrame

end IntervalFrame

section IntervalChild

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

namespace IntervalFrame

variable (R : IntervalFrame F N l u J h D T W q K M Z B E ω m p f G)
include R

lemma cube_multiple (ht : t ≤ J) : M*(stageSize N u t/M) = stageSize N u t := by
  have st := R.data.proj.stages
  have e : l-u*J ≤ l-u*t := by
    apply (add_le_add_iff_right (u*t)).mp
    rw [sub_add_self_of_le (st.cut ht)]
    exact (add_le_add_right (Arithmetic.mul_le_mul_left ht) _).trans_eq
      (sub_add_self_of_le (st.cut le_rfl))
  have h := st.size (t := J) le_rfl
  rw [R.last] at h
  exact mul_div_self_of_dvd.mpr
    (h.range_pow2.dvd_of_le (st.size ht).range_pow2
      (h.monotone_le (st.size ht) (Arithmetic.mul_le_mul_left e)))

lemma partition (ht : t < J) (hw : M * w ≤ stageSize N u t) :
    ∃ k, M*k = stageSize N u (t+1) ∧ 0 < k ∧ w ≤ k*q := by
  have le := succ_le_iff_lt.mpr ht
  have eq := R.cube_multiple le
  refine ⟨_,eq,?_,?_⟩
  · have pos := (R.data.proj.stages.size le).range_pos
    rcases eq_or_lt_of_le (Arithmetic.zero_le (stageSize N u (t+1)/M)) with z|l'
    · rw [← z,mul_zero] at eq
      exact (pos.ne' eq.symm).elim
    · exact l'
  · apply (mul_le_mul_iff_right₀ R.data.budget.pm).mp
    rw [← mul_assoc,eq,← R.data.proj.stages.ratio ht R.data.blocks]
    exact hw

theorem lower_upper (ht : t ≤ J) (ih : IntervalStatement G N l u J D p M B E t)
    (hp : a + w ≤ p) (hw : M * w ≤ stageSize N u t) (hα : α < D * D) :
    UpperImage F W N l u (256*h) D B ω t α (PreInterval f m a w)
      (B*w/stageSize N u t + intervalError J t E) := by
  have st := R.data.proj.stages
  have r := (R.book.read st ht hα hp).1
  have e := ih α hα a (le_self_add.trans hp) w (le_add_self.trans hp) hp hw
  exact ⟨_,r,root_floor (st.size ht).range_pos e⟩

theorem child (ht : t < J) (ih : IntervalStatement G N l u J D p M B E (t + 1))
    (hα : α < D * D) (hp : a + w ≤ p) (hw : M * w ≤ stageSize N u (t + 1)) :
    q*bookRoot G l u t α a w ≤
      B*w/stageSize N u (t+1) + intervalError J (t+1) E + E := by
  have st := R.data.proj.stages
  have next := succ_le_iff_lt.mpr ht
  obtain ⟨tree,suf⟩ := R.book.read st ht.le hα hp
  have fee := error_fits R.room R.data.unit (t+1)
  exact R.data.density_step ht (R.inject.pre a w) tree suf
    (fun _ hβ => R.lower_upper next ih hp hw hβ)
    (threshold_fits (st.size next).range_pos hw fee)

end IntervalFrame

end IntervalChild

section IntervalInduction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

namespace IntervalFrame

variable (R : IntervalFrame F N l u J h D T W q K M Z B E ω m p f G)
include R

theorem advance (ht : t < J) (ih : IntervalStatement G N l u J D p M B E (t + 1)) :
    IntervalStatement G N l u J D p M B E t := by
  intro α hα a _ w _ hp hw
  have st := R.data.proj.stages
  obtain ⟨k,ek,pk,fit⟩ := R.partition ht hw
  have lq := R.data.labels.mono R.data.small.le
  have rows := R.book.parts st ht.le hα hp k q
  have left := (R.book.read st ht.le hα hp).1
  have d := R.data.proj.parts_defined R.inject t α a w k
  have root := short_union_root (st.size ht.le) lq R.data.pos (R.data.local_precision t)
    R.data.budget.pk R.data.unit R.fee d left rows (fun _ _ => interval_cover pk fit)
  have run := lq.tot (family_column rows.1 (cubeBits l u t) 0)
  rw [st.ratio ht R.data.blocks]
  apply add_child_prices ht fit run root
  intro i _
  exact R.child ht ih hα (part_fit hp k i) ((Arithmetic.mul_le_mul_left
    (part_small w k i)).trans_eq ek)

theorem interval_induction (ht : t ≤ J) :
    IntervalStatement G N l u J D p M B E t := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := interval_statement_defined R.book.1 N l u J D p M B E
  have all : ∀ i ≤ J, IntervalStatement G N l u J D p M B E (J-i) := by
    intro i
    induction i using Relativized.succ_induction
    · definability
    case zero =>
      intro _
      rw [sub_zero]
      exact R.base
    case succ i ih =>
      intro top
      have hi := succ_le_iff_lt.mp top
      obtain ⟨lt,_,eq⟩ := reverse_index hi
      apply R.advance lt
      rw [← eq]
      exact ih hi.le
  have eq : J-(J-t) = t := by
    apply add_right_cancel (b := J-t)
    rw [sub_add_self_of_le (sub_le_self _ _),add_comm,sub_add_self_of_le ht]
  exact eq ▸ all (J-t) (sub_le_self _ _)

end IntervalFrame

end IntervalInduction

section IntervalConclusion

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

namespace IntervalFrame

variable (R : IntervalFrame F N l u J h D T W q K M Z B E ω m p f G)
include R

lemma start_image (α y : V) :
    Projected F W N u (256*h) D 0 α (PreInterval f m 0 p) y ↔ y < m ∧ y < N := by
  constructor
  · rintro ⟨x,hx,⟨xm,_,_⟩,g⟩
    rw [(R.data.proj.identity hx _ _).mp g]
    exact ⟨xm,hx⟩
  · rintro ⟨ym,hy⟩
    exact ⟨y,hy,⟨ym,Arithmetic.zero_le _,by rw [zero_add]; exact R.inject.range _ ym⟩,
      (R.data.proj.identity hy _ _).mpr rfl⟩

theorem conclusion (hm : m ≤ N) (hp : M * p ≤ N) :
    Z*m ≤ Z*p+N*(2*J+2) := by
  have st := R.data.proj.stages
  have zero : (0 : V) ≤ J := Arithmetic.zero_le J
  have α : (0 : V) < D*D := mul_pos R.data.proj.space.range_pos R.data.proj.space.range_pos
  have fit : 0+p ≤ p := (zero_add p).le
  obtain ⟨tree,suf⟩ := R.book.read st zero α fit
  have top := R.interval_induction zero 0 α 0 (Arithmetic.zero_le p) p le_rfl fit
    (by rwa [initial_size])
  have bits : cubeBits l u 0 = 2*l := by rw [cubeBits,mul_zero,sub_zero]
  unfold bookRoot intervalError at top
  rw [initial_size,bits,sub_zero] at top
  rw [initial_size,bits] at tree suf
  have g := tree.relabel (C := fun y => y < m)
    (fun y hy => (R.start_image _ y).trans ⟨And.left,fun e => ⟨e,hy⟩⟩)
  have low := initial_density st.power hm g suf
  have price : ω*(B*m) ≤ ω*(N*G (claimWord 0 0 0 p) (2*l) 0)+(2*l)*(N*B) := by
    rw [← mul_assoc ω B,mul_left_comm ω N]
    exact le_of_not_gt fun bad => low (.inr bad)
  have bound := root_allowance R.data.budget.pk R.cheap R.data.unit
    (root_precision R.data.pos R.data.prec price)
  have pos : 0 < E := by
    rcases eq_or_lt_of_le (Arithmetic.zero_le E) with e|e
    · have b := R.data.unit
      rw [← e,mul_zero] at b
      exact (R.data.denom.ne' b).elim
    · exact e
  have step := bound.trans (add_le_add_left top _)
  rw [R.data.unit] at step
  apply (mul_le_mul_iff_right₀ pos).mp
  exact le_of_balance step (by grind only)

end IntervalFrame

end IntervalConclusion

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
