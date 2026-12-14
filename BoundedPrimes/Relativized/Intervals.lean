import BoundedPrimes.Relativized.Density

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section IntervalSplit

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {N l L b i j z y x u v a d k m n S K J r : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

noncomputable def partStart (w k i : V) := min (k*i) w
noncomputable def partWidth (w k i : V) := partStart w k (i+1) - partStart w k i

theorem part_start_defined (w k : V) : Graph₁ (partStart w k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun z i => (k*i ≤ w ∧ z=k*i) ∨ (w<k*i ∧ z=w)) := by definability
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

lemma part_fit (hw : a+w ≤ p) (k i : V) :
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

theorem parts_sum (hw : w ≤ k*q) : Sums q (partWidth w k) w := by
  refine ⟨partStart w k,⟨inferInstance,inferInstance,?_,fun i _ => (part_end w k i).symm⟩,
    min_eq_right hw⟩
  simp [partStart]

theorem parts_cover (pk : 0 < k) (hw : w ≤ k*q) (low : a ≤ y) (high : y < a+w) :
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
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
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

lemma book_fit (ht : t ≤ J) (hα : α < D*D) (hp : a+w ≤ p) :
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
    (fam : TestSupply (2*l) N (bookSize J D p) B ω) :
    ∃ G, IntervalBook F W N l u s D J m p B ω f G := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := projection_defined F N u s D R.trace.graph
  have := cf.graph.1
  have := cf.graph.2
  apply fam
  unfold BookEvent Projected PreInterval
  definability

theorem IntervalBook.read (book : IntervalBook F W N l u s D J m p B ω f G)
    (st : CubeStages N l u J) (ht : t ≤ J) (hα : α < D*D) (hp : a+w ≤ p) :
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
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

theorem short_union_root (hn : Exponential n N) (lq : Brief q)
    (pw : 0 < ω) (prec : n*K ≤ ω) (pk : 0 < K)
    (de : B = Z*E) (price : (1+q)*Z ≤ K)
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

lemma interval_cover (pk : 0 < k) (hw : w ≤ k*q)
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
    (st : CubeStages N l u J) (ht : t ≤ J) (hα : α < D*D) (hp : a+w ≤ p) (k q : V) :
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
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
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

lemma error_fits (room : M*(2*J+1) ≤ Z) (de : B = Z*E) (t : V) :
    M*intervalError J t E ≤ B := by
  rw [intervalError,← mul_assoc,de]
  have e : 2*(J-t)+1 ≤ 2*J+1 :=
    add_le_add_left (Arithmetic.mul_le_mul_left (sub_le_self J t)) _
  exact Arithmetic.mul_le_mul_right ((Arithmetic.mul_le_mul_left e).trans room)

lemma root_floor (pN : 0 < N) (h : N*x ≤ B*w+N*E) : x ≤ B*w/N+E := by
  have e := div_monotone h N
  rwa [div_mul_right _ pN,div_add_mul_self' _ _ pN] at e

lemma threshold_fits (pN : 0 < N) (low : M*w ≤ N) (fee : M*E ≤ B) :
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

theorem add_child_prices (ht : t < J) (hw : w ≤ k*q)
    (run : Sums q g r)
    (root : x ≤ r+E)
    (child : ∀ i < q, q*g i ≤ B*partWidth w k i / N + intervalError J (t+1) E + E) :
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
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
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

lemma root_allowance (pos : 0 < K) (pz : Z ≤ K) (eq : B = Z*E)
    (h : K*x ≤ K*y+N*B) : x ≤ y+N*E := by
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
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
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

lemma partition (ht : t < J) (hw : M*w ≤ stageSize N u t) :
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
    (hp : a+w ≤ p) (hw : M*w ≤ stageSize N u t) (hα : α < D*D) :
    UpperImage F W N l u (256*h) D B ω t α (PreInterval f m a w)
      (B*w/stageSize N u t + intervalError J t E) := by
  have st := R.data.proj.stages
  have r := (R.book.read st ht hα hp).1
  have e := ih α hα a (le_self_add.trans hp) w (le_add_self.trans hp) hp hw
  exact ⟨_,r,root_floor (st.size ht).range_pos e⟩

theorem child (ht : t < J) (ih : IntervalStatement G N l u J D p M B E (t+1))
    (hα : α < D*D) (hp : a+w ≤ p) (hw : M*w ≤ stageSize N u (t+1)) :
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
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}

variable {α β : V}

variable {Z E ω Θ : V} {P Q : V → V → V}

variable {h₀ : V}

variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

namespace IntervalFrame

variable (R : IntervalFrame F N l u J h D T W q K M Z B E ω m p f G)
include R

theorem advance (ht : t < J) (ih : IntervalStatement G N l u J D p M B E (t+1)) :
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
  exact R.child ht ih hα (part_fit hp k i) ((Arithmetic.mul_le_mul_left (part_small w k i)).trans_eq ek)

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
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2*l) N}
variable {f g : V → V} {A C : V → Prop}

variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2*r) M} {U : V → V → V} {Y : V → V → V → V}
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

theorem conclusion (hm : m ≤ N) (hp : M*p ≤ N) :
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
