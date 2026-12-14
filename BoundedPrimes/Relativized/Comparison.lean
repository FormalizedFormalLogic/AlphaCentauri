import BoundedPrimes.Relativized.MatrixRows
import BoundedPrimes.Relativized.Averaging

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section GridAverage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma count_initial_segment (l : Brief k) (ha : a ≤ k) :
    CountOf k (fun t => t < a) a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun t => t < a) := by definability
  have whole := l.choose_count (fun t => t < a)
  have length : a+(k-a) = k := by rw [add_comm,sub_add_self_of_le ha]
  have first : CountOf a (fun t => t < a) (a*1) := (sum_constant a 1).congr
    (fun t ht => by simp [truthBit,ht])
  have last : CountOf (k-a) (fun t => a+t < a) 0 :=
    (sum_zero _).congr (fun t _ => by simp [truthBit,not_lt.mpr (le_self_add : a ≤ a+t)])
  have shifted : CountOf (a+(k-a)) (fun t => t < a) (tally k (fun t => t < a)) := by
    rw [length]; exact whole
  have e := sum_append shifted first last
  rw [mul_one,add_zero] at e
  have count : CountOf k (fun t => t < a) (tally k (fun t => t < a)) := whole
  rwa [e] at count

variable {u : V → V → V → V}

theorem threshold_tree (l : Brief k) (hk : k ≤ K) (small : ∀ y < N, f y ≤ k)
    (h : FamilyTree (fun t y => t < f y) n N K D W u) :
    ∃ r, MeanTree n N (k*D) (fun y => W*D*f y) r ∧ SuffixOnly n N r ∧
      ∀ j ≤ n, ∀ y < N, r j y ≤ W*D*k := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.1.1
  have := h.1.2
  have du : Graph₃ (fun t j y => W*u t j y) := by definability
  have de : Graph₁ (fun _ : V => D) := by definability
  have a := l.mean_sum (v := fun t y => W*D*truthBit (t < f y)) du de
    (fun t ht => (h.2 t (ht.trans_le hk)).1.mean_tree)
  rw [(sum_constant k D).total_eq] at a
  refine ⟨_,⟨a.graph,?_,a.upper,a.lower⟩,?_,?_⟩
  · intro y hy
    exact (a.leaf y hy).trans (Sums.total_eq (Sums.scale
      (count_initial_segment l (small y hy)) (W*D)))
  · intro j hj y hy z hz eq
    apply l.identify (family_column du j z)
    intro t ht
    exact congrArg (W*·) ((h.2 t (ht.trans_le hk)).2 j hj y hy z hz eq).symm
  · intro j hj y hy
    rw [mul_comm (W*D) k]
    apply (l.tot (family_column du j y)).bound
    exact fun t ht => Arithmetic.mul_le_mul_left ((h.2 t (ht.trans_le hk)).1.range j hj y hy)

end GridAverage

section XorForce

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma xor_involution (hn : Exponential n N) (hy : y < N) (a : V) :
    xorWord n N (xorWord n N y a) a = y := by
  have ht := (xor_bits hn hy a).1
  apply (xor_difference hn ht hy a).mpr
  have e := (xor_difference hn hy ht a).mp rfl
  exact fun i hi => (e i hi).trans ne_comm

lemma xor_unchanged {i : V} (hn : Exponential n N) (hy : y < N)
    (hi : i < n) (no : digit i a ≠ 1) : digit i (xorWord n N y a) = digit i y := by
  have ht := (xor_bits hn hy a).1
  exact (of_not_not fun h => no (((xor_difference hn hy ht a).mp rfl i hi).mpr (Ne.symm h)))

lemma xor_force (hn : Exponential n N) (hy : y < N) (hz : z < N)
    {b : Prop} (h : Force n j y z b) (a : V) :
    Force n j (xorWord n N y a) (xorWord n N z a) (b ↔ digit j a ≠ 1) := by
  intro i hi
  rw [(xor_bits hn hz a).2 i hi,(xor_bits hn hy a).2 i hi]
  have e := h i hi
  by_cases ij : i = j
  · subst i
    simp only [ne_eq,not_true_eq_false,false_and,true_and,or_false] at e ⊢
    rw [← e]
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j z) with f | f <;>
      rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j a) with g | g <;> simp [f,g]
  · have eq : digit i z = digit i y := by
      rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with f | f <;>
        rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with g | g <;>
          simp [f,g,ij] at e ⊢
    simp [ij,eq]

lemma xor_pair (hn : Exponential n N) (hy : y < N) {l u : V}
    (hl : l < N) (hu : u < N) (lo : Force n j y l False) (hi : Force n j y u True) (a : V) :
    (Force n j (xorWord n N y a) (xorWord n N l a) False ∧
     Force n j (xorWord n N y a) (xorWord n N u a) True) ∨
    (Force n j (xorWord n N y a) (xorWord n N u a) False ∧
     Force n j (xorWord n N y a) (xorWord n N l a) True) := by
  have h := xor_force hn hy hl lo a
  have g := xor_force hn hy hu hi a
  by_cases e : digit j a = 1
  · right; constructor <;> simp [e] at h g <;> assumption
  · left; constructor <;> simp [e] at h g <;> assumption

end XorForce

section XorTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

theorem MeanTree.translate (h : MeanTree n N E f r) (hn : Exponential n N) (a : V) :
    MeanTree n N E (fun y => f (xorWord n N y a)) (fun j y => r j (xorWord n N y a)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  refine ⟨?_,fun _ hy => h.leaf _ (xor_bits hn hy a).1,?_,?_⟩
  · unfold xorWord
    definability
  · intro j hj y hy l hl u hu lo hi
    have e := h.upper j hj _ (xor_bits hn hy a).1
    rcases xor_pair hn hy hl hu lo hi a with ⟨e₀,e₁⟩ | ⟨e₁,e₀⟩
    · exact e _ (xor_bits hn hl a).1 _ (xor_bits hn hu a).1 e₀ e₁
    · rw [add_comm (r j _) (r j _)]
      exact e _ (xor_bits hn hu a).1 _ (xor_bits hn hl a).1 e₁ e₀
  · intro j hj y hy l hl u hu lo hi
    have e := h.lower j hj _ (xor_bits hn hy a).1
    rcases xor_pair hn hy hl hu lo hi a with ⟨e₀,e₁⟩ | ⟨e₁,e₀⟩
    · exact e _ (xor_bits hn hl a).1 _ (xor_bits hn hu a).1 e₀ e₁
    · rw [add_comm (r j _) (r j _)]
      exact e _ (xor_bits hn hu a).1 _ (xor_bits hn hl a).1 e₁ e₀

theorem MeanTree.add (h : MeanTree n N E f r) (k : MeanTree n N F g s) :
    MeanTree n N (E+F) (fun y => f y+g y) (fun j y => r j y+s j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.graph.1
  have := h.graph.2
  have := k.graph.1
  have := k.graph.2
  refine ⟨by definability,fun y hy => congrArg₂ (·+·) (h.leaf y hy) (k.leaf y hy),?_,?_⟩
  · intro j hj y hy l hl u hu lo hi
    rw [mul_add,mul_add 2 E]
    exact (add_le_add (h.upper j hj y hy l hl u hu lo hi)
      (k.upper j hj y hy l hl u hu lo hi)).trans_eq (by ac_rfl)
  · intro j hj y hy l hl u hu lo hi
    rw [mul_add,mul_add 2 E]
    apply le_trans (le_of_eq _) ((add_le_add (h.lower j hj y hy l hl u hu lo hi)
      (k.lower j hj y hy l hl u hu lo hi)).trans_eq (by ac_rfl))
    ac_rfl

end XorTree

section PairComparison

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma SuffixOnly.root (hr : SuffixOnly n N r) (hy : y < N) (hz : z < N) : r n y = r n z :=
  hr n le_rfl _ hy _ hz (fun _ hi he => (hi.not_ge he).elim)

def PairEqual (n N a : V) (f g : V → V) : Prop :=
  ∀ y < N, f y+f (xorWord n N y a) = g y+g (xorWord n N y a)

theorem MeanTree.pair_le (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s)
    (hn : Exponential n N) (eq : PairEqual n N a f g) : r n 0 ≤ s n 0+n*(E+F) := by
  have cmp := (h.add (h.translate hn a)).compare (k.add (k.translate hn a)) hn
    (a := 0) (fun y hy => by rw [add_zero]; exact (eq y hy).le) le_rfl 0 hn.range_pos
  have ha := (xor_bits hn hn.range_pos a).1
  change r n 0+r n (xorWord n N 0 a) ≤ s n 0+s n (xorWord n N 0 a) + _ at cmp
  rw [hr.root ha hn.range_pos,hs.root ha hn.range_pos,zero_add] at cmp
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  rw [two_mul]
  exact cmp.trans_eq (by grind)

theorem MeanTree.pair_compare (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s)
    (hn : Exponential n N) (eq : PairEqual n N a f g) : ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  have x := h.pair_le k hr hs hn eq
  have y := k.pair_le h hs hr hn (a := a) (fun i hi => (eq i hi).symm)
  rw [add_comm F E] at y
  exact fun e => e.elim x.not_gt y.not_gt

def PairAction (n N a : V) (T : V → V) : Prop :=
  ∀ y < N, (T y = y ∧ T (xorWord n N y a) = xorWord n N y a) ∨
    (T y = xorWord n N y a ∧ T (xorWord n N y a) = y)

theorem PairAction.equal {T : V → V} (act : PairAction n N a T)
    (relation : ∀ y < N, g y = f (T y)) (hn : Exponential n N) : PairEqual n N a f g := by
  intro y hy
  rw [relation y hy,relation _ (xor_bits hn hy a).1]
  rcases act y hy with ⟨e,h⟩ | ⟨e,h⟩
  · rw [e,h]
  · rw [e,h,add_comm]

end PairComparison

section ControlledXor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma pair_of_involution (hn : Exponential n N) {T : V → V}
    (inv : ∀ y < N, T (T y) = y) (step : ∀ y < N, T y = y ∨ T y = xorWord n N y a) :
    PairAction n N a T := by
  intro y hy
  rcases step y hy with e | e
  · rcases step _ (xor_bits hn hy a).1 with u | u
    · exact .inl ⟨e,u⟩
    · rw [xor_involution hn hy] at u
      have h := inv _ (xor_bits hn hy a).1
      rw [u,e] at h
      exact .inl ⟨e,u.trans h⟩
  · exact .inr ⟨e,by rw [← e,inv y hy]⟩

open Classical in
noncomputable def toggleBy (n N a : V) (P : V → Prop) (y : V) :=
  if P y then xorWord n N y a else y

lemma toggle_defined (n N a : V) (dA : Relativized.level.DefinablePred A) :
    Graph₁ (toggleBy n N a A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have db : Graph₁ (fun y => xorWord n N y a+y) := by
    unfold xorWord
    definability
  have dg : Relativized.level.DefinableRel (fun z y => (A y ∧ z = xorWord n N y a) ∨ (¬ A y ∧ z = y)) := by
    unfold xorWord
    definability
  obtain ⟨t,ht⟩ := db.1
  refine ⟨⟨t,fun v => le_trans ?_ (ht v)⟩,dg.of_iff ?_⟩
  · by_cases e : A (v 0) <;> simp [toggleBy,e]
  · intro v
    by_cases e : A (v 1) <;> simp [toggleBy,e]

theorem toggle_action (hn : Exponential n N)
    (control : ∀ y < N, A (xorWord n N y a) ↔ A y) :
    PairAction n N a (toggleBy n N a A) := by
  intro y hy
  by_cases e : A y
  · right; simp [toggleBy,control y hy,e,xor_involution hn hy]
  · left; simp [toggleBy,control y hy,e]

lemma pair_toggle (hn : Exponential n N)
    (control : ∀ y < N, A (xorWord n N y a) ↔ A y) (f : V → V) :
    PairEqual n N a f (fun y => f (toggleBy n N a A y)) :=
  (toggle_action hn control).equal (fun _ _ => rfl) hn

end ControlledXor

section Reorder

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {σ : V → V}

def ReadBits (n N : V) (σ : V → V) (y z : V) : Prop :=
  z < N ∧ ∀ i < n, digit i z = 1 ↔ digit (σ i) y = 1

theorem reorder_exists (hn : Exponential n N) (dσ : Graph₁ σ) (y : V) :
    ∃! z, ReadBits n N σ y z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dσ.1
  have := dσ.2
  have dp : Relativized.level.DefinablePred (fun i => digit (σ i) y = 1) := by definability
  exact bit_comprehension (P := fun i => digit (σ i) y = 1) hn

theorem reorder_map (hn : Exponential n N) (dσ : Graph₁ σ) :
    ∃ T : V → V, Graph₁ T ∧ ∀ y, ReadBits n N σ y (T y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dσ.1
  have := dσ.2
  have d : Relativized.level.DefinableRel (fun z y => ReadBits n N σ y z) := by unfold ReadBits; definability
  let T := fun y => Classical.choose! (reorder_exists hn dσ y)
  have spec (y z : V) : z = T y ↔ ReadBits n N σ y z := Classical.choose!_eq_iff_right _
  exact ⟨T,⟨⟨&N,fun v => ((spec (v 0) _).mp rfl).1.le⟩,
    d.of_iff (fun v => spec (v 1) (v 0))⟩,fun y => (spec y _).mp rfl⟩

open Classical in
noncomputable def exchange (u v i : V) : V := if i=u then v else if i=v then u else i

lemma exchange_defined (u v : V) : Graph₁ (exchange u v) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun z i =>
    (i=u ∧ z=v) ∨ (i≠u ∧ ((i=v ∧ z=u) ∨ (i≠v ∧ z=i)))) := by definability
  have db : Graph₁ (fun i => u+v+i) := by definability
  obtain ⟨t,ht⟩ := db.1
  refine ⟨⟨t,fun w => le_trans ?_ (ht w)⟩,d.of_iff ?_⟩
  · by_cases a : w 0 = u
    · simp [exchange,a]
    · unfold exchange; split_ifs <;> simp
  · intro w
    by_cases e : w 1 = u <;> by_cases b : w 1 = v <;> simp [exchange,e,b]; grind

lemma exchange_spec (u v : V) (i : V) : exchange u v (exchange u v i) = i := by
  unfold exchange
  split_ifs <;> grind

end Reorder

section SwapMean

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V}

lemma exchange_lt (hu : u < n) (hv : v < n) (hi : i < n) : exchange u v i < n := by
  unfold exchange
  split_ifs <;> assumption

lemma read_digit {σ : V → V} (h : ReadBits n N σ y z) (hi : i < n) :
    digit i z = digit (σ i) y := by
  have e := h.2 i hi
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with f | f <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one (σ i) y) with g | g <;> simp [f,g] at e ⊢

theorem exchange_action (hn : Exponential n N) (hu : u < n) (hv : v < n)
    (ht : ∀ y < N, ReadBits n N (exchange u v) y (T y)) :
    ∃ a < N, PairAction n N a T := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun i => i = u ∨ i = v) := by definability
  obtain ⟨a,⟨ha,bits⟩,_⟩ := bit_comprehension (P := fun i => i=u ∨ i=v) hn
  refine ⟨a,ha,pair_of_involution hn ?_ ?_⟩
  · intro y hy
    have e := ht y hy
    have f := ht _ e.1
    apply word_ext hn f.1 hy
    intro i hi
    rw [read_digit f hi,read_digit e (exchange_lt hu hv hi),exchange_spec]
  · intro y hy
    have e := ht y hy
    by_cases same : digit u y = digit v y
    · left
      apply word_ext hn e.1 hy
      intro i hi
      rw [read_digit e hi]
      unfold exchange
      split_ifs <;> grind
    · right
      symm
      apply (xor_difference hn hy e.1 a).mpr
      intro i hi
      rw [bits i hi,read_digit e hi]
      unfold exchange
      split_ifs <;> grind

theorem transposition_mean (hn : Exponential n N) (hu : u < n) (hv : v < n)
    (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s)
    (matchval : ∀ y < N, ∀ z, ReadBits n N (exchange u v) y z → g y = f z) :
    ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  obtain ⟨T,_,spec⟩ := reorder_map hn (exchange_defined u v)
  obtain ⟨a,_,action⟩ := exchange_action hn hu hv (T := T) (fun y _ => spec y)
  exact h.pair_compare k hr hs hn (action.equal (fun y hy => matchval y hy _ (spec y)) hn)

end SwapMean

section MeanChain

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

lemma apart_chain {u : V → V} (du : Graph₁ u)
    (step : ∀ i < k, ¬ Apart E (u i) (u (i+1))) :
    ¬ Apart (k*E) (u 0) (u k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  suffices ∀ j ≤ k, u 0 ≤ u j + j*E ∧ u j ≤ u 0 + j*E by
    exact fun e => e.elim (this k le_rfl).1.not_gt (this k le_rfl).2.not_gt
  intro j
  induction j using Relativized.succ_induction
  · definability
  case zero => simp
  case succ i ih =>
    intro top
    have lt := succ_le_iff_lt.mp top
    obtain ⟨le,ge⟩ := ih lt.le
    have left := le_of_not_gt (fun e => step i lt (.inl e))
    have right := le_of_not_gt (fun e => step i lt (.inr e))
    rw [add_mul,one_mul]
    exact ⟨le.trans ((add_le_add_left left _).trans_eq (by ac_rfl)),
      right.trans ((add_le_add_left ge _).trans_eq (by ac_rfl))⟩

theorem pair_chain (hn : Exponential n N) {u : V → V → V → V} {v : V → V → V}
    (du : Graph₃ u)
    (trees : ∀ t ≤ k, MeanTree n N E (v t) (u t) ∧ SuffixOnly n N (u t))
    (step : ∀ i < k, ∃ a, PairEqual n N a (v i) (v (i+1))) :
    ¬ Apart (k*(n*(E+E))) (u 0 n 0) (u k n 0) := by
  apply apart_chain (k := k) (family_column du n 0)
  intro i hi
  obtain ⟨a,e⟩ := step i hi
  obtain ⟨h,hr⟩ := trees i hi.le
  obtain ⟨g,hs⟩ := trees _ (succ_le_iff_lt.mpr hi)
  exact h.pair_compare g hr hs hn e

theorem FamilyTree.chain {P : V → V → Prop} {u : V → V → V → V}
    (h : FamilyTree P n N K D W u) (hn : Exponential n N) (hk : k < K)
    (step : ∀ i < k, ∃ a, PairEqual n N a (fun y => (truthBit (P i y) : V))
      (fun y => truthBit (P (i+1) y))) :
    ¬ Apart (k*(n*(D+D))) (W*u 0 n 0) (W*u k n 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := h.1.1
  have := h.1.2
  have du : Graph₃ (fun t j y => W*u t j y) := by definability
  apply pair_chain hn (v := fun t y => W*D*truthBit (P t y)) du
  · intro t ht
    obtain ⟨s,e⟩ := h.2 t (ht.trans_lt hk)
    exact ⟨s.mean_tree,fun j hj _ hy _ hz eq => congrArg (W*·) (e j hj _ hy _ hz eq)⟩
  · intro i hi
    obtain ⟨a,e⟩ := step i hi
    refine ⟨a,fun y hy => ?_⟩
    exact (mul_add _ _ _).symm.trans ((congrArg (W*D*·) (e y hy)).trans (mul_add _ _ _))

end MeanChain

section ControlledBits

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

def DiffersOnly (n j y z : V) : Prop :=
  ∀ i < n, i ≠ j → digit i y = digit i z

def StableControls (n N : V) (M : V → V → Prop) : Prop :=
  ∀ j < n, ∀ y < N, ∀ z < N, DiffersOnly n j y z →
    (M j y ↔ M j z) ∧ (M j y → ∀ i ≤ j, (M i y ↔ M i z))

def ChangePrefix (n N : V) (M : V → V → Prop) (j y z : V) : Prop :=
  z < N ∧ ∀ i < n, digit i z = 1 ↔ ((digit i y = 1) ↔ ¬ (i < j ∧ M i y))

theorem prefix_map (hn : Exponential n N) (dM : Relativized.level.DefinableRel M) :
    ∃ T : V → V → V, Graph₂ T ∧ ∀ j y, ChangePrefix n N M j y (T j y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ex (j y : V) : ∃! z, ChangePrefix n N M j y z := by
    have d : Relativized.level.DefinablePred (fun i => (digit i y = 1) ↔ ¬ (i < j ∧ M i y)) := by definability
    exact bit_comprehension (P := fun i => (digit i y = 1) ↔ ¬ (i < j ∧ M i y)) hn
  let T := fun j y => Classical.choose! (ex j y)
  have spec (j y z : V) : z = T j y ↔ ChangePrefix n N M j y z := Classical.choose!_eq_iff_right _
  have dg : Relativized.level.DefinableRel₃ (fun z j y => ChangePrefix n N M j y z) := by
    unfold ChangePrefix
    definability
  exact ⟨T,⟨⟨&N,fun v => ((spec (v 0) (v 1) _).mp rfl).1.le⟩,
    dg.of_iff (fun v => spec (v 1) (v 2) (v 0))⟩,fun j y => (spec j y _).mp rfl⟩

lemma ChangePrefix.start (hn : Exponential n N) (h : ChangePrefix n N M 0 y z)
    (hy : y < N) : z = y := by
  apply word_ext hn h.1 hy
  intro i hi
  simp [h.2 i hi]

lemma one_flip (hn : Exponential n N) (hj : j < n) :
    ∃ a < N, ∀ y < N, DiffersOnly n j y (xorWord n N y a) ∧
      (digit j (xorWord n N y a) = 1 ↔ digit j y ≠ 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun i => i = j) := by definability
  obtain ⟨a,⟨ha,bits⟩,_⟩ := bit_comprehension (P := fun i => i=j) hn
  refine ⟨a,ha,fun y hy => ⟨fun i hi ne =>
    (xor_unchanged hn hy hi (mt (bits i hi).mp ne)).symm,?_⟩⟩
  rw [(xor_bits hn hy a).2 j hj,(bits j hj).mpr rfl]

end ControlledBits

section ControlledStep

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

theorem change_step (hn : Exponential n N) (stable : StableControls n N M)
    (run : ∀ j y, ChangePrefix n N M j y (T j y)) (hj : j < n) :
    ∃ a < N, ∃ U : V → V, PairAction n N a U ∧ ∀ y < N, T (j+1) y = T j (U y) := by
  obtain ⟨a,ha,flip⟩ := one_flip hn hj
  have preserve (y : V) (hy : y < N) :=
    stable j hj y hy _ (xor_bits hn hy a).1 (flip y hy).1
  refine ⟨a,ha,toggleBy n N a (M j),toggle_action hn
    (fun y hy => (preserve y hy).1.symm),?_⟩
  intro y hy
  apply word_ext hn (run _ _).1 (run _ _).1
  intro i hi
  rw [(run _ _).2 i hi,(run _ _).2 i hi]
  by_cases e : M j y
  · rw [show toggleBy n N a (M j) y = xorWord n N y a by simp [toggleBy,e]]
    rcases lt_trichotomy i j with l | rfl | l
    · rw [← (flip y hy).1 i hi l.ne,← (preserve y hy).2 e i l.le]
      simp [l,l.trans (lt_add_one j)]
    · simp [e,(flip y hy).2]
    · rw [← (flip y hy).1 i hi l.ne']
      simp [(succ_le_iff_lt.mpr l).not_gt,l.not_gt]
  · rw [show toggleBy n N a (M j) y = y by simp [toggleBy,e]]
    rcases lt_trichotomy i j with l | rfl | l
    · simp [l,l.trans (lt_add_one j)]
    · simp [e]
    · simp [(succ_le_iff_lt.mpr l).not_gt,l.not_gt]

theorem controlled_mean (hn : Exponential n N) (stable : StableControls n N M)
    (run : ∀ j y, ChangePrefix n N M j y (T j y))
    {u : V → V → V → V} (du : Graph₃ u)
    (trees : ∀ t ≤ n, MeanTree n N E (fun y => f (T t y)) (u t) ∧ SuffixOnly n N (u t)) :
    ¬ Apart (n*(n*(E+E))) (u 0 n 0) (u n n 0) := by
  apply pair_chain hn (v := fun t y => f (T t y)) du trees
  intro j hj
  obtain ⟨a,_,U,action,e⟩ := change_step hn stable run hj
  exact ⟨a,action.equal (fun y hy => congrArg f (e y hy)) hn⟩

end ControlledStep

section ShearMap

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

def BlockControl (n N : V) (B : V → Prop) (M : V → V → Prop) : Prop :=
  (∀ i < n, ∀ y < N, M i y → B i) ∧
  ∀ y < N, ∀ z < N, (∀ i < n, ¬ B i → digit i y = digit i z) →
    ∀ i < n, (M i y ↔ M i z)

variable {B : V → Prop}

theorem BlockControl.stable (h : BlockControl n N B M) : StableControls n N M := by
  intro j hj y hy z hz e
  by_cases b : B j
  · have c := h.2 y hy z hz (fun i hi nb => e i hi (by rintro rfl; exact nb b))
    exact ⟨c j hj,fun _ i hi => c i (hi.trans_lt hj)⟩
  · exact ⟨iff_of_false (mt (h.1 j hj y hy) b) (mt (h.1 j hj z hz) b),
      fun u => (b (h.1 j hj y hy u)).elim⟩

lemma ChangePrefix.unchanged (h : ChangePrefix n N M j y z) (hi : i < n) (e : ¬ M i y) :
    digit i y = digit i z := by
  have b := h.2 i hi
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with f | f <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i y) with g | g <;> simp [e,f,g] at b ⊢

theorem BlockControl.involution (h : BlockControl n N B M) (hn : Exponential n N)
    (hy : y < N) (e : ChangePrefix n N M j y z) (t : ChangePrefix n N M j z a) : a = y := by
  have same := h.2 y hy z e.1 (fun i hi nb => e.unchanged hi (mt (h.1 i hi y hy) nb))
  apply word_ext hn t.1 hy
  intro i hi
  rw [t.2 i hi,e.2 i hi,← same i hi]
  by_cases on : i < j ∧ M i y <;> simp [on]

def BlockShear (n N : V) (M : V → V → Prop) (U : V → V) : Prop :=
  ∀ y < N, ChangePrefix n N M n y (U y)

theorem block_shear_exists (hn : Exponential n N) (dM : Relativized.level.DefinableRel M)
    (h : BlockControl n N B M) :
    ∃ U, Graph₁ U ∧ BlockShear n N M U ∧ ∀ y < N, U (U y) = y := by
  obtain ⟨T,dt,run⟩ := prefix_map hn dM
  exact ⟨T n,matrix_row dt n,fun y _ => run n y,
    fun y hy => h.involution hn hy (run n y) (run n _)⟩

end ShearMap

section ShearComparison

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

lemma apart_join {x : V} (h : ¬ Apart a x y) (k : ¬ Apart b y z) :
    ¬ Apart (a+b) x z := by
  have l := le_of_not_gt fun e => h (.inl e)
  have m := le_of_not_gt fun e => k (.inl e)
  have r := le_of_not_gt fun e => h (.inr e)
  have w := le_of_not_gt fun e => k (.inr e)
  have left : x ≤ z+(a+b) := l.trans ((add_le_add_left m _).trans_eq (by ac_rfl))
  have right : z ≤ x+(a+b) := w.trans ((add_le_add_left r _).trans_eq (by ac_rfl))
  exact fun e => e.elim left.not_gt right.not_gt

lemma Estimates.equivalent {P : V → Prop} (h : Estimates A n N D W r)
    (k : Estimates P n N D W s) (hn : Exponential n N)
    (e : ∀ y < N, A y ↔ P y) : ¬ Apart (n*(D+D)) (W*r n 0) (W*s n 0) :=
  fun hbad => hbad.elim (h.monotone k hn (fun i hi => (e i hi).mp) le_rfl hn.range_pos).not_gt
    (k.monotone h hn (fun i hi => (e i hi).mpr) le_rfl hn.range_pos).not_gt

def HasFamilies (n N D W : V) : Prop :=
  ∀ P : V → V → Prop, Relativized.level.DefinableRel P → ∃ u, FamilyTree P n N N D W u

theorem HasFamilies.controlled (fam : HasFamilies n N D W) (hn : Exponential n N)
    (stable : StableControls n N M) (dM : Relativized.level.DefinableRel M) (dA : Relativized.level.DefinablePred A)
    {U : V → V} (act : BlockShear n N M U)
    (h : Estimates A n N D W r) (k : Estimates (fun y => A (U y)) n N D W s) :
    ¬ Apart ((n+2)*(n*(D+D))) (W*r n 0) (W*s n 0) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨T,dt,run⟩ := prefix_map hn dM
  have := dt.1
  have := dt.2
  obtain ⟨u,trees⟩ := fam (fun i y => A (T i y)) (by definability)
  have start := h.equivalent (trees.2 0 hn.range_pos).1 hn
    (fun y hy => iff_of_eq (congrArg A ((run 0 y).start hn hy).symm))
  have finish := (trees.2 n hn.lt).1.equivalent k hn (fun y hy => by
    have e : T n y = U y := word_ext hn (run n y).1 (act y hy).1
      (fun i hi => ((run n y).2 i hi).trans ((act y hy).2 i hi).symm)
    exact iff_of_eq (congrArg A e))
  have mid := trees.chain hn hn.lt (fun i hi => by
    obtain ⟨a,_,V',action,e⟩ := change_step hn stable run hi
    refine ⟨a,action.equal ?_ hn⟩
    intro y hy
    exact congrArg (fun z => (truthBit (A z) : V)) (e _ hy))
  rw [show (n+2)*(n*(D+D)) = n*(D+D)+n*(n*(D+D))+n*(D+D) by grind]
  exact apart_join (apart_join start mid) finish

end ShearComparison

section ShearCounting

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {i u v : V} {T : V → V → V} {M : V → V → Prop}

lemma HasFamilies.indicator (fam : HasFamilies n N D W) (hn : Exponential n N)
    (dA : Relativized.level.DefinablePred A) : ∃ r, Estimates A n N D W r ∧ SuffixOnly n N r := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨u,h⟩ := fam (fun _ y => A y) (by definability)
  exact ⟨_,h.2 0 hn.range_pos⟩

end ShearCounting

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
