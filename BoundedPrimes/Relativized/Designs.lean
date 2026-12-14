import BoundedPrimes.Relativized.Trees
import BoundedPrimes.Word

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {k Q n K : V}

theorem slot_pack {F : V → V → Prop} [Relativized.level.DefinableRel F]
    (hQ : Exponential k Q) (hK : Exponential (k*n) K)
    (total : ∀ i < n, ∃ y < Q, F i y) :
    ∃ z < K, ∀ i < n, F i (slot k Q z i) := by
  obtain ⟨z, hz, h⟩ := pack_words hQ hK total
  refine ⟨z, hz, ?_⟩
  intro i hi
  obtain ⟨u, hu, he⟩ := place_exists hK hi.le
  rw [slot_eq he]
  exact h i hi u hu he

end

section Rank

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X w M m i j u : V} {r : V → V}

def MaskRank (w m : V) (r : V → V) : Prop := Running w (fun i => digit i m) r

theorem mask_ranks (h : CountRoom X a) (hw : w ≤ (log X)^a) (M : V) :
    ∃ R : V → V → V, Bounded₂ R ∧ Relativized.level.DefinableFunction₂ R ∧ ∀ m < M, MaskRank w m (R m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (fun m i : V => digit i m) := by definability
  have := d.1
  have := d.2
  obtain ⟨R, b, dR, spec⟩ := uniform_sums (f := fun m i => digit i m) (m := M)
    h.pos (c := 0) (cutoff_step h.cutoff_le) hw
    (fun m _ i _ => by simpa using lt_of_le_of_lt (digit_le_one i m) h.large)
  exact ⟨R, b, dR, fun m hm => (spec m hm).1⟩

lemma MaskRank.bound (h : MaskRank w m r) : r w ≤ w := by
  have run : Running w (fun i => digit i m) r := h
  simpa using run.sums.bound (b := 1) (fun i _ => digit_le_one i m)

lemma MaskRank.strict (h : MaskRank w m r) (lt : i < j) (hj : j ≤ w)
    (hit : digit i m = 1) : r i < r j := by
  have run : Running w (fun i => digit i m) r := h
  apply succ_le_iff_lt.mp
  rw [← hit, ← run.next i (lt_of_lt_of_le lt hj)]
  exact run.mono (succ_le_iff_lt.mpr lt) hj

lemma MaskRank.injective (h : MaskRank w m r) (hi : i < w) (hj : j < w)
    (ei : digit i m = 1) (ej : digit j m = 1) (eq : r i = r j) : i = j := by
  rcases lt_trichotomy i j with l | e | l
  · exact ((h.strict l hj.le ei).ne eq).elim
  · exact e
  · exact ((h.strict l hi.le ej).ne eq.symm).elim

theorem MaskRank.surjective (h : MaskRank w m r) (hu : u < r w) :
    ∃ i < w, digit i m = 1 ∧ r i = u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have run : Running w (fun i => digit i m) r := h
  have := run.bounded
  have := run.formula
  suffices ∀ j ≤ w, u < r j → ∃ i < j, digit i m = 1 ∧ r i = u from this w le_rfl hu
  intro j
  induction j using Relativized.succ_induction
  · definability
  case zero => simp [run.zero]
  case succ j ih =>
    intro hj hj'
    have lt := succ_le_iff_lt.mp hj
    by_cases earlier : u < r j
    · obtain ⟨i, hi, hit⟩ := ih lt.le earlier
      exact ⟨i, hi.trans (lt_add_one _), hit⟩
    rw [run.next j lt] at hj'
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one j m) with bit | bit
    · rw [bit, add_zero] at hj'
      exact (earlier hj').elim
    · rw [bit] at hj'
      exact ⟨j, lt_add_one _, bit, le_antisymm (le_of_not_gt earlier) (lt_succ_iff_le.mp hj')⟩

end Rank

section Completions

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X k Q w B C m x y u : V} {r : V → V}

def Fits (k Q w x m y : V) : Prop :=
  ∀ i < w, digit i m ≠ 1 → slot k Q y i = slot k Q x i

def Fills (k Q w x m : V) (r : V → V) (u y : V) : Prop :=
  Fits k Q w x m y ∧
  ∀ i < w, digit i m = 1 → slot k Q y i = slot k Q u (r i)

instance fits_defined (k Q w x : V) : Relativized.level.DefinableRel (Fits k Q w x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Fits
  definability

instance fills_defined [Bounded₁ r] [Relativized.level.DefinableFunction₁ r] (k Q w x m : V) :
    Relativized.level.DefinableRel (Fills k Q w x m r) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Fills
  definability

theorem fill_word [Bounded₁ r] [Relativized.level.DefinableFunction₁ r]
    (hq : Exponential k Q) (hb : Exponential (k*w) B) (x m : V) (u : V) :
    ∃! y, y < B ∧ Fills k Q w x m r u y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun i v => (digit i m ≠ 1 → v = slot k Q x i) ∧
                        (digit i m = 1 → v = slot k Q u (r i))
  have d : Relativized.level.DefinableRel F := by unfold F; definability
  have total (i : V) (_ : i < w) : ∃ v < Q, F i v := by
    by_cases h : digit i m = 1
    · exact ⟨_, slot_lt hq u (r i), by simp [F, h]⟩
    · exact ⟨_, slot_lt hq x i, by simp [F, h]⟩
  obtain ⟨y, hy, hit⟩ := slot_pack hq hb total
  refine ⟨y, ⟨hy, fun i hi => (hit i hi).1, fun i hi => (hit i hi).2⟩, ?_⟩
  rintro z ⟨hz, off, on⟩
  apply slot_ext hq hb hz hy
  intro i hi
  by_cases e : digit i m = 1
  · exact (on i hi e).trans ((hit i hi).2 e).symm
  · exact (off i hi e).trans ((hit i hi).1 e).symm

theorem unfill_word (hq : Exponential k Q) (hr : MaskRank w m r)
    (hc : Exponential (k*r w) C) (hy : Fits k Q w x m y) :
    ∃! u, u < C ∧ Fills k Q w x m r u y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have run : Running w (fun i => digit i m) r := hr
  have := run.bounded
  have := run.formula
  let F := fun j v => ∃ i < w, digit i m = 1 ∧ r i = j ∧ slot k Q y i = v
  have d : Relativized.level.DefinableRel F := by unfold F; definability
  have total (j : V) (hj : j < r w) : ∃ v < Q, F j v := by
    obtain ⟨i, hi, bit, eq⟩ := hr.surjective hj
    exact ⟨_, slot_lt hq y i, i, hi, bit, eq, rfl⟩
  obtain ⟨u, hu, hit⟩ := slot_pack hq hc total
  have on (i : V) (hi : i < w) (bit : digit i m = 1) :
      slot k Q y i = slot k Q u (r i) := by
    obtain ⟨j, hj, bj, e, eq⟩ := hit _ (hr.strict hi le_rfl bit)
    rwa [hr.injective hj hi bj bit e] at eq
  refine ⟨u, ⟨hu, hy, on⟩, ?_⟩
  rintro z ⟨hz, _, on'⟩
  apply slot_ext hq hc hz hu
  intro j hj
  obtain ⟨i, hi, bit, rfl⟩ := hr.surjective hj
  exact (on' i hi bit).symm.trans (on i hi bit)

theorem completion_count (h : CountRoom X a) (hq : Exponential k Q)
    (hb : Exponential (k*w) B) (short : B ≤ (log X)^a) (hr : MaskRank w m r)
    (hc : Exponential (k*r w) C) (x : V) :
    CountOf B (Fits k Q w x m) C := by
  have run : Running w (fun i => digit i m) r := hr
  have := run.bounded
  have := run.formula
  have small := (hc.monotone_le hb (Arithmetic.mul_le_mul_left hr.bound)).trans short
  exact count_image (G := Fills k Q w x m r) h small short
    (fun u _ => fill_word hq hb x m u) (fun _ _ _ _ e => e.1)
    (fun _ _ e => unfill_word hq hr hc e)

end Completions

section Forbidden

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X k Q w M B D e x y m : V} {R : V → V → V}

def Forbidden (R : V → V → V) (k Q w M e x y : V) : Prop :=
  ∃ m < M, R m w + e ≤ w ∧ Fits k Q w x m y

def Agrees (k Q x y i : V) : Prop := slot k Q y i = slot k Q x i

instance agrees_defined (k Q x y : V) : Relativized.level.DefinablePred (Agrees k Q x y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Agrees
  definability

instance forbidden_defined [Bounded₂ R] [Relativized.level.DefinableFunction₂ R] (k Q w M e : V) :
    Relativized.level.DefinableRel (Forbidden R k Q w M e) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Forbidden Fits
  definability

/-- One previous word excludes at most M·D candidates, where M = 2^w
and D = Q^(w-e). The union ranges over all masks, including empty ones. -/
theorem forbidden_count [Bounded₂ R] [Relativized.level.DefinableFunction₂ R]
    (h : CountRoom X a) (hq : Exponential k Q) (hb : Exponential (k*w) B)
    (hd : Exponential (k*(w-e)) D) (he : e ≤ w)
    (short : B ≤ (log X)^a) (hm : M ≤ (log X)^a)
    (rank : ∀ m < M, MaskRank w m (R m)) (x : V) :
    ∃ u ≤ M*D, CountOf B (Forbidden R k Q w M e x) u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let G := fun m y => R m w + e ≤ w ∧ Fits k Q w x m y
  have d : Relativized.level.DefinableRel G := by unfold G; definability
  have f : Relativized.level.DefinablePred (fun y => Forbidden R k Q w M e x y) := by definability
  obtain ⟨u, hu, _⟩ := count_exists (P := fun y => Forbidden R k Q w M e x y) h short
  refine ⟨u, count_cover (G := G) h hm short ?_ hu (fun _ _ hit => hit), hu⟩
  intro m lm
  by_cases b : R m w + e ≤ w
  · have l : R m w ≤ w-e := (add_le_add_iff_right e).mp (by rwa [sub_add_self_of_le he])
    obtain ⟨C, lc, hc⟩ := place_exists hd l
    refine ⟨C, lc, ?_⟩
    simpa only [G, b, true_and] using completion_count h hq hb short (rank m lm) hc x
  · exact ⟨0, Arithmetic.zero_le _, count_none (fun _ _ hit => b hit.1)⟩

/-- The mask of all disagreements certifies the exact complement count. -/
theorem disagreement_count (hm : Exponential w M) (rank : ∀ m < M, MaskRank w m (R m))
    (k Q x y : V) :
    ∃ m < M, Fits k Q w x m y ∧
      ∀ u, CountOf w (Agrees k Q x y) u → R m w + u = w := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let P := fun i => ¬Agrees k Q x y i
  have d : Relativized.level.DefinablePred P := by unfold P; definability
  obtain ⟨m, ⟨lm, spec⟩, _⟩ := bit_comprehension (P := P) hm
  refine ⟨m, lm, fun i hi ne => Classical.byContradiction (fun h => ne ((spec i hi).mpr h)), ?_⟩
  intro u hu
  have run : Running w (fun i => digit i m) (R m) := rank m lm
  have one : Sums w (fun _ => 1) w := by simpa using sum_constant w 1
  apply Sums.unique _ one
  apply (run.sums.add hu).congr
  intro i hi
  by_cases hit : Agrees k Q x y i
  · have bit : digit i m = 0 := (le_one_iff_eq_zero_or_one.mp (digit_le_one i m)).resolve_right
      (fun h => (spec i hi).mp h hit)
    simp [bit, truthBit, hit]
  · simp [truthBit, hit, (spec i hi).mpr hit]

theorem few_agreements (h : CountRoom X a) (hm : Exponential w M)
    (small : M ≤ (log X)^a) (rank : ∀ m < M, MaskRank w m (R m))
    (ok : ¬Forbidden R k Q w M e x y) :
    ∃ u < e, CountOf w (Agrees k Q x y) u := by
  obtain ⟨u, hu, _⟩ := count_exists (P := Agrees k Q x y) h (hm.lt.le.trans small)
  obtain ⟨m, l, fits, exactCount⟩ := disagreement_count hm rank k Q x y
  refine ⟨u, lt_of_not_ge (fun ge => ok ⟨m, l, ?_, fits⟩), hu⟩
  exact le_trans (add_le_add_right ge _) (exactCount u hu).le

end Forbidden

section Greedy

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X n d b B T i z y : V} {F : V → V → Prop}

def Separated (F : V → V → Prop) (b B i z : V) : Prop :=
  ∀ j < i, ∀ l < j, ¬F (slot b B z l) (slot b B z j)

instance separated_defined [Relativized.level.DefinableRel F] (b B : V) :
    Relativized.level.DefinableRel (Separated F b B) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Separated
  definability

lemma Separated.push (prev : Separated F b B i z) (hb : Exponential b B)
    (ht : Exponential (b*i) T) (hz : z < T) (hy : y < B)
    (ok : ∀ l < i, ¬ F (slot b B z l) y) :
    Separated F b B (i+1) (z+T*y) := by
  obtain ⟨_, last, keep⟩ := slot_append hb ht hz hy
  intro j hj l hl
  rcases (lt_succ_iff_le.mp hj).lt_or_eq with h | rfl
  · rw [keep j h, keep l (hl.trans h)]
    exact prev j h l hl
  · rw [last, keep l hl]
    exact ok l hl

theorem greedy_list [Relativized.level.DefinableRel F] (h : CountRoom X a)
    (hb : Exponential b B) (ht : Exponential (b*n) T)
    (hn : n ≤ (log X)^a) (short : B ≤ (log X)^a)
    (bad : ∀ x < B, ∃ u ≤ d, CountOf B (F x) u) (space : n*d < B) :
    ∃ z < T, Separated F b B n z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∀ i ≤ n, ∀ L ≤ T, Exponential (b*i) L →
      ∃ z < L, Separated F b B i z from this n le_rfl T le_rfl ht
  intro i
  induction i using Relativized.succ_induction
  · definability
  case zero =>
    intro _ L _ he
    exact ⟨0, he.range_pos, fun j hj => False.elim (hj.not_ge (Arithmetic.zero_le j))⟩
  case succ i ih =>
    intro hi L _ he
    have le := (succ_le_iff_lt.mp hi).le
    obtain ⟨U, lu, pu⟩ := place_exists ht le
    obtain ⟨z, hz, prev⟩ := ih le U lu pu
    let G := fun j y => F (slot b B z j) y
    have dg : Relativized.level.DefinableRel G := by unfold G; definability
    have low : i*d < B := lt_of_le_of_lt (Arithmetic.mul_le_mul_right le) space
    obtain ⟨y, hy, ok⟩ := avoid_cover (G := G) h (le.trans hn) short
      (fun j _ => bad _ (slot_lt hb z j)) low
    rw [he.uniq (next_place pu hb)]
    exact ⟨_, pack_lt hz hy, prev.push hb pu hz hy ok⟩

/-- The selected list can be fixed canonically by bounded minimization. -/
def FirstSeparated (F : V → V → Prop) (b B n T z : V) : Prop :=
  z < T ∧ Separated F b B n z ∧ ∀ y < z, ¬Separated F b B n y

instance firstSeparated_defined [Relativized.level.DefinableRel F] (b B n T : V) :
    Relativized.level.DefinablePred (FirstSeparated F b B n T) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold FirstSeparated
  definability

theorem first_separated [Relativized.level.DefinableRel F] (hit : ∃ z < T, Separated F b B n z) :
    ∃! z, FirstSeparated F b B n T z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun z => Separated F b B n z) := by definability
  obtain ⟨v, hv, h⟩ := hit
  obtain ⟨z, hz, least⟩ := Relativized.least_number d (x := v) h
  have le : z ≤ v := le_of_not_gt (fun l => least v l h)
  refine ⟨z, ⟨lt_of_le_of_lt le hv, hz, least⟩, ?_⟩
  rintro y ⟨_, hy, first⟩
  exact le_antisymm (le_of_not_gt (fun l => first z l hz)) (le_of_not_gt (fun l => least y l hy))

end Greedy

section Design

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X k Q w M B D e n T : V}

def Common (S : V → V → V) (w j l i : V) : Prop := ∃ v < w, S j i = S l v

structure Design (n w t e : V) (S : V → V → V) : Prop where
  bounded : Bounded₂ S
  formula : Relativized.level.DefinableFunction₂ S
  positions : ∀ j < n, Positions (S j) w t
  small : ∀ j < n, ∀ l < j, ∃ u < e, CountOf w (Common S w j l) u

def graphSet (Q : V) (f : V → V → V) (j i : V) := i*Q + f j i

lemma graph_eq {i v x y : V} (hx : x < Q) (hy : y < Q) :
    i*Q + x = v*Q + y ↔ i = v ∧ x = y := by
  constructor
  · intro eq
    have e : i = v := by
      have h := congrArg (fun z => z / Q) eq
      simpa only [div_mul_add _ _ hx, div_mul_add _ _ hy] using h
    subst v
    exact ⟨rfl, add_left_cancel eq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem graph_design {f : V → V → V} [Bounded₂ f] [Relativized.level.DefinableFunction₂ f]
    (range : ∀ j < n, ∀ i < w, f j i < Q)
    (few : ∀ j < n, ∀ l < j, ∃ u < e, CountOf w (fun i => f j i = f l i) u) :
    Design n w (w*Q) e (graphSet Q f) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (graphSet Q f) := by unfold graphSet; definability
  refine ⟨d.1, d.2, ?_, ?_⟩
  · intro j hj
    constructor
    · intro i hi
      have h := pack_lt (range j hj i hi) hi
      simpa only [graphSet, mul_comm, add_comm] using h
    · intro i hi v hv eq
      exact ((graph_eq (range j hj i hi) (range j hj v hv)).mp eq).1
  · intro j hj l hl
    obtain ⟨u, hu, count⟩ := few j hj l hl
    refine ⟨u, hu, Sums.congr count ?_⟩
    intro i hi
    have iff : (f j i = f l i) ↔ Common (graphSet Q f) w j l i := by
      constructor
      · intro eq
        exact ⟨i, hi, by simp only [graphSet, eq]⟩
      · rintro ⟨v, hv, eq⟩
        obtain ⟨rfl, e'⟩ := (graph_eq (range j hj i hi) (range l (hl.trans hj) v hv)).mp eq
        exact e'
    exact congrArg truthBit (propext iff)

noncomputable def wordSets (k Q w B z : V) :=
  graphSet Q (fun j => slot k Q (slot (k*w) B z j))

/-- The first design with explicit witnesses. B = Q^w, M = 2^w,
D = Q^(w-e), T = B^n. No count is taken over possible lists. -/
theorem first_design_explicit (h : CountRoom X a)
    (hq : Exponential k Q) (hb : Exponential (k*w) B)
    (hm : Exponential w M) (hd : Exponential (k*(w-e)) D)
    (ht : Exponential (k*w*n) T) (he : e ≤ w)
    (short : B ≤ (log X)^a) (masks : M ≤ (log X)^a) (rows : n ≤ (log X)^a)
    (space : n*(M*D) < B) :
    ∃ z < T, Design n w (w*Q) e (wordSets k Q w B z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨R, _, _, rank⟩ := mask_ranks h (hm.lt.le.trans masks) M
  let F := Forbidden R k Q w M e
  have bad (x : V) (_ : x < B) : ∃ u ≤ M*D, CountOf B (F x) u :=
    forbidden_count h hq hb hd he short masks rank x
  obtain ⟨z, ⟨hz, prev, _⟩, _⟩ := first_separated (greedy_list h hb ht rows short bad space)
  let f := fun j => slot k Q (slot (k*w) B z j)
  have d : Graph₂ f := by unfold f; definability
  have := d.1
  have := d.2
  refine ⟨z, hz, graph_design (f := f) (fun _ _ _ _ => slot_lt hq _ _) ?_⟩
  intro j hj l hl
  exact few_agreements h hm masks rank (prev j hj l hl)

end Design

section DesignBounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {H L U n w e k K M Q B D E : V}

/-- L is the ceiling of log₂ H for H > 1. -/
noncomputable def ceilingLog (H : V) := log (H - 1) + 1

lemma ceiling_spec (hH : 1 < H) :
    ∃ U, Exponential (ceilingLog H) U ∧ H ≤ U ∧ U ≤ 2*H := by
  have h : 0 < H-1 := lt_of_not_ge (fun le => hH.not_ge
    (sub_eq_zero_iff_le.mp (le_antisymm le (Arithmetic.zero_le _))))
  obtain ⟨v, l, hv, lt⟩ := log_pos h
  have b := succ_le_iff_lt.mpr lt
  rw [sub_add_self_of_le hH.le] at b
  exact ⟨_, hv.succ, b, Arithmetic.mul_le_mul_left (l.trans (sub_le_self _ _))⟩

lemma standard_power (k : ℕ) : Exponential (k : V) ((2^k : ℕ) : V) := by
  simpa using power_scale (V := V) Exponential.exponential_one_two k

lemma cube_lengths (hn : 1 ≤ n) (size : n^3 ≤ H) : n ≤ H ∧ n^2 ≤ H := by
  have le : n^2 ≤ H := le_trans (pow_le_pow_right₀ hn (by decide : 2 ≤ 3)) size
  exact ⟨le_trans (by simpa only [pow_one] using
    (pow_le_pow_right₀ hn (by decide : 1 ≤ 2))) le, le⟩

lemma quarter_bounds (big : 4 ≤ L) (he : e = L/4) :
    1 ≤ e ∧ 4*e ≤ L ∧ L < 4*2*e := by
  subst e
  have h := div_monotone big 4
  rw [div_self zero_lt_four] at h
  refine ⟨h, mul_div_le _ _, lt_of_lt_of_le (lt_mul_div L zero_lt_four) ?_⟩
  rw [mul_assoc, two_mul]
  exact Arithmetic.mul_le_mul_left (add_le_add_right h _)

/-- The table bound from (3) in integral form. -/
theorem first_table (hu : Exponential L U) (cap : U ≤ 2*H)
    (big : 4 ≤ L) (size : n^3 ≤ H) (he : e = L/4) (pe : Exponential e E) :
    (n*E)^3 ≤ H^2 := by
  obtain ⟨pos, le, _⟩ := quarter_bounds big he
  have l : e+e+e+1 ≤ L := by
    refine le_trans (add_le_add_right pos _) (le_trans ?_ le)
    rw [← two_mul_two_eq_four, mul_assoc, two_mul, two_mul, add_assoc]
  have p := ((pe.add_mul pe).add_mul pe).succ.monotone_le hu l
  have e3 : E^3 ≤ H := by
    rw [pow_succ, sq]
    exact (mul_le_mul_iff_right₀ zero_lt_two).mp (p.trans cap)
  rw [mul_pow, sq H]
  exact (Arithmetic.mul_le_mul_right size).trans (Arithmetic.mul_le_mul_left e3)

lemma agreement_cost (big : 4 ≤ L) (wide : w ≤ K*L) (he : e = L/4)
    (bits : k = (K+2)*(4*2)) : L + w < k*e := by
  have h := (quarter_bounds big he).2.2
  calc
    L+w ≤ L+K*L := add_le_add_right wide _
    _ = (K+1)*L := by rw [add_mul, one_mul, add_comm]
    _ ≤ (K+2)*L := Arithmetic.mul_le_mul_right (add_le_add_right one_lt_two.le _)
    _ < (K+2)*(4*2*e) :=
      mul_lt_mul_of_pos_left h (lt_of_lt_of_le zero_lt_two le_add_self)
    _ = k*e := by rw [bits, ← mul_assoc]

/-- More candidates than the union bound for all previous words. -/
theorem first_room (hu : Exponential L U) (hn : n ≤ U)
    (hm : Exponential w M) (hb : Exponential (k*w) B)
    (hd : Exponential (k*(w-e)) D) (ew : e ≤ w) (cost : L+w < k*e) :
    n*(M*D) < B := by
  have l : L+w+k*(w-e) < k*w := by
    refine lt_of_lt_of_eq (add_lt_add_left cost _) ?_
    rw [← mul_add, add_tsub_self_of_le ew]
  rw [← mul_assoc]
  exact lt_of_le_of_lt (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right hn))
    (((hu.add_mul hm).add_mul hd).monotone hb l)

/-- The full list fits in H bits. The hypothesis on the fourth power
will follow from the numerical cutoff for the ceiling logarithm. -/
theorem first_list_bound (cap : U ≤ 2*H) (fourth : L^4 ≤ U)
    (wide : w ≤ K*L) (small : 2*(k*K) ≤ L) (size : n^2 ≤ H) :
    k*w*n ≤ H := by
  let g := k*K
  have lg : g ≤ L := le_trans le_two_mul_left small
  have sqg : 2*g*g ≤ L*L :=
    (Arithmetic.mul_le_mul_right small).trans (Arithmetic.mul_le_mul_left lg)
  have bound : 2*(g*L)^2 ≤ 2*H := calc
    2*(g*L)^2 = 2*g*g * L^2 := by rw [mul_pow, sq g, ← mul_assoc, ← mul_assoc]
    _ ≤ L*L * L^2 := Arithmetic.mul_le_mul_right sqg
    _ = L^4 := by rw [← sq, ← pow_add]
    _ ≤ 2*H := fourth.trans cap
  have b : (g*L)^2 ≤ H := (mul_le_mul_iff_right₀ zero_lt_two).mp bound
  have kw : k*w ≤ g*L := by
    unfold g
    rw [mul_assoc]
    exact Arithmetic.mul_le_mul_left wide
  apply Arithmetic.sq_le_sq.mp
  rw [mul_pow, sq H]
  exact (Arithmetic.mul_le_mul_right ((Arithmetic.sq_le_sq.mpr kw).trans b)).trans
    (Arithmetic.mul_le_mul_left size)

/-- An available power at the ceiling logarithm yields powers at all
smaller multiples of that logarithm by a standard integer. -/
theorem scaled_length (hu : Exponential L U) (cap : U ≤ 2*H)
    (hH : 2 ≤ H) (p : ℕ) {j : V} (l : j ≤ L*(p : V)) :
    ∃ B, Exponential j B ∧ B ≤ H^(2*p) := by
  obtain ⟨b, ⟨lb, hp⟩, _⟩ := power_initial_segment (power_scale hu p) l
  have le : U ≤ H^2 := by
    rw [sq]
    exact cap.trans (Arithmetic.mul_le_mul_right hH)
  refine ⟨b, hp, lb.trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (Arithmetic.zero_le _) le p

end DesignBounds

section FirstSizes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X L U n w e k K Q : V} {p : ℕ}

structure FirstSizes (X L n w k Q e : V) (p : ℕ) : Prop where
  table : ∃ E, Exponential e E ∧ (n*E)^3 ≤ (log X)^2
  length : w*Q ≤ L*(p : V)
  seeds : ∃ S, Exponential (w*Q) S ∧ S ≤ (log X)^(2*p)
  codes : ∃ B, Exponential (k*w) B ∧ B ≤ (log X)^(2*p) ∧
    ∃ T ≤ X, Exponential (k*w*n) T ∧ ∃ z < T, Design n w (w*Q) e (wordSets k Q w B z)

/-- The hypotheses here involve only the working lengths and their
standard coefficients. In particular no power witness for the whole
list or for the seed has to be provided. -/
theorem first_at_ceiling (room : CountRoom X (2*p)) (hH : 2 ≤ log X)
    (hu : Exponential L U) (low : log X ≤ U) (cap : U ≤ 2*log X)
    (big : 4 ≤ L) (fourth : L^4 ≤ U) (small : 2*(k*K) ≤ L)
    (bits : k = (K+2)*(4*2)) (hq : Exponential k Q) (scale : (p : V) = K*Q)
    (base : L ≤ w) (wide : w ≤ K*L) (he : e = L/4)
    (hn : 1 ≤ n) (size : n^3 ≤ log X) :
    FirstSizes X L n w k Q e p := by
  obtain ⟨le, sqn⟩ := cube_lengths hn size
  have ew : e ≤ w := by rw [he]; exact (div_le _ _).trans base
  have bound : w*Q ≤ L*(p : V) := by
    rw [scale, ← mul_assoc, mul_comm L K]
    exact Arithmetic.mul_le_mul_right wide
  have long : k*w ≤ L*(p : V) := by
    apply le_trans _ bound
    rw [mul_comm k w]
    exact Arithmetic.mul_le_mul_left hq.lt.le
  obtain ⟨B, hb, short⟩ := scaled_length hu cap hH p long
  have kpos : 0 < k := by
    rw [bits]
    exact mul_pos (lt_of_lt_of_le zero_lt_two le_add_self) (mul_pos zero_lt_four zero_lt_two)
  obtain ⟨M, ⟨lm, hm⟩, _⟩ := power_initial_segment hb (le_mul_self_of_pos_left kpos)
  obtain ⟨D, _, hd⟩ := place_exists hb (sub_le_self w e)
  obtain ⟨E, ⟨_, pe⟩, _⟩ := power_initial_segment hm ew
  have rows := ((le.trans low).trans (hu.monotone_le hm base)).trans (lm.trans short)
  have cost := agreement_cost big wide he bits
  have space := first_room hu (le.trans low) hm hb hd ew cost
  have list := first_list_bound cap fourth wide small sqn
  obtain ⟨b, lb, hex, _⟩ := log_pos room.pos
  obtain ⟨T, ⟨lt, ht⟩, _⟩ := power_initial_segment hex list
  exact ⟨⟨E, pe, first_table hu cap big size he pe⟩, bound, scaled_length hu cap hH p bound,
    B, hb, short, T, lt.trans lb, ht, first_design_explicit room hq hb hm hd ht ew
      short (lm.trans short) rows space⟩

end FirstSizes

section FirstPass

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

def firstBits (K : ℕ) := (K+2)*(4*2)
def firstAlphabet (K : ℕ) := 2 ^ firstBits K
def firstScale (K : ℕ) := K * firstAlphabet K

def firstFloor (K : ℕ) := 4 + 4*(2*4+4) + 2*(firstBits K * K)
def firstThreshold (K : ℕ) := 2 + 2 ^ firstFloor K + cutoff (2*firstScale K) 1

variable {X w n H L U : V}

lemma first_floor (K : ℕ) (hu : Exponential L U) (le : (firstFloor K : V) ≤ L) :
    4 ≤ L ∧ L^4 ≤ U ∧ 2*((firstBits K : V)*(K : V)) ≤ L := by
  have b : (4 : V) + 4*(2*4+4) + 2*((firstBits K : V)*(K : V)) ≤ L := by
    simpa only [firstFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using le
  have s := le_trans le_self_add b
  refine ⟨le_trans le_self_add s, ?_, le_trans le_add_self b⟩
  apply le_of_lt (polynomial_lt_power hu 4 (by decide) _)
  simpa only [Nat.cast_ofNat] using le_trans le_add_self s

lemma first_threshold (K : ℕ) (big : (firstThreshold K : V) ≤ log X) :
    2 ≤ log X ∧ CountRoom X (2*firstScale K) ∧
    ∃ U, Exponential (ceilingLog (log X)) U ∧ log X ≤ U ∧ U ≤ 2*log X ∧
      (firstFloor K : V) ≤ ceilingLog (log X) := by
  have h : (2 : V) + ((2 ^ firstFloor K : ℕ) : V) + (cutoff (2*firstScale K) 1 : V) ≤ log X := by
    simpa only [firstThreshold, Nat.cast_add, Nat.cast_ofNat] using big
  have hH : 2 ≤ log X := le_trans le_self_add (le_trans le_self_add h)
  have gt := lt_of_lt_of_le one_lt_two hH
  obtain ⟨U, hu, low, cap⟩ := ceiling_spec gt
  have fl : ((2 ^ firstFloor K : ℕ) : V) ≤ U :=
    le_trans le_add_self (le_trans le_self_add (h.trans low))
  exact ⟨hH, ⟨lt_of_lt_of_le gt (log_le_self _), le_trans le_add_self h⟩,
    U, hu, low, cap, ((standard_power (firstFloor K)).monotone_le_iff hu).mpr fl⟩

/-- The first design exists for n³ ≤ H and L ≤ w ≤ K L, with H = log X,
L = ceilingLog H and e = L/4. The list code is below X, the seed space
is short and the cube of the table size is at most H². -/
theorem first_design (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X) :
    CountRoom X (2*firstScale K) ∧
    FirstSizes X (ceilingLog (log X)) n w (firstBits K : V) (firstAlphabet K : V)
      (ceilingLog (log X)/4) (firstScale K) := by
  obtain ⟨hH, room, U, hu, low, cap, fl⟩ := first_threshold K big
  obtain ⟨large, fourth, small⟩ := first_floor K hu fl
  have bits : (firstBits K : V) = ((K : V)+2)*(4*2) := by
    simp only [firstBits, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have scale : (firstScale K : V) = (K : V)*(firstAlphabet K : V) :=
    Nat.cast_mul _ _
  exact ⟨room, first_at_ceiling room hH hu low cap large fourth small bits
    (standard_power (firstBits K)) scale base wide rfl hn size⟩

end FirstPass

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
