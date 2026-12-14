import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.CountingTrees
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.ShortIteration
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Basic
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.ShortSum

/-! # Relativized designs

Designs, schedules and cubic designs over the language with one extra predicate, and the resulting pass formula. -/

/-! ## Designs -/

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

/-! ## Schedules -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section SlotFormula

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc eval_embed

private theorem built {n : ℕ} (φ : 𝚺ᴬ₀.Semisentence n) :
    ℬ[<, lang].Hierarchy 𝚺 0 (Semiformula.lMap embed (Rewriting.emb φ.val : ArithmeticSemiformula ℕ n)) :=
  lift_bounded (by simp)

attribute [local simp] built

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

def dropFormula : Semiformula lang ℕ 3 :=
  “y z i. (∃ u <⁺ z, !(Semiformula.lMap embed exponentialDef.val) i u ∧ !(Semiformula.lMap embed divDef.val) y z u) ∨
    ((¬∃ u <⁺ z, !(Semiformula.lMap embed exponentialDef.val) i u) ∧ y = 0)”

def symbolFormula : Semiformula lang ℕ 5 :=
  “y k Q z i. ∃ v <⁺ z, !dropFormula v z (k*i) ∧ !(Semiformula.lMap embed remDef.val) y v Q”

def equalSymbol : Semiformula lang ℕ 5 :=
  “k Q x y i. ∃ v <⁺ x, !symbolFormula v k Q x i ∧ !symbolFormula v k Q y i”

def agreeBit : Semiformula lang ℕ 2 :=
  “i v. (v = 1 ∧ !equalSymbol &0 &1 &2 &3 i) ∨
    (v = 0 ∧ ¬!equalSymbol &0 &1 &2 &3 i)”

theorem symbol_bounded : ℬ[<, lang].Hierarchy 𝚺 0 symbolFormula := by
  simp [symbolFormula, dropFormula, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem agreeBit_bounded : ℬ[<, lang].Hierarchy 𝚺 0 agreeBit := by
  simp [agreeBit, equalSymbol, symbol_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

lemma drop_le (z i : V) : dropBits z i ≤ z := by
  rcases (drop_graph z i _).mp rfl with ⟨_, _, _, eq⟩ | ⟨_, eq⟩ <;> simp [eq]

lemma slot_le (k Q z i : V) : slot k Q z i ≤ z :=
  (mod_le _ _).trans (drop_le z (k*i))

lemma eval_dropFormula (v : Fin 3 → V) (env : ℕ → V) :
    dropFormula.Eval v env ↔ v 0 = dropBits (v 1) (v 2) := by
  simp [dropFormula, Semiformula.eval_substs, drop_graph, ShiftValue, lt_succ_iff_le]

theorem eval_symbolFormula (v : Fin 5 → V) (env : ℕ → V) :
    symbolFormula.Eval v env ↔ v 0 = slot (v 1) (v 2) (v 3) (v 4) := by
  simp [symbolFormula, Semiformula.eval_substs, eval_dropFormula, slot, drop_le, lt_succ_iff_le]

lemma eval_equalSymbol (v : Fin 5 → V) (env : ℕ → V) :
    equalSymbol.Eval v env ↔ Agrees (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [equalSymbol, Semiformula.eval_substs, eval_symbolFormula, Agrees, lt_succ_iff_le]
  intro h
  rw [h]
  exact slot_le _ _ _ _

theorem eval_agreeBit (k Q x y i v : V) (env : ℕ → V) :
    agreeBit.Eval ![i,v] (k :>ₙ Q :>ₙ x :>ₙ y :>ₙ env) ↔
      v = truthBit (Agrees k Q x y i) := by
  by_cases h : Agrees k Q x y i <;>
    simp [agreeBit, eval_equalSymbol, Semiformula.eval_substs, truthBit, h]

end SlotFormula

section CountFormula

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X w : V} {P : V → Prop}

section
variable {F A : V → V → Prop} {B N m y : V}

theorem prefix_agree {A' : V → V → Prop}
    [Relativized.level.DefinableRel A] [Relativized.level.DefinableRel A']
    (p : PrefixSum F N B A) (q : PrefixSum F N B A') (rows : Entries F N B)
    (hm : m ≤ N) {y' : V} (hy : A m y) (hy' : A' m y') : y = y' := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∃ z ≤ m * B, A m z ∧ A' m z by
    obtain ⟨z, _, h, h'⟩ := this
    exact ((p.total m hm).unique hy h).trans ((q.total m hm).unique h' hy')
  clear hy hy'
  revert hm
  induction m using Relativized.succ_induction
  · definability
  case zero => exact fun _ => ⟨0, Arithmetic.zero_le _, p.zero, q.zero⟩
  case succ m ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨z, _, hit, hit'⟩ := ih lt.le
    obtain ⟨v, ⟨hv, hf⟩, _⟩ := rows m lt
    have e := p.next m lt v hv hf z hit
    exact ⟨_, prefix_bound p rows h e, e, q.next m lt v hv hf z hit'⟩

end

/-- The algorithmic sum graph for an indicator agrees with CountOf. -/
theorem counted_iff [Relativized.level.DefinablePred P]
    {φ : Semiformula lang ℕ 2} (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ)
    (env : ℕ → V) (eq : ∀ i v, φ.Eval ![i,v] env ↔ v = truthBit (P i))
    (h : CountRoom X a) (short : w ≤ (log X)^a) (u : V) :
    PolySum (fun i v => φ.Eval ![i,v] env) a 0 X w u ↔ CountOf w P u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have input : Entries (fun i v => φ.Eval ![i,v] env) w (X^(0+1 : ℕ)) := by
    intro i _
    exact ⟨_, ⟨h.bit (P i), (eq i _).mpr rfl⟩, fun _ e => (eq i _).mp e.2⟩
  have core := (poly_correct hφ env h.pos (cutoff_step (c := 0) h.cutoff_le) short input).1
  have := poly_uniform hφ a 0 X env
  obtain ⟨_, ⟨R, hr, rfl⟩, _⟩ := count_exists (P := P) h short
  have := hr.bounded
  have := hr.formula
  have dr : Relativized.level.DefinableRel (fun i v => v = R i) := by definability
  have alt : PrefixSum (fun i v => φ.Eval ![i,v] env) w (X^(0+1 : ℕ)) (fun i v => v = R i) := by
    refine ⟨fun i _ => ⟨R i, rfl, fun _ e => e⟩, hr.zero.symm, ?_⟩
    rintro i hi x _ hit _ rfl
    rw [hr.next i hi, (eq i x).mp hit]
  have same (y : V) (hy : PolySum (fun i v => φ.Eval ![i,v] env) a 0 X w y) : y = R w :=
    prefix_agree core alt input le_rfl hy rfl
  constructor
  · intro hu
    rw [same _ hu]
    exact hr.sums
  · intro hu
    obtain ⟨y, hy⟩ := (core.total w le_rfl).exists
    rwa [Sums.unique hu hr.sums, ← same _ hy]

def agreementFormula (a : ℕ) : Semiformula lang ℕ 7 :=
  “k Q x y X w u. !(expose (expose (expose (expose (polyFormula agreeBit a 0)))))
    y x Q k X w u”

theorem agreement_bounded (a : ℕ) : ℬ[<, lang].Hierarchy 𝚺 0 (agreementFormula a) := by
  simp [agreementFormula, poly_bounded agreeBit_bounded]

theorem eval_agreementFormula (h : CountRoom X a) (short : w ≤ (log X)^a)
    (k Q x y u : V) (env : ℕ → V) :
    (agreementFormula a).Eval ![k,Q,x,y,X,w,u] env ↔ CountOf w (Agrees k Q x y) u := by
  simp only [agreementFormula, Semiformula.eval_substs]
  simpa [eval_expose, eval_polyFormula, Matrix.comp_vecCons''] using
    counted_iff (P := Agrees k Q x y) agreeBit_bounded
      (k :>ₙ Q :>ₙ x :>ₙ y :>ₙ env) (fun i v => eval_agreeBit k Q x y i v env) h short u

end CountFormula

section ListFormula

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X k Q w n B e z : V}

def ListOK (k Q w n B e z : V) : Prop :=
  ∀ j < n, ∀ l < j, ∃ u < e, CountOf w
    (Agrees k Q (slot (k*w) B z l) (slot (k*w) B z j)) u

def listFormula (a : ℕ) : Semiformula lang ℕ 8 :=
  “X k Q w n B e z. ∀ j < n, ∀ l < j, ∃ u < e,
    ∃ x <⁺ z, !symbolFormula x (k*w) B z l ∧
    ∃ y <⁺ z, !symbolFormula y (k*w) B z j ∧
    !(agreementFormula a) k Q x y X w u”

theorem list_bounded (a : ℕ) : ℬ[<, lang].Hierarchy 𝚺 0 (listFormula a) := by
  simp [listFormula, symbol_bounded, agreement_bounded]

theorem eval_listFormula (h : CountRoom X a) (short : w ≤ (log X)^a)
    (k Q n B e z : V) (env : ℕ → V) :
    (listFormula a).Eval ![X,k,Q,w,n,B,e,z] env ↔ ListOK k Q w n B e z := by
  simp [listFormula, Semiformula.eval_substs, Matrix.comp_vecCons'', eval_symbolFormula, slot_le, lt_succ_iff_le,
    eval_agreementFormula h short, ListOK]

theorem list_definable (h : CountRoom X a) (short : w ≤ (log X)^a) (k Q n B e : V) :
    Relativized.level.DefinablePred (ListOK k Q w n B e) := by
  let ψ : Semiformula lang ℕ 1 := “z. !(listFormula a) &0 &1 &2 &3 &4 &5 &6 z”
  have hd : ℬ[<, lang].Hierarchy 𝚺 0 ψ := by simp [ψ, list_bounded]
  let env : ℕ → V := X :>ₙ k :>ₙ Q :>ₙ w :>ₙ n :>ₙ B :>ₙ e :>ₙ (fun _ => 0)
  apply (Bounding.definablePred_of_hierarchy hd env).of_iff
  intro v
  have E₀ : env 0 = X := rfl
  have E₁ : env 1 = k := rfl
  have E₂ : env 2 = Q := rfl
  have E₃ : env 3 = w := rfl
  have E₄ : env 4 = n := rfl
  have E₅ : env 5 = B := rfl
  have E₆ : env 6 = e := rfl
  simp [ψ, Semiformula.eval_substs, Matrix.comp_vecCons'', E₀, E₁, E₂, E₃, E₄, E₅, E₆, eval_listFormula h short]

lemma common_iff_agree (hq : Exponential k Q) (j l : V) {i : V} (hi : i < w) :
    Common (wordSets k Q w B z) w j l i ↔
      Agrees k Q (slot (k*w) B z l) (slot (k*w) B z j) i := by
  constructor
  · rintro ⟨v, _, h⟩
    unfold wordSets graphSet at h
    obtain ⟨rfl, e'⟩ := (graph_eq (slot_lt hq _ _) (slot_lt hq _ _)).mp h
    exact e'
  · intro h
    refine ⟨i, hi, ?_⟩
    exact congrArg (fun y => i*Q+y) h

theorem list_iff_design (hq : Exponential k Q) :
    ListOK k Q w n B e z ↔ Design n w (w*Q) e (wordSets k Q w B z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor
  · intro ok
    let f := fun j => slot k Q (slot (k*w) B z j)
    have d : Graph₂ f := by unfold f; definability
    have := d.1
    have := d.2
    exact graph_design (f := f) (fun _ _ _ _ => slot_lt hq _ _) ok
  · intro good j hj l hl
    obtain ⟨u, hu, count⟩ := good.small j hj l hl
    exact ⟨u, hu, Sums.congr count (fun _ hi =>
      congrArg truthBit (propext (common_iff_agree hq j l hi)))⟩

end ListFormula

section ChooseDesign

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc eval_embed built

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X k Q w n B e z : V}

def Chosen (X k Q w n e B z : V) : Prop :=
  B ≤ X ∧ Exponential (k*w) B ∧
  (∃ T ≤ X, Exponential (k*w*n) T ∧ z < T) ∧
  ListOK k Q w n B e z ∧ ∀ y < z, ¬ListOK k Q w n B e y

def chosenFormula (a : ℕ) : Semiformula lang ℕ 8 :=
  “X k Q w n e B z. B < X + 1 ∧ !(Semiformula.lMap embed exponentialDef.val) (k*w) B ∧
    (∃ T <⁺ X, !(Semiformula.lMap embed exponentialDef.val) (k*w*n) T ∧ z < T) ∧
    !(listFormula a) X k Q w n B e z ∧
    ∀ y < z, ¬!(listFormula a) X k Q w n B e y”

theorem chosen_bounded (a : ℕ) : ℬ[<, lang].Hierarchy 𝚺 0 (chosenFormula a) := by
  simp [chosenFormula, list_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem eval_chosenFormula (h : CountRoom X a) (short : w ≤ (log X)^a)
    (k Q n e B z : V) (env : ℕ → V) :
    (chosenFormula a).Eval ![X,k,Q,w,n,e,B,z] env ↔ Chosen X k Q w n e B z := by
  simp [chosenFormula, Semiformula.eval_substs, Matrix.comp_vecCons'',
    eval_listFormula h short, Chosen, le_iff_lt_succ]

theorem Chosen.unique {C y : V} (h : Chosen X k Q w n e B z)
    (g : Chosen X k Q w n e C y) : C = B ∧ y = z := by
  have eq := g.2.1.uniq h.2.1
  subst C
  exact ⟨rfl, le_antisymm (le_of_not_gt (fun l => g.2.2.2.2 _ l h.2.2.2.1))
    (le_of_not_gt (fun l => h.2.2.2.2 _ l g.2.2.2.1))⟩

theorem Chosen.design (h : Chosen X k Q w n e B z) (hq : Exponential k Q) :
    Design n w (w*Q) e (wordSets k Q w B z) :=
  (list_iff_design hq).mp h.2.2.2.1

theorem choose_design {p : ℕ} {L : V} (room : CountRoom X (2*p)) (kp : 0 < k)
    (hq : Exponential k Q) (sz : FirstSizes X L n w k Q e p) :
    w ≤ (log X)^(2*p) ∧
    ∃ B ≤ X, ∃ z < X, Chosen X k Q w n e B z ∧
      ∀ C ≤ X, ∀ y < X, Chosen X k Q w n e C y → C = B ∧ y = z := by
  obtain ⟨B, hb, bound, T, lt, ht, v, lv, good⟩ := sz.codes
  have short : w ≤ (log X)^(2*p) :=
    (le_mul_self_of_pos_left kp).trans (hb.lt.le.trans bound)
  have lim := (short_lt room.pos room.cutoff_le bound).le
  have d := list_definable room short k Q n B e
  obtain ⟨z, hz, least⟩ := Relativized.least_number d (x := v) ((list_iff_design hq).mpr good)
  have l : z < T := lt_of_le_of_lt (le_of_not_gt (fun h => least v h
    ((list_iff_design hq).mpr good))) lv
  have chosen : Chosen X k Q w n e B z := ⟨lim, hb, ⟨T, lt, ht, l⟩, hz, least⟩
  exact ⟨short, B, lim, z, lt_of_lt_of_le l lt, chosen, fun _ _ _ _ => chosen.unique⟩

end ChooseDesign

section PositionFormula

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X k Q w n B e z : V}

/-- Inputs of the first pass made available at one common scale. -/
structure InitialPass (X k Q n w e B z S N : V) (a : ℕ) : Prop where
  room : CountRoom X a
  chosen : Chosen X k Q w n e B z
  design : Design n w (w*Q) e (wordSets k Q w B z)
  seed : Exponential (w*Q) S
  short : S ≤ (log X)^a
  output : Exponential n N
  output_le : N ≤ X
  width : w ≤ (log X)^a
  masks : ∃ M ≤ S, Exponential w M

/-- The mask space and output space are supplied by available powers. -/
theorem initial_pass (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X) :
    ∃ B z S N, InitialPass X (firstBits K : V) (firstAlphabet K : V) n w
      (ceilingLog (log X)/4) B z S N (2*firstScale K) := by
  obtain ⟨room, sz⟩ := first_design K big base wide hn size
  have pos : 0 < (firstBits K : V) := by
    simp only [firstBits, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact mul_pos (lt_of_lt_of_le zero_lt_two le_add_self) (mul_pos zero_lt_four zero_lt_two)
  have hq := standard_power (V := V) (firstBits K)
  obtain ⟨short, B, _, z, _, chosen, _⟩ := choose_design room pos hq sz
  obtain ⟨S, ps, ls⟩ := sz.seeds
  obtain ⟨U, lu, pu, _⟩ := log_pos room.pos
  obtain ⟨N, ⟨ln, pn⟩, _⟩ := power_initial_segment pu (cube_lengths hn size).1
  obtain ⟨M, ⟨lm, pm⟩, _⟩ := power_initial_segment ps (le_mul_self_of_pos_right hq.range_pos)
  exact ⟨B, z, S, N, room, chosen, chosen.design hq, ps, ls, pn, ln.trans lu,
    short, M, lm, pm⟩

end PositionFormula

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Cubic Design -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section Cubic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {x r s t u a b c d a' b' c' d' : V}

def lin (a b x : V) := a + x*b
def quad (a b c x : V) := a + x*lin b c x
def cubic (a b c d x : V) := a + x*quad b c d x

lemma factor_step {y z q : V} (lt : r < x) (h : y = z+(x-r)*q) (a : V) :
    a + x*y = (a+r*z)+(x-r)*(z+x*q) := by
  rw [h, mul_add, mul_add (x-r), ← add_assoc (a+r*z), add_assoc a (r*z),
    ← add_mul, add_tsub_self_of_le lt.le, mul_left_comm x (x-r), add_assoc]

lemma lin_factor (lt : r < x) (a b : V) :
    lin a b x = lin a b r + (x-r)*b := by
  rw [lin, lin, add_assoc, ← add_mul, add_tsub_self_of_le lt.le]

lemma quad_factor (lt : r < x) (a b c : V) :
    quad a b c x = quad a b c r + (x-r)*lin (lin b c r) c x :=
  factor_step lt (lin_factor lt b c) a

lemma cubic_factor (lt : r < x) (a b c d : V) :
    cubic a b c d x = cubic a b c d r + (x-r)*quad (quad b c d r) (lin c d r) d x :=
  factor_step lt (quad_factor lt b c d) a

lemma cancel_slope {y z y' z' : V} (lt : r < x) (atR : y = y')
    (atX : y+(x-r)*z = y'+(x-r)*z') : z = z' := by
  have ne : x-r ≠ 0 := fun h => lt.not_ge (sub_eq_zero_iff_le.mp h)
  rw [atR] at atX
  exact mul_left_cancel₀ ne (add_left_cancel atX)

lemma lin_unique (lt : r < s) (h : lin a b r = lin a' b' r)
    (k : lin a b s = lin a' b' s) : a = a' ∧ b = b' := by
  rw [lin_factor lt, lin_factor lt a' b'] at k
  have eq := cancel_slope lt h k
  rw [lin, lin, eq] at h
  exact ⟨add_right_cancel h, eq⟩

lemma quad_unique (l : r < s) (m : s < t) (h : quad a b c r = quad a' b' c' r)
    (k : quad a b c s = quad a' b' c' s) (p : quad a b c t = quad a' b' c' t) :
    a = a' ∧ b = b' ∧ c = c' := by
  rw [quad_factor l, quad_factor l a' b' c'] at k
  rw [quad_factor (l.trans m), quad_factor (l.trans m) a' b' c'] at p
  obtain ⟨eq, ec⟩ := lin_unique m (cancel_slope l h k) (cancel_slope (l.trans m) h p)
  rw [quad, quad, eq] at h
  rw [lin, lin, ec] at eq
  exact ⟨add_right_cancel h, add_right_cancel eq, ec⟩

theorem cubic_unique (l : r < s) (m : s < t) (n : t < u)
    (h : cubic a b c d r = cubic a' b' c' d' r)
    (k : cubic a b c d s = cubic a' b' c' d' s)
    (p : cubic a b c d t = cubic a' b' c' d' t)
    (q : cubic a b c d u = cubic a' b' c' d' u) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [cubic_factor l, cubic_factor l a' b' c' d'] at k
  rw [cubic_factor (l.trans m), cubic_factor (l.trans m) a' b' c' d'] at p
  have e := (l.trans m).trans n
  rw [cubic_factor e, cubic_factor e a' b' c' d'] at q
  obtain ⟨eq, ef, ed⟩ := quad_unique m n (cancel_slope l h k)
    (cancel_slope (l.trans m) h p) (cancel_slope e h q)
  rw [cubic, cubic, eq] at h
  rw [quad, quad, ef] at eq
  rw [lin, lin, ed] at ef
  exact ⟨add_right_cancel h, add_right_cancel eq, add_right_cancel ef, ed⟩

end Cubic

section FourHits

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w M u m i j : V} {a : ℕ} {R : V → V} {P : V → Prop}

lemma MaskRank.reflect (rank : MaskRank w m R) (hi : i < w) (lt : R i < R j) :
    i < j := by
  by_contra! h
  have run : Running w (fun k => digit k m) R := rank
  exact lt.not_ge (run.mono h hi.le)

theorem four_hits [Relativized.level.DefinablePred P] (room : CountRoom X a)
    (hm : Exponential w M) (short : w ≤ (log X)^a)
    (cnt : CountOf w P u) (big : 4 ≤ u) :
    ∃ r s t v, r < s ∧ s < t ∧ t < v ∧ v < w ∧ P r ∧ P s ∧ P t ∧ P v := by
  obtain ⟨m, ⟨lm, spec⟩, _⟩ := bit_comprehension (P := P) hm
  obtain ⟨F, _, _, ranks⟩ := mask_ranks room short M
  have rank := ranks _ lm
  have run : Running w (fun i => digit i m) (F m) := rank
  have eq : F m w = u := by
    apply Sums.unique _ cnt
    apply run.sums.congr
    intro i hi
    by_cases hit : P i
    · simp [truthBit, hit, (spec i hi).mpr hit]
    · have z := (le_one_iff_eq_zero_or_one.mp (digit_le_one i m)).resolve_right
        (mt (spec i hi).mp hit)
      simp [truthBit, hit, z]
  rw [← eq] at big
  have l : (2 : V)+1 < F m w := by
    apply succ_le_iff_lt.mp
    rw [add_assoc, one_add_one_eq_two, ← two_mul, two_mul_two_eq_four]
    exact big
  obtain ⟨v, hv, pv, ev⟩ := rank.surjective l
  obtain ⟨t, ht, pt, et⟩ := rank.surjective ((lt_add_one _).trans l)
  have l' := one_lt_two.trans ((lt_add_one _).trans l)
  obtain ⟨s, hs, ps, es⟩ := rank.surjective l'
  obtain ⟨r, hr, pr, er⟩ := rank.surjective (zero_lt_one.trans l')
  exact ⟨r, s, t, v, rank.reflect hr (by rw [er, es]; exact zero_lt_one),
    rank.reflect hs (by rw [es, et]; exact one_lt_two),
    rank.reflect ht (by rw [et, ev]; exact lt_add_one _), hv,
    (spec _ hr).mp pr, (spec _ hs).mp ps, (spec _ ht).mp pt, (spec _ hv).mp pv⟩

end FourHits

section IntegerDesign

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w M n B j l x : V} {a : ℕ}

noncomputable def cubicRow (B j x : V) := cubic (j%B) (j/B%B) (j/B/B%B) (j/B/B/B) x

lemma from_digits {u v : V} (lo : u%B = v%B) (hi : u/B = v/B) : u = v := by
  calc
    u = B*(u/B)+u%B := (div_add_mod _ _).symm
    _ = v := by rw [hi, lo, div_add_mod]

theorem cubic_row_unique {r s t v : V} (l₀ : r < s) (l₁ : s < t) (l₂ : t < v)
    (er : cubicRow B j r = cubicRow B l r)
    (es : cubicRow B j s = cubicRow B l s)
    (et : cubicRow B j t = cubicRow B l t)
    (ev : cubicRow B j v = cubicRow B l v) : j = l := by
  obtain ⟨e, f, g, h⟩ := cubic_unique l₀ l₁ l₂ er es et ev
  exact from_digits e (from_digits f (from_digits g h))

lemma horner_bound {b y : V} (hx : x < w) (hb : b < B) (k : ℕ)
    (hy : y < B*w^k) : b + x*y < B*w^(k+1) := by
  have one : 1 ≤ w := pos_iff_one_le.mp (lt_of_le_of_lt (Arithmetic.zero_le _) hx)
  have lim : B ≤ B*w^k := le_mul_self_of_pos_right (pow_pos (pos_iff_one_le.mpr one) k)
  rw [pow_succ, ← mul_assoc]
  apply lt_of_le_of_lt (add_le_add_right (Arithmetic.mul_le_mul_left hy.le) b)
  rw [mul_comm x]
  exact pack_lt (lt_of_lt_of_le hb lim) hx

theorem cubic_range (pos : 0 < B) (hj : j < B^4) (hx : x < w) :
    cubicRow B j x < B*w^3 := by
  have drop (u : V) (k : ℕ) (h : u < B^(k+1)) : u/B < B^k :=
    div_lt_of_lt_mul (by rwa [← pow_succ])
  have top : j/B/B/B < B*w^0 := by
    simpa using drop _ 1 (drop _ 2 (drop _ 3 hj))
  exact horner_bound hx (mod_lt j pos) 2
    (horner_bound hx (mod_lt _ pos) 1 (horner_bound hx (mod_lt _ pos) 0 top))

theorem integer_design (room : CountRoom X a) (hm : Exponential w M)
    (short : w ≤ (log X)^a) (pos : 0 < B) (cap : n ≤ B^4) :
    Design n w (w*(B*w^3)) 4 (graphSet (B*w^3) (cubicRow B)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Graph₂ (cubicRow B) := by
    unfold cubicRow cubic quad lin
    definability
  have := d.1
  have := d.2
  apply graph_design (fun _ hj _ hi => cubic_range pos (lt_of_lt_of_le hj cap) hi)
  intro j _ l hl
  let P := fun i => cubicRow B j i = cubicRow B l i
  have df : Relativized.level.DefinablePred P := by unfold P; definability
  obtain ⟨u, cnt, _⟩ := count_exists (P := P) room short
  refine ⟨u, lt_of_not_ge ?_, cnt⟩
  intro big
  obtain ⟨_, _, _, _, h, k, v, _, er, es, et, ev⟩ := four_hits room hm short cnt big
  exact hl.ne' (cubic_row_unique h k v er es et ev)

end IntegerDesign

section CubicSizes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {X w M n C B L U H v : V} {a : ℕ}

lemma times_le {x y u v : V} (h : x ≤ u) (k : y ≤ v) : x*y ≤ u*v :=
  (Arithmetic.mul_le_mul_right h).trans (Arithmetic.mul_le_mul_left k)

lemma cubic_radix (hu : Exponential L U) (low : H ≤ U) (cap : U ≤ 2*H)
    (hc : 1 ≤ C) (nle : n ≤ C*H) :
    ∃ v, 0 < v ∧ v^4 ≤ 2*H ∧ n ≤ (C*(2*v))^4 := by
  obtain ⟨v, ⟨_, hv⟩, _⟩ := power_initial_segment hu (div_le L 4)
  have small := (power_scale hv 4).monotone_le hu (by
    simpa only [Nat.cast_ofNat] using div_mul_le L 4)
  have large := hu.monotone_le (power_scale hv.succ 4) (by
    simpa only [Nat.cast_ofNat, mul_comm] using (lt_mul_div L zero_lt_four).le)
  refine ⟨v, hv.range_pos, small.trans cap, ?_⟩
  rw [mul_pow]
  exact nle.trans (times_le (by simpa using
    (pow_le_pow_right₀ hc (by decide : 1 ≤ 4))) (low.trans large))

lemma cubic_length (base : 2 ≤ L) (cl : C ≤ L) (width : w ≤ L^2) :
    w*(C*(2*v)*w^3) ≤ L^10*v := by
  calc
    _ ≤ L^2*(L*(L*v)*(L^2)^3) :=
      times_le width (times_le (times_le cl (times_le base le_rfl))
        (pow_le_pow_left₀ (Arithmetic.zero_le _) width 3))
    _ = _ := by
      rw [← pow_mul, show L^10 = (L^2*(L*L))*L^(2*3) by
        rw [← sq L, ← pow_add, ← pow_add]]
      ac_rfl

lemma cubic_seed (base : 2 ≤ L) (poly : L^124 ≤ 2*H)
    (width : w ≤ L^2) (cl : C ≤ L) (radix : v^4 ≤ 2*H) :
    (w*(C*(2*v)*w^3))^3 ≤ H := by
  have p : L^123 ≤ H := by
    apply (mul_le_mul_iff_right₀ (zero_lt_two : (0 : V) < 2)).mp
    apply le_trans (Arithmetic.mul_le_mul_right base)
    rwa [mul_comm, ← pow_succ]
  have bound : (L^10*v)^12 ≤ H^4 := calc
    _ = L^120*(v^4)^3 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ L^120*(L*H)^3 := Arithmetic.mul_le_mul_left
      (pow_le_pow_left₀ (Arithmetic.zero_le _) (radix.trans (Arithmetic.mul_le_mul_right base)) 3)
    _ = L^123*H^3 := by rw [mul_pow, ← mul_assoc, ← pow_add]
    _ ≤ H*H^3 := Arithmetic.mul_le_mul_right p
    _ = H^4 := by rw [pow_succ H 3, mul_comm]
  apply Arithmetic.sq_le_sq.mp
  apply Arithmetic.sq_le_sq.mp
  rw [← pow_four_eq_sq_sq, ← pow_four_eq_sq_sq, ← pow_mul]
  exact (pow_le_pow_left₀ (Arithmetic.zero_le _) (cubic_length base cl width) 12).trans bound

theorem second_design (room : CountRoom X a) (hm : Exponential w M)
    (short : M ≤ (log X)^a) (high : 1 < log X)
    (large : (124 : V)*(2*124+4) ≤ ceilingLog (log X))
    (base : 2 ≤ ceilingLog (log X))
    (hc : 1 ≤ C) (cl : C ≤ ceilingLog (log X))
    (width : w ≤ ceilingLog (log X)^2) (nle : n ≤ C*log X) (pos : 1 ≤ w) :
    ∃ B, 0 < B ∧ n ≤ B^4 ∧ 1 ≤ w*(B*w^3) ∧ (w*(B*w^3))^3 ≤ log X ∧
      Design n w (w*(B*w^3)) 4 (graphSet (B*w^3) (cubicRow B)) := by
  obtain ⟨U, hu, low, cap⟩ := ceiling_spec high
  have poly := (polynomial_lt_power hu 124 (by decide) (by
    simpa only [Nat.cast_ofNat] using large)).le.trans cap
  obtain ⟨v, pv, radix, bound⟩ := cubic_radix hu low cap hc nle
  have pb := mul_pos (pos_iff_one_le.mpr hc) (mul_pos zero_lt_two pv)
  have pw := pos_iff_one_le.mpr pos
  exact ⟨_, pb, bound, pos_iff_one_le.mp (mul_pos pw (mul_pos pb (pow_pos pw 3))),
    cubic_seed base poly width cl radix,
    integer_design room hm (hm.lt.le.trans short) pb bound⟩

end CubicSizes

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Pass Formula -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Relativized.Proof (Agrees truthBit CountOf ListOK Chosen FirstSizes choose_design
  firstThreshold firstScale firstBits firstAlphabet ceilingLog first_threshold first_design)

-- This sentence has no oracle. Interpret the predicate by the empty relation
-- to reuse the design and counting results for the expanded language.
local instance emptyDesignOracle {M : Type*} : Relativized.Oracle M := ⟨fun _ _ => False⟩

local instance emptyDesignInduction {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
    M↓[Relativized.lang] ⊧* Relativized.scheme := by
  apply Relativized.scheme_of_definable
  change 𝚺ᴬ₀.Definable (fun _ : Fin 2 → M => False)
  infer_instance

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def dropFormula : ArithmeticSemiformula ℕ 3 :=
  “y z i. (∃ u <⁺ z, !exponentialDef i u ∧ !divDef y z u) ∨
    ((¬∃ u <⁺ z, !exponentialDef i u) ∧ y = 0)”

def symbolFormula : ArithmeticSemiformula ℕ 5 :=
  “y k Q z i. ∃ v <⁺ z, !dropFormula v z (k*i) ∧ !remDef y v Q”

def equalSymbol : ArithmeticSemiformula ℕ 5 :=
  “k Q x y i. ∃ v <⁺ x, !symbolFormula v k Q x i ∧ !symbolFormula v k Q y i”

def agreeBit : ArithmeticSemiformula ℕ 2 :=
  “i v. (v = 1 ∧ !equalSymbol &0 &1 &2 &3 i) ∨
    (v = 0 ∧ ¬!equalSymbol &0 &1 &2 &3 i)”

theorem symbol_bounded : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 symbolFormula := by
  simp [symbolFormula, dropFormula, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem agreeBit_bounded : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 agreeBit := by
  simp [agreeBit, equalSymbol, symbol_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

lemma drop_le (z i : V) : dropBits z i ≤ z := by
  rcases (drop_graph z i _).mp rfl with ⟨_, _, _, eq⟩ | ⟨_, eq⟩ <;> simp [eq]

lemma slot_le (k Q z i : V) : slot k Q z i ≤ z :=
  (mod_le _ _).trans (drop_le z (k*i))

lemma eval_dropFormula (v : Fin 3 → V) (env : ℕ → V) :
    dropFormula.Eval v env ↔ v 0 = dropBits (v 1) (v 2) := by
  simp [dropFormula, Semiformula.eval_substs, drop_graph, ShiftValue]

theorem eval_symbolFormula (v : Fin 5 → V) (env : ℕ → V) :
    symbolFormula.Eval v env ↔ v 0 = slot (v 1) (v 2) (v 3) (v 4) := by
  simp [symbolFormula, Semiformula.eval_substs, eval_dropFormula, slot, drop_le]

lemma eval_equalSymbol (v : Fin 5 → V) (env : ℕ → V) :
    equalSymbol.Eval v env ↔ Agrees (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [equalSymbol, Semiformula.eval_substs, eval_symbolFormula, Agrees]
  intro h
  rw [h]
  exact slot_le _ _ _ _

theorem eval_agreeBit (k Q x y i v : V) (env : ℕ → V) :
    agreeBit.Eval ![i,v] (k :>ₙ Q :>ₙ x :>ₙ y :>ₙ env) ↔
      v = truthBit (Agrees k Q x y i) := by
  by_cases h : Agrees k Q x y i <;>
    simp [agreeBit, eval_equalSymbol, Semiformula.eval_substs, truthBit, h]

variable {a : ℕ} {X w : V} {P : V → Prop}

theorem counted_iff [𝚺ᴬ₀.DefinablePred P]
    {φ : ArithmeticSemiformula ℕ 2} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ)
    (env : ℕ → V) (eq : ∀ i v, φ.Eval ![i,v] env ↔ v = truthBit (P i))
    (h : Relativized.Proof.CountRoom X a) (short : w ≤ (log X)^a) (u : V) :
    PolySum (fun i v => φ.Eval ![i,v] env) a 0 X w u ↔ CountOf w P u := by
  simpa only [Relativized.eval_embed] using
    Relativized.Proof.counted_iff (P := P) (Relativized.lift_bounded hφ) env
      (fun i v => (Relativized.eval_embed _ _ _).trans (eq i v)) h short u

def agreementFormula (a : ℕ) : ArithmeticSemiformula ℕ 7 :=
  “k Q x y X w u. !(expose (expose (expose (expose (polyFormula agreeBit a 0)))))
    y x Q k X w u”

theorem agreement_bounded (a : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (agreementFormula a) := by
  simp [agreementFormula, poly_bounded agreeBit_bounded]

theorem eval_agreementFormula (h : Relativized.Proof.CountRoom X a) (short : w ≤ (log X)^a)
    (k Q x y u : V) (env : ℕ → V) :
    (agreementFormula a).Eval ![k,Q,x,y,X,w,u] env ↔ CountOf w (Agrees k Q x y) u := by
  have : 𝚺ᴬ₀.DefinablePred (Agrees k Q x y) := by
    unfold Agrees
    definability
  simp only [agreementFormula, Semiformula.eval_substs]
  simpa [eval_expose, eval_polyFormula, Matrix.comp_vecCons''] using
    counted_iff (P := Agrees k Q x y) agreeBit_bounded
      (k :>ₙ Q :>ₙ x :>ₙ y :>ₙ env) (fun i v => eval_agreeBit k Q x y i v env) h short u

def listFormula (a : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “X k Q w n B e z. ∀ j < n, ∀ l < j, ∃ u < e,
    ∃ x <⁺ z, !symbolFormula x (k*w) B z l ∧
    ∃ y <⁺ z, !symbolFormula y (k*w) B z j ∧
    !(agreementFormula a) k Q x y X w u”

theorem list_bounded (a : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (listFormula a) := by
  simp [listFormula, symbol_bounded, agreement_bounded]

theorem eval_listFormula (h : Relativized.Proof.CountRoom X a) (short : w ≤ (log X)^a)
    (k Q n B e z : V) (env : ℕ → V) :
    (listFormula a).Eval ![X,k,Q,w,n,B,e,z] env ↔ ListOK k Q w n B e z := by
  simp [listFormula, Semiformula.eval_substs, Matrix.comp_vecCons'', eval_symbolFormula, slot_le,
    eval_agreementFormula h short, ListOK]

def chosenFormula (a : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “X k Q w n e B z. B < X + 1 ∧ !exponentialDef (k*w) B ∧
    (∃ T <⁺ X, !exponentialDef (k*w*n) T ∧ z < T) ∧
    !(listFormula a) X k Q w n B e z ∧
    ∀ y < z, ¬!(listFormula a) X k Q w n B e y”

theorem chosen_bounded (a : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (chosenFormula a) := by
  simp [chosenFormula, list_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem eval_chosenFormula (h : Relativized.Proof.CountRoom X a) (short : w ≤ (log X)^a)
    (k Q n e B z : V) (env : ℕ → V) :
    (chosenFormula a).Eval ![X,k,Q,w,n,e,B,z] env ↔ Chosen X k Q w n e B z := by
  simp [chosenFormula, Semiformula.eval_substs, Matrix.comp_vecCons'',
    eval_listFormula h short, Chosen, le_iff_lt_succ]

variable {p : ℕ} {k Q n L e : V}

def FirstResult (X L k Q w n e : V) (p : ℕ) : Prop :=
  w ≤ (log X)^(2*p) ∧ w*Q ≤ L*(p : V) ∧
  (∃ S ≤ (log X)^(2*p), Exponential (w*Q) S) ∧
  (∃ E ≤ X, Exponential e E ∧ (n*E)^3 ≤ (log X)^2) ∧
  ∃ B ≤ X, ∃ z < X, Chosen X k Q w n e B z ∧
    ∀ C ≤ X, ∀ y < X, Chosen X k Q w n e C y → C = B ∧ y = z

theorem first_result (room : Relativized.Proof.CountRoom X (2*p)) (kp : 0 < k) (hq : Exponential k Q)
    (ew : e ≤ w) (sz : FirstSizes X L n w k Q e p) : FirstResult X L k Q w n e p := by
  obtain ⟨short, B, l, z, hz, ok, unique⟩ := choose_design room kp hq sz
  obtain ⟨E, pe, b⟩ := sz.table
  obtain ⟨S, ps, ls⟩ := sz.seeds
  have le : E ≤ X := (pe.monotone_le ok.2.1 (ew.trans (le_mul_self_of_pos_left kp))).trans l
  exact ⟨short, sz.length, ⟨S, ls, ps⟩, ⟨E, le, pe, b⟩, B, l, z, hz, ok, unique⟩

def resultFormula (p : ℕ) : ArithmeticSemiformula ℕ 8 :=
  “X H L k Q w n e.
    w < (!(powerTerm (2*p)) H) + 1 ∧ w*Q < L*↑p + 1 ∧
    (∃ S <⁺ (!(powerTerm (2*p)) H), !exponentialDef (w*Q) S) ∧
    (∃ E <⁺ X, !exponentialDef e E ∧ (n*E)*(n*E)*(n*E) < H*H+1) ∧
    ∃ B <⁺ X, ∃ z < X, !(chosenFormula (2*p)) X k Q w n e B z ∧
      ∀ C <⁺ X, ∀ y < X, !(chosenFormula (2*p)) X k Q w n e C y → C = B ∧ y = z”

theorem result_bounded (p : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (resultFormula p) := by
  simp [resultFormula, chosen_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem eval_resultFormula (room : Relativized.Proof.CountRoom X (2*p))
    (L k Q w n e : V) (env : ℕ → V) :
    (resultFormula p).Eval ![X,log X,L,k,Q,w,n,e] env ↔ FirstResult X L k Q w n e p := by
  have cube (y : V) : y^3 = y*y*y := by rw [pow_succ, sq]
  by_cases short : w ≤ (log X)^(2*p)
  · simp [resultFormula, Semiformula.eval_substs, Matrix.comp_vecCons'', Semiterm.val_substs,
      val_powerTerm, numeral_eq_natCast, eval_chosenFormula room short, FirstResult,
      cube, sq, le_iff_lt_succ]
  · have ne := mt le_iff_lt_succ.mpr short
    simp [resultFormula, Semiformula.eval_substs, Semiterm.val_substs, val_powerTerm,
      FirstResult, ne, short]

end FFL.FirstOrder.Arithmetic.BoundedPrimes

/-! ## Pass Schema -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Relativized.Proof (firstThreshold firstScale firstBits firstAlphabet ceilingLog
  first_threshold first_design)

attribute [local instance] emptyDesignOracle emptyDesignInduction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def passSpec (K : ℕ) : ArithmeticFormula ℕ :=
  “∀ X, ∀ w, ∀ n, ∀ H, !logDef H X →
    ∀ v, !subDef v H 1 → ∀ J, !logDef J v →
    ∀ e, !divDef e (J+1) ↑(4 : ℕ) →
    ↑(firstThreshold K) < H+1 → J+1 < w+1 → w < ↑K*(J+1)+1 →
    1 < n+1 → n*n*n < H+1 →
    !(resultFormula (firstScale K)) X H (J+1) ↑(firstBits K) ↑(firstAlphabet K) w n e”

def passSentence (K : ℕ) : ArithmeticSentence := .univCl (passSpec K)

def PassStatement (K : ℕ) (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ X w n : M, (firstThreshold K : M) ≤ log X →
    ceilingLog (log X) ≤ w → w ≤ (K : M)*ceilingLog (log X) →
    1 ≤ n → n^3 ≤ log X →
    FirstResult X (ceilingLog (log X)) (firstBits K : M) (firstAlphabet K : M) w n
      (ceilingLog (log X)/4) (firstScale K)

theorem pass_statement (K : ℕ) : PassStatement K V := by
  intro X w n big base wide hn size
  obtain ⟨room, sz⟩ := first_design K big base wide hn size
  have pos : 0 < (firstBits K : V) := by
    simp only [firstBits, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact mul_pos (lt_of_lt_of_le zero_lt_two le_add_self) (mul_pos zero_lt_four zero_lt_two)
  exact first_result room pos (standard_power (firstBits K)) ((div_le _ _).trans base) sz

lemma eval_passSpec (K : ℕ) (env : ℕ → V) :
    (passSpec K).Eval ![] env ↔ PassStatement K V := by
  have cube (y : V) : y^3 = y*y*y := by rw [pow_succ, sq]
  simp [passSpec, Semiformula.eval_substs, Matrix.comp_vecCons'', numeral_eq_natCast,
    PassStatement, ceilingLog, cube, ← le_iff_lt_succ]
  refine forall_congr' (fun X => forall_congr' (fun w => forall_congr' (fun n => ?_)))
  apply forall_congr'
  intro big
  have room := (first_threshold K big).2.1
  simp only [eval_resultFormula room, pos_iff_one_le]

theorem models_passSentence_iff (K : ℕ) :
    V↓[ℒₒᵣ] ⊧ passSentence K ↔ PassStatement K V := by
  simp [models_iff, passSentence, Semiformula.eval_univCl, eval_passSpec]

/-- Keep the sentence abstract during the completeness step. -/
private theorem derive (σ : ArithmeticSentence)
    (P : ∀ M : Type, [ORingStructure M] → [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] → Prop)
    (ev : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], M↓[ℒₒᵣ] ⊧ σ ↔ P M)
    (pr : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀], P M) : 𝗜𝚫₀ ⊢ σ := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro M _ _
  exact (ev M).mpr (pr M)

theorem first_design_idelta0 (K : ℕ) : 𝗜𝚫₀ ⊢ passSentence K :=
  derive (passSentence K) (PassStatement K) (fun M _ _ => models_passSentence_iff (V := M) K)
    (fun M _ _ => pass_statement (V := M) K)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
