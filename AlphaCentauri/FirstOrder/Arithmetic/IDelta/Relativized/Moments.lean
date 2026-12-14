import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Designs
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Interpolation

/-! # Moments

Totals, failure analysis and moment estimates for the relativized argument. -/

/-! ## Totals -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section
variable {V : Type*} [ORingStructure V] [Oracle V] {k : ℕ}

theorem _root_.FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.FunctionGraph.of_iff
    {f g : (Fin k → V) → V} (h : FunctionGraph f) (eq : ∀ v, f v = g v) :
    FunctionGraph g := by
  rw [← funext eq]
  exact h

lemma graph_term [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (T : ArithmeticSemiterm V k) :
    FunctionGraph (fun v => T.val v id) :=
  ⟨(DefinableBoundedFunction.term T).1, of_arithmetic (h := (DefinableBoundedFunction.term T).2)⟩
end

section ShortIntervals

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

def Brief (n : V) : Prop := ∃ X d, CountRoom X d ∧ n ≤ (log X) ^ d

lemma CountRoom.enlarge (room : CountRoom X d) (le : X ≤ Y) : CountRoom Y d :=
  ⟨room.large.trans_le le, room.cutoff_le.trans (log_monotone le)⟩

lemma Brief.mono (h : Brief n) (le : m ≤ n) : Brief m := by
  obtain ⟨X, d, room, bound⟩ := h
  exact ⟨X, d, room, le.trans bound⟩

lemma brief_of_bound (h : n ≤ (log X) ^ d) : Brief n := by
  let L : V := ((2 ^ cutoff d 1 : ℕ) : V)
  let Y := 2 + X + L
  have two : (2 : V) ≤ Y := le_trans le_self_add le_self_add
  have xl : X ≤ Y := le_trans le_add_self le_self_add
  have lim : (cutoff d 1 : V) ≤ log Y :=
    (standard_power (V := V) (cutoff d 1)).log_eq_of_exp.ge.trans
      (log_monotone (show L ≤ Y from le_add_self))
  exact ⟨Y, d, ⟨one_lt_two.trans_le two, lim⟩,
    h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone xl) d)⟩

lemma Brief.mul (l : Brief m) (r : Brief n) : Brief (m * n) := by
  obtain ⟨X, d, _, hm⟩ := l
  obtain ⟨Y, e, _, hn⟩ := r
  apply brief_of_bound (X := X + Y) (d := d + e)
  rw [pow_add]
  exact times_le (hm.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le_self_add) d))
    (hn.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le_add_self) e))

lemma Brief.both (l : Brief m) (r : Brief n) (B : V) :
    ∃ X d, CountRoom X d ∧ B < X ∧ m ≤ (log X) ^ d ∧ n ≤ (log X) ^ d := by
  rcases le_total m n with le | le
  · obtain ⟨X, d, room, h⟩ := r
    have e : X ≤ X + B + 1 := le_trans le_self_add le_self_add
    have top := h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone e) d)
    exact ⟨_, d, room.enlarge e, lt_succ_iff_le.mpr le_add_self, le.trans top, top⟩
  · obtain ⟨X, d, room, h⟩ := l
    have e : X ≤ X + B + 1 := le_trans le_self_add le_self_add
    have top := h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone e) d)
    exact ⟨_, d, room.enlarge e, lt_succ_iff_le.mpr le_add_self, top, le.trans top⟩

theorem finite_majorant {q : V → V → V} (bd : Bounded₂ q) (m n : V) :
    ∃ B, ∀ i < m, ∀ j < n, q i j ≤ B := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨t, ht⟩ := bd
  refine ⟨t.val ![m, n] id, fun i hi j hj => le_trans (ht ![i, j]) ?_⟩
  apply Tarski.Structure.Monotone.term_monotone t _ (fun _ => le_rfl)
  intro k
  refine Fin.cases hi.le (fun k => ?_) k
  exact Fin.cases hj.le (fun k => Fin.elim0 k) k

lemma Brief.sum (l : Brief n) (df : Graph₁ f) : ∃! y, Sums n f y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  obtain ⟨t, ht⟩ := df.1
  obtain ⟨X, d, room, top, small, _⟩ := l.both l (t.val ![n] id)
  apply sum_exists room.pos (cutoff_step (c := 0) room.cutoff_le) small
  intro i hi
  rw [pow_one]
  exact lt_of_le_of_lt (ht ![i]) ((Tarski.Structure.Monotone.term_monotone t
    (fun j => by cases j using Fin.cases <;> simp [hi.le]) (fun _ => le_rfl)).trans_lt top)

end ShortIntervals

section ShortTotal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

open Classical in
noncomputable def total (n : V) (f : V → V) : V :=
  if h : ∃ y, Sums n f y then Classical.choose h else 0

theorem Sums.total_eq (s : Sums n f u) : total n f = u := by
  have ex : ∃ y, Sums n f y := ⟨_, s⟩
  rw [total, dite_eq_left ex]
  exact (Classical.choose_spec ex : Sums n f _).unique s

lemma Brief.tot (l : Brief n) (df : Graph₁ f) :
    Sums n f (total n f) := by
  obtain ⟨u, s, _⟩ := l.sum df
  rw [s.total_eq]
  exact s

theorem Brief.swap (l : Brief m) (r : Brief n) {q : V → V → V}
    (dq : Graph₂ q) :
    total m (fun i => total n (q i)) = total n (fun j => total m (fun i => q i j)) := by
  have := dq.1
  have := dq.2
  obtain ⟨B, hB⟩ := finite_majorant dq.1 m n
  obtain ⟨X, d, room, top, hm, hn⟩ := l.both r B
  have lim (i : V) (hi : i < m) (j : V) (hj : j < n) :
      q i j < X ^ (0 + 1 : ℕ) := by simpa using (hB i hi j hj).trans_lt top
  obtain ⟨u, ds, _⟩ := double_exists room.pos room.cutoff_le hm hn lim
  obtain ⟨s, hs, es⟩ := ds.swap room.pos room.cutoff_le hm hn lim
  obtain ⟨t, ht, et⟩ := ds
  exact (et.congr (fun i hi => (ht i hi).total_eq.symm)).total_eq.trans
    (es.congr (fun j hj => (hs j hj).total_eq.symm)).total_eq.symm

theorem Brief.reindex (l : Brief m) (r : Brief n) {G : V → V → Prop}
    (dG : Relativized.level.DefinableRel G) (df : Graph₁ f)
    (rows : ∀ i < m, ∃! j, j < n ∧ G i j)
    (cols : ∀ j < n, ∃! i, i < m ∧ G i j)
    (eq : ∀ i < m, ∀ j < n, G i j → f i = g j) : total m f = total n g := by
  have := df.1
  have := df.2
  have s := l.tot df
  obtain ⟨X, d, room, top, hm, hn⟩ := l.both r (total m f)
  exact (sum_reindex (P := G) (c := 0) s room.pos room.cutoff_le hm hn
    (fun _ hi => by simpa using (s.entry_le hi).trans_lt top) rows cols eq).total_eq.symm

theorem Brief.choose_count (l : Brief n) (P : V → Prop) [Relativized.level.DefinablePred P] :
    CountOf n P (total n (fun i => truthBit (P i))) :=
  l.tot (bit_defined P)

end ShortTotal

section SumParameter

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

private def fixArg (φ : Semiformula lang ℕ 3) : Semiformula lang ℕ 2 :=
  “i v. !(Rew.shift ▹ φ) &0 i v”

theorem parameter_formula {F : V → V → V → Prop} [hF : Relativized.level.DefinableRel₃ F]
    (d : ℕ) :
    Relativized.level.DefinableRel₄ (fun t Z i y => PolySum (F t) d 0 Z i y) := by
  obtain ⟨e, φ, hφ, rfl⟩ : ∃ (e : ℕ → V) (φ : Semiformula lang ℕ 3),
      ℬ[<, lang].Hierarchy 𝚺 0 φ ∧ F = fun t i v => φ.Eval ![t, i, v] e := by
    rcases hF with ⟨θ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
      by funext t i v; simp [Semiformula.eval_rewriteMap, hp.df.iff]⟩
  have hs : ℬ[<, lang].Hierarchy 𝚺 0 (fixArg φ) := by simp [fixArg, hφ]
  have hd := poly_bounded hs d 0
  let ψ : Semiformula lang ℕ 4 := “t Z i y. !(expose (polyFormula (fixArg φ) d 0)) t Z i y”
  have he : ℬ[<, lang].Hierarchy 𝚺 0 ψ := by simp [ψ, hd]
  apply (Bounding.definable_of_hierarchy he e).of_iff
  intro v
  simp [ψ, eval_expose, eval_polyFormula, fixArg, Matrix.comp_vecCons'']

theorem parameter_majorant {q : V → V → V} (bd : Bounded₂ q) (X n : V) :
    ∃ B : V → V, Graph₁ B ∧
      ∀ t, X ≤ B t ∧ ∀ i < n, q t i < B t := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨t, ht⟩ := bd
  let T : ArithmeticSemiterm V 1 := Rew.subst ![#0, &n] t
  let A := fun x => T.val ![x] id
  have da : Graph₁ A := by
    apply (graph_term T).of_iff
    intro v
    unfold A
    rw [show ![v 0] = v by funext i; cases i using Fin.cases <;> simp]
  have := da.1
  have := da.2
  refine ⟨fun x => X + A x + 1, by definability, fun x => ⟨le_trans le_self_add le_self_add, ?_⟩⟩
  intro i hi
  apply lt_succ_iff_le.mpr
  apply le_trans _ le_add_self
  apply le_trans (ht ![x, i])
  have e : A x = t.val ![x, n] id := by
    simp [A, T, Semiterm.val_substs, Matrix.comp_vecCons'']
  rw [e]
  apply Tarski.Structure.Monotone.term_monotone t _ (fun _ => le_rfl)
  intro k
  exact Fin.cases le_rfl (fun k => Fin.cases hi.le (fun j => Fin.elim0 j) k) k

end SumParameter

section TotalFamily

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

lemma specialize_sum (G : V → V → V → V → Prop) [Relativized.level.DefinableRel₄ G]
    (B : V → V) [Bounded₁ B] [Relativized.level.DefinableFunction₁ B] (n t : V) :
    Relativized.level.DefinableRel (fun y i => G i (B i) n y) ∧
    Relativized.level.DefinableRel (fun i y => G t (B t) i y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor <;> definability

lemma total_correct {F : V → V → Prop} [Relativized.level.DefinableRel F]
    (room : CountRoom X d) (short : n ≤ (log X) ^ d) (df : Graph₁ f)
    (small : ∀ i < n, f i < X) (eq : ∀ i y, F i y ↔ y = f i)
    (formula : Relativized.level.DefinableRel (PolySum F d 0 X)) :
    PolySum F d 0 X n (total n f) ∧ ∀ y, PolySum F d 0 X n y → y = total n f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have input : Entries F n (X ^ (0 + 1 : ℕ)) := fun i hi =>
    ⟨_, ⟨by simpa using small i hi, (eq i _).mpr rfl⟩, fun _ e => (eq i _).mp e.2⟩
  have core := (model_sum room.pos (cutoff_step (c := 0) room.cutoff_le) short input).1
  obtain ⟨R, hr, er⟩ := (show Brief n from ⟨X, d, room, short⟩).tot df
  have := hr.bounded
  have := hr.formula
  have dr : Relativized.level.DefinableRel (fun i v => v = R i) := by definability
  have alt : PrefixSum F n (X ^ (0 + 1 : ℕ)) (fun i v => v = R i) := by
    refine ⟨fun i _ => ⟨R i, rfl, fun _ e => e⟩, hr.zero.symm, ?_⟩
    rintro i hi x _ hit _ rfl
    rw [hr.next i hi, (eq i x).mp hit]
  have same (y : V) (hy : PolySum F d 0 X n y) : y = total n f :=
    (prefix_agree core alt input le_rfl hy rfl).trans er
  obtain ⟨y, hy⟩ := (core.total n le_rfl).exists
  exact ⟨(same _ hy) ▸ hy, same⟩

theorem Brief.family (l : Brief n) {q : V → V → V} (dq : Graph₂ q) :
    Graph₁ (fun t => total n (q t)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  obtain ⟨X, d, room, short⟩ := l
  obtain ⟨B, db, hB⟩ := parameter_majorant dq.1 X n
  have := db.1
  have := db.2
  have lim : Graph₁ (fun t => n * B t) := by definability
  obtain ⟨T, hT⟩ := lim.1
  let F := fun t i y => y = q t i
  have df : Relativized.level.DefinableRel₃ F := by unfold F; definability
  let A := fun t Z i y => PolySum (F t) d 0 Z i y
  have da : Relativized.level.DefinableRel₄ A := parameter_formula (F := F) d
  have proto (t : V) := specialize_sum A B n t
  have row (t : V) : Graph₁ (fun i => q t i) := by definability
  have proof (t : V) : A t (B t) n (total n (q t)) ∧ ∀ y, A t (B t) n y → y = total n (q t) := by
    have dt : Relativized.level.DefinableRel (F t) := by unfold F; definability
    have le := (hB t).1
    exact total_correct (F := F t) (room.enlarge le)
      (short.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le) d))
      (row t) (hB t).2 (fun _ _ => Iff.rfl) (proto t).2
  refine ⟨⟨T, fun v => le_trans ?_ (hT v)⟩, (proto 0).1.of_iff ?_⟩
  · exact ((show Brief n from ⟨X, d, room, short⟩).tot (row (v 0))).bound
      (fun i hi => ((hB _).2 i hi).le)
  · intro v
    exact ⟨fun e => e.symm ▸ (proof (v 1)).1, (proof (v 1)).2 _⟩

end TotalFamily

section TotalRules

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

lemma definable_pair_lift {z : V → V} (dz : Graph₁ z) :
    Graph₂ (fun i j => z ⟪i, j⟫) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dz.1
  have := dz.2
  definability

theorem Brief.family₂ (l : Brief n) {q : V → V → V → V} (dq : Graph₃ q) :
    Graph₂ (fun i j => total n (q i j)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  let g := fun t k => q (π₁ t) (π₂ t) k
  have dg : Graph₂ g := by unfold g; definability
  let s := fun t => total n (g t)
  have ds : Graph₁ s := l.family dg
  have d := definable_pair_lift ds
  apply d.of_iff
  intro v
  have e : g ⟪v 0, v 1⟫ = q (v 0) (v 1) := by funext i; simp [g]
  exact congrArg (total n) e

lemma Brief.compare (l : Brief n) (df : Graph₁ f)
    (dg : Graph₁ g) (e : ∀ i < n, f i ≤ g i) :
    total n f ≤ total n g := (l.tot df).mono (l.tot dg) e

lemma Brief.identify (l : Brief n) (df : Graph₁ f)
    (e : ∀ i < n, f i = g i) : total n g = total n f := ((l.tot df).congr e).total_eq

lemma Brief.plus (l : Brief n) (df : Graph₁ f)
    (dg : Graph₁ g) :
    total n (fun i => f i + g i) = total n f + total n g := ((l.tot df).add (l.tot dg)).total_eq

lemma Brief.times (l : Brief n) (df : Graph₁ f) (c : V) :
    total n (fun i => c * f i) = c * total n f := ((l.tot df).scale c).total_eq

lemma Brief.right_times (l : Brief n) (df : Graph₁ f) (c : V) :
    total n (fun i => f i * c) = total n f * c := by
  rw [mul_comm _ c]
  exact (((l.tot df).scale c).congr (fun _ _ => mul_comm _ _)).total_eq

lemma Brief.spatial_sum (l : Brief m) (r : Brief n) {q : V → V → V}
    (dq : Graph₂ q) :
    DoubleSum m n q (total m (fun i => total n (q i))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  exact ⟨_, fun i _ => r.tot (f := fun j => q i j) (by definability), l.tot (r.family dq)⟩

end TotalRules

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Matrix rows -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] {U : V → V → V}

noncomputable def tally (n : V) (P : V → Prop) := total n (fun i => (truthBit (P i) : V))

lemma matrix_row (du : Graph₂ U) (i : V) :
    Graph₁ (U i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  exact show Graph₁ (fun j => U i j) by definability

lemma matrix_flip (du : Graph₂ U) :
    Graph₂ (fun j i => U i j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  definability

lemma square_function {f : V → V} (df : Graph₁ f) :
    Graph₁ (fun i => f i * f i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  definability

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Failure -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section FailureParts

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

def Miss (f : V → V) (G H : V → Prop) (w m P K n D y q : V) : Prop :=
  ∃ a < K, F.Restriction f w m P K n y q a ∧ ¬ F.Score G H w m P K n D y q a

def Rival (f : V → V) (G H : V → Prop) (w m P K n D y q c : V) : Prop :=
  ∃ a < K, F.Restriction f w m P K n y q a ∧ F.Competitor G H w m P K n D y q a c

lemma error_formulas (R S : V → V → Prop) [Relativized.level.DefinableRel R]
    [Relativized.level.DefinableRel S]
    (w K n : V) :
    Relativized.level.DefinablePred (fun q => ∃ a < K, R q a ∧ ¬ S q a) ∧
    Relativized.level.DefinableRel (fun q c => ∃ a < K, R q a ∧ ∃ e < K,
      e ≠ a ∧ S q e ∧ F.Common w K n a e c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor <;> definability

lemma fix_test (T : V → V → V → V → Prop) [Relativized.level.DefinableRel₄ T] (j y : V) :
    Relativized.level.DefinableRel (fun q e => T j y q e) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

theorem parts_defined (room : CountRoom X d) (short : testSize p ≤ (log X) ^ d)
    (f : V → V) [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    (G H : V → V → Prop) [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H]
        (w m P K n D y j : V) :
    Relativized.level.DefinablePred (F.Miss f (G j) (H j) w m P K n D y) ∧
    Relativized.level.DefinableRel (F.Rival f (G j) (H j) w m P K n D y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ds := F.score_formula room short G H w m P K n D
  have dS : Relativized.level.DefinableRel (fun q e => F.Score (G j) (H j) w m P K n D y q e) :=
    fix_test (fun j y q e => F.Score (G j) (H j) w m P K n D y q e) j y
  have dR : Relativized.level.DefinableRel (fun q a => F.Restriction f w m P K n y q a) := by
      definability
  exact F.error_formulas w K n (R := fun q a => F.Restriction f w m P K n y q a)
    (S := fun q e => F.Score (G j) (H j) w m P K n D y q e)

end WordField

end FailureParts

section RivalChange

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem restriction_change (hp : Exponential w p) (hK : Exponential (w * n) K)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r)
    (sub : F.Substitute w n r a b) (scale : F.Rescale w m P c q z) (f : V → V) (y : V) :
    F.Restriction f w m P K n y z b ↔ F.Restriction f w m P K n y q a := by
  constructor
  · intro test u hu
    obtain ⟨t, ⟨ht, rfl⟩, _⟩ := F.solve_mul hc nc hu
    obtain ⟨x, hx, e, v⟩ := test t ht
    exact ⟨x, hx, (F.rescale_on_curve hp ht hc scale y x).mp e,
      (F.substitute_evaluation hp hK hc ht h sub _).mp v⟩
  · intro test t ht
    obtain ⟨x, hx, e, v⟩ := test _ (F.closed.mul_lt _ hc _ ht)
    exact ⟨x, hx, (F.rescale_on_curve hp ht hc scale y x).mpr e,
      (F.substitute_evaluation hp hK hc ht h sub _).mpr v⟩

theorem rival_change (hp : Exponential w p) (hK : Exponential (w * n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X) ^ d)
    (hc : c < p) (nc : c ≠ 0) (scale : F.Rescale w m P c q z) (f : V → V)
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] (y D :
        V) :
    F.Rival f G H w m P K n D y q c ↔ F.Rival f G H w m P K n D y z 1 := by
  obtain ⟨r, _, h⟩ := F.weights_exist hp hK hc
  have perm := F.substitution_permutation hp hK hc nc h
  constructor
  · rintro ⟨a, ha, good, bad⟩
    obtain ⟨b, ⟨hb, sub⟩, _⟩ := perm.forward a ha
    exact ⟨b, hb, (F.restriction_change hp hK hc nc h sub scale f y).mpr good,
      (F.competitor_change hp hK room short hc nc h ha hb sub scale G H y D).mpr bad⟩
  · rintro ⟨b, hb, good, bad⟩
    obtain ⟨a, ⟨ha, sub⟩, _⟩ := perm.backward b hb
    exact ⟨a, ha, (F.restriction_change hp hK hc nc h sub scale f y).mp good,
      (F.competitor_change hp hK room short hc nc h ha hb sub scale G H y D).mp bad⟩

end WordField

end RivalChange

section ShortMass

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

lemma bit_matrix (P : V → V → Prop) [Relativized.level.DefinableRel P] :
    Graph₂ (fun i j => (truthBit (P i j) : V)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dp : Relativized.level.DefinablePred (fun z => P (π₁ z) (π₂ z)) := by definability
  apply (definable_pair_lift (bit_defined (fun z => P (π₁ z) (π₂ z)))).of_iff
  intro v
  simp

lemma Brief.transport (l : Brief m) {G : V → V → Prop} (perm : PermutationGraph m G)
    {P Q : V → Prop} (dp : Relativized.level.DefinablePred P)
    (e : ∀ i < m, ∀ j < m, G i j → (P i ↔ Q j)) : tally m P = tally m Q :=
  l.reindex l perm.formula (bit_defined P) perm.forward perm.backward
    (fun i hi j hj h => congrArg _ (propext (e i hi j hj h)))

theorem Brief.symmetry (l : Brief m) (r : Brief n)
    (P : V → V → Prop) [Relativized.level.DefinableRel P] (b : V)
    (eq : ∀ j < n, tally m (fun i => P i j) = b)
    (cap : ∀ i < m, tally n (P i) ≤ a) : n * b ≤ m * a := by
  have dp := bit_matrix P
  have e : total n (fun j => total m (fun i => truthBit (P i j))) = n * b :=
    ((sum_constant n b).congr (fun j hj => (eq j hj).symm)).total_eq
  rw [← e, ← l.swap r dp]
  exact (l.tot (r.family dp)).bound cap

lemma Brief.union_bound (l : Brief m) {P Q : V → Prop} (dp : Relativized.level.DefinablePred P)
    (dq : Relativized.level.DefinablePred Q) : tally m (fun i => P i ∨ Q i) ≤ tally m
        P + tally m Q := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have du : Relativized.level.DefinablePred (fun i => P i ∨ Q i) := by definability
  apply Sums.mono (l.choose_count _) (Sums.add (l.choose_count P) (l.choose_count Q))
  intro i _
  by_cases a : P i <;> by_cases b : Q i <;> simp [truthBit, a, b]

end ShortMass

section RivalAverage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

include F in
lemma nonzero_point {t : V} (ht : t < p - 1) : 1 + t < p ∧ 1 + t ≠ 0 := by
  constructor
  · rw [add_comm]
    exact (add_lt_add_left ht 1).trans_eq (sub_add_self_of_le F.closed.size.le)
  · exact (pos_iff_one_le.mpr le_self_add).ne'

theorem rival_average (hp : Exponential w p) (hP : Exponential (w * m) P)
    (hK : Exponential (w * n) K) (room : CountRoom X d) (short : testSize p ≤ (log X) ^ d)
    (l : Brief (P * P)) (r : Brief (p - 1)) (f : V → V) (G H : V → Prop)
    [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H]
    (dr : Relativized.level.DefinableRel (F.Rival f G H w m P K n D y))
    (cap : ∀ q < P * P, tally (p - 1) (fun t => F.Rival f G H w m P K n D y q (1 + t)) ≤ b) :
    (p - 1) * tally (P * P) (fun q => F.Rival f G H w m P K n D y q 1) ≤ P * P * b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : Relativized.level.DefinableRel (fun q t => F.Rival f G H w m P K n D y q (1 + t)) := by
      definability
  apply l.symmetry r (fun q t => F.Rival f G H w m P K n D y q (1 + t)) _ _ cap
  intro t ht
  obtain ⟨hc, nc⟩ := F.nonzero_point ht
  apply l.transport (F.rescale_permutation hp hP hc nc) (by definability)
  exact fun _ _ _ _ scale => F.rival_change hp hK room short hc nc scale f G H y D

end WordField

end RivalAverage

section FailureUnion

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem failure_union (hp : Exponential w p) (hP : Exponential (w * m) P)
    (l : Brief (P * P)) (f : V → V) (G H : V → V → Prop)
    (dm : Relativized.level.DefinablePred (F.Miss f (G j) (H j) w m P K n D y))
    (dr : Relativized.level.DefinableRel (F.Rival f (G j) (H j) w m P K n D y)) :
    tally (P * P) (F.Failure f G H w m P K n D j y) ≤
      tally (P * P) (F.Miss f (G j) (H j) w m P K n D y) +
      tally (P * P) (fun q => F.Rival f (G j) (H j) w m P K n D y q 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have perm := F.anchor_permutation hp hP F.closed.size one_ne_zero y
  have de : Relativized.level.DefinablePred (fun q => F.Rival f (G j) (H j) w m P K n D y q 1) := by
      definability
  apply le_trans _ (l.union_bound dm de)
  apply le_of_eq
  symm
  apply l.transport perm (by definability)
  intro q hq z hz eq
  constructor
  · rintro (⟨a, ha, e, miss⟩ | ⟨a, ha, e, rival⟩)
    · exact ⟨q, hq, eq, a, ha, e, .inl miss⟩
    · exact ⟨q, hq, eq, a, ha, e, .inr rival⟩
  · rintro ⟨v, hv, map, a, ha, e, h⟩
    have := (perm.backward z hz).unique ⟨hv, map⟩ ⟨hq, eq⟩
    subst v
    exact h.imp (fun miss => ⟨a, ha, e, miss⟩) (fun rival => ⟨a, ha, e, rival⟩)

end WordField

end FailureUnion

section RateArithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s h H D R U W T A B : V} {d C : ℕ}

lemma error_coefficient (high : 1 < H) (small : h < H) : 128 + 32 * h < H ^ 8 := by
  have two := one_lt_iff_two_le.mp high
  have e : (128 : V) ≤ 64 * H :=
    le_trans (show (128 : V) ≤ 64 * 2 by exact le_of_eq (by grind)) (Arithmetic.mul_le_mul_left two)
  have f : 32 * h < 64 * H := by
    have e₀ : (0 : V) < 32 := by exact_mod_cast (by decide : 0 < 32)
    have e₁ : (32 : V) ≤ 64 := by exact_mod_cast (by decide : 32 ≤ 64)
    exact (mul_lt_mul_of_pos_left small e₀).trans_le (Arithmetic.mul_le_mul_right e₁)
  have g : (128 : V) ≤ H ^ 7 := le_trans (show (128 : V) ≤ 2 ^ 7 by exact le_of_eq (by grind))
    (pow_le_pow_left₀ (Arithmetic.zero_le _) two 7)
  calc
    _ < 64 * H + 64 * H := add_lt_add_of_le_of_lt e f
    _ = 128 * H := by grind
    _ ≤ H ^ 7 * H := Arithmetic.mul_le_mul_right g
    _ = H ^ 8 := (pow_succ _ 7).symm

lemma DecoderScale.rate_room (S : DecoderScale X C d s w p K) :
    (log X) ^ 12 * (8 * (4 * (log X) ^ d) ^ 2 + 2 * curveDegree s * (4 * (log X) ^ d) ^
        2) ≤ p - 1 := by
  have pos := zero_lt_one.trans S.high
  have less :
      (log X) ^ 12 * (8 * (4 * (log X) ^ d) ^ 2 + 2 * curveDegree s * (4 * (log X) ^
          d) ^ 2) < p := by
    calc
      _ = ((log X) ^ d) ^ 2 * (log X) ^ 12 * (128 + 32 * curveDegree s) := by grind
      _ < ((log X) ^ d) ^ 2 * (log X) ^ 12 * (log X) ^ 8 :=
        mul_lt_mul_of_pos_left (error_coefficient S.high S.degree_small)
          (mul_pos (pow_pos (pow_pos pos d) 2) (pow_pos pos 12))
      _ = (log X) ^ (fieldExponent d) := by
        rw [← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm d]
        rfl
      _ ≤ p := S.lower
  apply (add_le_add_iff_right (1 : V)).mp
  rw [sub_add_self_of_le (pos_iff_one_le.mp S.alphabet.range_pos)]
  exact succ_le_iff_lt.mpr less

lemma combine_errors (nz : 0 < T) (room : H * (A + B) ≤ T) (union : W ≤ U + D)
    (miss : T * U ≤ R * A) (rival : T * D ≤ R * B) : H * W ≤ R := by
  apply (mul_le_mul_iff_right₀ nz).mp
  calc
    _ = H * (T * W) := by ac_rfl
    _ ≤ H * (T * (U + D)) := Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left union)
    _ = H * (T * U + T * D) := by rw [mul_add T]
    _ ≤ H * (R * A + R * B) := Arithmetic.mul_le_mul_left (add_le_add miss rival)
    _ = H * (A + B) * R := by grind
    _ ≤ T * R := Arithmetic.mul_le_mul_right room

end RateArithmetic

section UniqueRestriction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S

lemma point_power : Exponential (w * 32) (p ^ 32) := by
  simpa only [Nat.cast_ofNat] using power_scale S.alphabet 32

lemma sample_brief : Brief (p ^ 32 * p ^ 32) := by
  rw [← pow_add]
  exact brief_of_bound S.sample_short.2

lemma tail_brief : Brief (p - 1) := (brief_of_bound S.field_short).mono (sub_le_self p 1)

lemma degree_lt_field : curveDegree s < p := by
  exact S.degree_small.trans_le (le_trans (by
    simpa using pow_le_pow_right₀ S.high.le
      (show 1 ≤ fieldExponent d by unfold fieldExponent; omega)) S.lower)

theorem restriction_unique {f : V → V} (small : ∀ x < p ^ 32, f x < p)
    (ha : a < K) (hb : b < K)
    (ra : F.Restriction f w 32 (p ^ 32) K (curveDegree s + 1) y q a)
    (rb : F.Restriction f w 32 (p ^ 32) K (curveDegree s + 1) y q b) : a = b := by
  by_contra ne
  obtain ⟨r, hr, count⟩ := S.agreement F ha hb ne
  have eq : r = p * 1 := Sums.unique count ((sum_constant p 1).congr (by
    intro t ht
    obtain ⟨x, hx, cx, va⟩ := ra t ht
    obtain ⟨z, hz, cz, vb⟩ := rb t ht
    have := (F.curve_value S.alphabet S.point_power ht y (q % (p ^ 32)) (q / (p ^ 32))).unique
      ⟨hz, cz⟩ ⟨hx, cx⟩
    subst z
    have e : F.Common w K (curveDegree s + 1) a b t := ⟨_, small _ hx, va, vb⟩
    simp [truthBit, e]))
  rw [mul_one] at eq
  exact (hr.trans_lt S.degree_lt_field).ne eq

end DecoderScale

end UniqueRestriction

section LocalBounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

def ListBound (X : V) (d : ℕ) (s w K : V) : Prop :=
  ∀ (G H : V → Prop), Relativized.level.DefinablePred G → Relativized.level.DefinablePred H →
    ∀ y q a, a < K →
    tally (p - 1) (fun t => F.Competitor G H w 32 (p ^ 32) K (curveDegree s + 1)
      (4 * (log X) ^ d) y q a (1 + t)) ≤ 2 * curveDegree s * (4 * (log X) ^ d) ^ 2

def MissBound (X : V) (d : ℕ) (s w K : V) : Prop :=
  ∀ (f : V → V), Bounded₁ f → Relativized.level.DefinableFunction₁ f → (∀ x < p ^ 32, f x < p) →
    ∀ (G H : V → Prop), Relativized.level.DefinablePred G → Relativized.level.DefinablePred H →
    Advantage (F.Encoded f (p ^ 32)) G H (p ^ 33) ((log X) ^ d) 1 →
    ∀ y, (p - 1) * tally (p ^ 32 * p ^ 32)
      (F.Miss f G H w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d) y) ≤
      p ^ 32 * p ^ 32 * (8 * (4 * (log X) ^ d) ^ 2)

end WordField

theorem DecoderScale.rivals (S : DecoderScale X C d s w p K) (F : WordField p)
    (lists : F.ListBound X d s w K) (f : V → V) (small : ∀ x < p ^ 32, f x < p)
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H]
    (dr : Relativized.level.DefinableRel (F.Rival f G H w 32 (p ^ 32) K (curveDegree s + 1)
        (4 * (log X) ^ d) y))
    (existsTrue : ∀ q < p ^ 32 * p ^ 32, ∃ a < K, F.Restriction f w 32 (p ^ 32) K
        (curveDegree s + 1) y q a) :
    (p - 1) * tally (p ^ 32 * p ^ 32) (fun q =>
      F.Rival f G H w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d) y q 1) ≤
        p ^ 32 * p ^ 32 * (2 * curveDegree s * (4 * (log X) ^ d) ^ 2) := by
  apply F.rival_average S.alphabet S.point_power S.power S.room S.test_short
    S.sample_brief S.tail_brief f G H dr
  intro q hq
  obtain ⟨a, ha, ra⟩ := existsTrue q hq
  apply le_trans _ (lists G H inferInstance inferInstance y q a ha)
  apply le_of_eq
  congr 1
  funext t
  apply propext
  constructor
  · rintro ⟨b, hb, rb, hit⟩
    have := S.restriction_unique F small ha hb ra rb
    subst b
    exact hit
  · exact fun hit => ⟨a, ha, ra, hit⟩

end LocalBounds

section SectionSixBounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s n : V} {d C : ℕ}

lemma tail_positive (hp : 1 < p) : 0 < p - 1 := by
  apply (add_lt_add_iff_right (1 : V)).mp
  rwa [zero_add, sub_add_self_of_le hp.le]

theorem DecoderScale.rate (S : DecoderScale X C d s w p K) (F : WordField p)
    (miss : F.MissBound X d s w K) (lists : F.ListBound X d s w K) (loc : V → V) :
    F.RateBound X C d s w K loc := by
  intro f Y bf df table G H dG dH j adv i hi
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let y := loc i
  have g : Relativized.level.DefinablePred (fun x => G j x) := by definability
  have h : Relativized.level.DefinablePred (fun x => H j x) := by definability
  have failed := F.failure_formula S.room S.test_short f G H w 32 (p ^ 32) K
    (curveDegree s + 1) (4 * (log X) ^ d)
  have dy : Relativized.level.DefinablePred (fun z =>
      F.Failure f G H w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d) j y
          z) := by definability
  obtain ⟨dm, dr⟩ := F.parts_defined S.room S.test_short f G H w 32 (p ^ 32) K
    (curveDegree s + 1) (4 * (log X) ^ d) y j
  refine ⟨_, S.sample_brief.choose_count (fun z =>
    F.Failure f G H w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d) j y z), ?_⟩
  exact combine_errors (tail_positive F.closed.size) S.rate_room
    (F.failure_union S.alphabet S.point_power S.sample_brief f G H dm dr)
    (miss f bf df table.1 _ _ g h adv y)
    (S.rivals F lists f table.1 _ _ dr (table.2.2.2 i hi))

def LocalBounds (X : V) (C d : ℕ) : Prop :=
  ∀ s w p K, DecoderScale X C d s w p K → ∀ F : WordField p,
    F.MissBound X d s w K ∧ F.ListBound X d s w K

theorem LocalBounds.curves (h : LocalBounds X C d) : CurveInputs X C d := by
  intro s w p K S F
  obtain ⟨miss, lists⟩ := h s w p K S F
  exact ⟨gridLocation s p 32, inferInstance, inferInstance, S.interpolation F,
      S.rate F miss lists _⟩

theorem section_six_from_bounds (C d : ℕ) (hc : 1 ≤ C)
    (large : (curveThreshold C d : V) ≤ log X)
    (length : n ≤ (C : V) * log X) (first : LocalBounds X C (d + 10)) (second : LocalBounds X C d) :
    ∃ N D, Exponential n N ∧ N ≤ X ^ C ∧ 0 < D ∧
      D ≤ (log X) ^ (d + 10 + 2 * firstScale (decoderWidth (d + 10))) ∧
      ∀ A : V → Prop, Relativized.level.DefinablePred A → ∃ r, Estimates A n N D ((log X) ^ d) r :=
  section_six_from_curves C d hc large length first.curves second.curves

end SectionSixBounds

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Pack sums -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.unusedSectionVars false

section PackSum

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

theorem Brief.pack (l : Brief m) (r : Brief n) (df : Graph₁ f) :
    total (m * n) f = total n (fun j => total m (fun i => f (i + m * j))) := by
  obtain ⟨u, h, e⟩ := (l.mul r).tot df
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := h.bounded
  have := h.formula
  have db : Graph₁ (fun j => u (m * j)) := by definability
  symm
  apply Sums.total_eq
  refine ⟨fun j => u (m * j), ⟨db.1, db.2, by simp [h.zero], ?_⟩, e⟩
  intro j hj
  have top : m * (j + 1) ≤ m * n := Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr hj)
  rw [mul_add, mul_one] at top
  rw [mul_add, mul_one]
  have line : Graph₁ (fun i => f (i + m * j)) := by definability
  exact sum_append (h.restrict top).sums (h.restrict (le_self_add.trans top)).sums
    ((l.tot line).congr fun i _ => congrArg f (add_comm _ _))

lemma low_pack (hi : a < m) (j : V) : (a + m * j) % m = a := by
  rw [add_comm, mul_comm m, mod_mul_add_of_lt _ _ hi]

lemma high_pack (hi : a < m) (j : V) : (a + m * j) / m = j := by
  rw [div_add_mul_self' _ _ ((Arithmetic.zero_le a).trans_lt hi), div_eq_zero_of_lt _ hi, zero_add]

theorem Brief.unpack (l : Brief m) (r : Brief n) (df : Graph₁ f)
    {q : V → V → V} (dq : Graph₂ q)
    (e : ∀ i < m, ∀ j < n, f (i + m * j) = q j i) :
    total (m * n) f = total n (fun j => total m (q j)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  rw [l.pack r df]
  apply r.identify (l.family dq)
  intro j hj
  symm
  apply l.identify (f := fun i => q j i) (by definability)
  exact fun i hi => (e i hi j hj).symm

end PackSum

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Moments -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section Gram

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

lemma matrix_weight {Q : V → V → V} (dq : Graph₂ Q)
    (df : Graph₁ f) :
    Graph₂ (fun i j => Q i j * f i) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  have := df.1
  have := df.2
  definability

theorem Brief.gram (l : Brief m) (r : Brief n) {U W : V → V → V}
    (du : Graph₂ U) (dw : Graph₂ W) :
    total m (fun i => total n (U i) * total n (W i)) =
      total n (fun j => total n (fun k => total m (fun i => U i j * W i k))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  have := dw.1
  have := dw.2
  have rowU (i : V) : Graph₁ (fun j => U i j) := by definability
  have rowW (i : V) : Graph₁ (fun j => W i j) := by definability
  apply Eq.trans _ ((l.swap r (matrix_weight du (r.family dw))).trans _)
  · exact congrArg (total m) (funext fun i => (r.right_times (rowU i) _).symm)
  apply congrArg (total n)
  funext j
  have key : Graph₂ (fun i k => U i j * W i k) := by definability
  exact Eq.trans (congrArg (total m) (funext fun i => (r.times (rowW i) (U i j)).symm))
    (l.swap r key)

theorem Brief.gram_def (l : Brief m) {U W : V → V → V}
    (du : Graph₂ U) (dw : Graph₂ W) :
    Graph₂ (fun j k => total m (fun i => U i j * W i k)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  have := dw.1
  have := dw.2
  exact l.family₂ (q := fun j k i => U i j * W i k) (by definability)

end Gram

section SecondMoment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

theorem Brief.column_mean (l : Brief m) (r : Brief n) {U : V → V → V}
    (du : Graph₂ U) (eq : ∀ j < n, total m (fun i => U i j) = m * a) :
    total m (fun i => total n (U i)) = m * (n * a) := by
  rw [l.swap r du, ((sum_constant n (m * a)).congr (fun j hj => (eq j hj).symm)).total_eq]
  ac_rfl

theorem Brief.diagonal (r : Brief n) {U : V → V → V} (du : Graph₂ U)
    (diag : ∀ j < n, U j j ≤ b)
    (off : ∀ j < n, ∀ k < n, j ≠ k → U j k ≤ a) :
    total n (fun j => total n (U j)) ≤ n * (n * a + b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  apply (r.tot (r.family du)).bound
  intro j hj
  have row : Graph₁ (fun k => U j k) := by definability
  have e : Sums n (fun k => b * truthBit (k = j)) b := by
    have q := sum_single (f := fun k => b * truthBit (k = j)) hj
      (fun i _ ne => by simp [truthBit, ne])
    simpa only [truthBit, ite_true, mul_one] using q
  apply (r.tot row).mono ((sum_constant n a).add e)
  intro k hk
  by_cases ne : j = k
  · subst k
    simp only [truthBit, ite_true, mul_one]
    exact (diag j hj).trans le_add_self
  · exact (off j hj k hk ne).trans le_self_add

theorem Brief.second_moment (l : Brief m) (r : Brief n) {U : V → V → V}
    (du : Graph₂ U) (cap : ∀ i < m, ∀ j < n, U i j ≤ b)
    (off : ∀ j < n, ∀ k < n, j ≠ k → total m (fun i => U i j * U i k) = m * (a * a)) :
    total m (fun i => total n (U i) * total n (U i)) ≤
      m * ((n * a) * (n * a)) + n * (m * (b * b)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  rw [l.gram r du du]
  have diag (j : V) (hj : j < n) :
      total m (fun i => U i j * U i j) ≤ m * (b * b) := by
    have d : Graph₁ (fun i => U i j * U i j) := by definability
    exact (l.tot d).bound (fun i hi => times_le (cap i hi j hj) (cap i hi j hj))
  exact (r.diagonal (l.gram_def du du) diag
    (fun j hj k hk ne => (off j hj k hk ne).le)).trans_eq (by grind)

end SecondMoment

section TailSquare

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

lemma gap_square (le : a + c ≤ b) : c * c + 2 * b * a ≤ a * a + b * b := by
  have eq := sub_add_self_of_le (le_self_add.trans le : a ≤ b)
  have hc : c ≤ b - a := (add_le_add_iff_right a).mp (by rwa [eq, add_comm c])
  have e : (b - a) * (b - a) + 2 * b * a = a * a + b * b := by
    generalize h : b - a = t at *
    rw [← eq]
    grind
  exact (add_le_add_left (times_le hc hc) _).trans_eq e

variable {D : V}

lemma flag_square (P : Prop) (h : P → D * a + c ≤ D * b) :
    c * c * truthBit P + (D * D * (2 * b)) * a ≤ D * D * (a * a) + D * D * (b * b) := by
  by_cases e : P
  · simp only [truthBit, e, ite_true, mul_one]
    exact le_trans (le_of_eq (show _ = c * c + 2 * (D * b) * (D * a) by grind))
      ((gap_square (h e)).trans_eq (by grind))
  · simp only [truthBit, e, ite_false, mul_zero, zero_add]
    exact le_trans (le_of_eq (show _ = 2 * (D * a) * (D * b) by grind))
      ((two_mul_le_add_sq (D * a) (D * b)).trans_eq (by grind))

theorem brief_chebyshev {P : V → Prop} (count : CountOf m P v) (s : Sums m f (m * b))
    (sqsum : Sums m (fun i => f i * f i) u) (moment : u ≤ m * (b * b) + k)
    (low : ∀ i < m, P i → D * f i + c ≤ D * b) : c * c * v ≤ D * D * k := by
  have h := Sums.mono ((Sums.scale count (c * c)).add (s.scale (D * D * (2 * b))))
    ((sqsum.scale (D * D)).add (sum_constant m (D * D * (b * b))))
    (fun i hi => flag_square (P i) (low i hi))
  have g := h.trans (add_le_add_left (Arithmetic.mul_le_mul_left moment) _)
  apply (add_le_add_iff_right (D * D * (2 * b) * (m * b))).mp
  exact g.trans_eq (by grind)

end TailSquare

section Variance

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

theorem Brief.variance (l : Brief m) (r : Brief n) (hn : 0 < n) (hc : 0 < c)
    {U : V → V → V} (du : Graph₂ U) {D : V} {P : V → Prop}
    (dp : Relativized.level.DefinablePred P)
    (cap : ∀ i < m, ∀ j < n, U i j ≤ 2 * c)
    (mean : ∀ j < n, total m (fun i => U i j) = m * a)
    (off : ∀ j < n, ∀ k < n, j ≠ k → total m (fun i => U i j * U i k) = m * (a * a))
    (low : ∀ i < m, P i → D * total n (U i) + n * c ≤ D * (n * a)) :
    n * tally m P ≤ m * (8 * D ^ 2) := by
  have sqd {z : V → V} (dz : Graph₁ z) :
      Graph₁ (fun i => z i * z i) := by
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
    have := dz.1
    have := dz.2
    definability
  have sd := r.family du
  have e := l.column_mean r du mean
  have s := l.tot sd
  rw [e] at s
  have b := brief_chebyshev (l.choose_count P) s (l.tot (sqd sd))
    (l.second_moment r du cap off) low
  apply (mul_le_mul_iff_right₀ (mul_pos hn (mul_pos hc hc))).mp
  change n * (c * c) * (n * total m (fun i => truthBit (P i))) ≤ _
  rw [show n * (c * c) * (n * total m (fun i => truthBit (P i))) =
      n * c * (n * c) * total m (fun i => truthBit (P i)) by ac_rfl]
  apply b.trans
  have le : (4 : V) ≤ 8 := by simpa using (Nat.cast_le (α := V)).mpr (by decide : 4 ≤ 8)
  apply le_trans _ (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left
    (Arithmetic.mul_le_mul_right le)))
  exact le_of_eq (by grind)

end Variance

section CurveMatrix

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

def Samples (w m P y : V) (x : V → V → V) : Prop :=
  ∀ q t, t < p - 1 → x q t < P ∧ F.OnCurve w m y (1 + t) (q % P) (q / P) (x q t)

theorem sample_matrix (hp : Exponential w p) (hP : Exponential (w * m) P) (y : V) :
    ∃ x, Graph₂ x ∧ F.Samples w m P y x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ex (q t : V) := F.curve_value hp hP (mod_lt (1 + t) F.pow.pos) y (q % P) (q / P)
  let x := fun q t => Classical.choose! (ex q t)
  have spec (q t z : V) : z = x q t ↔ z < P ∧ F.OnCurve w m y ((1 + t) % p) (q % P) (q / P) z :=
    Classical.choose!_eq_iff_right _
  have dx : Relativized.level.DefinableRel₃
      (fun z q t => z < P ∧ F.OnCurve w m y ((1 + t) % p) (q % P) (q / P) z) := by
    unfold OnCurve curve
    definability
  refine ⟨x, ⟨⟨&P, fun v => ((spec (v 0) (v 1) _).mp rfl).1.le⟩,
    dx.of_iff (fun v => spec (v 1) (v 2) (v 0))⟩, ?_⟩
  intro q t ht
  have u := (spec q t _).mp rfl
  have e : (1 + t) % p = 1 + t := by simpa using low_pack (F.nonzero_point ht).1 0
  rwa [e] at u

lemma sample_unique (hp : Exponential w p) (hP : Exponential (w * m) P)
    {x : V → V → V} (hx : F.Samples w m P y x) {t : V} (ht : t < p - 1)
    (hz : z < P) (e : F.OnCurve w m y (1 + t) (q % P) (q / P) z) : x q t = z :=
  (F.curve_value hp hP (F.nonzero_point ht).1 y (q % P) (q / P)).unique (hx _ _ ht) ⟨hz, e⟩

end WordField

end CurveMatrix

section PackProduct

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

theorem Brief.coord (l : Brief m) (df : Graph₁ f) :
    total (m * m) (fun z => f (z % m)) = m * total m f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  rw [l.unpack l (f := fun z => f (z % m)) (q := fun _ i => f i)
    (by definability) (by definability) (fun i hi j _ => congrArg f (low_pack hi j))]
  exact (sum_constant _ _).total_eq

theorem Brief.product (l : Brief m) (r : Brief n)
    (df : Graph₁ f) (dg : Graph₁ g) :
    total (m * n) (fun z => f (z % m) * g (z / m)) = total m f * total n g := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  have h (i : V) (hi : i < m) (j : V) (_ : j < n) :
      f ((i + m * j) % m) * g ((i + m * j) / m) = f i * g j := by rw [low_pack hi, high_pack hi]
  rw [l.unpack r (f := fun z => f (z % m) * g (z / m)) (q := fun j i => f i * g j)
    (by definability) (by definability) h]
  exact (congrArg (total n) (funext fun j => l.right_times df (g j))).trans (r.times dg _)

end PackProduct

section CurveVariance

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem sample_variance (hp : Exponential w p) (hP : Exponential (w * m) P)
    (l : Brief P) (r : Brief (p - 1)) {x : V → V → V} (dx : Graph₂ x)
    (hx : F.Samples w m P y x) {f : V → V} (df : Graph₁ f)
    (cap : ∀ i < P, f i ≤ 2 * p) {E : V → Prop} (dE : Relativized.level.DefinablePred E)
    (low : ∀ q < P * P, E q →
      D * (P * total (p - 1) (fun t => f (x q t))) + (p - 1) * (P * p) ≤ D *
          ((p - 1) * total P f)) :
    (p - 1) * tally (P * P) E ≤ P * P * (8 * D ^ 2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dx.1
  have := dx.2
  have := df.1
  have := df.2
  have du : Graph₂ (fun i j => P * f (x i j)) := by definability
  have row (i : V) : Graph₁ (fun j => f (x i j)) := by definability
  have col (j : V) : Graph₁ (fun i => f (x i j)) := by definability
  apply (l.mul l).variance r (tail_positive F.closed.size) (mul_pos hP.range_pos F.pow.pos)
    (a := total P f) du dE
  · intro i _ j hj
    exact (Arithmetic.mul_le_mul_left (cap _ (hx i j hj).1)).trans_eq (by ac_rfl)
  · intro j hj
    obtain ⟨ht, nt⟩ := F.nonzero_point hj
    have perm := F.anchor_permutation hp hP ht nt y
    have e : total (P * P) (fun i => f (x i j)) = total (P * P) (fun z => f (z % P)) :=
      (l.mul l).reindex (l.mul l) perm.formula (col j) perm.forward perm.backward
        (fun _ _ z _ h => congrArg f (F.sample_unique hp hP hx hj (mod_lt z hP.range_pos) h.1))
    rw [(l.mul l).times (col j), e, l.coord df, mul_assoc]
  · intro j hj k hk ne
    obtain ⟨ht, nt⟩ := F.nonzero_point hj
    obtain ⟨hu, nu⟩ := F.nonzero_point hk
    have perm := F.curve_permutation hp hP ht hu nt nu (fun e => ne (add_left_cancel e)) y
    have dp : Graph₁ (fun i => P * f (x i j) * (P * f (x i k))) := by definability
    have dw : Graph₁ (fun i => P * f i) := by definability
    have e : total (P * P) (fun i => P * f (x i j) * (P * f (x i k))) =
        total (P * P) (fun z => P * f (z % P) * (P * f (z / P))) := by
      apply (l.mul l).reindex (l.mul l) perm.formula dp perm.forward perm.backward
      intro i _ z hz h
      rw [F.sample_unique hp hP hx hj (mod_lt z hP.range_pos) h.1,
        F.sample_unique hp hP hx hk (div_lt_of_lt_mul hz) h.2]
    rw [e, l.product l dw dw, l.times df]
    ac_rfl
  · intro i hi h
    rw [r.times (row i)]
    exact low i hi h

end WordField

end CurveVariance

section ShiftedScore

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p P m a b c : V} {A B : V → Prop} {w : V → V}

noncomputable def votes (p P : V) (A : V → Prop) (x : V) : V :=
  tally p (fun v => A (x + P * v))

lemma votes_defined (l : Brief p) (P : V) (dA : Relativized.level.DefinablePred A) :
    Graph₁ (votes p P A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun x v => A (x + P * v)) := by definability
  exact l.family (bit_matrix (fun x v => A (x + P * v)))

lemma votes_bound (l : Brief p) (P : V) (dA : Relativized.level.DefinablePred A) (x : V) :
    votes p P A x ≤ p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun v => A (x + P * v)) := by definability
  exact count_bit_bound (l.choose_count (fun v => A (x + P * v)))

def Shifted (p P : V) (A B : V → Prop) (w : V → V) : Prop :=
  ∀ x, w x + votes p P B x = p + votes p P A x

lemma shift_difference {f g : V → V} (df : Graph₁ f)
    (dg : Graph₁ g) (p : V) :
    Graph₁ (fun x => p + f x - g x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  definability

theorem shifted_exists (l : Brief p) (P : V)
    (dA : Relativized.level.DefinablePred A) (dB : Relativized.level.DefinablePred B) :
    ∃ w, Graph₁ w ∧ Shifted p P A B w ∧ ∀ x < P, w x ≤ 2 * p := by
  refine ⟨_, shift_difference (votes_defined l P dA) (votes_defined l P dB) p, ?_, ?_⟩
  · intro x
    exact sub_add_self_of_le ((votes_bound l P dB x).trans le_self_add)
  · intro x _
    rw [two_mul]
    exact (sub_le_self _ _).trans (add_le_add_right (votes_bound l P dA x) _)

lemma flatten_votes (l : Brief p) (r : Brief P)
    (dA : Relativized.level.DefinablePred A) (ha : CountOf (P * p) A a) : total P
        (votes p P A) = a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun x v => A (x + P * v)) := by definability
  exact (r.swap l (bit_matrix (fun x v => A (x + P * v)))).trans
    ((r.pack l (bit_defined A)).symm.trans (Sums.total_eq ha))

end ShiftedScore

section ScoreGap

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p P m a b c D W u v z : V} {A B : V → Prop} {w : V → V}

lemma sum_shift {f g : V → V} (l : Brief m) (df : Graph₁ f)
    (dg : Graph₁ g) (dw : Graph₁ w)
    (e : ∀ i < m, w i + g i = p + f i) :
    total m w + total m g = m * p + total m f :=
  Sums.unique (((l.tot dw).add (l.tot dg)).congr e) ((sum_constant m p).add (l.tot df))

lemma raise_margin (adv : W * v + m < W * u) (e : z + v = m + u) :
    4 * W * m + 2 * m ≤ 4 * W * z := by
  have two : (2 : V) ≤ 4 := by exact_mod_cast (by decide : 2 ≤ 4)
  apply (add_le_add_iff_right (4 * W * v)).mp
  calc
    _ = 4 * W * m + (4 * (W * v) + 2 * m) := by grind
    _ ≤ 4 * W * m + (4 * (W * v) + 4 * m) := add_le_add_right
      (add_le_add_right (Arithmetic.mul_le_mul_right two) _) _
    _ = 4 * W * m + 4 * (W * v + m) := by grind
    _ ≤ 4 * W * m + 4 * (W * u) := add_le_add_right (Arithmetic.mul_le_mul_left adv.le) _
    _ = 4 * W * (m + u) := by grind
    _ = _ := by rw [← e, mul_add]

theorem global_score (l : Brief p) (r : Brief P)
    (dA : Relativized.level.DefinablePred A) (dB : Relativized.level.DefinablePred B)
    (dw : Graph₁ w) (s : Shifted p P A B w)
    (ha : CountOf (P * p) A a) (hb : CountOf (P * p) B b)
    (adv : W * b + P * p < W * a) :
    4 * W * (P * p) + 2 * (P * p) ≤ 4 * W * total P w := by
  have e := sum_shift r (votes_defined l P dA) (votes_defined l P dB) dw (fun i _ => s i)
  rw [flatten_votes l r dA ha, flatten_votes l r dB hb] at e
  exact raise_margin adv e

lemma score_deficit (e : z + v = m * p + u) (low : D * u ≤ D * v + p * m)
    (high : D * (P * p) + 2 * (P * p) ≤ D * a) : D * (P * z) + m * (P * p) ≤ D * (m * a) := by
  have bound : D * z ≤ D * (m * p) + p * m := by
    apply (add_le_add_iff_right (D * v)).mp
    calc
      _ = D * (z + v) := (mul_add _ _ _).symm
      _ = D * (m * p) + D * u := by rw [e, mul_add]
      _ ≤ D * (m * p) + (D * v + p * m) := add_le_add_right low _
      _ = _ := by ac_rfl
  calc
    _ = P * (D * z) + m * (P * p) := by ac_rfl
    _ ≤ P * (D * (m * p) + p * m) + m * (P * p) := add_le_add_left
        (Arithmetic.mul_le_mul_left bound) _
    _ = m * (D * (P * p) + 2 * (P * p)) := by grind
    _ ≤ m * (D * a) := Arithmetic.mul_le_mul_left high
    _ = _ := by ac_rfl

end ScoreGap

section TrueEvent

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

variable {f : V → V} {x : V → V → V}

theorem true_event (hp : Exponential w p) (hP : Exponential (w * m) P)
    (hK : Exponential (w * n) K) (small : ∀ i < P, f i < p)
    (hx : F.Samples w m P y x) (ra : F.Restriction f w m P K n y q a)
    (G H : V → Prop) {t v : V} (ht : t < p - 1) (hv : v < p) :
    F.Event G H w m P K n y q a (v + p * t) ↔
      Select (F.Encoded f P) G H (x q t + P * v) := by
  have ht' := (F.nonzero_point ht).1
  obtain ⟨z, hz, cz, ev⟩ := ra _ ht'
  have eq := F.sample_unique hp hP hx ht hz cz
  subst z
  have sx := hx q t ht
  have hi : testPoint p (v + p * t) = 1 + t := by
    rw [testPoint, high_pack hv, add_comm]
  unfold Event Select Encoded
  rw [hi, low_pack hv, low_pack sx.1, high_pack sx.1]
  constructor
  · rintro ⟨i, hi, u, hu, ci, eu, h⟩
    have := F.sample_unique hp hP hx ht hi ci
    subst i
    have := (F.evaluate_unique hp hK le_rfl ht' a).unique ⟨hu, eu⟩ ⟨small _ sx.1, ev⟩
    subst u
    exact h
  · exact fun h => ⟨_, sx.1, _, small _ sx.1, sx.2, ev, h⟩

theorem event_tally (hp : Exponential w p) (hP : Exponential (w * m) P)
    (hK : Exponential (w * n) K) (small : ∀ i < P, f i < p)
    (hx : F.Samples w m P y x) (dx : Graph₂ x)
    (ra : F.Restriction f w m P K n y q a) (l : Brief p)
    [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] :
    CountOf (testSize p) (F.Event G H w m P K n y q a)
      (total (p - 1) (fun t => votes p P (Select (F.Encoded f P) G H) (x q t))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dx.1
  have := dx.2
  have r := l.mono (sub_le_self p 1)
  have de : Relativized.level.DefinablePred (fun i => F.Event G H w m P K n y q a i) := by
      definability
  have ds : Relativized.level.DefinableRel (fun t v =>
      Select (F.Encoded f P) G H (x q t + P * v)) := by definability
  have h := l.unpack r (bit_defined (fun i => F.Event G H w m P K n y q a i))
    (bit_matrix (fun t v => Select (F.Encoded f P) G H (x q t + P * v)))
    (fun _ hv _ ht => congrArg _ (propext (F.true_event hp hP hK small hx ra G H ht hv)))
  exact h ▸ (l.mul r).choose_count (fun i => F.Event G H w m P K n y q a i)

end WordField

end TrueEvent

section Deficient

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

lemma compose_row {x : V → V → V} {f : V → V} (dx : Graph₂ x)
    (df : Graph₁ f) (q : V) :
    Graph₁ (fun t => f (x q t)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dx.1
  have := dx.2
  have := df.1
  have := df.2
  definability

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem deficient (hp : Exponential w p) (hP : Exponential (w * m) P)
    (hK : Exponential (w * n) K) (l : Brief p)
    {f : V → V} [Bounded₁ f] [Relativized.level.DefinableFunction₁ f] (small : ∀ i < P, f i < p)
    {x : V → V → V} (hx : F.Samples w m P y x) (dx : Graph₂ x)
    {G H : V → Prop} [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H]
    {u : V → V} (du : Graph₁ u)
    (shift : Shifted p P (Select (F.Encoded f P) G H) (Select (F.Encoded f P) H G) u)
    (high : D * (P * p) + 2 * (P * p) ≤ D * total P u)
    (miss : F.Miss f G H w m P K n D y q) :
    D * (P * total (p - 1) (fun t => u (x q t))) + (p - 1) * (P * p) ≤ D *
        ((p - 1) * total P u) := by
  obtain ⟨a, _, ra, fail⟩ := miss
  have sum := sum_shift (l.mono (sub_le_self p 1))
    (compose_row dx (votes_defined l P (A := Select (F.Encoded f P) G H) inferInstance) q)
    (compose_row dx (votes_defined l P (A := Select (F.Encoded f P) H G) inferInstance) q)
    (compose_row dx du q) (fun t _ => shift (x q t))
  apply score_deficit sum _ high
  apply le_of_not_ge
  intro h
  exact fail ⟨_, _, F.event_tally hp hP hK small hx dx ra l G H,
    F.event_tally hp hP hK small hx dx ra l H G, h⟩

end WordField

end Deficient

section MissBound

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S

lemma point_brief : Brief (p ^ 32) :=
  brief_of_bound ((pow_le_pow_right₀ (pos_iff_one_le.mp S.alphabet.range_pos)
    (by decide : 32 ≤ 65)).trans S.short)

lemma score_defined (G H : V → Prop) [Relativized.level.DefinablePred G]
    [Relativized.level.DefinablePred H] (y : V) :
    Relativized.level.DefinableRel (fun q a => F.Score G H w 32 (p ^ 32) K
      (curveDegree s + 1) (4 * (log X) ^ d) y q a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have g : Relativized.level.DefinableRel (fun (_ : V) v => G v) := by definability
  have h : Relativized.level.DefinableRel (fun (_ : V) v => H v) := by definability
  have t := F.score_formula S.room S.test_short (fun _ v => G v) (fun _ v => H v)
    w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d)
  exact WordField.fix_test (fun (_ : V) y q a =>
    F.Score G H w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d) y q a) 0 y

theorem miss_bound : F.MissBound X d s w K := by
  intro f bf df small G H dg dh adv y
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dA : Relativized.level.DefinablePred (Select (F.Encoded f (p ^ 32)) G H) := inferInstance
  have dB : Relativized.level.DefinablePred (Select (F.Encoded f (p ^ 32)) H G) := inferInstance
  have l := brief_of_bound S.field_short
  obtain ⟨u, du, shift, cap⟩ := shifted_exists l (p ^ 32) dA dB
  rw [show p ^ 33 = p ^ 32 * p from pow_succ _ 32] at adv
  obtain ⟨a, b, ha, hb, adv⟩ := adv
  rw [one_mul] at adv
  have high := global_score l S.point_brief dA dB du shift ha hb adv
  obtain ⟨x, dx, hx⟩ := F.sample_matrix S.alphabet S.point_power y
  have ds := S.score_defined F G H y
  have dr : Relativized.level.DefinableRel (fun q a =>
    F.Restriction f w 32 (p ^ 32) K (curveDegree s + 1) y q a) := by definability
  have de := (F.error_formulas (fun q a =>
    F.Restriction f w 32 (p ^ 32) K (curveDegree s + 1) y q a)
    (fun q a => F.Score G H w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d) y q a)
    w K (curveDegree s + 1)).1
  apply F.sample_variance S.alphabet S.point_power S.point_brief S.tail_brief dx hx du cap de
  intro q _ miss
  exact F.deficient S.alphabet S.point_power S.power l small hx dx du shift high miss

end DecoderScale

end MissBound

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

/-! ## Lists -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section ListScalar

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n h p D N a b u v x y S A B : V}

lemma correlation_square (D N u v : V) :
    2 * D * N * u + D ^ 2 * (u + v) ^ 2 ≤ 2 * D * N * v + (2 * D ^ 2 * (u * u + v * v) + N ^ 2) :=
        by
  apply (add_le_add_iff_right (2 * (D * u) * (D * v))).mp
  calc
    _ = 2 * (D * u) * (D * v + N) + D ^ 2 * (u + v) ^ 2 := by grind
    _ ≤ (D * u) ^ 2 + (D * v + N) ^ 2 + D ^ 2 * (u + v) ^ 2 :=
      add_le_add_left (two_mul_le_add_sq (D * u) (D * v + N)) _
    _ = _ := by grind

lemma row_square (D : V) (size : u + v = N)
    (mode : a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    2 * D * N * a + D ^ 2 * N ^ 2 ≤ 2 * D * N * b + (2 * D ^ 2 * (u * u + v * v) + N ^ 2) := by
  rcases mode with rfl | ⟨e, f⟩ | ⟨e, f⟩
  · apply add_le_add_right
    calc
      _ = D ^ 2 * ((u * u + v * v) + 2 * u * v) := by rw [← size]; grind
      _ ≤ D ^ 2 * ((u * u + v * v) + (u ^ 2 + v ^ 2)) :=
        Arithmetic.mul_le_mul_left (add_le_add_right (two_mul_le_add_sq u v) _)
      _ = 2 * D ^ 2 * (u * u + v * v) := by grind
      _ ≤ _ := le_self_add
  · rw [e, f]
    have z := correlation_square D N u v
    rwa [size] at z
  · rw [e, f]
    have z := correlation_square D N v u
    rwa [add_comm v u, size, add_comm (v * v)] at z

lemma list_energy (pass : D * B + m * N ≤ D * A)
    (sqsum : 2 * D * N * A + m * (D ^ 2 * N ^ 2) ≤ 2 * D * N * B + (2 * D ^ 2 * S + m * N ^ 2))
    (gram : 2 * S ≤ N * (N * (m + p * h) + m * h)) :
    m * N ^ 2 ≤ D ^ 2 * N * (N * (p * h) + m * h) := by
  apply (add_le_add_iff_right (2 * D * N * B + m * (D ^ 2 * N ^ 2) + m * N ^ 2)).mp
  calc
    _ = 2 * N * (D * B + m * N) + m * (D ^ 2 * N ^ 2) := by grind
    _ ≤ 2 * N * (D * A) + m * (D ^ 2 * N ^ 2) :=
      add_le_add_left (Arithmetic.mul_le_mul_left pass) _
    _ = 2 * D * N * A + m * (D ^ 2 * N ^ 2) := by ac_rfl
    _ ≤ _ := sqsum
    _ = 2 * D * N * B + (D ^ 2 * (2 * S) + m * N ^ 2) := by ac_rfl
    _ ≤ 2 * D * N * B + (D ^ 2 * (N * (N * (m + p * h) + m * h)) + m * N ^ 2) :=
      add_le_add_right (add_le_add_left (Arithmetic.mul_le_mul_left gram) _) _
    _ = _ := by grind

lemma list_cancel (hp : 0 < p) (hn : 0 < n) (room : 2 * h * D ^ 2 ≤ n)
    (e : p * n * N ^ 2 ≤ D ^ 2 * N * (N * (p * h) + p * n * h)) : N ≤ 2 * h * D ^ 2 := by
  rcases (Arithmetic.zero_le N).eq_or_lt with z | pos
  · rw [← z]; exact Arithmetic.zero_le _
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos hp hn) pos)).mp
  apply (add_le_add_iff_left (p * n * N ^ 2)).mp
  calc
    _ = 2 * (p * n * N ^ 2) := by grind
    _ ≤ 2 * (D ^ 2 * N * (N * (p * h) + p * n * h)) := Arithmetic.mul_le_mul_left e
    _ = p * N ^ 2 * (2 * h * D ^ 2) + p * n * N * (2 * h * D ^ 2) := by grind
    _ ≤ p * N ^ 2 * n + p * n * N * (2 * h * D ^ 2) := add_le_add_left
        (Arithmetic.mul_le_mul_left room) _
    _ = _ := by ac_rfl

end ListScalar

section ListGram

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n h p D N a b u v x y S : V} {U W A B : V → V → V} {L : V → Prop}

noncomputable def innerSum (m : V) (U : V → V → V) (j k : V) :=
  total m (fun i => U i j * U i k)

noncomputable def squareMass (m n : V) (U : V → V → V) :=
  total m (fun i => total n (U i) * total n (U i))

theorem Brief.inner_rows (l : Brief m) (r : Brief n) (du : Graph₂ U) :
    Sums n (fun j => total n (innerSum m U j)) (squareMass m n U) := by
  unfold squareMass
  rw [l.gram r du du]
  exact r.tot (r.family (l.gram_def du du))

theorem Brief.inner_bound (l : Brief m) (r : Brief n)
    (du : Graph₂ U) (dw : Graph₂ W)
    (active : CountOf n L N)
    (cap : ∀ j < n, 2 * (total n (innerSum m U j) + total n (innerSum m W j)) ≤
      (N * (m + p * h) + m * h) * truthBit (L j)) :
    2 * (squareMass m n U + squareMass m n W) ≤ N * (N * (m + p * h) + m * h) := by
  rw [mul_comm N (N * (m + p * h) + m * h)]
  exact (((l.inner_rows r du).add (l.inner_rows r dw)).scale 2).mono
    (Sums.scale active _) cap

end ListGram

section ListInequality

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n h p D N a b u v x y S : V} {U W A B : V → V → V} {L : V → Prop}

def Aligned (m n N : V) (U W A B : V → V → V) : Prop :=
  ∀ i < m, total n (U i) + total n (W i) = N ∧
    (total n (A i) = total n (B i) ∨
    (total n (A i) = total n (U i) ∧ total n (B i) = total n (W i)) ∨
    (total n (A i) = total n (W i) ∧ total n (B i) = total n (U i)))

theorem Brief.column_pass (l : Brief m) (r : Brief n)
    (da : Graph₂ A) (db : Graph₂ B)
    (active : CountOf n L N)
    (pass : ∀ j < n, D * total m (fun i => B i j) + m * truthBit (L j) ≤
      D * total m (fun i => A i j)) :
    D * total m (fun i => total n (B i)) + m * N ≤ D * total m (fun i => total n (A i)) := by
  rw [l.swap r da, l.swap r db]
  exact (((r.tot (l.family (matrix_flip db))).scale D).add (Sums.scale active m)).mono
    ((r.tot (l.family (matrix_flip da))).scale D) pass

theorem Brief.list_inequality (l : Brief m) (r : Brief n)
    (du : Graph₂ U) (dw : Graph₂ W)
    (da : Graph₂ A) (db : Graph₂ B)
    (active : CountOf n L N) (align : Aligned m n N U W A B)
    (pass : ∀ j < n, D * total m (fun i => B i j) + m * truthBit (L j) ≤
      D * total m (fun i => A i j))
    (cap : ∀ j < n, 2 * (total n (innerSum m U j) + total n (innerSum m W j)) ≤
      (N * (m + p * h) + m * h) * truthBit (L j)) :
    m * N ^ 2 ≤ D ^ 2 * N * (N * (p * h) + m * h) := by
  apply list_energy (l.column_pass r da db active pass) _ (l.inner_bound r du dw active cap)
  have su := l.tot (square_function (r.family du))
  have sw := l.tot (square_function (r.family dw))
  apply (((l.tot (r.family da)).scale (2 * D * N)).add (sum_constant m (D ^ 2 * N ^ 2))).mono
    (((l.tot (r.family db)).scale (2 * D * N)).add
      (((su.add sw).scale (2 * D ^ 2)).add (sum_constant m (N ^ 2))))
  exact fun i hi => row_square D (align i hi).1 (align i hi).2

end ListInequality

section LeastCompetitor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {K : V} {R : V → V → Prop}

def FirstHit (R : V → V → Prop) (K j a : V) : Prop :=
  (a < K ∧ R j a ∧ ∀ b < a, ¬ R j b) ∨ (a = 0 ∧ ∀ b < K, ¬ R j b)

theorem first_hit_exists (dR : Relativized.level.DefinableRel R) (K j : V) : ∃! a,
    FirstHit R K j a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun a => R j a) := by definability
  by_cases hit : ∃ a < K, R j a
  · obtain ⟨a, ha, ea⟩ := hit
    obtain ⟨b, hb, minb⟩ := Relativized.least_number d (x := a) ea
    have lt := lt_of_le_of_lt (le_of_not_gt (fun e => minb a e ea)) ha
    refine ⟨b, .inl ⟨lt, hb, minb⟩, ?_⟩
    rintro z (⟨_, hz, minz⟩ | ⟨_, none⟩)
    · exact le_antisymm (le_of_not_gt fun h => minz _ h hb) (le_of_not_gt fun h => minb _ h hz)
    · exact (none b lt hb).elim
  · refine ⟨0, .inr ⟨rfl, fun b hb e => hit ⟨b, hb, e⟩⟩, ?_⟩
    rintro z (⟨hz, ez, _⟩ | ⟨eq, _⟩)
    · exact (hit ⟨z, hz, ez⟩).elim
    · exact eq

theorem choose_first_hit (dR : Relativized.level.DefinableRel R) (K : V) :
    ∃ Q : V → V, Graph₁ Q ∧
      ∀ j, (∃ a < K, R j a) → Q j < K ∧ R j (Q j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let Q := fun j => Classical.choose! (first_hit_exists dR K j)
  have spec (j z : V) : z = Q j ↔ FirstHit R K j z := Classical.choose!_eq_iff_right _
  have dg : Relativized.level.DefinableRel (fun z j => FirstHit R K j z) := by
    unfold FirstHit
    definability
  refine ⟨Q, ⟨⟨&K, ?_⟩, dg.of_iff (fun v => spec (v 1) (v 0))⟩, ?_⟩
  · intro v
    rcases (spec (v 0) _).mp rfl with ⟨le, _⟩ | ⟨e, _⟩
    · exact le.le
    · simpa using e.le.trans (Arithmetic.zero_le K)
  · rintro j ⟨a, ha, ea⟩
    rcases (spec j _).mp rfl with ⟨lt, e, _⟩ | ⟨_, none⟩
    · exact ⟨lt, e⟩
    · exact (none a ha ea).elim

end LeastCompetitor

section ActiveColumns

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n h p D N a b u v x y S : V} {U W A B : V → V → V} {L : V → Prop}

noncomputable def activeBit (L : V → Prop) (T : V → V → Prop) (i j : V) : V :=
  truthBit (L j ∧ T i j)

lemma active_def (dL : Relativized.level.DefinablePred L) {T : V → V → Prop}
    (dT : Relativized.level.DefinableRel T) : Graph₂ (activeBit L T) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : Relativized.level.DefinableRel (fun i j => L j ∧ T i j) := by definability
  exact bit_matrix _

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme] in
lemma active_total {T : V → V → Prop} {j : V} (hj : L j) :
    total m (fun i => activeBit L T i j) = tally m (fun i => T i j) := by
  simp only [activeBit, hj, true_and, tally]

lemma inactive_total {T : V → V → Prop} {j : V} (hj : ¬ L j) :
    total m (fun i => activeBit L T i j) = 0 := by
  simp only [activeBit, hj, false_and, truthBit, ite_false]
  exact (sum_zero m).total_eq

lemma active_aligned {T G H : V → V → Prop}
    (active : CountOf n L N)
    (mode : ∀ i < m, (∀ j, G i j ↔ H i j) ∨
      ((∀ j, G i j ↔ T i j) ∧ (∀ j, H i j ↔ ¬ T i j)) ∨
      ((∀ j, G i j ↔ ¬ T i j) ∧ (∀ j, H i j ↔ T i j)))
    (r : Brief n) (dL : Relativized.level.DefinablePred L) (dt : Relativized.level.DefinableRel T) :
    Aligned m n N (activeBit L T) (activeBit L (fun i j => ¬ T i j))
      (activeBit L G) (activeBit L H) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dn : Relativized.level.DefinableRel (fun i j => ¬ T i j) := by definability
  intro i hi
  constructor
  · apply Sums.unique _ active
    apply ((r.tot (matrix_row (active_def dL dt) i)).add
      (r.tot (matrix_row (active_def dL dn) i))).congr
    intro j _
    by_cases h : L j <;> by_cases e : T i j <;> simp [activeBit, truthBit, h, e]
  · have eq {A B : V → V → Prop} (e : ∀ j, A i j ↔ B i j) :
        total n (activeBit L A i) = total n (activeBit L B i) := by
      exact congrArg (total n) (funext fun j => by simp only [activeBit, e])
    rcases mode i hi with a | ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl (eq a)
    · exact .inr (.inl ⟨eq a, eq b⟩)
    · exact .inr (.inr ⟨eq a, eq b⟩)

end ActiveColumns

section ActiveInner

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n h p D N a b u v x y S : V} {U W A B : V → V → V} {L : V → Prop}

variable {T : V → V → Prop} {j k : V}

lemma zero_inner (off : ¬ L j ∨ ¬ L k) : innerSum m (activeBit L T) j k = 0 := by
  apply Sums.total_eq
  apply (sum_zero m).congr
  intro i _
  rcases off with e | e <;> simp [activeBit, truthBit, e]

theorem active_inner (l : Brief m) (dL : Relativized.level.DefinablePred L)
    (dt : Relativized.level.DefinableRel T)
    (hj : L j) (hk : L k) :
    innerSum m (activeBit L T) j k + innerSum m (activeBit L (fun i j => ¬ T i j)) j k =
    tally m (fun i => T i j ↔ T i k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dn : Relativized.level.DefinableRel (fun i j => ¬ T i j) := by definability
  have line {U : V → V → V} (du : Graph₂ U) :
      Sums m (fun i => U i j * U i k) (innerSum m U j k) := by
    have := du.1
    have := du.2
    exact l.tot (f := fun i => U i j * U i k) (by definability)
  symm
  apply Sums.total_eq
  apply ((line (active_def dL dt)).add (line (active_def dL dn))).congr
  intro i _
  by_cases a : T i j <;> by_cases b : T i k <;> simp [truthBit, activeBit, hj, hk, a, b]

theorem active_cap (l : Brief m) (r : Brief n) (active : CountOf n L N)
    (dL : Relativized.level.DefinablePred L) (dt : Relativized.level.DefinableRel T)
    (estimate : L j → ∃ E : V → Prop, ∃ z ≤ h, CountOf n E z ∧
      ∀ k < n, L k → 2 * tally m (fun i => T i j ↔ T i k) ≤ (m + p * h) + m * truthBit (E k)) :
    2 * (total n (innerSum m (activeBit L T) j) +
      total n (innerSum m (activeBit L (fun i j => ¬ T i j)) j)) ≤
      (N * (m + p * h) + m * h) * truthBit (L j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dn : Relativized.level.DefinableRel (fun i j => ¬ T i j) := by definability
  have line {U : V → V → V} (du : Graph₂ U) :
      Sums n (innerSum m U j) (total n (innerSum m U j)) :=
    r.tot (matrix_row (l.gram_def du du) j)
  have st := ((line (active_def dL dt)).add (line (active_def dL dn))).scale 2
  by_cases hj : L j
  · obtain ⟨E, z, hz, cnt, hit⟩ := estimate hj
    rw [show (truthBit (L j) : V) = 1 by simp [truthBit, hj], mul_one, mul_comm N]
    apply le_trans _ (add_le_add_right (Arithmetic.mul_le_mul_left hz) _)
    apply st.mono ((Sums.scale active _).add (Sums.scale cnt _))
    intro k hk
    by_cases act : L k
    · rw [active_inner l dL dt hj act, show (truthBit (L k) : V) = 1 by simp
        [truthBit, act], mul_one]
      exact hit k hk act
    · rw [zero_inner (.inr act), zero_inner (.inr act), add_zero, mul_zero]
      exact Arithmetic.zero_le _
  · apply le_trans _ (Arithmetic.zero_le _)
    apply st.mono (sum_zero n)
    intro k _
    rw [zero_inner (.inl hj), zero_inner (.inl hj), add_zero, mul_zero]

end ActiveInner

section TestSign

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

def Minus (w K n a i : V) : Prop :=
  ∃ u < p, F.Evaluates w K n a (testPoint p i) u ∧ F.charBit u (i % p) = 1

instance minus_defined (w K n : V) : Relativized.level.DefinableRel (F.Minus w K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Minus testPoint
  definability

lemma minus_iff (hp : Exponential w p) (hK : Exponential (w * n) K)
    {i u : V} (hi : i < testSize p) (hu : u < p) (ev : F.Evaluates w K n a (testPoint p i) u) :
    F.Minus w K n a i ↔ F.charBit u (i % p) = 1 := by
  constructor
  · rintro ⟨v, hv, e, h⟩
    rwa [(F.evaluate_unique hp hK le_rfl (test_point_lt F.closed.size hi) a).unique
      ⟨hv, e⟩ ⟨hu, ev⟩] at h
  · exact fun h => ⟨u, hu, ev, h⟩

lemma char_binary (u v : V) : F.charBit u v = 0 ∨ F.charBit u v = 1 := by
  unfold charBit
  rw [digit_eq (by simp : Exponential (0 : V) 1), div_one]
  apply le_one_iff_eq_zero_or_one.mp
  apply lt_succ_iff_le.mp
  rw [one_add_one_eq_two]
  exact mod_lt _ zero_lt_two

theorem same_sign (hp : Exponential w p) (hK : Exponential (w * n) K)
    {i : V} (hi : i < testSize p) (a b : V) :
    (F.Minus w K n a i ↔ F.Minus w K n b i) ↔
      F.SameChar w K n a b (testPoint p i) (i % p) := by
  have lt := test_point_lt F.closed.size hi
  obtain ⟨u, ⟨hu, eu⟩, uu⟩ := F.evaluate_unique hp hK le_rfl lt a
  obtain ⟨v, ⟨hv, ev⟩, uv⟩ := F.evaluate_unique hp hK le_rfl lt b
  rw [F.minus_iff hp hK hi hu eu, F.minus_iff hp hK hi hv ev]
  constructor
  · intro e
    refine ⟨u, hu, v, hv, eu, ev, ?_⟩
    rcases F.char_binary u (i % p) with z | z <;> rcases F.char_binary v (i % p) with t | t <;>
      simp [z, t] at e ⊢
  · rintro ⟨x, hx, y, hy, ex, ey, e⟩
    rw [uu _ ⟨hx, ex⟩, uv _ ⟨hy, ey⟩] at e
    rw [e]

end WordField

end TestSign

section TestCorrelation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S

lemma test_brief : Brief (testSize p) := brief_of_bound S.test_short

theorem packed_correlation (ha : a < K) (hb : b < K) (ne : a ≠ b) :
    2 * tally (testSize p) (fun i =>
      F.Minus w K (curveDegree s + 1) a i ↔ F.Minus w K (curveDegree s + 1) b i) ≤
        testSize p + p * curveDegree s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have l := brief_of_bound S.field_short
  have r := S.tail_brief
  have d : Relativized.level.DefinablePred (fun i =>
      F.Minus w K (curveDegree s + 1) a i ↔ F.Minus w K (curveDegree s + 1) b i) := by definability
  have de : Relativized.level.DefinableRel (fun t v =>
      F.SameChar w K (curveDegree s + 1) a b (1 + t) v) := by definability
  have db := bit_matrix (fun t v => F.SameChar w K (curveDegree s + 1) a b (1 + t) v)
  obtain ⟨u, su, lim⟩ := S.correlation F ha hb ne
  have eq := (r.spatial_sum l db).unique su
  unfold tally testSize
  rw [l.unpack r (bit_defined (fun i =>
    F.Minus w K (curveDegree s + 1) a i ↔ F.Minus w K (curveDegree s + 1) b i)) db
      (fun v hv t ht => ?_), eq, mul_comm p (p - 1)]
  · exact lim
  · have hi : v + p * t < testSize p := pack_lt hv ht
    rw [F.same_sign S.alphabet S.power hi, testPoint, high_pack hv, low_pack hv, add_comm t]

theorem repeated_correlation (ha : a < K) (hb : b < K) (E : Prop) (rep : a = b → E) :
    2 * tally (testSize p) (fun i =>
      F.Minus w K (curveDegree s + 1) a i ↔ F.Minus w K (curveDegree s + 1) b i) ≤
        testSize p + p * curveDegree s + testSize p * truthBit E := by
  by_cases ne : a = b
  · have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
    have d : Relativized.level.DefinablePred (fun i =>
      F.Minus w K (curveDegree s + 1) a i ↔ F.Minus w K (curveDegree s + 1) b i) := by definability
    have cap := count_bit_bound (S.test_brief.choose_count (fun i =>
      F.Minus w K (curveDegree s + 1) a i ↔ F.Minus w K (curveDegree s + 1) b i))
    rw [two_mul, show (truthBit E : V) = 1 by simp [truthBit, rep ne], mul_one]
    exact add_le_add (cap.trans le_self_add) cap
  · exact (S.packed_correlation F ha hb ne).trans le_self_add

end DecoderScale

end TestCorrelation

section ScoreAlignment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

lemma event_iff (hp : Exponential w p) (hP : Exponential (w * m) P) (hK : Exponential (w * n) K)
    {i x : V} (hi : i < testSize p) (hx : x < P)
    (cx : F.OnCurve w m y (testPoint p i) (q % P) (q / P) x)
    (G H : V → Prop) (a : V) :
    F.Event G H w m P K n y q a i ↔
      (¬ F.Minus w K n a i ∧ G (x + P * (i % p))) ∨ (F.Minus w K n a i ∧ H (x + P * (i % p))) := by
  have ht := test_point_lt F.closed.size hi
  obtain ⟨u, ⟨hu, eu⟩, uu⟩ := F.evaluate_unique hp hK le_rfl ht a
  rw [F.minus_iff hp hK hi hu eu]
  constructor
  · rintro ⟨z, hz, v, hv, cz, ev, e⟩
    rwa [(F.curve_value hp hP ht y (q % P) (q / P)).unique ⟨hz, cz⟩ ⟨hx, cx⟩, uu _ ⟨hv, ev⟩] at e
  · exact fun h => ⟨x, hx, u, hu, cx, eu, h⟩

theorem score_alignment (hp : Exponential w p) (hP : Exponential (w * m) P)
    (hK : Exponential (w * n) K) (r : Brief (p - 1)) {L : V → Prop} {N : V}
    (dL : Relativized.level.DefinablePred L) (active : CountOf (p - 1) L N)
    (Q : V → V) (dq : Graph₁ Q) (G H : V → Prop) (y q : V) :
    Aligned (testSize p) (p - 1) N
      (activeBit L (fun i j => F.Minus w K n (Q j) i))
      (activeBit L (fun i j => ¬ F.Minus w K n (Q j) i))
      (activeBit L (fun i j => F.Event G H w m P K n y q (Q j) i))
      (activeBit L (fun i j => F.Event H G w m P K n y q (Q j) i)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  apply active_aligned active _ r dL (by definability)
  intro i hi
  obtain ⟨x, ⟨hx, cx⟩, _⟩ := F.curve_value hp hP (test_point_lt F.closed.size hi) y (q % P) (q / P)
  by_cases g : G (x + P * (i % p)) <;> by_cases h : H (x + P * (i % p)) <;>
    simp [F.event_iff hp hP hK hi hx cx, g, h]

end WordField

end ScoreAlignment

section ActiveScore

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem active_pass (G H : V → Prop) (Q : V → V) (L : V → Prop)
    (pass : L j → F.Score G H w m P K n D y q (Q j)) :
    D * total (testSize p) (fun i =>
      activeBit L (fun i k => F.Event H G w m P K n y q (Q k) i) i j) +
      testSize p * truthBit (L j) ≤
    D * total (testSize p) (fun i =>
      activeBit L (fun i k => F.Event G H w m P K n y q (Q k) i) i j) := by
  by_cases e : L j
  · obtain ⟨a, b, ha, hb, le⟩ := pass e
    rw [active_total e, active_total e, show (truthBit (L j) : V) = 1 by simp
        [truthBit, e], _root_.mul_one]
    unfold tally
    rwa [Sums.total_eq ha, Sums.total_eq hb]
  · rw [inactive_total e, inactive_total e]
    simp [truthBit, e]

end WordField

theorem DecoderScale.competitors (S : DecoderScale X C d s w p K) (F : WordField p)
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] (y q
        a : V) :
    let L := fun t => F.Competitor G H w 32 (p ^ 32) K (curveDegree s + 1)
        (4 * (log X) ^ d) y q a (1 + t)
    Relativized.level.DefinablePred L ∧ ∃ Q : V → V, Graph₁ Q ∧
      ∀ j, L j → Q j < K ∧ Q j ≠ a ∧
        F.Score G H w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d) y q (Q j) ∧
        F.Common w K (curveDegree s + 1) a (Q j) (1 + j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ds := S.score_defined F G H y
  let R := fun j e => e ≠ a ∧
    F.Score G H w 32 (p ^ 32) K (curveDegree s + 1) (4 * (log X) ^ d) y q e ∧
    F.Common w K (curveDegree s + 1) a e (1 + j)
  have dr : Relativized.level.DefinableRel R := by unfold R; definability
  have exist_def {T : V → V → Prop} (dT : Relativized.level.DefinableRel T) :
      Relativized.level.DefinablePred (fun j => ∃ a < K, T j a) := by definability
  exact ⟨exist_def dr, choose_first_hit dr K⟩

end ActiveScore

section Repetitions

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S

theorem column_cap {Q : V → V} (dq : Graph₁ Q) (ha : a < K)
    {L : V → Prop} {N : V} (dL : Relativized.level.DefinablePred L) (active : CountOf (p - 1) L N)
    (pick : ∀ j, L j → Q j < K ∧ Q j ≠ a ∧ F.Common w K (curveDegree s + 1) a (Q j) (1 + j))
    (j : V) :
    2 * (total (p - 1) (innerSum (testSize p)
      (activeBit L (fun i j => F.Minus w K (curveDegree s + 1) (Q j) i)) j) +
      total (p - 1) (innerSum (testSize p)
      (activeBit L (fun i j => ¬ F.Minus w K (curveDegree s + 1) (Q j) i)) j)) ≤
      (N * (testSize p + p * curveDegree s) + testSize p * curveDegree s) * truthBit (L j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  apply active_cap S.test_brief S.tail_brief active dL (by definability)
  intro hj
  obtain ⟨hb, ne, _⟩ := pick j hj
  obtain ⟨r, hr, cnt⟩ := S.agreement F ha hb ne.symm
  have dE : Relativized.level.DefinablePred (fun t => F.Common w K (curveDegree s + 1) a (Q j) t) :=
      by definability
  obtain ⟨z, hz, ct⟩ := count_tail (P := fun t => F.Common w K (curveDegree s + 1) a (Q j) t)
    S.room S.field_short F.closed.size.le cnt
  refine ⟨_, z, hz.trans hr, ct, ?_⟩
  intro k _ hk
  apply S.repeated_correlation F hb (pick k hk).1
  intro eq
  rw [eq]
  exact (pick k hk).2.2

lemma list_room : 2 * curveDegree s * (4 * (log X) ^ d) ^ 2 ≤ p - 1 := by
  have a := le_add_self.trans (show
    8 * (4 * (log X) ^ d) ^ 2 + 2 * curveDegree s * (4 * (log X) ^ d) ^ 2 ≤ p - 1 from
      (le_mul_of_one_le_left (Arithmetic.zero_le _) (one_le_pow₀ S.high.le)).trans S.rate_room)
  exact a

end DecoderScale

end Repetitions

section ListBound

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S

theorem list_bound : F.ListBound X d s w K := by
  intro G H dg dh y q a ha
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let L := fun j => F.Competitor G H w 32 (p ^ 32) K (curveDegree s + 1)
      (4 * (log X) ^ d) y q a (1 + j)
  obtain ⟨dl, Q, dq, pick⟩ := S.competitors F G H y q a
  have dL : Relativized.level.DefinablePred L := dl
  have cnt : CountOf (p - 1) L (tally (p - 1) L) := S.tail_brief.choose_count L
  have := dq.1
  have := dq.2
  have du : Relativized.level.DefinableRel (fun i j => F.Minus w K (curveDegree s + 1) (Q j) i) :=
      by definability
  have dv : Relativized.level.DefinableRel (fun i j => ¬ F.Minus w K (curveDegree s + 1) (Q j) i) :=
      by definability
  have da : Relativized.level.DefinableRel (fun i j =>
      F.Event G H w 32 (p ^ 32) K (curveDegree s + 1) y q (Q j) i) := by definability
  have db : Relativized.level.DefinableRel (fun i j =>
      F.Event H G w 32 (p ^ 32) K (curveDegree s + 1) y q (Q j) i) := by definability
  apply list_cancel F.pow.pos (tail_positive F.closed.size) S.list_room
  exact S.test_brief.list_inequality S.tail_brief (active_def dL du) (active_def dL dv)
    (active_def dL da) (active_def dL db) cnt
    (F.score_alignment S.alphabet S.point_power S.power S.tail_brief dL cnt Q dq G H y q)
    (fun j _ => F.active_pass G H Q L (fun hj => (pick j hj).2.2.1))
    (fun j _ => S.column_cap F dq ha dL cnt
      (fun k hk => ⟨(pick k hk).1, (pick k hk).2.1, (pick k hk).2.2.2⟩) j)

end DecoderScale

end ListBound

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
