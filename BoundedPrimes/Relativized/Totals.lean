import BoundedPrimes.Relativized.Schedules
import BoundedPrimes.Relativized.CubicDesign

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

def Brief (n : V) : Prop := ∃ X d, CountRoom X d ∧ n ≤ (log X)^d

lemma CountRoom.enlarge (room : CountRoom X d) (le : X ≤ Y) : CountRoom Y d :=
  ⟨room.large.trans_le le, room.cutoff_le.trans (log_monotone le)⟩

lemma Brief.mono (h : Brief n) (le : m ≤ n) : Brief m := by
  obtain ⟨X,d,room,bound⟩ := h
  exact ⟨X,d,room,le.trans bound⟩

lemma brief_of_bound (h : n ≤ (log X)^d) : Brief n := by
  let L : V := ((2^cutoff d 1 : ℕ) : V)
  let Y := 2+X+L
  have two : (2 : V) ≤ Y := le_trans le_self_add le_self_add
  have xl : X ≤ Y := le_trans le_add_self le_self_add
  have lim : (cutoff d 1 : V) ≤ log Y :=
    (standard_power (V := V) (cutoff d 1)).log_eq_of_exp.ge.trans
      (log_monotone (show L ≤ Y from le_add_self))
  exact ⟨Y,d,⟨one_lt_two.trans_le two,lim⟩,
    h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone xl) d)⟩

lemma Brief.mul (l : Brief m) (r : Brief n) : Brief (m*n) := by
  obtain ⟨X,d,_,hm⟩ := l
  obtain ⟨Y,e,_,hn⟩ := r
  apply brief_of_bound (X := X+Y) (d := d+e)
  rw [pow_add]
  exact times_le (hm.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le_self_add) d))
    (hn.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le_add_self) e))

lemma Brief.both (l : Brief m) (r : Brief n) (B : V) :
    ∃ X d, CountRoom X d ∧ B < X ∧ m ≤ (log X)^d ∧ n ≤ (log X)^d := by
  rcases le_total m n with le | le
  · obtain ⟨X,d,room,h⟩ := r
    have e : X ≤ X+B+1 := le_trans le_self_add le_self_add
    have top := h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone e) d)
    exact ⟨_,d,room.enlarge e,lt_succ_iff_le.mpr le_add_self,le.trans top,top⟩
  · obtain ⟨X,d,room,h⟩ := l
    have e : X ≤ X+B+1 := le_trans le_self_add le_self_add
    have top := h.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone e) d)
    exact ⟨_,d,room.enlarge e,lt_succ_iff_le.mpr le_add_self,top,le.trans top⟩

theorem finite_majorant {q : V → V → V} (bd : Bounded₂ q) (m n : V) :
    ∃ B, ∀ i < m, ∀ j < n, q i j ≤ B := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨t,ht⟩ := bd
  refine ⟨t.val ![m,n] id,fun i hi j hj => le_trans (ht ![i,j]) ?_⟩
  apply Tarski.Structure.Monotone.term_monotone t _ (fun _ => le_rfl)
  intro k
  refine Fin.cases hi.le (fun k => ?_) k
  exact Fin.cases hj.le (fun k => Fin.elim0 k) k

lemma Brief.sum (l : Brief n) (df : Graph₁ f) : ∃! y, Sums n f y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  obtain ⟨t,ht⟩ := df.1
  obtain ⟨X,d,room,top,small,_⟩ := l.both l (t.val ![n] id)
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
  have ex : ∃ y, Sums n f y := ⟨_,s⟩
  rw [total, dite_eq_left ex]
  exact (Classical.choose_spec ex : Sums n f _).unique s

lemma Brief.tot (l : Brief n) (df : Graph₁ f) :
    Sums n f (total n f) := by
  obtain ⟨u,s,_⟩ := l.sum df
  rw [s.total_eq]
  exact s

theorem Brief.swap (l : Brief m) (r : Brief n) {q : V → V → V}
    (dq : Graph₂ q) :
    total m (fun i => total n (q i)) = total n (fun j => total m (fun i => q i j)) := by
  have := dq.1
  have := dq.2
  obtain ⟨B,hB⟩ := finite_majorant dq.1 m n
  obtain ⟨X,d,room,top,hm,hn⟩ := l.both r B
  have lim (i : V) (hi : i < m) (j : V) (hj : j < n) :
      q i j < X^(0+1 : ℕ) := by simpa using (hB i hi j hj).trans_lt top
  obtain ⟨u,ds,_⟩ := double_exists room.pos room.cutoff_le hm hn lim
  obtain ⟨s,hs,es⟩ := ds.swap room.pos room.cutoff_le hm hn lim
  obtain ⟨t,ht,et⟩ := ds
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
  obtain ⟨X,d,room,top,hm,hn⟩ := l.both r (total m f)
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
      ℬ[<, lang].Hierarchy 𝚺 0 φ ∧ F = fun t i v => φ.Eval ![t,i,v] e := by
    rcases hF with ⟨θ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
      by funext t i v; simp [Semiformula.eval_rewriteMap, hp.df.iff]⟩
  have hs : ℬ[<, lang].Hierarchy 𝚺 0 (fixArg φ) := by simp [fixArg, hφ]
  have hd := poly_bounded hs d 0
  let ψ : Semiformula lang ℕ 4 := “t Z i y. !(expose (polyFormula (fixArg φ) d 0)) t Z i y”
  have he : ℬ[<, lang].Hierarchy 𝚺 0 ψ := by simp [ψ,hd]
  apply (Bounding.definable_of_hierarchy he e).of_iff
  intro v
  simp [ψ,eval_expose, eval_polyFormula, fixArg, Matrix.comp_vecCons'']

theorem parameter_majorant {q : V → V → V} (bd : Bounded₂ q) (X n : V) :
    ∃ B : V → V, Graph₁ B ∧
      ∀ t, X ≤ B t ∧ ∀ i < n, q t i < B t := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨t,ht⟩ := bd
  let T : ArithmeticSemiterm V 1 := Rew.subst ![#0,&n] t
  let A := fun x => T.val ![x] id
  have da : Graph₁ A := by
    apply (graph_term T).of_iff
    intro v
    unfold A
    rw [show ![v 0] = v by funext i; cases i using Fin.cases <;> simp]
  have := da.1
  have := da.2
  refine ⟨fun x => X+A x+1, by definability,fun x => ⟨le_trans le_self_add le_self_add,?_⟩⟩
  intro i hi
  apply lt_succ_iff_le.mpr
  apply le_trans _ le_add_self
  apply le_trans (ht ![x,i])
  have e : A x = t.val ![x,n] id := by
    simp [A,T,Semiterm.val_substs,Matrix.comp_vecCons'']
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
    (room : CountRoom X d) (short : n ≤ (log X)^d) (df : Graph₁ f)
    (small : ∀ i < n, f i < X) (eq : ∀ i y, F i y ↔ y = f i)
    (formula : Relativized.level.DefinableRel (PolySum F d 0 X)) :
    PolySum F d 0 X n (total n f) ∧ ∀ y, PolySum F d 0 X n y → y = total n f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have input : Entries F n (X^(0+1 : ℕ)) := fun i hi =>
    ⟨_,⟨by simpa using small i hi,(eq i _).mpr rfl⟩,fun _ e => (eq i _).mp e.2⟩
  have core := (model_sum room.pos (cutoff_step (c := 0) room.cutoff_le) short input).1
  obtain ⟨R,hr,er⟩ := (show Brief n from ⟨X,d,room,short⟩).tot df
  have := hr.bounded
  have := hr.formula
  have dr : Relativized.level.DefinableRel (fun i v => v = R i) := by definability
  have alt : PrefixSum F n (X^(0+1 : ℕ)) (fun i v => v = R i) := by
    refine ⟨fun i _ => ⟨R i,rfl,fun _ e => e⟩,hr.zero.symm,?_⟩
    rintro i hi x _ hit _ rfl
    rw [hr.next i hi,(eq i x).mp hit]
  have same (y : V) (hy : PolySum F d 0 X n y) : y = total n f :=
    (prefix_agree core alt input le_rfl hy rfl).trans er
  obtain ⟨y,hy⟩ := (core.total n le_rfl).exists
  exact ⟨(same _ hy) ▸ hy,same⟩

theorem Brief.family (l : Brief n) {q : V → V → V} (dq : Graph₂ q) :
    Graph₁ (fun t => total n (q t)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  obtain ⟨X,d,room,short⟩ := l
  obtain ⟨B,db,hB⟩ := parameter_majorant dq.1 X n
  have := db.1
  have := db.2
  have lim : Graph₁ (fun t => n * B t) := by definability
  obtain ⟨T,hT⟩ := lim.1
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
  refine ⟨⟨T,fun v => le_trans ?_ (hT v)⟩,(proto 0).1.of_iff ?_⟩
  · exact ((show Brief n from ⟨X,d,room,short⟩).tot (row (v 0))).bound
      (fun i hi => ((hB _).2 i hi).le)
  · intro v
    exact ⟨fun e => e.symm ▸ (proof (v 1)).1,(proof (v 1)).2 _⟩

end TotalFamily

section TotalRules

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

lemma definable_pair_lift {z : V → V} (dz : Graph₁ z) :
    Graph₂ (fun i j => z ⟪i,j⟫) := by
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
  have e : g ⟪v 0,v 1⟫ = q (v 0) (v 1) := by funext i; simp [g]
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
  exact ⟨_,fun i _ => r.tot (f := fun j => q i j) (by definability),l.tot (r.family dq)⟩

end TotalRules

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
