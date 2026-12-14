import BoundedPrimes.Relativized.Curves
import BoundedPrimes.Relativized.Schedules

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section CountFamily

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n X : V} {d : ℕ}

lemma count_bit_bound {P : V → Prop} {u : V} (h : CountOf n P u) : u ≤ n := by
  have b (i : V) (_ : i < n) : (truthBit (P i) : V) ≤ 1 := by
    by_cases e : P i <;> simp [truthBit, e]
  simpa only [mul_one] using Sums.bound h b

lemma fix_middle (A : V → V → V → Prop) [Relativized.level.DefinableRel₃ A] (n : V) :
    Relativized.level.DefinableRel (fun t u => A t n u) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

theorem count_family (room : CountRoom X d) (short : n ≤ (log X)^d)
    (P : V → V → Prop) [Relativized.level.DefinableRel P] :
    Relativized.level.DefinableRel (fun t u => CountOf n (P t) u) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := (flag_defined P).1
  have := (flag_defined P).2
  let G := fun t i v => v = flag P t i
  have dg : Relativized.level.DefinableRel₃ G := by unfold G; definability
  let A := fun t i y => PolySum (G t) d 0 X i y
  have uniform : Relativized.level.DefinableRel₃ A := family_formula (F := G) d 0 X
  have graph := fix_middle A n
  have eq (t : V) : Relativized.level.DefinableRel (G t) := by
    change Relativized.level.DefinableRel (fun i v => G t i v)
    definability
  have same (t u : V) : PolySum (G t) d 0 X n u ↔ CountOf n (P t) u := by
    have dt : Relativized.level.DefinablePred (fun i => P t i) := by definability
    obtain ⟨env, φ, hφ, e⟩ : ∃ (e : ℕ → V) (φ : Semiformula lang ℕ 2),
        ℬ[<, lang].Hierarchy 𝚺 0 φ ∧ G t = fun i v => φ.Eval ![i,v] e := by
      rcases eq t with ⟨θ, hθ⟩
      have : Inhabited V := Classical.inhabited_of_nonempty'
      exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
        by funext i v; simp [Semiformula.eval_rewriteMap, hθ.df.iff]⟩
    rw [e]
    apply counted_iff (P := fun i => P t i) hφ env _ room short
    intro i v
    change (fun i v => φ.Eval ![i,v] env) i v ↔ _
    rw [← e]
    rfl
  exact graph.of_iff (fun _ => (same _ _).symm)

end CountFamily

section ScoreFormula

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p X N : V} {d : ℕ}

def Wins (N D : V) (E J : V → V → Prop) (t : V) : Prop :=
  ∃ u v, CountOf N (E t) u ∧ CountOf N (J t) v ∧ D*v+N ≤ D*u

lemma wins_graph (L R : V → V → Prop) [Relativized.level.DefinableRel L] [Relativized.level.DefinableRel R] (N D : V) :
    Relativized.level.DefinablePred (fun t => ∃ u ≤ N, ∃ v ≤ N,
      L t u ∧ R t v ∧ D*v + N ≤ D*u) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

lemma wins_formula (room : CountRoom X d) (short : N ≤ (log X)^d) (D : V)
    (E J : V → V → Prop) [Relativized.level.DefinableRel E] [Relativized.level.DefinableRel J] :
    Relativized.level.DefinablePred (Wins N D E J) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let L := fun t u => CountOf N (E t) u
  let R := fun t v => CountOf N (J t) v
  have dl : Relativized.level.DefinableRel L := count_family room short E
  have dr : Relativized.level.DefinableRel R := count_family room short J
  apply (wins_graph L R N D).of_iff
  intro t
  exact ⟨fun ⟨u,v,l,r,h⟩ => ⟨u,count_bit_bound l,v,count_bit_bound r,l,r,h⟩,
    fun ⟨u,_,v,_,l,r,h⟩ => ⟨u,v,l,r,h⟩⟩

lemma unpack_four (A : V → Prop) [Relativized.level.DefinablePred A] :
    Relativized.level.DefinableRel₄ (fun x y z u => A ⟪⟪x,y⟫,⟪z,u⟫⟫) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

namespace WordField

variable (F : WordField p)

def PackedEvent (G H : V → V → Prop) (w m P K n t i : V) : Prop :=
  F.Event (G (π₁ (π₁ t))) (H (π₁ (π₁ t))) w m P K n
    (π₂ (π₁ t)) (π₁ (π₂ t)) (π₂ (π₂ t)) i

instance packed_event_defined (G H : V → V → Prop)
    [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H] (w m P K n : V) :
    Relativized.level.DefinableRel (F.PackedEvent G H w m P K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PackedEvent Event testPoint
  definability

theorem score_formula (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (G H : V → V → Prop) [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H] (w m P K n D : V) :
    Relativized.level.DefinableRel₄ (fun j y q a => F.Score (G j) (H j) w m P K n D y q a) := by
  let A := Wins (testSize p) D (F.PackedEvent G H w m P K n) (F.PackedEvent H G w m P K n)
  have da : Relativized.level.DefinablePred A := wins_formula room short D _ _
  apply (unpack_four A).of_iff
  intro v
  have e (U T : V → V → Prop) :
      F.PackedEvent U T w m P K n ⟪⟪v 0,v 1⟫,⟪v 2,v 3⟫⟫ =
        F.Event (U (v 0)) (T (v 0)) w m P K n (v 1) (v 2) (v 3) := by
    funext j
    simp [PackedEvent]
  simp only [A, Wins, Score, e]

end WordField

end ScoreFormula

section Candidate

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

def CheckAnchor (w m P K n : V) (S : V → V → V → V → Prop)
    (j h y a : V) : Prop :=
  a < K ∧ h < P*P*p ∧ F.Evaluates w K n a 1 (h/(P*P)) ∧
    ∃ q < P*P, F.Anchor w m P y 1 q (h%(P*P)) ∧ S j y q a

theorem check_anchor_formula (w m P K n : V) (S : V → V → V → V → Prop)
    [Relativized.level.DefinableRel₄ S] :
    Relativized.level.DefinableRel₄ (F.CheckAnchor w m P K n S) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold CheckAnchor Anchor OnCurve curve
  definability

def Candidate (G H : V → V → Prop) (w m P K n D : V) (j h y a : V) : Prop :=
  F.CheckAnchor w m P K n (fun l => F.Score (G l) (H l) w m P K n D) j h y a

def OutputOne (w K n a : V) : Prop := F.Evaluates w K n a 0 1

instance output_one_defined (w K n : V) : Relativized.level.DefinablePred (F.OutputOne w K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold OutputOne
  definability

theorem candidate_formula (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (G H : V → V → Prop) [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H] (w m P K n D : V) :
    Relativized.level.DefinableRel₄ (F.Candidate G H w m P K n D) := by
  have s := F.score_formula room short G H w m P K n D
  exact F.check_anchor_formula w m P K n (fun j y q a => F.Score (G j) (H j) w m P K n D y q a)

variable {j y q z u a : V} {G H : V → V → Prop}

theorem candidate_correct (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hq : q < P*P) (hz : z < P*P) (anchor : F.Anchor w m P y 1 q z)
    (hu : u < p) (ha : a < K) (value : F.Evaluates w K n a 1 u)
    (pass : F.Score (G j) (H j) w m P K n D y q a)
    (good : ¬ F.Competitor (G j) (H j) w m P K n D y q a 1) :
    ∀ b, F.Candidate G H w m P K n D j (z+P*P*u) y b ↔ b = a := by
  intro b
  have pos := mul_pos hP.range_pos hP.range_pos
  have low : (z+P*P*u)%(P*P) = z := by
    rw [add_comm, mul_comm (P*P), mod_mul_add_of_lt _ _ hz]
  have high : (z+P*P*u)/(P*P) = u := by
    rw [div_add_mul_self' _ _ pos, div_eq_zero_of_lt _ hz, zero_add]
  unfold Candidate CheckAnchor
  rw [low, high]
  constructor
  · rintro ⟨hb, _, eb, q', hq', anchor', pass'⟩
    have same := ((F.anchor_permutation hp hP F.closed.size one_ne_zero y).backward z hz).unique
      ⟨hq',anchor'⟩ ⟨hq,anchor⟩
    subst q'
    exact of_not_not fun ne => good ⟨b,hb,ne,pass',u,hu,value,eb⟩
  · rintro rfl
    exact ⟨ha, pack_lt hz hu, value, q, hq, anchor, pass⟩

end WordField

end Candidate

section CurveFailure

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

def Restriction (f : V → V) (w m P K n y q a : V) : Prop :=
  ∀ t < p, ∃ x < P, F.OnCurve w m y t (q%P) (q/P) x ∧ F.Evaluates w K n a t (f x)

instance restriction_defined (f : V → V) [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    (w m P K n : V) : Relativized.level.DefinableRel₃ (F.Restriction f w m P K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Restriction OnCurve curve
  definability

def Failure (f : V → V) (G H : V → V → Prop) (w m P K n D j y z : V) : Prop :=
  ∃ q < P*P, F.Anchor w m P y 1 q z ∧ ∃ a < K, F.Restriction f w m P K n y q a ∧
    (¬ F.Score (G j) (H j) w m P K n D y q a ∨ F.Competitor (G j) (H j) w m P K n D y q a 1)

def FailedTest (R : V → V → V → Prop) (S : V → V → V → V → Prop)
    (w m P K n j y z : V) : Prop :=
  ∃ q < P*P, F.Anchor w m P y 1 q z ∧ ∃ a < K, R y q a ∧
    (¬ S j y q a ∨ ∃ e < K, e ≠ a ∧ S j y q e ∧ F.Common w K n a e 1)

lemma failed_test_defined (R : V → V → V → Prop) (S : V → V → V → V → Prop)
    [Relativized.level.DefinableRel₃ R] [Relativized.level.DefinableRel₄ S] (w m P K n : V) :
    Relativized.level.DefinableRel₃ (F.FailedTest R S w m P K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold FailedTest Anchor OnCurve curve
  definability

theorem failure_formula (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (f : V → V) [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    (G H : V → V → Prop) [Relativized.level.DefinableRel G] [Relativized.level.DefinableRel H] (w m P K n D : V) :
    Relativized.level.DefinableRel₃ (F.Failure f G H w m P K n D) := by
  have s := F.score_formula room short G H w m P K n D
  exact F.failed_test_defined (F.Restriction f w m P K n)
    (fun j y q a => F.Score (G j) (H j) w m P K n D y q a) w m P K n

lemma curve_zero (hp : Exponential w p) (m y a b : V) : F.OnCurve w m y 0 a b y := by
  intro i _
  have z (x : V) (hx : x < p) : F.mul 0 x = 0 :=
    congrArg Subtype.val ((F.algebra.mc F.closed.origin ⟨x,hx⟩).trans (F.algebra.mz _))
  have small := F.closed.add_lt _ (slot_lt hp a i) _
    (F.closed.mul_lt _ F.pow.pos _ (slot_lt hp b i))
  rw [curve, z _ small]
  exact congrArg Subtype.val (F.algebra.az ⟨_,slot_lt hp y i⟩)

theorem restriction_at_zero {f : V → V} {y q a : V} (hp : Exponential w p)
    (hP : Exponential (w*m) P) (hK : Exponential (w*n) K)
    (hy : y < P) (hf : f y < p) (e : F.Restriction f w m P K n y q a) :
    F.OutputOne w K n a ↔ f y = 1 := by
  obtain ⟨x, hx, point, value⟩ := e 0 F.pow.pos
  have eq := (F.curve_value hp hP F.pow.pos y (q%P) (q/P)).unique ⟨hx,point⟩
    ⟨hy,F.curve_zero hp m y _ _⟩
  subst x
  exact ⟨fun h => (F.evaluate_unique hp hK le_rfl F.pow.pos a).unique
    ⟨hf,value⟩ ⟨F.closed.size,h⟩, fun h => by rw [h] at value; exact value⟩

end WordField

end CurveFailure

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
