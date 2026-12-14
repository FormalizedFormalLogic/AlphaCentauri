import BoundedPrimes.Relativized.PolySum
import BoundedPrimes.Relativized.Targets
import BoundedPrimes.ShortIntervals

/-!
Exact pigeonhole for short intervals in the expanded language. Count inputs
which have some output in the first k holes. A single input can be related
to many holes. In the absence of a collision the count can increase by at
most one when a hole is added. Only the first b+1 inputs need to be short.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def Hit (k t : V) : Prop := ∃ y < k, rel t y

def Entry (k t v : V) : Prop := (Hit k t ∧ v = 1) ∨ (¬Hit k t ∧ v = 0)

def hitBit : Semiformula lang ℕ 2 :=
  “t v. ((∃ y < &0, !atom t y) ∧ v = 1) ∨ ((¬∃ y < &0, !atom t y) ∧ v = 0)”

theorem hitBit_bounded : ℬ[<,lang].Hierarchy 𝚺 0 hitBit := by
  have ha : ℬ[<,lang].Hierarchy 𝚺 0 (atom (ξ := ℕ)) := .rel _ _ _ _
  simp [hitBit, ha, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma eval_hitBit (k : V) (e : ℕ → V) :
    (fun t v => hitBit.Eval ![t,v] (k :>ₙ e)) = Entry k := by
  funext t v
  simp [hitBit, Semiformula.eval_substs, Hit, Entry]

def Census (X : V) (a : ℕ) (k n y : V) : Prop := PolySum (Entry k) a 0 X n y

instance census_defined (X : V) (a : ℕ) : level.DefinableRel₃ (Census X a) := by
  let ψ : Semiformula lang ℕ 3 := “k m y. !(Rew.shift ▹ expose (polyFormula hitBit a 0)) k &0 m y”
  have hd : ℬ[<,lang].Hierarchy 𝚺 0 ψ := by simp [ψ, poly_bounded hitBit_bounded]
  apply (Bounding.definable_of_hierarchy hd (X :>ₙ (fun _ => 0))).of_iff
  intro v
  simp [ψ, eval_expose, eval_polyFormula, eval_hitBit, Census, Matrix.comp_vecCons'']

variable [V↓[lang] ⊧* scheme] {a : ℕ} {m b X : V}

theorem census_prefix (large : 1 < X) (big : (cutoff a 0 : V) ≤ log X)
    (small : m ≤ (log X)^a) (k : V) :
    PrefixSum (Entry k) m X (Census X a k) := by
  have rows : Entries (Entry k) m X := by
    intro i _
    by_cases h : Hit k i
    · refine ⟨1, ⟨large, .inl ⟨h, rfl⟩⟩, ?_⟩
      intro y hy
      simpa [Entry, h] using hy.2
    · refine ⟨0, ⟨zero_lt_one.trans large, .inr ⟨h, rfl⟩⟩, ?_⟩
      intro y hy
      simpa [Entry, h] using hy.2
  have r := poly_correct hitBit_bounded (k :>ₙ (fun _ => 0)) (zero_lt_one.trans large) big small
  simp only [eval_hitBit, Nat.zero_add, pow_one] at r
  exact (r rows).1

section Counting

variable (large : 1 < X) (p : ∀ k : V, PrefixSum (Entry k) m X (Census X a k))

include large p

omit [V↓[lang] ⊧* scheme] in
lemma count_hit {i k y : V} (hi : i < m) (h : Hit k i) (hy : Census X a k i y) :
    Census X a k (i+1) (y+1) :=
  (p k).next i hi 1 large (.inl ⟨h, rfl⟩) y hy

omit [V↓[lang] ⊧* scheme] in
lemma count_miss {i k y : V} (hi : i < m) (h : ¬Hit k i) (hy : Census X a k i y) :
    Census X a k (i+1) y := by
  simpa using (p k).next i hi 0 (zero_lt_one.trans large) (.inr ⟨h, rfl⟩) y hy

lemma census_endpoints (tot : Total m b) :
    Census X a 0 m 0 ∧ Census X a b m m := by
  suffices ∀ i ≤ m, Census X a 0 i 0 ∧ Census X a b i i from this m le_rfl
  intro i
  induction i using succ_induction
  · definability
  case zero => exact fun _ => ⟨(p 0).zero, (p b).zero⟩
  case succ i ih =>
    intro h
    have hi := succ_le_iff_lt.mp h
    obtain ⟨l,r⟩ := ih hi.le
    refine ⟨count_miss large p hi ?_ l, count_hit large p hi (tot i hi) r⟩
    rintro ⟨y,hy,_⟩
    exact (not_lt_of_ge (Arithmetic.zero_le y)) hy

/-- If the new hole has already raised the count, the induction
invariant supplies a witness who would collide with any new user. -/
lemma census_step (bad : ¬Collision m b) {k : V} (hk : k < b) :
    ∃ y ≤ m, Census X a k m y ∧ ∃ z ≤ m, Census X a (k+1) m z ∧
      (z = y ∨ (z = y+1 ∧ ∃ x < m, rel x k)) := by
  suffices ∀ i ≤ m, ∃ y ≤ i, Census X a k i y ∧ ∃ z ≤ i, Census X a (k+1) i z ∧
      (z = y ∨ (z = y+1 ∧ ∃ x < i, rel x k)) from this m le_rfl
  intro i
  induction i using succ_induction
  · definability
  case zero =>
    exact fun _ => ⟨0, le_rfl, (p k).zero, 0, le_rfl, (p (k+1)).zero, .inl rfl⟩
  case succ i ih =>
    intro h
    have hi := succ_le_iff_lt.mp h
    obtain ⟨y,hy,cy,z,hz,cz,alt⟩ := ih hi.le
    have keep : z = y ∨ (z = y+1 ∧ ∃ x < i+1, rel x k) := by
      rcases alt with e | ⟨e,x,hx,r⟩
      · exact .inl e
      · exact .inr ⟨e,x,hx.trans (lt_add_one i),r⟩
    by_cases lower : Hit k i
    · have upper : Hit (k+1) i := by
        obtain ⟨u,hu,r⟩ := lower
        exact ⟨u,hu.trans (lt_add_one k),r⟩
      refine ⟨y+1, add_le_add_left hy _, count_hit large p hi lower cy,
        z+1, add_le_add_left hz _, count_hit large p hi upper cz, ?_⟩
      rcases keep with e | ⟨e,w⟩
      · exact .inl (by rw [e])
      · exact .inr ⟨by rw [e],w⟩
    refine ⟨y, hy.trans (lt_add_one i).le, count_miss large p hi lower cy, ?_⟩
    by_cases upper : Hit (k+1) i
    · have r : rel i k := by
        obtain ⟨u,hu,r⟩ := upper
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hu) with hu | rfl
        · exact False.elim (lower ⟨u,hu,r⟩)
        · exact r
      refine ⟨z+1, add_le_add_left hz _, count_hit large p hi upper cz,
        .inr ⟨?_,i,lt_add_one i,r⟩⟩
      rcases alt with e | ⟨_,x,hx,s⟩
      · rw [e]
      · exact False.elim (bad ⟨x,hx.trans hi,i,hi,k,hk,s,r,hx.ne⟩)
    · exact ⟨z,hz.trans (lt_add_one i).le,count_miss large p hi upper cz,keep⟩

lemma census_bound (bad : ¬Collision m b) (tot : Total m b) : m ≤ b := by
  obtain ⟨empty,full⟩ := census_endpoints large p tot
  suffices ∀ k ≤ b, ∃ y ≤ k, Census X a k m y by
    obtain ⟨y,hy,c⟩ := this b le_rfl
    exact ((p b).total m le_rfl).unique full c |>.le.trans hy
  intro k
  induction k using succ_induction
  · definability
  case zero => exact fun _ => ⟨0,le_rfl,empty⟩
  case succ k ih =>
    intro h
    have hk := succ_le_iff_lt.mp h
    obtain ⟨y,hy,c⟩ := ih hk.le
    obtain ⟨u,_,cu,z,_,cz,alt⟩ := census_step large p bad hk
    have hu := ((p k).total m le_rfl).unique cu c
    refine ⟨z,?_,cz⟩
    rcases alt with e | ⟨e,_⟩
    · rw [e,hu]
      exact hy.trans (lt_add_one k).le
    · rw [e,hu]
      exact add_le_add_left hy _

end Counting

/-- No cutoff on X is needed. A larger ambient witness for the short
sum can be chosen in the model. Restrict a long domain to b+1 inputs. -/
theorem short_collision (small : b ≤ (log X)^a) (more : b < m) (tot : Total m b) :
    Collision m b := by
  obtain ⟨y,hy,_⟩ := tot 0 ((Arithmetic.zero_le b).trans_lt more)
  have one := pos_iff_one_le.mp ((Arithmetic.zero_le y).trans_lt hy)
  have two : Brief (2 : V) := by
    apply brief_of_bound (d := 1) (X := (2 : V)*2)
    rw [pow_one, log_two_mul_of_pos zero_lt_two, log_two, one_add_one_eq_two]
  have short : Brief (b+1) := by
    apply (two.mul (brief_of_bound small)).mono
    rw [two_mul]
    exact add_le_add_right one _
  obtain ⟨Y,d,room,top⟩ := short
  have p := census_prefix room.large (cutoff_step (c := 0) room.cutoff_le) top
  have sub := lt_iff_succ_le.mp more
  have t : Total (b+1) b := fun i hi => tot i (hi.trans_le sub)
  by_contra bad
  have no : ¬Collision (b+1) b := by
    rintro ⟨i,hi,j,hj,r⟩
    exact bad ⟨i,hi.trans_le sub,j,hj.trans_le sub,r⟩
  exact (lt_add_one b).not_ge (census_bound room.large p no t)

/-- Exact pigeonhole on a short target interval, for each fixed exponent. -/
def shortPigeonhole (a : ℕ) : Sentence lang := .univCl
  “∀ m, ∀ b, ∀ X, ∀ H, !(Semiformula.lMap embed logDef.val) H X →
    b < (!((powerTerm a).lMap embed) H) + 1 → b < m →
    (∀ x < m, ∃ y < b, !atom x y) →
    ∃ x < m, ∃ z < m, ∃ y < b, !atom x y ∧ !atom z y ∧ x ≠ z”

omit [V↓[lang] ⊧* scheme] in
theorem models_shortPigeonhole_iff (a : ℕ) :
    V↓[lang] ⊧ shortPigeonhole a ↔ ∀ m b X : V,
      b ≤ (log X)^a → b < m → Total m b → Collision m b := by
  simp [models_iff, Semiformula.eval_univCl, shortPigeonhole, Total, Collision,
    Semiformula.eval_substs, Semiterm.val_substs, eval_embed, val_embed, val_powerTerm,
    Matrix.comp_vecCons'', ← le_iff_lt_succ]

theorem short_pigeonhole_provable (a : ℕ) : theory ⊢ shortPigeonhole a := by
  simp only [provable_iff, models_shortPigeonhole_iff]
  intro V _ _ _ _ m b X small more tot
  exact short_collision small more tot

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
