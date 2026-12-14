import AlphaCentauri.FirstOrder.Arithmetic.Pigeonhole.Basic
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.ShortSum
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.MissingMessage
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.ShortIteration
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Basic
import Foundation.FirstOrder.Arithmetic.Exponential.Log
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.ShortSum
import AlphaCentauri.FirstOrder.Arithmetic.IDelta.Relativized.Density

/-! # Weak pigeonhole principle over `𝗜𝚺₀`

The weak pigeonhole principle for definable functions and relations, proved through an expansion
of the language by a relation symbol. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section Compression

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- `f` is a `𝚺ᴬ₀`-definable bounded injection of `m` into `p`. -/
structure Compression (m p : V) (f : V → V) : Prop where
  graph : DefinableBoundedFunction₁ f
  range : ∀ x < m, f x < p
  inj : ∀ x < m, ∀ y < m, f x = f y → x = y

end Compression

namespace Relativized

/-- The weak pigeonhole inequality `(log X) ^ a * m ≤ ((log X) ^ a + 1) * b` for a relation symbol
`atom` that is total on `m` and injective, as a sentence of the expanded language. -/
def quantitative (a : ℕ) : Sentence lang := .univCl
  “∀ m, ∀ b, ∀ X, ∀ H, 1 < X → !(Semiformula.lMap embed logDef.val) H X →
    (∀ x < m, ∃ y < b, !atom x y) →
    (∀ x < m, ∀ z < m, ∀ y < b, !atom x y → !atom z y → x = z) →
    !((powerTerm a).lMap embed) H * m < (!((powerTerm a).lMap embed) H + 1) * b + 1”

variable {V : Type*} [ORingStructure V] [Oracle V]

def Total (m b : V) : Prop := ∀ x < m, ∃ y < b, rel x y

def Collision (m b : V) : Prop :=
  ∃ x < m, ∃ z < m, ∃ y < b, rel x y ∧ rel z y ∧ x ≠ z

lemma models_quantitative [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (a : ℕ) :
    V↓[lang] ⊧ quantitative a ↔ ∀ m b X : V, 1 < X → Total m b → ¬Collision m b →
      (log X)^a*m ≤ ((log X)^a+1)*b := by
  simp [models_iff, Semiformula.eval_univCl, quantitative, Total, Collision,
    Semiformula.eval_substs, Semiterm.val_substs, eval_embed, val_embed, val_powerTerm,
    Matrix.comp_vecCons'', ← le_iff_lt_succ]

lemma quantitative_iff (a : ℕ) :
    theory ⊢ quantitative a ↔ ∀ (V : Type) [ORingStructure V] [Oracle V]
      [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme],
      ∀ m b X : V, 1 < X → Total m b → ¬Collision m b →
        (log X)^a*m ≤ ((log X)^a+1)*b := by
  simp only [provable_iff, models_quantitative]

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def Hit (k t : V) : Prop := ∃ y < k, rel t y

def Entry (k t v : V) : Prop := (Hit k t ∧ v = 1) ∨ (¬Hit k t ∧ v = 0)

def hitBit : Semiformula lang ℕ 2 :=
  “t v. ((∃ y < &0, !atom t y) ∧ v = 1) ∨ ((¬∃ y < &0, !atom t y) ∧ v = 0)”

lemma hitBit_bounded : ℬ[<,lang].Hierarchy 𝚺 0 hitBit := by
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

lemma census_prefix (large : 1 < X) (big : (cutoff a 0 : V) ≤ log X)
    (small : m ≤ (log X) ^ a) (k : V) :
    PrefixSum (Entry k) m X (Census X a k) := by
  have rows : Entries (Entry k) m X := by
    intro i _
    by_cases h : Hit k i
    · use 1
      constructor
      · exact ⟨large, .inl ⟨h, rfl⟩⟩
      intro y hy
      simpa [Entry, h] using hy.2
    · use 0
      constructor
      · exact ⟨zero_lt_one.trans large, .inr ⟨h, rfl⟩⟩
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
    constructor
    · apply count_miss large p hi _ l
      rintro ⟨y,hy,_⟩
      exact (not_lt_of_ge (Arithmetic.zero_le y)) hy
    · exact count_hit large p hi (tot i hi) r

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
      use y+1
      constructor
      · exact add_le_add_left hy _
      constructor
      · exact count_hit large p hi lower cy
      use z+1
      constructor
      · exact add_le_add_left hz _
      constructor
      · exact count_hit large p hi upper cz
      rcases keep with e | ⟨e,w⟩
      · exact .inl (by rw [e])
      · exact .inr ⟨by rw [e],w⟩
    use y
    constructor
    · exact hy.trans (lt_add_one i).le
    constructor
    · exact count_miss large p hi lower cy
    by_cases upper : Hit (k+1) i
    · have r : rel i k := by
        obtain ⟨u,hu,r⟩ := upper
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hu) with hu | rfl
        · exact False.elim (lower ⟨u,hu,r⟩)
        · exact r
      use z+1
      constructor
      · exact add_le_add_left hz _
      constructor
      · exact count_hit large p hi upper cz
      apply Or.inr
      constructor
      · rcases alt with e | ⟨_,x,hx,s⟩
        · rw [e]
        · exact False.elim (bad ⟨x,hx.trans hi,i,hi,k,hk,s,r,hx.ne⟩)
      · exact ⟨i,lt_add_one i,r⟩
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
    use z
    constructor
    · rcases alt with e | ⟨e,_⟩
      · rw [e,hu]
        exact hy.trans (lt_add_one k).le
      · rw [e,hu]
        exact add_le_add_left hy _
    · exact cz

end Counting

/-- Pigeonhole for a total relation from `m` to `b` when `b < m` and `b ≤ (log X) ^ a`. -/
lemma short_collision (small : b ≤ (log X) ^ a) (more : b < m) (tot : Total m b) :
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

namespace Proof

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]
variable {N l L b i j z y x u v a d k m n S K J r R : V}
variable {T : V → V → V} {W : V → V → V → V} {hn : Exponential (2 * l) N}
variable {f g : V → V} {A C : V → Prop}
variable {M p q e c t s u' r' y' z' a' B D w h : V}
variable {hm : Exponential (2 * r) M} {U : V → V → V} {Y : V → V → V → V}
variable {F : WordField b} {C₀ : V → V}
variable {α β : V}
variable {Z E ω Θ : V} {P Q : V → V → V}
variable {h₀ : V}
variable {G : V → V → V → V} {δ γ y₀ y₁ i₀ : V}

structure PigeonScale (N l u J h D q K M Z : V) : Prop where
  stages : CubeStages N l u J
  binary : Pow2 h
  rate : Exponential h K
  short : Brief K
  words : Exponential (4*(256*h*J)) D
  blocks : Exponential (2*u) q
  many : 2 ≤ q
  index : 2*u < 4*(256*h)
  budget : DensityBudget K (12+2*(256*h)+10) q M Z
  last : stageSize N u J = M
  room : M*(2*J+1) ≤ Z
  fee : (1+q)*Z ≤ K

lemma PigeonScale.bound (R : PigeonScale N l u J h D q K M Z)
    (cf : Compression m p f) (hm : m ≤ N) (hp : M * p ≤ N) :
    Z*m ≤ Z*p + N*(2*J+2) := by
  obtain ⟨b,hb,lb,⟨F⟩⟩ := walk_word_space R.binary R.rate R.short
  have small := (R.blocks.monotone_iff hb).mp R.index
  obtain ⟨T,W,proj⟩ := build_projector F R.stages hb R.words
  have hn := R.stages.power
  have height := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  obtain ⟨E,ω,pe,pw,_,_,prec,supply⟩ := arbitrary_supply hn (height.mul R.short)
    (b*b*(q*q) + bookSize J D p)
  have fam := supply.enlarge Z
  have data : DensityData F N l u J h D T W q K M Z (Z*E) E ω :=
    ⟨proj,R.rate,R.short,lb,R.blocks,R.many,small,R.budget,mul_pos R.budget.pz pe,rfl,pw,
      prec,fam.restrict le_self_add⟩
  obtain ⟨G,book⟩ := proj.book cf (fam.restrict le_add_self)
  have frame : IntervalFrame F N l u J h D T W q K M Z (Z*E) E ω m p f G :=
    ⟨data,cf,book,R.last,R.room,R.fee⟩
  exact frame.conclusion hm hp

lemma pigeon_radix (hm : 0 < m) (short : Brief r) :
    ∃ u q, Pow2 u ∧ Exponential (2*u) q ∧ Brief q ∧
      65536 ≤ q ∧ log m+1 ≤ q ∧ r+1 ≤ q := by
  obtain ⟨X,d,_,le⟩ := short
  let Y := X+2*m+((2^fieldThreshold (d+16) : ℕ) : V)
  have size := (standard_power (V := V) (fieldThreshold (d+16))).log_eq_of_exp.ge.trans
    (log_monotone (show ((2^fieldThreshold (d+16) : ℕ) : V) ≤ Y from le_add_self))
  have top : log m+1 ≤ log Y := (level_pow m).succ.log_eq_of_exp.ge.trans
    (log_monotone (show 2*level m ≤ Y from (Arithmetic.mul_le_mul_left (level_spec hm).1).trans
      (le_add_self.trans le_self_add)))
  have large : 2 ≤ log Y := (le_self_add.trans
    (show (2 : V)+((2^fieldFloor (d+16) : ℕ) : V) ≤ log Y by
      simpa only [fieldThreshold,Nat.cast_add,Nat.cast_ofNat] using size))
  have one := one_lt_two.le.trans large
  obtain ⟨u,p,pw,_,_,hp,low,small,_⟩ := decoder_field (d+16) (by omega) size
  have l : log Y ≤ p := by
    simpa only [pow_one] using (pow_le_pow_right₀ one (show 1 ≤ d+16 by omega)).trans low
  have pl : 2 ≤ p := large.trans l
  have lr : r ≤ p := le.trans ((pow_le_pow_left₀ (Arithmetic.zero_le _)
    (log_monotone (show X ≤ Y from le_self_add.trans le_self_add)) d).trans
      ((pow_le_pow_right₀ one (Nat.le_add_right _ _)).trans low))
  have high : (65536 : V) ≤ p := by
    have e : (65536 : V) = 2^16 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → V) (show (65536 : ℕ) = 2^16 by decide)
    rw [e]
    exact (pow_le_pow_left₀ (Arithmetic.zero_le _) large 16).trans
      ((pow_le_pow_right₀ one (Nat.le_add_left _ _)).trans low)
  have step : p+1 ≤ p*p := calc
    _ ≤ p+p := add_le_add_right (one_lt_two.le.trans pl) _
    _ = 2*p := (two_mul p).symm
    _ ≤ p*p := Arithmetic.mul_le_mul_right pl
  have b := brief_of_bound small
  exact ⟨u,p*p,pw,by rw [two_mul]; exact hp.add_mul hp,b.mul b,
    high.trans (le_self_add.trans step),top.trans (l.trans (le_self_add.trans step)),
    (add_le_add_left lr _).trans step⟩

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma pigeon_round (hm : 0 < m) (pw : Pow2 u) (hq : Exponential (2 * u) q)
    (len : log m + 1 ≤ q) :
    ∃ J R, J ≤ q ∧ Exponential (2*u*J) R ∧ m ≤ R ∧ R ≤ m*q := by
  let J := log m/(2*u) + 1
  obtain ⟨v,⟨l,hv⟩,_⟩ := power_initial_segment (level_pow m) (mul_div_le (log m) (2*u))
  have hr : Exponential (2*u*J) (v*q) := by
    rw [show J = log m/(2*u)+1 from rfl,mul_add,mul_one]
    exact hv.add_mul hq
  exact ⟨J,v*q,(add_le_add_left (div_le _ _) 1).trans len,hr,
    ((hr.lt_iff_log_lt hm).mpr (lt_mul_div _ (mul_pos zero_lt_two pw.pos))).le,
    Arithmetic.mul_le_mul_right (l.trans (level_spec hm).1)⟩

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma radix_small (big : 65536 ≤ q) (a : ℕ) (ha : a ≤ 65536) : (a : V) ≤ q :=
  (Nat.cast_le.mpr ha).trans (by simpa only [Nat.cast_ofNat] using big)

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma fee_plus {a : ℕ} (two : 2 ≤ q) (hx : x ≤ q ^ a) (hy : y ≤ q ^ a) :
    x+y ≤ q^(a+1) := by
  rw [pow_succ,mul_comm]
  exact (add_le_add hx hy).trans (by rw [← two_mul]; exact Arithmetic.mul_le_mul_right two)

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma fee_times {a b : ℕ} (hx : x ≤ q ^ a) (hy : y ≤ q ^ b) : x * y ≤ q ^ (a + b) := by
  rw [pow_add]
  exact times_le hx hy

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma radix_height (big : 65536 ≤ q) (hq : Exponential (2 * u) q) :
    12+2*(256*(64*(2*u)))+10 ≤ q^2 := by
  have one : 1 ≤ q := by simpa using radix_small big 1 (by decide)
  have c : 32790 ≤ q := by simpa only [Nat.cast_ofNat] using radix_small big 32790 (by decide)
  calc
    _ = 22*1 + 32768*(2*u) := by grind only
    _ ≤ 22*q + 32768*q := add_le_add (Arithmetic.mul_le_mul_left one)
      (Arithmetic.mul_le_mul_left hq.lt.le)
    _ = 32790*q := by grind only
    _ ≤ q^2 := by rw [sq]; exact Arithmetic.mul_le_mul_right c

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma radix_loss (big : 65536 ≤ q) (height : h ≤ q ^ 2) : densityLoss q h ≤ q ^ 8 := by
  have two : 2 ≤ q := by simpa using radix_small big 2 (by decide)
  have one := one_lt_two.le.trans two
  have three : 3 ≤ q^1 := by simpa using radix_small big 3 (by decide)
  have six : 6 ≤ q := by simpa using radix_small big 6 (by decide)
  have next (a : ℕ) (e : 1 ≤ a) : q ≤ q^a := by simpa using pow_le_pow_right₀ one e
  have qq : q*q ≤ q^2 := (sq _).symm.le
  have c := fee_plus two (fee_times three height) (six.trans (next 3 (by decide)))
  have b := fee_plus two (next 3 (by decide)) (fee_plus two (one.trans (next 2 (by decide))) qq)
  have a := fee_plus two ((fee_times (next 1 le_rfl) height).trans
    (pow_le_pow_right₀ one (by decide : 1+2 ≤ 4))) b
  have d := fee_plus two (a.trans (pow_le_pow_right₀ one (by decide : 4+1 ≤ 6))) (fee_times qq c)
  exact fee_plus two d (next 7 (by decide))

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma radix_depth (big : 65536 ≤ q) (len : J ≤ q) : 2*J+2 ≤ q^2 := by
  have four : 4 ≤ q := by simpa using radix_small big 4 (by decide)
  have one : 1 ≤ q := by simpa using radix_small big 1 (by decide)
  calc
    _ = 2*J+2*1 := by rw [mul_one]
    _ ≤ 2*q+2*q := add_le_add (Arithmetic.mul_le_mul_left len) (Arithmetic.mul_le_mul_left one)
    _ = 4*q := by grind only
    _ ≤ q^2 := by rw [sq]; exact Arithmetic.mul_le_mul_right four

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma radix_budget (big : 65536 ≤ q) (hq : Exponential (2 * u) q) :
    DensityBudget (q^64) (12+2*(256*(64*(2*u)))+10) q (q^12) (q^20) := by
  have two : 2 ≤ q^1 := by simpa using radix_small big 2 (by decide)
  have eight : 8 ≤ q^1 := by simpa using radix_small big 8 (by decide)
  have one : 1 ≤ q := by simpa using radix_small big 1 (by decide)
  have pos := hq.range_pos
  constructor
  · exact pow_pos pos _
  · exact pow_pos pos _
  · exact pow_pos pos _
  · rw [← pow_mul]
    exact (fee_times (fee_times eight (le_refl (q^20))) (sq q).symm.le).trans
      (pow_le_pow_right₀ one (by decide : 1+20+2 ≤ 12*2))
  · exact (fee_times (fee_times two (le_refl (q^20)))
      (radix_loss big (radix_height big hq))).trans
      (pow_le_pow_right₀ one (by decide : 1+20+8 ≤ 64))

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma pigeon_instance (pw : Pow2 u) (hq : Exponential (2 * u) q)
    (short : Brief q) (big : 65536 ≤ q) (len : J ≤ q) (hr : Exponential (2 * u * J) R) :
    PigeonScale (q^12*R) (u*12+u*J) u J (64*(2*u)) (R^65536) q (q^64) (q^12) (q^20) := by
  have two : 2 ≤ q := by simpa using radix_small big 2 (by decide)
  have one := one_lt_two.le.trans two
  have rate : Exponential (64*(2*u)) (q^64) := by
    rw [mul_comm]
    simpa only [Nat.cast_ofNat] using power_scale hq 64
  have lo : 2 ≤ u*12 := calc
    2 ≤ (12 : V) := by simpa only [Nat.cast_ofNat] using
      (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 12)
    _ ≤ u*12 := le_mul_of_one_le_left (Arithmetic.zero_le _) (pos_iff_one_le.mp pw.pos)
  have bin : Pow2 (64*(2*u)) := by
    have a := ((standard_power (V := V) 7).add_mul (exponential_of_pow2 pw)).range_pow2
    have e : 64*(2*u) = ((2^7 : ℕ) : V)*u := by
      rw [show (2^7 : ℕ) = 128 from rfl,Nat.cast_ofNat]
      grind only
    rwa [e]
  have k : (1 : V) ≤ 65535 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using
      (Nat.cast_le (α := V)).mpr (by decide : 1 ≤ 65535)
  have more : 2*u < 4*(256*(64*(2*u))) := calc
    _ < 2*u+65535*(2*u) := lt_add_of_pos_right _
      (mul_pos (pos_iff_one_le.mpr k) (mul_pos zero_lt_two pw.pos))
    _ = _ := by grind only
  constructor
  · constructor
    · have h := (power_scale hq 12).add_mul hr
      rw [Nat.cast_ofNat,show 2*u*12+2*u*J = 2*(u*12+u*J) by grind only] at h
      exact h
    · exact add_le_add_left lo _
  · exact bin
  · exact rate
  · exact short.pow_nat _
  · have e : 4*(256*(64*(2*u))*J) = 2*u*J*((65536 : ℕ) : V) := by
      rw [Nat.cast_ofNat]
      grind only
    rw [e]
    exact power_scale hr 65536
  · exact hq
  · exact two
  · exact more
  · exact radix_budget big hq
  · rw [stageSize,← mul_assoc,drop_eq hr,mul_comm,div_mul_right _ hr.range_pos]
  · have h := (add_le_add_right (one_lt_two.le : (1 : V) ≤ 2) (2*J)).trans (radix_depth big len)
    exact (fee_times (le_refl (q^12)) h).trans (pow_le_pow_right₀ one (by decide : 12+2 ≤ 20))
  · have e : q ≤ q^1 := (pow_one _).symm.le
    exact (fee_times (fee_plus two (one.trans e) e) (le_refl (q^20))).trans
      (pow_le_pow_right₀ one (by decide : 1+1+20 ≤ 64))

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma compression_precision (less : p ≤ m) (rate : r + 1 ≤ k) (cost : k * m ≤ k * p + m) :
    r*m ≤ (r+1)*p := by
  let z := k-(r+1)
  have e : r+1+z = k := add_tsub_self_of_le rate
  rw [← e] at cost
  have h : z*p ≤ z*m := Arithmetic.mul_le_mul_left less
  exact le_of_balance (add_le_add cost h) (by grind only)

omit [Oracle V] [V↓[lang] ⊧* scheme] in
lemma compression_error (big : 65536 ≤ q) (len : J ≤ q) (cap : y ≤ m * q) :
    q^12*y*(2*J+2) ≤ q^15*m := calc
  _ ≤ q^12*(m*q)*q^2 := times_le (Arithmetic.mul_le_mul_left cap) (radix_depth big len)
  _ = (q^12*q^1*q^2)*m := by rw [pow_one]; ac_rfl
  _ = _ := by rw [← pow_add,← pow_add]

lemma weak_pigeonhole (cf : Compression m p f) (short : Brief r) : r*m ≤ (r+1)*p := by
  rcases le_or_gt m p with le|less
  · exact times_le le_self_add le
  have hm := (Arithmetic.zero_le _).trans_lt less
  obtain ⟨u,q,pw,hq,sm,big,size,rate⟩ := pigeon_radix hm short
  obtain ⟨J,R,len,hr,lo,cap⟩ := pigeon_round hm pw hq size
  have tree := pigeon_instance pw hq sm big len hr
  have lower : 1 ≤ q^12 := pos_iff_one_le.mp tree.budget.pm
  have h := tree.bound cf (lo.trans (le_mul_of_one_le_left (Arithmetic.zero_le _) lower))
    (Arithmetic.mul_le_mul_left (less.le.trans lo))
  have cost := h.trans (add_le_add_right (compression_error big len cap) _)
  have one := pos_iff_one_le.mp hq.range_pos
  apply compression_precision less.le (rate.trans (show q ≤ q^5 by
    simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 5)))
  apply (mul_le_mul_iff_right₀ (pow_pos hq.range_pos 15)).mp
  rw [mul_add,← mul_assoc,← mul_assoc,← pow_add]
  exact cost

section Relational

variable {R : V → V → Prop}

lemma bounded_pick (dR : Relativized.level.DefinableRel R) (p : V) :
    ∃ f : V → V, Graph₁ f ∧
      ∀ x, (∃ y < p, R x y) → f x < p ∧ R x (f x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let S := fun x y => (y < p ∧ R x y) ∨ y = p
  have ds : Relativized.level.DefinableRel S := by unfold S; definability
  have ex (x : V) : ∃ y, S x y ∧ ∀ z < y, ¬S x z :=
    Relativized.least_number (show Relativized.level.DefinablePred (S x) by definability) (x := p)
      (.inr rfl)
  choose f hf using ex
  have least (x y : V) (hy : S x y) : f x ≤ y := le_of_not_gt fun h => (hf x).2 y h hy
  have bd : Bounded₁ f := ⟨&p, fun w => least _ p (.inr rfl)⟩
  have df : Relativized.level.DefinableFunction₁ f := by
    have d : Relativized.level.DefinableRel (fun y x => S x y ∧ ∀ z < y, ¬S x z) := by definability
    apply d.of_iff
    intro w
    symm
    change (S (w 1) (w 0) ∧ ∀ z < w 0, ¬S (w 1) z) ↔ w 0 = f (w 1)
    constructor
    · rintro ⟨h,l⟩
      exact le_antisymm (le_of_not_gt fun e => l _ e (hf _).1) (least _ _ h)
    · intro eq
      rw [eq]
      exact hf _
  use f
  apply And.intro ⟨bd,df⟩
  rintro x ⟨y,hy,h⟩
  exact (hf x).1.resolve_right ((least x y (.inl ⟨hy,h⟩)).trans_lt hy).ne

lemma relational_compression (dR : Relativized.level.DefinableRel R)
    (total : ∀ x < m, ∃ y < p, R x y)
    (disjoint : ∀ x < m, ∀ z < m, ∀ y < p, R x y → R z y → x = z) :
    ∃ f, Compression m p f := by
  obtain ⟨f,df,hf⟩ := bounded_pick dR p
  have hit (x) (hx : x < m) := hf x (total x hx)
  use f
  constructor
  · exact df
  · intro x hx
    exact (hit x hx).1
  · intro x hx z hz eq
    exact disjoint _ hx _ hz _ (hit _ hx).1 (hit _ hx).2 (eq.symm ▸ (hit _ hz).2)

lemma relational_weak_pigeonhole (dR : Relativized.level.DefinableRel R)
    (total : ∀ x < m, ∃ y < p, R x y)
    (disjoint : ∀ x < m, ∀ z < m, ∀ y < p, R x y → R z y → x = z)
    (X : V) (a : ℕ) : (log X)^a*m ≤ ((log X)^a+1)*p := by
  obtain ⟨_,cf⟩ := relational_compression dR total disjoint
  exact weak_pigeonhole cf (brief_of_bound le_rfl)

end Relational

end Proof

section Oracle

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

lemma oracle_bound {m b : V} (total : Total m b) (no : ¬Collision m b)
    (X : V) (a : ℕ) : (log X)^a*m ≤ ((log X)^a+1)*b := by
  apply Proof.relational_weak_pigeonhole query_defined total _ X a
  intro x hx z hz y hy p q
  exact Classical.byContradiction fun ne => no ⟨x,hx,z,hz,y,hy,p,q,ne⟩

lemma quantitative_provable (a : ℕ) : theory ⊢ quantitative a := by
  apply (quantitative_iff a).mpr
  intro M _ _ _ _ m b X _ total no
  exact oracle_bound total no X a

end Oracle

section Relational

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V → V → Prop} {m b r : V} {a : ℕ}

lemma relational_of_quantitative (h : theory ⊢ quantitative a)
    (dR : 𝚺ᴬ₀.DefinableRel R)
    (total : ∀ x < m, ∃ y < b, R x y)
    (disjoint : ∀ x < m, ∀ z < m, ∀ y < b, R x y → R z y → x = z)
    (X : V) : (log X)^a*m ≤ ((log X)^a+1)*b := by
  let : Oracle V := ⟨R⟩
  have no : ¬Collision m b := by
    rintro ⟨x,hx,z,hz,y,hy,u,v,ne⟩
    exact ne (disjoint x hx z hz y hy u v)
  have bound := (models_quantitative a).mp (interpret h dR) m b
  rcases lt_or_ge 1 X with large | small
  · exact bound X large total no
  have l : log X = 0 := le_antisymm ((log_monotone small).trans log_one.le) (Arithmetic.zero_le _)
  cases a with
  | zero => simpa only [pow_zero] using bound 2 one_lt_two total no
  | succ a => simp [l, pow_succ]

end Relational

end Relativized

section Weak

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {m p r x : V} {f : V → V}
  {R : V → V → Prop}

lemma bounded_pick (dR : 𝚺ᴬ₀.DefinableRel R) (p : V) :
    ∃ f : V → V, DefinableBoundedFunction₁ f ∧
      ∀ x, (∃ y < p, R x y) → f x < p ∧ R x (f x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let S := fun x y => (y < p ∧ R x y) ∨ y = p
  have ds : 𝚺ᴬ₀.DefinableRel S := by unfold S; definability
  have ex (x : V) : ∃ y, S x y ∧ ∀ z < y, ¬S x z :=
    ISigma0.least_number (show 𝚺ᴬ₀.DefinablePred (S x) by definability) (x := p) (.inr rfl)
  choose f hf using ex
  have least (x y : V) (hy : S x y) : f x ≤ y := le_of_not_gt fun h => (hf x).2 y h hy
  have bd : Bounded₁ f := ⟨&p, fun w => least _ p (.inr rfl)⟩
  have df : 𝚺ᴬ₀.DefinableFunction₁ f := by
    have d : 𝚺ᴬ₀.DefinableRel (fun y x => S x y ∧ ∀ z < y, ¬S x z) := by definability
    apply d.of_iff
    intro w
    symm
    change (S (w 1) (w 0) ∧ ∀ z < w 0, ¬S (w 1) z) ↔ w 0 = f (w 1)
    constructor
    · rintro ⟨h,l⟩
      exact le_antisymm (le_of_not_gt fun e => l _ e (hf _).1) (least _ _ h)
    · intro eq
      rw [eq]
      exact hf _
  use f
  apply And.intro ⟨bd,df⟩
  rintro x ⟨y,hy,h⟩
  exact (hf x).1.resolve_right ((least x y (.inl ⟨hy,h⟩)).trans_lt hy).ne

lemma relational_compression (dR : 𝚺ᴬ₀.DefinableRel R)
    (total : ∀ x < m, ∃ y < p, R x y)
    (disjoint : ∀ x < m, ∀ z < m, ∀ y < p, R x y → R z y → x = z) :
    ∃ f, Compression m p f := by
  obtain ⟨f,df,hf⟩ := bounded_pick dR p
  have hit (x) (hx : x < m) := hf x (total x hx)
  use f
  constructor
  · exact df
  · intro x hx
    exact (hit x hx).1
  · intro x hx z hz eq
    exact disjoint _ hx _ hz _ (hit _ hx).1 (hit _ hx).2 (eq.symm ▸ (hit _ hz).2)

/-- A total injective `𝚺ᴬ₀`-definable relation from `m` to `p` satisfies
`(log X) ^ a * m ≤ ((log X) ^ a + 1) * p`. -/
theorem relational_weak_pigeonhole (dR : 𝚺ᴬ₀.DefinableRel R) (total : ∀ x < m, ∃ y < p, R x y)
    (disjoint : ∀ x < m, ∀ z < m, ∀ y < p, R x y → R z y → x = z) (X : V) (a : ℕ) :
    (log X)^a*m ≤ ((log X)^a+1)*p :=
  Relativized.relational_of_quantitative (Relativized.quantitative_provable a)
    dR total disjoint X

/-- A `Compression` of `m` into `p` satisfies `r * m ≤ (r + 1) * p` for every short `r`. -/
theorem weak_pigeonhole (cf : Compression m p f) (short : Brief r) : r*m ≤ (r+1)*p := by
  rcases le_or_gt m p with le | lt
  · exact times_le le_self_add le
  obtain ⟨X,a,_,hr⟩ := short
  have d : 𝚺ᴬ₀.DefinableRel (fun x y => y = f x) := cf.graph.2.rel.retraction ![1,0]
  have bound := relational_weak_pigeonhole d (m := m) (p := p)
    (fun x hx => ⟨f x, cf.range x hx, rfl⟩)
    (fun x hx z hz _ _ h h' => cf.inj x hx z hz (h.symm.trans h')) X a
  let u := (log X)^a - r
  have add : r + u = (log X)^a := add_tsub_self_of_le hr
  rw [← add] at bound
  have extra : u*p ≤ u*m := Arithmetic.mul_le_mul_left lt.le
  exact le_of_balance (add_le_add bound extra) (by grind only)

lemma no_nine_into_eight (hx : 0 < x) (cf : Compression (9 * x) (8 * x) f) : False := by
  have h := weak_pigeonhole cf (standard_brief 9)
  rw [Nat.cast_ofNat] at h
  have bad : (9+1)*(8*x) < 9*(9*x) := calc
    _ < (9+1)*(8*x)+x := lt_add_of_pos_right _ hx
    _ = _ := by grind only
  exact bad.not_ge h

lemma exists_collision_of_two_mul (dR : 𝚺ᴬ₀.DefinableRel R) (pos : 0 < p)
    (total : ∀ x < p + p, ∃ y < p, R x y) :
    ∃ x < p + p, ∃ z < p + p, ∃ y < p, R x y ∧ R z y ∧ x ≠ z := by
  by_contra no
  have bound := relational_weak_pigeonhole dR total
    (fun x hx z hz y hy h h' ↦
      Classical.byContradiction fun ne ↦ no ⟨x, hx, z, hz, y, hy, h, h', ne⟩)
    (2*2) 1
  rw [log_two_mul_of_pos zero_lt_two, log_two, one_add_one_eq_two, pow_one] at bound
  exact (lt_add_of_pos_right ((2+1)*p) pos).not_ge
    ((show (2+1)*p+p = 2*(p+p) by grind only).le.trans bound)

end Weak

end FFL.FirstOrder.Arithmetic.BoundedPrimes

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding

open _root_.FFL.Entailment BoundedPrimes

/-- `𝗜𝚺₀` proves the weak pigeonhole principle for `𝚫ᴬ₀` formulas.
- [PWW88, Theorem 1] -/
instance : 𝗪𝗣𝗛𝗣 𝚺 0 ⪯ 𝗜𝚺₀ := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₀ := inferInstance
  apply weakerThan_of_models.{0}
  intro V _ _
  apply Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  apply (models_weakPigeonholeAxiom_iff φ).mpr
  intro f a ha total
  have le : a + a ≤ a * a := calc
    a + a = 2 * a := (two_mul a).symm
    _ ≤ a * a := Arithmetic.mul_le_mul_right (one_lt_iff_two_le.mp ha)
  obtain ⟨x, hx, z, hz, y, hy, h, h', ne⟩ := exists_collision_of_two_mul
    (Bounding.definableRel_of_hierarchy (Bounding.PrenexHierarchy.zero_iff.mp hφ) f)
    (zero_lt_one.trans ha) fun x hx ↦ total x (hx.trans_le le)
  exact ⟨x, hx.trans_le le, z, hz.trans_le le, y, hy, ne, h, h'⟩

end FFL.FirstOrder.Arithmetic
