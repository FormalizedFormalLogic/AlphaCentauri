import BoundedPrimes.Relativized.Intervals

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section PigeonScale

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

theorem PigeonScale.bound (R : PigeonScale N l u J h D q K M Z)
    (cf : Compression m p f) (hm : m ≤ N) (hp : M*p ≤ N) :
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

end PigeonScale

section PigeonRadix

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

theorem pigeon_radix (hm : 0 < m) (short : Brief r) :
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

theorem pigeon_round (hm : 0 < m) (pw : Pow2 u) (hq : Exponential (2*u) q)
    (len : log m+1 ≤ q) :
    ∃ J R, J ≤ q ∧ Exponential (2*u*J) R ∧ m ≤ R ∧ R ≤ m*q := by
  let J := log m/(2*u) + 1
  obtain ⟨v,⟨l,hv⟩,_⟩ := power_initial_segment (level_pow m) (mul_div_le (log m) (2*u))
  have hr : Exponential (2*u*J) (v*q) := by
    rw [show J = log m/(2*u)+1 from rfl,mul_add,mul_one]
    exact hv.add_mul hq
  exact ⟨J,v*q,(add_le_add_left (div_le _ _) 1).trans len,hr,
    ((hr.lt_iff_log_lt hm).mpr (lt_mul_div _ (mul_pos zero_lt_two pw.pos))).le,
    Arithmetic.mul_le_mul_right (l.trans (level_spec hm).1)⟩

end PigeonRadix

section PigeonBudget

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

lemma radix_small (big : 65536 ≤ q) (a : ℕ) (ha : a ≤ 65536) : (a : V) ≤ q :=
  (Nat.cast_le.mpr ha).trans (by simpa only [Nat.cast_ofNat] using big)

lemma fee_plus {a : ℕ} (two : 2 ≤ q) (hx : x ≤ q^a) (hy : y ≤ q^a) :
    x+y ≤ q^(a+1) := by
  rw [pow_succ,mul_comm]
  exact (add_le_add hx hy).trans (by rw [← two_mul]; exact Arithmetic.mul_le_mul_right two)

lemma fee_times {a b : ℕ} (hx : x ≤ q^a) (hy : y ≤ q^b) : x*y ≤ q^(a+b) := by
  rw [pow_add]
  exact times_le hx hy

lemma radix_height (big : 65536 ≤ q) (hq : Exponential (2*u) q) :
    12+2*(256*(64*(2*u)))+10 ≤ q^2 := by
  have one : 1 ≤ q := by simpa using radix_small big 1 (by decide)
  have c : 32790 ≤ q := by simpa only [Nat.cast_ofNat] using radix_small big 32790 (by decide)
  calc
    _ = 22*1 + 32768*(2*u) := by grind only
    _ ≤ 22*q + 32768*q := add_le_add (Arithmetic.mul_le_mul_left one)
      (Arithmetic.mul_le_mul_left hq.lt.le)
    _ = 32790*q := by grind only
    _ ≤ q^2 := by rw [sq]; exact Arithmetic.mul_le_mul_right c

lemma radix_loss (big : 65536 ≤ q) (height : h ≤ q^2) : densityLoss q h ≤ q^8 := by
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

lemma radix_depth (big : 65536 ≤ q) (len : J ≤ q) : 2*J+2 ≤ q^2 := by
  have four : 4 ≤ q := by simpa using radix_small big 4 (by decide)
  have one : 1 ≤ q := by simpa using radix_small big 1 (by decide)
  calc
    _ = 2*J+2*1 := by rw [mul_one]
    _ ≤ 2*q+2*q := add_le_add (Arithmetic.mul_le_mul_left len) (Arithmetic.mul_le_mul_left one)
    _ = 4*q := by grind only
    _ ≤ q^2 := by rw [sq]; exact Arithmetic.mul_le_mul_right four

theorem radix_budget (big : 65536 ≤ q) (hq : Exponential (2*u) q) :
    DensityBudget (q^64) (12+2*(256*(64*(2*u)))+10) q (q^12) (q^20) := by
  have two : 2 ≤ q^1 := by simpa using radix_small big 2 (by decide)
  have eight : 8 ≤ q^1 := by simpa using radix_small big 8 (by decide)
  have one : 1 ≤ q := by simpa using radix_small big 1 (by decide)
  have pos := hq.range_pos
  refine ⟨pow_pos pos _,pow_pos pos _,pow_pos pos _,?_,?_⟩
  · rw [← pow_mul]
    exact (fee_times (fee_times eight (le_refl (q^20))) (sq q).symm.le).trans
      (pow_le_pow_right₀ one (by decide : 1+20+2 ≤ 12*2))
  · exact (fee_times (fee_times two (le_refl (q^20)))
      (radix_loss big (radix_height big hq))).trans
      (pow_le_pow_right₀ one (by decide : 1+20+8 ≤ 64))

end PigeonBudget

section PigeonInstance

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

variable {R : V}

theorem pigeon_instance (pw : Pow2 u) (hq : Exponential (2*u) q)
    (short : Brief q) (big : 65536 ≤ q) (len : J ≤ q) (hr : Exponential (2*u*J) R) :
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
    simpa only [Nat.cast_ofNat,Nat.cast_one] using (Nat.cast_le (α := V)).mpr (by decide : 1 ≤ 65535)
  have more : 2*u < 4*(256*(64*(2*u))) := calc
    _ < 2*u+65535*(2*u) := lt_add_of_pos_right _
      (mul_pos (pos_iff_one_le.mpr k) (mul_pos zero_lt_two pw.pos))
    _ = _ := by grind only
  refine ⟨⟨?_,add_le_add_left lo _⟩,bin,rate,short.pow_nat _,?_,hq,two,more,
    radix_budget big hq,?_,?_,?_⟩
  · have h := (power_scale hq 12).add_mul hr
    rw [Nat.cast_ofNat,show 2*u*12+2*u*J = 2*(u*12+u*J) by grind only] at h
    exact h
  · have e : 4*(256*(64*(2*u))*J) = 2*u*J*((65536 : ℕ) : V) := by
      rw [Nat.cast_ofNat]
      grind only
    rw [e]
    exact power_scale hr 65536
  · rw [stageSize,← mul_assoc,drop_eq hr,mul_comm,div_mul_right _ hr.range_pos]
  · have h := (add_le_add_right (one_lt_two.le : (1 : V) ≤ 2) (2*J)).trans (radix_depth big len)
    exact (fee_times (le_refl (q^12)) h).trans (pow_le_pow_right₀ one (by decide : 12+2 ≤ 20))
  · have e : q ≤ q^1 := (pow_one _).symm.le
    exact (fee_times (fee_plus two (one.trans e) e) (le_refl (q^20))).trans
      (pow_le_pow_right₀ one (by decide : 1+1+20 ≤ 64))

end PigeonInstance

section WeakPigeonhole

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

lemma compression_precision (less : p ≤ m) (rate : r+1 ≤ k) (cost : k*m ≤ k*p+m) :
    r*m ≤ (r+1)*p := by
  let z := k-(r+1)
  have e : r+1+z = k := add_tsub_self_of_le rate
  rw [← e] at cost
  have h : z*p ≤ z*m := Arithmetic.mul_le_mul_left less
  exact le_of_balance (add_le_add cost h) (by grind only)

lemma compression_error (big : 65536 ≤ q) (len : J ≤ q) (cap : y ≤ m*q) :
    q^12*y*(2*J+2) ≤ q^15*m := calc
  _ ≤ q^12*(m*q)*q^2 := times_le (Arithmetic.mul_le_mul_left cap) (radix_depth big len)
  _ = (q^12*q^1*q^2)*m := by rw [pow_one]; ac_rfl
  _ = _ := by rw [← pow_add,← pow_add]

theorem weak_pigeonhole (cf : Compression m p f) (short : Brief r) : r*m ≤ (r+1)*p := by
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

theorem no_nine_into_eight (hx : 0 < x) (cf : Compression (9*x) (8*x) f) : False := by
  have h := weak_pigeonhole cf (standard_brief 9)
  rw [Nat.cast_ofNat] at h
  have bad : (9+1)*(8*x) < 9*(9*x) := calc
    _ < (9+1)*(8*x)+x := lt_add_of_pos_right _ hx
    _ = _ := by grind only
  exact bad.not_ge h

end WeakPigeonhole

section RelationalPigeonhole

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

variable {R : V → V → Prop}

theorem bounded_pick (dR : Relativized.level.DefinableRel R) (p : V) :
    ∃ f : V → V, Graph₁ f ∧
      ∀ x, (∃ y < p, R x y) → f x < p ∧ R x (f x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let S := fun x y => (y < p ∧ R x y) ∨ y = p
  have ds : Relativized.level.DefinableRel S := by unfold S; definability
  have ex (x : V) : ∃ y, S x y ∧ ∀ z < y, ¬S x z :=
    Relativized.least_number (show Relativized.level.DefinablePred (S x) by definability) (x := p) (.inr rfl)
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
  refine ⟨f,⟨bd,df⟩,?_⟩
  rintro x ⟨y,hy,h⟩
  exact (hf x).1.resolve_right ((least x y (.inl ⟨hy,h⟩)).trans_lt hy).ne

theorem relational_compression (dR : Relativized.level.DefinableRel R)
    (total : ∀ x < m, ∃ y < p, R x y)
    (disjoint : ∀ x < m, ∀ z < m, ∀ y < p, R x y → R z y → x = z) :
    ∃ f, Compression m p f := by
  obtain ⟨f,df,hf⟩ := bounded_pick dR p
  have hit (x) (hx : x < m) := hf x (total x hx)
  refine ⟨f,df,fun _ hx => (hit _ hx).1,?_⟩
  intro x hx z hz eq
  exact disjoint _ hx _ hz _ (hit _ hx).1 (hit _ hx).2 (eq.symm ▸ (hit _ hz).2)

theorem relational_weak_pigeonhole (dR : Relativized.level.DefinableRel R)
    (total : ∀ x < m, ∃ y < p, R x y)
    (disjoint : ∀ x < m, ∀ z < m, ∀ y < p, R x y → R z y → x = z)
    (X : V) (a : ℕ) : (log X)^a*m ≤ ((log X)^a+1)*p := by
  obtain ⟨_,cf⟩ := relational_compression dR total disjoint
  exact weak_pigeonhole cf (brief_of_bound le_rfl)

end RelationalPigeonhole

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
