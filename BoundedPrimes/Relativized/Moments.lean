import BoundedPrimes.Relativized.Failure
import BoundedPrimes.Relativized.PackSum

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
    (du : Graph₂ U) (eq : ∀ j < n, total m (fun i => U i j) = m*a) :
    total m (fun i => total n (U i)) = m*(n*a) := by
  rw [l.swap r du, ((sum_constant n (m*a)).congr (fun j hj => (eq j hj).symm)).total_eq]
  ac_rfl

theorem Brief.diagonal (r : Brief n) {U : V → V → V} (du : Graph₂ U)
    (diag : ∀ j < n, U j j ≤ b)
    (off : ∀ j < n, ∀ k < n, j ≠ k → U j k ≤ a) :
    total n (fun j => total n (U j)) ≤ n*(n*a+b) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  apply (r.tot (r.family du)).bound
  intro j hj
  have row : Graph₁ (fun k => U j k) := by definability
  have e : Sums n (fun k => b*truthBit (k = j)) b := by
    have q := sum_single (f := fun k => b*truthBit (k = j)) hj
      (fun i _ ne => by simp [truthBit,ne])
    simpa only [truthBit,ite_true,mul_one] using q
  apply (r.tot row).mono ((sum_constant n a).add e)
  intro k hk
  by_cases ne : j = k
  · subst k
    simp only [truthBit,ite_true,mul_one]
    exact (diag j hj).trans le_add_self
  · exact (off j hj k hk ne).trans le_self_add

theorem Brief.second_moment (l : Brief m) (r : Brief n) {U : V → V → V}
    (du : Graph₂ U) (cap : ∀ i < m, ∀ j < n, U i j ≤ b)
    (off : ∀ j < n, ∀ k < n, j ≠ k → total m (fun i => U i j * U i k) = m*(a*a)) :
    total m (fun i => total n (U i)*total n (U i)) ≤
      m*((n*a)*(n*a)) + n*(m*(b*b)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := du.1
  have := du.2
  rw [l.gram r du du]
  have diag (j : V) (hj : j < n) :
      total m (fun i => U i j*U i j) ≤ m*(b*b) := by
    have d : Graph₁ (fun i => U i j*U i j) := by definability
    exact (l.tot d).bound (fun i hi => times_le (cap i hi j hj) (cap i hi j hj))
  exact (r.diagonal (l.gram_def du du) diag
    (fun j hj k hk ne => (off j hj k hk ne).le)).trans_eq (by grind)

end SecondMoment

section TailSquare

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

lemma gap_square (le : a+c ≤ b) : c*c + 2*b*a ≤ a*a + b*b := by
  have eq := sub_add_self_of_le (le_self_add.trans le : a ≤ b)
  have hc : c ≤ b-a := (add_le_add_iff_right a).mp (by rwa [eq,add_comm c])
  have e : (b-a)*(b-a) + 2*b*a = a*a + b*b := by
    generalize h : b-a = t at *
    rw [← eq]
    grind
  exact (add_le_add_left (times_le hc hc) _).trans_eq e

variable {D : V}

lemma flag_square (P : Prop) (h : P → D*a+c ≤ D*b) :
    c*c*truthBit P + (D*D*(2*b))*a ≤ D*D*(a*a)+D*D*(b*b) := by
  by_cases e : P
  · simp only [truthBit,e,ite_true,mul_one]
    exact le_trans (le_of_eq (show _ = c*c+2*(D*b)*(D*a) by grind))
      ((gap_square (h e)).trans_eq (by grind))
  · simp only [truthBit,e,ite_false,mul_zero,zero_add]
    exact le_trans (le_of_eq (show _ = 2*(D*a)*(D*b) by grind))
      ((two_mul_le_add_sq (D*a) (D*b)).trans_eq (by grind))

theorem brief_chebyshev {P : V → Prop} (count : CountOf m P v) (s : Sums m f (m*b))
    (sqsum : Sums m (fun i => f i*f i) u) (moment : u ≤ m*(b*b)+k)
    (low : ∀ i < m, P i → D*f i+c ≤ D*b) : c*c*v ≤ D*D*k := by
  have h := Sums.mono ((Sums.scale count (c*c)).add (s.scale (D*D*(2*b))))
    ((sqsum.scale (D*D)).add (sum_constant m (D*D*(b*b))))
    (fun i hi => flag_square (P i) (low i hi))
  have g := h.trans (add_le_add_left (Arithmetic.mul_le_mul_left moment) _)
  apply (add_le_add_iff_right (D*D*(2*b)*(m*b))).mp
  exact g.trans_eq (by grind)

end TailSquare

section Variance

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

theorem Brief.variance (l : Brief m) (r : Brief n) (hn : 0 < n) (hc : 0 < c)
    {U : V → V → V} (du : Graph₂ U) {D : V} {P : V → Prop}
    (dp : Relativized.level.DefinablePred P)
    (cap : ∀ i < m, ∀ j < n, U i j ≤ 2*c)
    (mean : ∀ j < n, total m (fun i => U i j) = m*a)
    (off : ∀ j < n, ∀ k < n, j ≠ k → total m (fun i => U i j * U i k) = m*(a*a))
    (low : ∀ i < m, P i → D*total n (U i)+n*c ≤ D*(n*a)) :
    n*tally m P ≤ m*(8*D^2) := by
  have sqd {z : V → V} (dz : Graph₁ z) :
      Graph₁ (fun i => z i*z i) := by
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
  change n*(c*c)*(n*total m (fun i => truthBit (P i))) ≤ _
  rw [show n*(c*c)*(n*total m (fun i => truthBit (P i))) =
      n*c*(n*c)*total m (fun i => truthBit (P i)) by ac_rfl]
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
  ∀ q t, t < p-1 → x q t < P ∧ F.OnCurve w m y (1+t) (q%P) (q/P) (x q t)

theorem sample_matrix (hp : Exponential w p) (hP : Exponential (w*m) P) (y : V) :
    ∃ x, Graph₂ x ∧ F.Samples w m P y x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ex (q t : V) := F.curve_value hp hP (mod_lt (1+t) F.pow.pos) y (q%P) (q/P)
  let x := fun q t => Classical.choose! (ex q t)
  have spec (q t z : V) : z = x q t ↔ z < P ∧ F.OnCurve w m y ((1+t)%p) (q%P) (q/P) z :=
    Classical.choose!_eq_iff_right _
  have dx : Relativized.level.DefinableRel₃
      (fun z q t => z < P ∧ F.OnCurve w m y ((1+t)%p) (q%P) (q/P) z) := by
    unfold OnCurve curve
    definability
  refine ⟨x, ⟨⟨&P,fun v => ((spec (v 0) (v 1) _).mp rfl).1.le⟩,
    dx.of_iff (fun v => spec (v 1) (v 2) (v 0))⟩,?_⟩
  intro q t ht
  have u := (spec q t _).mp rfl
  have e : (1+t)%p = 1+t := by simpa using low_pack (F.nonzero_point ht).1 0
  rwa [e] at u

lemma sample_unique (hp : Exponential w p) (hP : Exponential (w*m) P)
    {x : V → V → V} (hx : F.Samples w m P y x) {t : V} (ht : t < p-1)
    (hz : z < P) (e : F.OnCurve w m y (1+t) (q%P) (q/P) z) : x q t = z :=
  (F.curve_value hp hP (F.nonzero_point ht).1 y (q%P) (q/P)).unique (hx _ _ ht) ⟨hz,e⟩

end WordField

end CurveMatrix

section PackProduct

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

theorem Brief.coord (l : Brief m) (df : Graph₁ f) :
    total (m*m) (fun z => f (z%m)) = m*total m f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  rw [l.unpack l (f := fun z => f (z%m)) (q := fun _ i => f i)
    (by definability) (by definability) (fun i hi j _ => congrArg f (low_pack hi j))]
  exact (sum_constant _ _).total_eq

theorem Brief.product (l : Brief m) (r : Brief n)
    (df : Graph₁ f) (dg : Graph₁ g) :
    total (m*n) (fun z => f (z%m)*g (z/m)) = total m f * total n g := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  have h (i : V) (hi : i < m) (j : V) (_ : j < n) :
      f ((i+m*j)%m)*g ((i+m*j)/m) = f i*g j := by rw [low_pack hi,high_pack hi]
  rw [l.unpack r (f := fun z => f (z%m)*g (z/m)) (q := fun j i => f i*g j)
    (by definability) (by definability) h]
  exact (congrArg (total n) (funext fun j => l.right_times df (g j))).trans (r.times dg _)

end PackProduct

section CurveVariance

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem sample_variance (hp : Exponential w p) (hP : Exponential (w*m) P)
    (l : Brief P) (r : Brief (p-1)) {x : V → V → V} (dx : Graph₂ x)
    (hx : F.Samples w m P y x) {f : V → V} (df : Graph₁ f)
    (cap : ∀ i < P, f i ≤ 2*p) {E : V → Prop} (dE : Relativized.level.DefinablePred E)
    (low : ∀ q < P*P, E q →
      D*(P*total (p-1) (fun t => f (x q t)))+(p-1)*(P*p) ≤ D*((p-1)*total P f)) :
    (p-1)*tally (P*P) E ≤ P*P*(8*D^2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dx.1
  have := dx.2
  have := df.1
  have := df.2
  have du : Graph₂ (fun i j => P*f (x i j)) := by definability
  have row (i : V) : Graph₁ (fun j => f (x i j)) := by definability
  have col (j : V) : Graph₁ (fun i => f (x i j)) := by definability
  apply (l.mul l).variance r (tail_positive F.closed.size) (mul_pos hP.range_pos F.pow.pos)
    (a := total P f) du dE
  · intro i _ j hj
    exact (Arithmetic.mul_le_mul_left (cap _ (hx i j hj).1)).trans_eq (by ac_rfl)
  · intro j hj
    obtain ⟨ht,nt⟩ := F.nonzero_point hj
    have perm := F.anchor_permutation hp hP ht nt y
    have e : total (P*P) (fun i => f (x i j)) = total (P*P) (fun z => f (z%P)) :=
      (l.mul l).reindex (l.mul l) perm.formula (col j) perm.forward perm.backward
        (fun _ _ z _ h => congrArg f (F.sample_unique hp hP hx hj (mod_lt z hP.range_pos) h.1))
    rw [(l.mul l).times (col j),e,l.coord df,mul_assoc]
  · intro j hj k hk ne
    obtain ⟨ht,nt⟩ := F.nonzero_point hj
    obtain ⟨hu,nu⟩ := F.nonzero_point hk
    have perm := F.curve_permutation hp hP ht hu nt nu (fun e => ne (add_left_cancel e)) y
    have dp : Graph₁ (fun i => P*f (x i j)*(P*f (x i k))) := by definability
    have dw : Graph₁ (fun i => P*f i) := by definability
    have e : total (P*P) (fun i => P*f (x i j)*(P*f (x i k))) =
        total (P*P) (fun z => P*f (z%P)*(P*f (z/P))) := by
      apply (l.mul l).reindex (l.mul l) perm.formula dp perm.forward perm.backward
      intro i _ z hz h
      rw [F.sample_unique hp hP hx hj (mod_lt z hP.range_pos) h.1,
        F.sample_unique hp hP hx hk (div_lt_of_lt_mul hz) h.2]
    rw [e,l.product l dw dw,l.times df]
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
  tally p (fun v => A (x+P*v))

lemma votes_defined (l : Brief p) (P : V) (dA : Relativized.level.DefinablePred A) :
    Graph₁ (votes p P A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun x v => A (x+P*v)) := by definability
  exact l.family (bit_matrix (fun x v => A (x+P*v)))

lemma votes_bound (l : Brief p) (P : V) (dA : Relativized.level.DefinablePred A) (x : V) :
    votes p P A x ≤ p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun v => A (x+P*v)) := by definability
  exact count_bit_bound (l.choose_count (fun v => A (x+P*v)))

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
    ∃ w, Graph₁ w ∧ Shifted p P A B w ∧ ∀ x < P, w x ≤ 2*p := by
  refine ⟨_,shift_difference (votes_defined l P dA) (votes_defined l P dB) p,?_,?_⟩
  · intro x
    exact sub_add_self_of_le ((votes_bound l P dB x).trans le_self_add)
  · intro x _
    rw [two_mul]
    exact (sub_le_self _ _).trans (add_le_add_right (votes_bound l P dA x) _)

lemma flatten_votes (l : Brief p) (r : Brief P)
    (dA : Relativized.level.DefinablePred A) (ha : CountOf (P*p) A a) : total P (votes p P A) = a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinableRel (fun x v => A (x+P*v)) := by definability
  exact (r.swap l (bit_matrix (fun x v => A (x+P*v)))).trans
    ((r.pack l (bit_defined A)).symm.trans (Sums.total_eq ha))

end ShiftedScore

section ScoreGap

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p P m a b c D W u v z : V} {A B : V → Prop} {w : V → V}

lemma sum_shift {f g : V → V} (l : Brief m) (df : Graph₁ f)
    (dg : Graph₁ g) (dw : Graph₁ w)
    (e : ∀ i < m, w i + g i = p + f i) :
    total m w + total m g = m*p + total m f :=
  Sums.unique (((l.tot dw).add (l.tot dg)).congr e) ((sum_constant m p).add (l.tot df))

lemma raise_margin (adv : W*v + m < W*u) (e : z+v = m+u) :
    4*W*m+2*m ≤ 4*W*z := by
  apply (add_le_add_iff_right (4*W*v)).mp
  calc
    _ = 4*W*m+(4*(W*v)+2*m) := by grind
    _ ≤ 4*W*m+(4*(W*v)+4*m) := add_le_add_right
      (add_le_add_right (Arithmetic.mul_le_mul_right (show (2 : V) ≤ 4 by simpa using (Nat.cast_le (α := V)).mpr (by decide : 2 ≤ 4))) _) _
    _ = 4*W*m+4*(W*v+m) := by grind
    _ ≤ 4*W*m+4*(W*u) := add_le_add_right (Arithmetic.mul_le_mul_left adv.le) _
    _ = 4*W*(m+u) := by grind
    _ = _ := by rw [← e,mul_add]

theorem global_score (l : Brief p) (r : Brief P)
    (dA : Relativized.level.DefinablePred A) (dB : Relativized.level.DefinablePred B)
    (dw : Graph₁ w) (s : Shifted p P A B w)
    (ha : CountOf (P*p) A a) (hb : CountOf (P*p) B b)
    (adv : W*b + P*p < W*a) :
    4*W*(P*p)+2*(P*p) ≤ 4*W*total P w := by
  have e := sum_shift r (votes_defined l P dA) (votes_defined l P dB) dw (fun i _ => s i)
  rw [flatten_votes l r dA ha,flatten_votes l r dB hb] at e
  exact raise_margin adv e

lemma score_deficit (e : z+v = m*p+u) (low : D*u ≤ D*v+p*m)
    (high : D*(P*p)+2*(P*p) ≤ D*a) : D*(P*z)+m*(P*p) ≤ D*(m*a) := by
  have bound : D*z ≤ D*(m*p)+p*m := by
    apply (add_le_add_iff_right (D*v)).mp
    calc
      _ = D*(z+v) := (mul_add _ _ _).symm
      _ = D*(m*p)+D*u := by rw [e,mul_add]
      _ ≤ D*(m*p)+(D*v+p*m) := add_le_add_right low _
      _ = _ := by ac_rfl
  calc
    _ = P*(D*z)+m*(P*p) := by ac_rfl
    _ ≤ P*(D*(m*p)+p*m)+m*(P*p) := add_le_add_left (Arithmetic.mul_le_mul_left bound) _
    _ = m*(D*(P*p)+2*(P*p)) := by grind
    _ ≤ m*(D*a) := Arithmetic.mul_le_mul_left high
    _ = _ := by ac_rfl

end ScoreGap

section TrueEvent

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

variable {f : V → V} {x : V → V → V}

theorem true_event (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hK : Exponential (w*n) K) (small : ∀ i < P, f i < p)
    (hx : F.Samples w m P y x) (ra : F.Restriction f w m P K n y q a)
    (G H : V → Prop) {t v : V} (ht : t < p-1) (hv : v < p) :
    F.Event G H w m P K n y q a (v+p*t) ↔
      Select (F.Encoded f P) G H (x q t+P*v) := by
  have ht' := (F.nonzero_point ht).1
  obtain ⟨z,hz,cz,ev⟩ := ra _ ht'
  have eq := F.sample_unique hp hP hx ht hz cz
  subst z
  have sx := hx q t ht
  have hi : testPoint p (v+p*t) = 1+t := by
    rw [testPoint,high_pack hv,add_comm]
  unfold Event Select Encoded
  rw [hi,low_pack hv,low_pack sx.1,high_pack sx.1]
  constructor
  · rintro ⟨i,hi,u,hu,ci,eu,h⟩
    have := F.sample_unique hp hP hx ht hi ci
    subst i
    have := (F.evaluate_unique hp hK le_rfl ht' a).unique ⟨hu,eu⟩ ⟨small _ sx.1,ev⟩
    subst u
    exact h
  · exact fun h => ⟨_,sx.1,_,small _ sx.1,sx.2,ev,h⟩

theorem event_tally (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hK : Exponential (w*n) K) (small : ∀ i < P, f i < p)
    (hx : F.Samples w m P y x) (dx : Graph₂ x)
    (ra : F.Restriction f w m P K n y q a) (l : Brief p)
    [Bounded₁ f] [Relativized.level.DefinableFunction₁ f]
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] :
    CountOf (testSize p) (F.Event G H w m P K n y q a)
      (total (p-1) (fun t => votes p P (Select (F.Encoded f P) G H) (x q t))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dx.1
  have := dx.2
  have r := l.mono (sub_le_self p 1)
  have de : Relativized.level.DefinablePred (fun i => F.Event G H w m P K n y q a i) := by definability
  have ds : Relativized.level.DefinableRel (fun t v =>
      Select (F.Encoded f P) G H (x q t+P*v)) := by definability
  have h := l.unpack r (bit_defined (fun i => F.Event G H w m P K n y q a i))
    (bit_matrix (fun t v => Select (F.Encoded f P) G H (x q t+P*v)))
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

theorem deficient (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hK : Exponential (w*n) K) (l : Brief p)
    {f : V → V} [Bounded₁ f] [Relativized.level.DefinableFunction₁ f] (small : ∀ i < P, f i < p)
    {x : V → V → V} (hx : F.Samples w m P y x) (dx : Graph₂ x)
    {G H : V → Prop} [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H]
    {u : V → V} (du : Graph₁ u)
    (shift : Shifted p P (Select (F.Encoded f P) G H) (Select (F.Encoded f P) H G) u)
    (high : D*(P*p)+2*(P*p) ≤ D*total P u)
    (miss : F.Miss f G H w m P K n D y q) :
    D*(P*total (p-1) (fun t => u (x q t)))+(p-1)*(P*p) ≤ D*((p-1)*total P u) := by
  obtain ⟨a,_,ra,fail⟩ := miss
  have sum := sum_shift (l.mono (sub_le_self p 1))
    (compose_row dx (votes_defined l P (A := Select (F.Encoded f P) G H) inferInstance) q)
    (compose_row dx (votes_defined l P (A := Select (F.Encoded f P) H G) inferInstance) q)
    (compose_row dx du q) (fun t _ => shift (x q t))
  apply score_deficit sum _ high
  apply le_of_not_ge
  intro h
  exact fail ⟨_,_,F.event_tally hp hP hK small hx dx ra l G H,
    F.event_tally hp hP hK small hx dx ra l H G,h⟩

end WordField

end Deficient

section MissBound

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S

lemma point_brief : Brief (p^32) :=
  brief_of_bound ((pow_le_pow_right₀ (pos_iff_one_le.mp S.alphabet.range_pos)
    (by decide : 32 ≤ 65)).trans S.short)

lemma score_defined (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] (y : V) :
    Relativized.level.DefinableRel (fun q a => F.Score G H w 32 (p^32) K
      (curveDegree s+1) (4*(log X)^d) y q a) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have g : Relativized.level.DefinableRel (fun (_ : V) v => G v) := by definability
  have h : Relativized.level.DefinableRel (fun (_ : V) v => H v) := by definability
  have t := F.score_formula S.room S.test_short (fun _ v => G v) (fun _ v => H v)
    w 32 (p^32) K (curveDegree s+1) (4*(log X)^d)
  exact WordField.fix_test (fun (_ : V) y q a =>
    F.Score G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q a) 0 y

theorem miss_bound : F.MissBound X d s w K := by
  intro f bf df small G H dg dh adv y
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dA : Relativized.level.DefinablePred (Select (F.Encoded f (p^32)) G H) := inferInstance
  have dB : Relativized.level.DefinablePred (Select (F.Encoded f (p^32)) H G) := inferInstance
  have l := brief_of_bound S.field_short
  obtain ⟨u,du,shift,cap⟩ := shifted_exists l (p^32) dA dB
  rw [show p^33 = p^32*p from pow_succ _ 32] at adv
  obtain ⟨a,b,ha,hb,adv⟩ := adv
  rw [one_mul] at adv
  have high := global_score l S.point_brief dA dB du shift ha hb adv
  obtain ⟨x,dx,hx⟩ := F.sample_matrix S.alphabet S.point_power y
  have ds := S.score_defined F G H y
  have dr : Relativized.level.DefinableRel (fun q a =>
    F.Restriction f w 32 (p^32) K (curveDegree s+1) y q a) := by definability
  have de := (F.error_formulas (fun q a =>
    F.Restriction f w 32 (p^32) K (curveDegree s+1) y q a)
    (fun q a => F.Score G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q a)
    w K (curveDegree s+1)).1
  apply F.sample_variance S.alphabet S.point_power S.point_brief S.tail_brief dx hx du cap de
  intro q _ miss
  exact F.deficient S.alphabet S.point_power S.power l small hx dx du shift high miss

end DecoderScale

end MissBound

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
