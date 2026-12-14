import BoundedPrimes.Relativized.Moments

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section ListScalar

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n h p D N a b u v x y S A B : V}

lemma correlation_square (D N u v : V) :
    2*D*N*u + D^2*(u+v)^2 ≤ 2*D*N*v + (2*D^2*(u*u+v*v)+N^2) := by
  apply (add_le_add_iff_right (2*(D*u)*(D*v))).mp
  calc
    _ = 2*(D*u)*(D*v+N)+D^2*(u+v)^2 := by grind
    _ ≤ (D*u)^2+(D*v+N)^2+D^2*(u+v)^2 :=
      add_le_add_left (two_mul_le_add_sq (D*u) (D*v+N)) _
    _ = _ := by grind

lemma row_square (D : V) (size : u+v=N)
    (mode : a=b ∨ (a=u ∧ b=v) ∨ (a=v ∧ b=u)) :
    2*D*N*a + D^2*N^2 ≤ 2*D*N*b + (2*D^2*(u*u+v*v)+N^2) := by
  rcases mode with rfl | ⟨e,f⟩ | ⟨e,f⟩
  · apply add_le_add_right
    calc
      _ = D^2*((u*u+v*v)+2*u*v) := by rw [← size]; grind
      _ ≤ D^2*((u*u+v*v)+(u^2+v^2)) :=
        Arithmetic.mul_le_mul_left (add_le_add_right (two_mul_le_add_sq u v) _)
      _ = 2*D^2*(u*u+v*v) := by grind
      _ ≤ _ := le_self_add
  · rw [e,f]
    have z := correlation_square D N u v
    rwa [size] at z
  · rw [e,f]
    have z := correlation_square D N v u
    rwa [add_comm v u,size,add_comm (v*v)] at z

lemma list_energy (pass : D*B+m*N ≤ D*A)
    (sqsum : 2*D*N*A + m*(D^2*N^2) ≤ 2*D*N*B + (2*D^2*S+m*N^2))
    (gram : 2*S ≤ N*(N*(m+p*h)+m*h)) :
    m*N^2 ≤ D^2*N*(N*(p*h)+m*h) := by
  apply (add_le_add_iff_right (2*D*N*B + m*(D^2*N^2)+m*N^2)).mp
  calc
    _ = 2*N*(D*B+m*N)+m*(D^2*N^2) := by grind
    _ ≤ 2*N*(D*A)+m*(D^2*N^2) :=
      add_le_add_left (Arithmetic.mul_le_mul_left pass) _
    _ = 2*D*N*A + m*(D^2*N^2) := by ac_rfl
    _ ≤ _ := sqsum
    _ = 2*D*N*B + (D^2*(2*S)+m*N^2) := by ac_rfl
    _ ≤ 2*D*N*B + (D^2*(N*(N*(m+p*h)+m*h))+m*N^2) :=
      add_le_add_right (add_le_add_left (Arithmetic.mul_le_mul_left gram) _) _
    _ = _ := by grind

lemma list_cancel (hp : 0 < p) (hn : 0 < n) (room : 2*h*D^2 ≤ n)
    (e : p*n*N^2 ≤ D^2*N*(N*(p*h)+p*n*h)) : N ≤ 2*h*D^2 := by
  rcases (Arithmetic.zero_le N).eq_or_lt with z | pos
  · rw [← z]; exact Arithmetic.zero_le _
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos hp hn) pos)).mp
  apply (add_le_add_iff_left (p*n*N^2)).mp
  calc
    _ = 2*(p*n*N^2) := by grind
    _ ≤ 2*(D^2*N*(N*(p*h)+p*n*h)) := Arithmetic.mul_le_mul_left e
    _ = p*N^2*(2*h*D^2)+p*n*N*(2*h*D^2) := by grind
    _ ≤ p*N^2*n+p*n*N*(2*h*D^2) := add_le_add_left (Arithmetic.mul_le_mul_left room) _
    _ = _ := by ac_rfl

end ListScalar

section ListGram

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n h p D N a b u v x y S : V} {U W A B : V → V → V} {L : V → Prop}

noncomputable def innerSum (m : V) (U : V → V → V) (j k : V) :=
  total m (fun i => U i j * U i k)

noncomputable def squareMass (m n : V) (U : V → V → V) :=
  total m (fun i => total n (U i)*total n (U i))

theorem Brief.inner_rows (l : Brief m) (r : Brief n) (du : Graph₂ U) :
    Sums n (fun j => total n (innerSum m U j)) (squareMass m n U) := by
  unfold squareMass
  rw [l.gram r du du]
  exact r.tot (r.family (l.gram_def du du))

theorem Brief.inner_bound (l : Brief m) (r : Brief n)
    (du : Graph₂ U) (dw : Graph₂ W)
    (active : CountOf n L N)
    (cap : ∀ j < n, 2*(total n (innerSum m U j) + total n (innerSum m W j)) ≤
      (N*(m+p*h)+m*h)*truthBit (L j)) :
    2*(squareMass m n U+squareMass m n W) ≤ N*(N*(m+p*h)+m*h) := by
  rw [mul_comm N (N*(m+p*h)+m*h)]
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
    (pass : ∀ j < n, D*total m (fun i => B i j)+m*truthBit (L j) ≤
      D*total m (fun i => A i j)) :
    D*total m (fun i => total n (B i))+m*N ≤ D*total m (fun i => total n (A i)) := by
  rw [l.swap r da,l.swap r db]
  exact (((r.tot (l.family (matrix_flip db))).scale D).add (Sums.scale active m)).mono
    ((r.tot (l.family (matrix_flip da))).scale D) pass

theorem Brief.list_inequality (l : Brief m) (r : Brief n)
    (du : Graph₂ U) (dw : Graph₂ W)
    (da : Graph₂ A) (db : Graph₂ B)
    (active : CountOf n L N) (align : Aligned m n N U W A B)
    (pass : ∀ j < n, D*total m (fun i => B i j)+m*truthBit (L j) ≤
      D*total m (fun i => A i j))
    (cap : ∀ j < n, 2*(total n (innerSum m U j) + total n (innerSum m W j)) ≤
      (N*(m+p*h)+m*h)*truthBit (L j)) :
    m*N^2 ≤ D^2*N*(N*(p*h)+m*h) := by
  apply list_energy (l.column_pass r da db active pass) _ (l.inner_bound r du dw active cap)
  have su := l.tot (square_function (r.family du))
  have sw := l.tot (square_function (r.family dw))
  apply (((l.tot (r.family da)).scale (2*D*N)).add (sum_constant m (D^2*N^2))).mono
    (((l.tot (r.family db)).scale (2*D*N)).add
      (((su.add sw).scale (2*D^2)).add (sum_constant m (N^2))))
  exact fun i hi => row_square D (align i hi).1 (align i hi).2

end ListInequality

section LeastCompetitor

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {K : V} {R : V → V → Prop}

def FirstHit (R : V → V → Prop) (K j a : V) : Prop :=
  (a < K ∧ R j a ∧ ∀ b < a, ¬ R j b) ∨ (a = 0 ∧ ∀ b < K, ¬ R j b)

theorem first_hit_exists (dR : Relativized.level.DefinableRel R) (K j : V) : ∃! a, FirstHit R K j a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : Relativized.level.DefinablePred (fun a => R j a) := by definability
  by_cases hit : ∃ a < K, R j a
  · obtain ⟨a,ha,ea⟩ := hit
    obtain ⟨b,hb,minb⟩ := Relativized.least_number d (x := a) ea
    have lt := lt_of_le_of_lt (le_of_not_gt (fun e => minb a e ea)) ha
    refine ⟨b,.inl ⟨lt,hb,minb⟩,?_⟩
    rintro z (⟨_,hz,minz⟩ | ⟨_,none⟩)
    · exact le_antisymm (le_of_not_gt fun h => minz _ h hb) (le_of_not_gt fun h => minb _ h hz)
    · exact (none b lt hb).elim
  · refine ⟨0,.inr ⟨rfl,fun b hb e => hit ⟨b,hb,e⟩⟩,?_⟩
    rintro z (⟨hz,ez,_⟩ | ⟨eq,_⟩)
    · exact (hit ⟨z,hz,ez⟩).elim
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
  refine ⟨Q,⟨⟨&K,?_⟩,dg.of_iff (fun v => spec (v 1) (v 0))⟩,?_⟩
  · intro v
    rcases (spec (v 0) _).mp rfl with ⟨le,_⟩ | ⟨e,_⟩
    · exact le.le
    · simpa using e.le.trans (Arithmetic.zero_le K)
  · rintro j ⟨a,ha,ea⟩
    rcases (spec j _).mp rfl with ⟨lt,e,_⟩ | ⟨_,none⟩
    · exact ⟨lt,e⟩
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
  simp only [activeBit,hj,true_and,tally]

lemma inactive_total {T : V → V → Prop} {j : V} (hj : ¬ L j) :
    total m (fun i => activeBit L T i j) = 0 := by
  simp only [activeBit,hj,false_and,truthBit,ite_false]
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
    by_cases h : L j <;> by_cases e : T i j <;> simp [activeBit,truthBit,h,e]
  · have eq {A B : V → V → Prop} (e : ∀ j, A i j ↔ B i j) :
        total n (activeBit L A i) = total n (activeBit L B i) := by
      exact congrArg (total n) (funext fun j => by simp only [activeBit,e])
    rcases mode i hi with a | ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl (eq a)
    · exact .inr (.inl ⟨eq a,eq b⟩)
    · exact .inr (.inr ⟨eq a,eq b⟩)

end ActiveColumns

section ActiveInner

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n h p D N a b u v x y S : V} {U W A B : V → V → V} {L : V → Prop}

variable {T : V → V → Prop} {j k : V}

lemma zero_inner (off : ¬ L j ∨ ¬ L k) : innerSum m (activeBit L T) j k = 0 := by
  apply Sums.total_eq
  apply (sum_zero m).congr
  intro i _
  rcases off with e | e <;> simp [activeBit,truthBit,e]

theorem active_inner (l : Brief m) (dL : Relativized.level.DefinablePred L) (dt : Relativized.level.DefinableRel T)
    (hj : L j) (hk : L k) :
    innerSum m (activeBit L T) j k + innerSum m (activeBit L (fun i j => ¬ T i j)) j k =
    tally m (fun i => T i j ↔ T i k) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dn : Relativized.level.DefinableRel (fun i j => ¬ T i j) := by definability
  have line {U : V → V → V} (du : Graph₂ U) :
      Sums m (fun i => U i j*U i k) (innerSum m U j k) := by
    have := du.1
    have := du.2
    exact l.tot (f := fun i => U i j*U i k) (by definability)
  symm
  apply Sums.total_eq
  apply ((line (active_def dL dt)).add (line (active_def dL dn))).congr
  intro i _
  by_cases a : T i j <;> by_cases b : T i k <;> simp [truthBit,activeBit,hj,hk,a,b]

theorem active_cap (l : Brief m) (r : Brief n) (active : CountOf n L N)
    (dL : Relativized.level.DefinablePred L) (dt : Relativized.level.DefinableRel T)
    (estimate : L j → ∃ E : V → Prop, ∃ z ≤ h, CountOf n E z ∧
      ∀ k < n, L k → 2*tally m (fun i => T i j ↔ T i k) ≤ (m+p*h)+m*truthBit (E k)) :
    2*(total n (innerSum m (activeBit L T) j) +
      total n (innerSum m (activeBit L (fun i j => ¬ T i j)) j)) ≤
      (N*(m+p*h)+m*h)*truthBit (L j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dn : Relativized.level.DefinableRel (fun i j => ¬ T i j) := by definability
  have line {U : V → V → V} (du : Graph₂ U) :
      Sums n (innerSum m U j) (total n (innerSum m U j)) :=
    r.tot (matrix_row (l.gram_def du du) j)
  have st := ((line (active_def dL dt)).add (line (active_def dL dn))).scale 2
  by_cases hj : L j
  · obtain ⟨E,z,hz,cnt,hit⟩ := estimate hj
    rw [show (truthBit (L j) : V) = 1 by simp [truthBit,hj],mul_one,mul_comm N]
    apply le_trans _ (add_le_add_right (Arithmetic.mul_le_mul_left hz) _)
    apply st.mono ((Sums.scale active _).add (Sums.scale cnt _))
    intro k hk
    by_cases act : L k
    · rw [active_inner l dL dt hj act,show (truthBit (L k) : V) = 1 by simp [truthBit,act],mul_one]
      exact hit k hk act
    · rw [zero_inner (.inr act),zero_inner (.inr act),add_zero,mul_zero]
      exact Arithmetic.zero_le _
  · apply le_trans _ (Arithmetic.zero_le _)
    apply st.mono (sum_zero n)
    intro k _
    rw [zero_inner (.inl hj),zero_inner (.inl hj),add_zero,mul_zero]

end ActiveInner

section TestSign

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

def Minus (w K n a i : V) : Prop :=
  ∃ u < p, F.Evaluates w K n a (testPoint p i) u ∧ F.charBit u (i%p) = 1

instance minus_defined (w K n : V) : Relativized.level.DefinableRel (F.Minus w K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold Minus testPoint
  definability

lemma minus_iff (hp : Exponential w p) (hK : Exponential (w*n) K)
    {i u : V} (hi : i < testSize p) (hu : u < p) (ev : F.Evaluates w K n a (testPoint p i) u) :
    F.Minus w K n a i ↔ F.charBit u (i%p) = 1 := by
  constructor
  · rintro ⟨v,hv,e,h⟩
    rwa [(F.evaluate_unique hp hK le_rfl (test_point_lt F.closed.size hi) a).unique
      ⟨hv,e⟩ ⟨hu,ev⟩] at h
  · exact fun h => ⟨u,hu,ev,h⟩

lemma char_binary (u v : V) : F.charBit u v = 0 ∨ F.charBit u v = 1 := by
  unfold charBit
  rw [digit_eq (by simp : Exponential (0 : V) 1),div_one]
  apply le_one_iff_eq_zero_or_one.mp
  apply lt_succ_iff_le.mp
  rw [one_add_one_eq_two]
  exact mod_lt _ zero_lt_two

theorem same_sign (hp : Exponential w p) (hK : Exponential (w*n) K)
    {i : V} (hi : i < testSize p) (a b : V) :
    (F.Minus w K n a i ↔ F.Minus w K n b i) ↔
      F.SameChar w K n a b (testPoint p i) (i%p) := by
  have lt := test_point_lt F.closed.size hi
  obtain ⟨u,⟨hu,eu⟩,uu⟩ := F.evaluate_unique hp hK le_rfl lt a
  obtain ⟨v,⟨hv,ev⟩,uv⟩ := F.evaluate_unique hp hK le_rfl lt b
  rw [F.minus_iff hp hK hi hu eu,F.minus_iff hp hK hi hv ev]
  constructor
  · intro e
    refine ⟨u,hu,v,hv,eu,ev,?_⟩
    rcases F.char_binary u (i%p) with z | z <;> rcases F.char_binary v (i%p) with t | t <;>
      simp [z,t] at e ⊢
  · rintro ⟨x,hx,y,hy,ex,ey,e⟩
    rw [uu _ ⟨hx,ex⟩,uv _ ⟨hy,ey⟩] at e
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
    2*tally (testSize p) (fun i =>
      F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i) ≤
        testSize p+p*curveDegree s := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have l := brief_of_bound S.field_short
  have r := S.tail_brief
  have d : Relativized.level.DefinablePred (fun i =>
      F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i) := by definability
  have de : Relativized.level.DefinableRel (fun t v =>
      F.SameChar w K (curveDegree s+1) a b (1+t) v) := by definability
  have db := bit_matrix (fun t v => F.SameChar w K (curveDegree s+1) a b (1+t) v)
  obtain ⟨u,su,lim⟩ := S.correlation F ha hb ne
  have eq := (r.spatial_sum l db).unique su
  unfold tally testSize
  rw [l.unpack r (bit_defined (fun i =>
    F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i)) db
      (fun v hv t ht => ?_),eq,mul_comm p (p-1)]
  · exact lim
  · have hi : v+p*t < testSize p := pack_lt hv ht
    rw [F.same_sign S.alphabet S.power hi, testPoint,high_pack hv,low_pack hv,add_comm t]

theorem repeated_correlation (ha : a < K) (hb : b < K) (E : Prop) (rep : a=b → E) :
    2*tally (testSize p) (fun i =>
      F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i) ≤
        testSize p+p*curveDegree s + testSize p*truthBit E := by
  by_cases ne : a=b
  · have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
    have d : Relativized.level.DefinablePred (fun i =>
      F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i) := by definability
    have cap := count_bit_bound (S.test_brief.choose_count (fun i =>
      F.Minus w K (curveDegree s+1) a i ↔ F.Minus w K (curveDegree s+1) b i))
    rw [two_mul,show (truthBit E : V) = 1 by simp [truthBit,rep ne],mul_one]
    exact add_le_add (cap.trans le_self_add) cap
  · exact (S.packed_correlation F ha hb ne).trans le_self_add

end DecoderScale

end TestCorrelation

section ScoreAlignment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

lemma event_iff (hp : Exponential w p) (hP : Exponential (w*m) P) (hK : Exponential (w*n) K)
    {i x : V} (hi : i < testSize p) (hx : x < P)
    (cx : F.OnCurve w m y (testPoint p i) (q%P) (q/P) x)
    (G H : V → Prop) (a : V) :
    F.Event G H w m P K n y q a i ↔
      (¬ F.Minus w K n a i ∧ G (x+P*(i%p))) ∨ (F.Minus w K n a i ∧ H (x+P*(i%p))) := by
  have ht := test_point_lt F.closed.size hi
  obtain ⟨u,⟨hu,eu⟩,uu⟩ := F.evaluate_unique hp hK le_rfl ht a
  rw [F.minus_iff hp hK hi hu eu]
  constructor
  · rintro ⟨z,hz,v,hv,cz,ev,e⟩
    rwa [(F.curve_value hp hP ht y (q%P) (q/P)).unique ⟨hz,cz⟩ ⟨hx,cx⟩,uu _ ⟨hv,ev⟩] at e
  · exact fun h => ⟨x,hx,u,hu,cx,eu,h⟩

theorem score_alignment (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hK : Exponential (w*n) K) (r : Brief (p-1)) {L : V → Prop} {N : V}
    (dL : Relativized.level.DefinablePred L) (active : CountOf (p-1) L N)
    (Q : V → V) (dq : Graph₁ Q) (G H : V → Prop) (y q : V) :
    Aligned (testSize p) (p-1) N
      (activeBit L (fun i j => F.Minus w K n (Q j) i))
      (activeBit L (fun i j => ¬ F.Minus w K n (Q j) i))
      (activeBit L (fun i j => F.Event G H w m P K n y q (Q j) i))
      (activeBit L (fun i j => F.Event H G w m P K n y q (Q j) i)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  apply active_aligned active _ r dL (by definability)
  intro i hi
  obtain ⟨x,⟨hx,cx⟩,_⟩ := F.curve_value hp hP (test_point_lt F.closed.size hi) y (q%P) (q/P)
  by_cases g : G (x+P*(i%p)) <;> by_cases h : H (x+P*(i%p)) <;>
    simp [F.event_iff hp hP hK hi hx cx,g,h]

end WordField

end ScoreAlignment

section ActiveScore

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem active_pass (G H : V → Prop) (Q : V → V) (L : V → Prop)
    (pass : L j → F.Score G H w m P K n D y q (Q j)) :
    D*total (testSize p) (fun i =>
      activeBit L (fun i k => F.Event H G w m P K n y q (Q k) i) i j) +
      testSize p*truthBit (L j) ≤
    D*total (testSize p) (fun i =>
      activeBit L (fun i k => F.Event G H w m P K n y q (Q k) i) i j) := by
  by_cases e : L j
  · obtain ⟨a,b,ha,hb,le⟩ := pass e
    rw [active_total e, active_total e,show (truthBit (L j) : V) = 1 by simp [truthBit,e],_root_.mul_one]
    unfold tally
    rwa [Sums.total_eq ha,Sums.total_eq hb]
  · rw [inactive_total e,inactive_total e]
    simp [truthBit,e]

end WordField

theorem DecoderScale.competitors (S : DecoderScale X C d s w p K) (F : WordField p)
    (G H : V → Prop) [Relativized.level.DefinablePred G] [Relativized.level.DefinablePred H] (y q a : V) :
    let L := fun t => F.Competitor G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q a (1+t)
    Relativized.level.DefinablePred L ∧ ∃ Q : V → V, Graph₁ Q ∧
      ∀ j, L j → Q j < K ∧ Q j ≠ a ∧
        F.Score G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q (Q j) ∧
        F.Common w K (curveDegree s+1) a (Q j) (1+j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have ds := S.score_defined F G H y
  let R := fun j e => e ≠ a ∧
    F.Score G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q e ∧
    F.Common w K (curveDegree s+1) a e (1+j)
  have dr : Relativized.level.DefinableRel R := by unfold R; definability
  have exist_def {T : V → V → Prop} (dT : Relativized.level.DefinableRel T) :
      Relativized.level.DefinablePred (fun j => ∃ a < K, T j a) := by definability
  exact ⟨exist_def dr,choose_first_hit dr K⟩

end ActiveScore

section Repetitions

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K X s a b y q j : V} {d C : ℕ}

namespace DecoderScale

variable (S : DecoderScale X C d s w p K) (F : WordField p)
include S

theorem column_cap {Q : V → V} (dq : Graph₁ Q) (ha : a < K)
    {L : V → Prop} {N : V} (dL : Relativized.level.DefinablePred L) (active : CountOf (p-1) L N)
    (pick : ∀ j, L j → Q j < K ∧ Q j ≠ a ∧ F.Common w K (curveDegree s+1) a (Q j) (1+j))
    (j : V) :
    2*(total (p-1) (innerSum (testSize p)
      (activeBit L (fun i j => F.Minus w K (curveDegree s+1) (Q j) i)) j) +
      total (p-1) (innerSum (testSize p)
      (activeBit L (fun i j => ¬ F.Minus w K (curveDegree s+1) (Q j) i)) j)) ≤
      (N*(testSize p+p*curveDegree s)+testSize p*curveDegree s)*truthBit (L j) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  apply active_cap S.test_brief S.tail_brief active dL (by definability)
  intro hj
  obtain ⟨hb,ne,_⟩ := pick j hj
  obtain ⟨r,hr,cnt⟩ := S.agreement F ha hb ne.symm
  have dE : Relativized.level.DefinablePred (fun t => F.Common w K (curveDegree s+1) a (Q j) t) := by definability
  obtain ⟨z,hz,ct⟩ := count_tail (P := fun t => F.Common w K (curveDegree s+1) a (Q j) t)
    S.room S.field_short F.closed.size.le cnt
  refine ⟨_,z,hz.trans hr,ct,?_⟩
  intro k _ hk
  apply S.repeated_correlation F hb (pick k hk).1
  intro eq
  rw [eq]
  exact (pick k hk).2.2

lemma list_room : 2*curveDegree s*(4*(log X)^d)^2 ≤ p-1 := by
  have a := le_add_self.trans (show
    8*(4*(log X)^d)^2+2*curveDegree s*(4*(log X)^d)^2 ≤ p-1 from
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
  let L := fun j => F.Competitor G H w 32 (p^32) K (curveDegree s+1) (4*(log X)^d) y q a (1+j)
  obtain ⟨dl,Q,dq,pick⟩ := S.competitors F G H y q a
  have dL : Relativized.level.DefinablePred L := dl
  have cnt : CountOf (p-1) L (tally (p-1) L) := S.tail_brief.choose_count L
  have := dq.1
  have := dq.2
  have du : Relativized.level.DefinableRel (fun i j => F.Minus w K (curveDegree s+1) (Q j) i) := by definability
  have dv : Relativized.level.DefinableRel (fun i j => ¬ F.Minus w K (curveDegree s+1) (Q j) i) := by definability
  have da : Relativized.level.DefinableRel (fun i j =>
      F.Event G H w 32 (p^32) K (curveDegree s+1) y q (Q j) i) := by definability
  have db : Relativized.level.DefinableRel (fun i j =>
      F.Event H G w 32 (p^32) K (curveDegree s+1) y q (Q j) i) := by definability
  apply list_cancel F.pow.pos (tail_positive F.closed.size) S.list_room
  exact S.test_brief.list_inequality S.tail_brief (active_def dL du) (active_def dL dv)
    (active_def dL da) (active_def dL db) cnt
    (F.score_alignment S.alphabet S.point_power S.power S.tail_brief dL cnt Q dq G H y q)
    (fun j _ => F.active_pass G H Q L (fun hj => (pick j hj).2.2.1))
    (fun j _ => S.column_cap F dq ha dL cnt
      (fun k hk => ⟨(pick k hk).1,(pick k hk).2.1,(pick k hk).2.2.2⟩) j)

end DecoderScale

end ListBound

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
