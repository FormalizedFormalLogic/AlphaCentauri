import BoundedPrimes.Relativized.Walk

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section ProductSquare

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

lemma root_pospart (x y : V) : x ≤ y+(x-y) := by
  rcases le_total x y with h | h
  · exact h.trans le_self_add
  · rw [add_comm,sub_add_self_of_le h]

theorem square_mean_le (p₁ : MeanTree n N F (fun y => w*f y) P)
    (p₂ : MeanTree n N F (fun y => w*g y) Q) :
    MeanLE n N w (fee n F (P n 0-Q n 0)) f g :=
  ⟨_,_,_,_,_,_,p₁,p₂,fun _ _ => (add_comm _ _).le,root_pospart _ _,rfl⟩

theorem linear_mean_le (tree : MeanTree n N E f P) (w : V) :
    MeanLE n N w (fee n (w*E) 0) f (fun _ => P n 0) :=
  ⟨_,0,_,_,_,_,tree.scale w,(constant_tree n N (w*P n 0)).increase (Arithmetic.zero_le (w*E)),
    fun _ _ => (add_comm _ _).le,by simp,rfl⟩

lemma product_square (x y u v : V) :
    8*x*y + (negNorm (2*x) (2*u) + negNorm (2*y) (2*v) + 8*v*u + 8*u*v) ≤
    8*u*v + (posNorm (2*x) (2*u) + posNorm (2*y) (2*v) + 8*v*x + 8*u*y) := by
  apply square_transfer (2*x+2*v) (2*y+2*u)
  unfold posNorm negNorm
  grind only

noncomputable def pairFee (n w E F B u v : V) :=
  fee n F u + fee n F v + 8*B*fee n (w*E) 0 + 8*B*fee n (w*E) 0

theorem product_mean_le (t : MeanTree n N E f P) (s : MeanTree n N E g Q)
    (hp : P n 0 ≤ B) (hq : Q n 0 ≤ B)
    (p₁ : MeanLE n N w (fee n F u)
      (fun y => posNorm (2*f y) (2*P n 0)) (fun y => negNorm (2*f y) (2*P n 0)))
    (p₂ : MeanLE n N w (fee n F v)
      (fun y => posNorm (2*g y) (2*Q n 0)) (fun y => negNorm (2*g y) (2*Q n 0))) :
    MeanLE n N w (pairFee n w E F B u v)
      (fun y => 8*f y*g y) (fun _ => 8*P n 0*Q n 0) := by
  have x := ((linear_mean_le t w).scale (8*Q n 0)).inflate
    (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hq) :
      8*Q n 0*fee n (w*E) 0 ≤ 8*B*fee n (w*E) 0)
  have y := ((linear_mean_le s w).scale (8*P n 0)).inflate
    (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left hp) :
      8*P n 0*fee n (w*E) 0 ≤ 8*B*fee n (w*E) 0)
  apply (((p₁.add p₂).add x).add y).weaken
  exact fun _ _ => product_square _ _ _ _

end ProductSquare

section ProductBudget

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

lemma mean_product_shift (hx : x ≤ u+δ) (hy : y ≤ v+δ) (hu : u ≤ B) (hb : y ≤ B) :
    8*x*y ≤ 8*u*v + 16*B*δ := by
  have t := times_le (le_refl δ) hb
  have s := times_le hu (le_refl δ)
  calc
    _ = 8*(x*y) := by grind only
    _ ≤ 8*((u+δ)*y) := Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hx)
    _ = 8*(u*y+δ*y) := by grind only
    _ ≤ 8*(u*(v+δ)+δ*B) :=
      Arithmetic.mul_le_mul_left (add_le_add (Arithmetic.mul_le_mul_left hy) t)
    _ = 8*(u*v+u*δ+δ*B) := by grind only
    _ ≤ 8*(u*v+B*δ+δ*B) :=
      Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add_right s _) _)
    _ = _ := by grind only

lemma precision_room (one : 1 ≤ n) (K : V) :
    n*K ≤ n*(n+3)*K ∧ n*(n+3)*K ≤ walkPrecision n K := by
  have e : n+3 ≤ 4*n := by
    have x : 3*1 ≤ 3*n := Arithmetic.mul_le_mul_left one
    exact (show n+3 = n+3*1 by grind only).le.trans
      ((add_le_add_right x n).trans_eq (by grind only))
  have p : n^2 ≤ n^4 := by
    have h : 1 ≤ n^2 := by rw [sq]; exact one.trans (le_mul_of_one_le_right (Arithmetic.zero_le _) one)
    rw [pow_four_eq_sq_sq,sq (n^2)]
    exact le_mul_of_one_le_right (Arithmetic.zero_le _) h
  have t : n*(n+3) ≤ 49680*n^4 := by
    calc
      _ ≤ n*(4*n) := Arithmetic.mul_le_mul_left e
      _ = 4*n^2 := by grind only
      _ ≤ _ := times_le (le_self_add.trans_eq (show (4 : V)+49676 = 49680 by grind)) p
  exact ⟨Arithmetic.mul_le_mul_right
    (le_mul_of_one_le_right (Arithmetic.zero_le _) (one.trans le_self_add)),
    Arithmetic.mul_le_mul_right t⟩

noncomputable def productLoss (n j B E D W u v : V) :=
  pairFee n (W*D) E (8*B^2*D) B u v + W*D*(16*B*(j*(n*(n+3)*E)))

theorem product_rate (one : 1 ≤ n)
    (hu : K*u ≤ 9*B^2*(W*D)) (hv : K*v ≤ 9*B^2*(W*D))
    (p : walkPrecision n K * E ≤ B) (q : walkPrecision n K ≤ W) (j : V) :
    K*productLoss n j B E D W u v ≤ (82+16*j)*B^2*(W*D) := by
  obtain ⟨a,t⟩ := precision_room one K
  have f : n*K*E ≤ B := (Arithmetic.mul_le_mul_right (a.trans t)).trans p
  have g : n*(n+3)*K*E ≤ B := (Arithmetic.mul_le_mul_right t).trans p
  have m : 32*B^2*D*(n*K) ≤ 32*B^2*D*W :=
    Arithmetic.mul_le_mul_left (a.trans (t.trans q))
  have r : 32*B*(W*D)*(n*K*E) ≤ 32*B*(W*D)*B := Arithmetic.mul_le_mul_left f
  have z : 16*B*(W*D)*j*(n*(n+3)*K*E) ≤ 16*B*(W*D)*j*B := Arithmetic.mul_le_mul_left g
  apply le_of_balance (add_le_add (add_le_add (add_le_add (add_le_add hu hv) m) r) z)
  unfold productLoss pairFee fee
  grind only

end ProductBudget

section WalkPair

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

theorem WalkRows.pair (p : WalkRows L n N b d e D W P H A₁ A₂)
    (q : WalkRows L n N b d e D W Q G B₁ B₂) (hn : Exponential n N)
    (j : V) (hj : j ≤ L)
    (hp : ¬ Apart (j*(n*(n+3)*(b*d))) (H 0 n 0) (H j n 0))
    (hq : ¬ Apart (j*(n*(n+3)*(b*d))) (G 0 n 0) (G j n 0)) :
    MeanLE n N (W*D) (productLoss n j (e*d*b) (b*d) D W (varRoot n A₁ A₂ j) (varRoot n B₁ B₂ j))
      (fun y => 8*(e*d*P j y)*(e*d*Q j y)) (fun _ => 8*H 0 n 0*G 0 n 0) := by
  have t := lt_succ_iff_le.mpr hj
  obtain ⟨a,_,c⟩ := p.means.2 j t
  obtain ⟨z,_,w⟩ := q.means.2 j t
  have ep := square_mean_le (p.plus.2 j t).1 (p.minus.2 j t).1
  have eq := square_mean_le (q.plus.2 j t).1 (q.minus.2 j t).1
  have m := product_mean_le a z (c _ le_rfl _ hn.range_pos) (w _ le_rfl _ hn.range_pos) ep eq
  have drift := mean_product_shift
    (le_of_not_gt fun bad => hp (.inr bad)) (le_of_not_gt fun bad => hq (.inr bad))
    ((p.means.2 _ (lt_succ_iff_le.mpr (Arithmetic.zero_le L))).2.2 _ le_rfl _ hn.range_pos)
    (w _ le_rfl _ hn.range_pos)
  apply m.allowance
  intro y _
  exact le_of_balance drift (by ac_rfl)

def WalkTest (N L b : V) (T U P : V → V → V) : Prop :=
  Graph₂ P ∧ (∀ i < L+1, ∀ y < N, P i y ≤ b) ∧
  ∀ i < L, LazyStep N T U (P i) (P (i+1))

theorem mixed_product (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (power : Exponential J K) (hk : Brief K) (small : Brief b) :
    let L := 256*J
    ∃ (T : V → V → V) (d e D W : V), ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < D ∧ 0 < W ∧ Brief d ∧ Brief e ∧ Brief D ∧ Brief W ∧
      walkPrecision (2*l) K ≤ e ∧ walkPrecision (2*l) K ≤ W ∧
      ∀ P Q, WalkTest N L b T (flipAt hn) P → WalkTest N L b T (flipAt hn) Q →
      ∃ r s E,
        MeanTree (2*l) N (b*d) (fun y => e*d*P 0 y) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*Q 0 y) s ∧
        K*E ≤ (82+16*L)*(e*d*b)^2*(W*D) ∧
        MeanLE (2*l) N (W*D) E
          (fun y => 8*(e*d*P L y)*(e*d*Q L y)) (fun _ => 8*r (2*l) 0*s (2*l) 0) := by
  obtain ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,lD,lW,ae,aw,go⟩ :=
    walk_counting hn hl power hk small le_rfl
  refine ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,lD,lW,ae,aw,?_⟩
  intro P Q p q
  obtain ⟨H,A₁,A₂,r,_,a,x⟩ := go P p.1 p.2.1 p.2.2
  obtain ⟨G,B₁,B₂,s,_,c,y⟩ := go Q q.1 q.2.1 q.2.2
  have be : walkPrecision (2*l) K * (b*d) ≤ e*d*b :=
    (Arithmetic.mul_le_mul_right ae :
      walkPrecision (2*l) K * (b*d) ≤ e*(b*d)).trans_eq (by ac_rfl)
  have rate := product_rate (one_lt_two.le.trans (motion_size hl).1) x y be aw (256*J)
  have t := lt_succ_iff_le.mpr (Arithmetic.zero_le (256*J))
  exact ⟨H 0,G 0,_,(r.means.2 _ t).1,(s.means.2 _ t).1,rate,
    r.pair s hn _ le_rfl (a _ le_rfl) (c _ le_rfl)⟩

end WalkPair

section UniformPair

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

structure UniformPair (b m : V) (α β : V → V) : Prop where
  left : Graph₁ α
  right : Graph₁ β
  expose : ∃ Z : V → V → Prop, Relativized.level.DefinableRel Z ∧
    (∀ i < b*b*m, ∃! j, j < b*b*m ∧ Z i j) ∧
    (∀ j < b*b*m, ∃! i, i < b*b*m ∧ Z i j) ∧
    ∀ i < b*b*m, ∀ j < b*b*m, Z i j →
      α i = (j%(b*b))%b ∧ β i = (j%(b*b))/b

lemma Brief.repeat_low (l : Brief b) (t : Brief m) (df : Graph₁ f) :
    total (b*m) (fun z => f (z%b)) = m*total b f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  rw [l.unpack t (f := fun z => f (z%b)) (q := fun _ i => f i)
    (by definability) (by definability) (fun i hi j _ => congrArg f (low_pack hi j))]
  exact (sum_constant _ _).total_eq

theorem UniformPair.product (u : UniformPair b m α β) (lb : Brief b) (lm : Brief m)
    (df : Graph₁ f) (dg : Graph₁ g) :
    total (b*b*m) (fun i => f (α i)*g (β i)) = m*(total b f*total b g) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨Z,dZ,rows,cols,eq⟩ := u.expose
  have := u.left.1
  have := u.left.2
  have := u.right.1
  have := u.right.2
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  have dd : Graph₁ (fun i => f (α i)*g (β i)) := by definability
  have l := (lb.mul lb).mul lm
  rw [← lb.product lb df dg,← (lb.mul lb).repeat_low lm (packed_product_column df dg b)]
  apply l.reindex l dZ dd rows cols
  intro i hi j hj e
  rw [(eq i hi j hj e).1,(eq i hi j hj e).2]

theorem UniformPair.hits (u : UniformPair b m α β) (lb : Brief b) (lm : Brief m)
    (d₁ : Relativized.level.DefinableRel C₁) (d₂ : Relativized.level.DefinableRel C₂) (y : V) :
    tally (b*b*m) (fun i => C₁ (α i) y ∧ C₂ (β i) y) =
      m*(tally b (fun i => C₁ i y)*tally b (fun i => C₂ i y)) := by
  have e := u.product lb lm (matrix_row (matrix_flip (bit_matrix C₁)) y)
    (matrix_row (matrix_flip (bit_matrix C₂)) y)
  refine Eq.trans ?_ e
  apply congrArg (total (b*b*m))
  funext i
  by_cases a : C₁ (α i) y <;> by_cases c : C₂ (β i) y <;> simp [truthBit,a,c]

theorem UniformPair.event (u : UniformPair b m α β)
    (d₁ : Relativized.level.DefinableRel C₁) (d₂ : Relativized.level.DefinableRel C₂) :
    Relativized.level.DefinableRel (fun i y => C₁ (α i) y ∧ C₂ (β i) y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := u.left.1
  have := u.left.2
  have := u.right.1
  have := u.right.2
  definability

end UniformPair

section LabelMean

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

theorem FamilyTree.aggregate (l : Brief R) (dZ : Relativized.level.DefinableRel Z)
    (trees : FamilyTree Z n N R σ ρ G) :
    MeanTree n N (R*σ) (fun y => ρ*σ*tally R (fun i => Z i y))
      (fun j y => ρ*total R (fun i => G i j y)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := trees.1.1
  have := trees.1.2
  have du : Graph₃ (fun t j y => ρ*G t j y) := by definability
  have e := l.mean_sum (v := fun t y => ρ*σ*truthBit (Z t y)) du (e := fun _ => σ)
    (by definability) (fun t ht => (trees.2 t ht).1.mean_tree)
  rw [(sum_constant R σ).total_eq] at e
  have h : (fun j y => total R (fun t => ρ*G t j y)) =
      (fun j y => ρ*total R (fun t => G t j y)) := by
    funext j y
    exact l.times (family_column trees.1 j y) ρ
  have f : (fun y => total R (fun t => ρ*σ*truthBit (Z t y))) =
      (fun y => ρ*σ*tally R (fun i => Z i y)) := by
    funext y
    exact l.times (matrix_row (matrix_flip (bit_matrix Z)) y) _
  exact h ▸ f ▸ e

lemma MeanLE.rescale (p : MeanLE n N w E f g) (c : V) :
    MeanLE n N (c*w) (c*E) f g := by
  obtain ⟨_,u,_,_,_,_,t,s,l,h,rfl⟩ := p
  refine ⟨_,c*u,_,_,_,_,t.scale c,s.scale c,?_,?_,?_⟩
  · intro y hy
    rw [mul_assoc c w,mul_assoc c w,← mul_add,← mul_add]
    exact Arithmetic.mul_le_mul_left (l y hy)
  · rw [← mul_add]
    exact Arithmetic.mul_le_mul_left h
  · grind only

theorem label_tree (lb : Brief b) (lm : Brief m) (pair : UniformPair b m α β)
    (d₁ : Relativized.level.DefinableRel C₁) (d₂ : Relativized.level.DefinableRel C₂)
    (trees : FamilyTree (fun i y => C₁ (α i) y ∧ C₂ (β i) y) n N (b*b*m) σ ρ G)
    (pf : ∀ y < N, f y = tally b (fun i => C₁ i y))
    (pg : ∀ y < N, g y = tally b (fun i => C₂ i y)) (w M : V) :
    MeanTree n N (8*w*M^2*(b*b*m*σ))
      (fun y => ρ*σ*m*w*(8*(M*f y)*(M*g y)))
      (fun j y => 8*w*M^2*(ρ*total (b*b*m) (fun i => G i j y))) := by
  have e := (FamilyTree.aggregate ((lb.mul lb).mul lm) (pair.event d₁ d₂) trees).scale (8*w*M^2)
  refine ⟨e.graph,?_,e.upper,e.lower⟩
  intro y hy
  rw [e.leaf y hy,pair.hits lb lm d₁ d₂ y,pf y hy,pg y hy]
  grind only

end LabelMean

section LabelBudget

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

lemma label_budget (pw : 0 < w) (pr : 0 < ρ) (hr : n*K ≤ ρ)
    (rate : K*E ≤ (82+16*L)*(M*b)^2*w)
    (raw : 8*w*M^2*(ρ*z) ≤ ρ*σ*m*w*(8*x*y) +
      (ρ*σ*m*E+n*(8*w*M^2*(b*b*m*σ)+0))) :
    K*(M*b)^2*z ≤ σ*(b*b*m)*(K*x*y+(12+2*L)*(M*b)^2) := by
  have pos : 0 < (8 : V) := pos_iff_one_le.mpr
    (le_self_add.trans_eq (show (1 : V)+7 = 8 by grind))
  have a : K*b^2*(8*w*M^2*(ρ*z)) ≤
      K*b^2*(ρ*σ*m*w*(8*x*y)+(ρ*σ*m*E+n*(8*w*M^2*(b*b*m*σ)+0))) :=
    Arithmetic.mul_le_mul_left raw
  have d : ρ*σ*(b*b*m)*(K*E) ≤ ρ*σ*(b*b*m)*((82+16*L)*(M*b)^2*w) :=
    Arithmetic.mul_le_mul_left rate
  have t : 8*w*(M*b)^2*(b*b*m)*σ*(n*K) ≤ 8*w*(M*b)^2*(b*b*m)*σ*ρ :=
    Arithmetic.mul_le_mul_left hr
  have e := Arithmetic.zero_le (6*w*ρ*σ*(b*b*m)*(M*b)^2)
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos pos pw) pr)).mp
  apply le_of_balance (add_le_add (add_le_add (add_le_add a d) t) e)
  grind only

theorem label_mixing (hn : Exponential n N) (lb : Brief b) (lm : Brief m)
    (pair : UniformPair b m α β) (d₁ : Relativized.level.DefinableRel C₁) (d₂ : Relativized.level.DefinableRel C₂)
    (trees : FamilyTree (fun i y => C₁ (α i) y ∧ C₂ (β i) y) n N (b*b*m) σ ρ G)
    (pf : ∀ y < N, f y = tally b (fun i => C₁ i y))
    (pg : ∀ y < N, g y = tally b (fun i => C₂ i y))
    (pw : 0 < w) (pr : 0 < ρ) (hr : n*K ≤ ρ)
    (rate : K*E ≤ (82+16*L)*(M*b)^2*w)
    (mix : MeanLE n N w E (fun y => 8*(M*f y)*(M*g y)) (fun _ => 8*x*z)) :
    K*(M*b)^2*total (b*b*m) (fun i => G i n 0) ≤
      σ*(b*b*m)*(K*x*z+(12+2*L)*(M*b)^2) := by
  have tree := label_tree lb lm pair d₁ d₂ trees pf pg w M
  exact label_budget pw pr hr rate
    ((mix.rescale (ρ*σ*m)).bound hn tree (constant_tree _ _ _))

end LabelBudget

section IntersectionMixing

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

variable {C : V → Prop}

theorem intersection_mixing (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (power : Exponential J K) (hk : Brief K) (lb : Brief b) (lm : Brief m) :
    let L := 256*J
    ∃ (T : V → V → V) (d e σ ρ : V), ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < σ ∧ 0 < ρ ∧ Brief d ∧ Brief e ∧ Brief σ ∧ Brief ρ ∧
      walkPrecision (2*l) K ≤ e ∧ 2*l*K ≤ ρ ∧
      ∀ α β P Q (A C : V → Prop) (C₁ C₂ : V → V → Prop),
      UniformPair b m α β → WalkTest N L b T (flipAt hn) P → WalkTest N L b T (flipAt hn) Q →
      (∀ y < N, P 0 y = b*truthBit (A y)) → (∀ y < N, Q 0 y = b*truthBit (C y)) →
      Relativized.level.DefinableRel C₁ → Relativized.level.DefinableRel C₂ →
      (∀ y < N, P L y = tally b (fun i => C₁ i y)) →
      (∀ y < N, Q L y = tally b (fun i => C₂ i y)) →
      ∃ r s G,
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (A y)) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (C y)) s ∧
        FamilyTree (fun i y => C₁ (α i) y ∧ C₂ (β i) y) (2*l) N (b*b*m) σ ρ G ∧
        K*(e*d*b)^2*total (b*b*m) (fun i => G i (2*l) 0) ≤
          σ*(b*b*m)*(K*r (2*l) 0*s (2*l) 0+(12+2*L)*(e*d*b)^2) := by
  obtain ⟨T,d,e,D,W,sh,hd,he,hD,hW,ld,le,_,_,ae,_,go⟩ :=
    mixed_product hn hl power hk lb
  have t := (tree_height_short hn).mono (le_self_add : 2*l ≤ 2*l+1)
  obtain ⟨σ,ρ,hσ,hρ,lσ,lρ,hr,mk⟩ := arbitrary_supply hn (t.mul hk) (b*b*m)
  refine ⟨T,d,e,σ,ρ,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,?_⟩
  intro α β P Q A C C₁ C₂ pair p q a c d₁ d₂ pf pg
  obtain ⟨r,s,E,u,v,rate,mix⟩ := go P Q p q
  obtain ⟨G,trees⟩ := mk _ (pair.event d₁ d₂)
  refine ⟨r,s,G,⟨u.graph,?_,u.upper,u.lower⟩,⟨v.graph,?_,v.upper,v.lower⟩,trees,?_⟩
  · intro y hy
    rw [u.leaf y hy,a y hy,mul_assoc (e*d)]
  · intro y hy
    rw [v.leaf y hy,c y hy,mul_assoc (e*d)]
  · exact label_mixing hn lb lm pair d₁ d₂ trees pf pg (mul_pos hW hD) hρ hr rate mix

end IntersectionMixing

section CurveLabels

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}

namespace WordField

variable (F : WordField p)

noncomputable def walkWord (c z : V) := F.curve 0 (c+1) (z%p) (z/p)

theorem walk_word_defined : Graph₂ F.walkWord := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold walkWord curve
  definability

theorem walk_word_range (hc : c < p) (hi : i < c) (hz : z < p*p) : F.walkWord i z < p :=
  F.curve_lt F.pow.pos ((succ_le_iff_lt.mpr hi).trans_lt hc) (mod_lt _ F.pow.pos)
    (div_lt_of_lt_mul hz)

theorem word_permutation (hc : c < p) (hi : i < c) (hj : j < c) (ne : i ≠ j) :
    PermutationGraph (p*p) (fun z k => F.walkWord i z = k%p ∧ F.walkWord j z = k/p) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := F.walk_word_defined.1
  have := F.walk_word_defined.2
  refine ⟨by definability,?_,?_⟩
  · intro z hz
    exact pair_outputs (R := fun a => F.walkWord i z = a) (T := fun b => F.walkWord j z = b)
      ⟨_,⟨F.walk_word_range hc hi hz,rfl⟩,fun _ e => e.2.symm⟩
      ⟨_,⟨F.walk_word_range hc hj hz,rfl⟩,fun _ e => e.2.symm⟩
  · intro k hk
    have ti := (succ_le_iff_lt.mpr hi).trans_lt hc
    have tj := (succ_le_iff_lt.mpr hj).trans_lt hc
    obtain ⟨a,ha,b,hb,h,g,r⟩ := F.curve_two_points F.pow.pos ti tj
      (pos_iff_one_le.mpr le_add_self).ne'
      (pos_iff_one_le.mpr le_add_self).ne' (fun e => ne (add_right_cancel e))
      (mod_lt k F.pow.pos) (div_lt_of_lt_mul hk)
    exact pair_unique (R := fun a b => F.curve 0 (i+1) a b = k%p ∧ F.curve 0 (j+1) a b = k/p)
      ⟨a,ha,b,hb,⟨h,g⟩,fun u hu v hv e => r u hu v hv e.1 e.2⟩

theorem uniform_walk_words (hc : c < p) (hi : i < c) (hj : j < c) (ne : i ≠ j) :
    UniformPair p 1 (F.walkWord i) (F.walkWord j) := by
  have g := F.word_permutation hc hi hj ne
  refine ⟨matrix_row F.walk_word_defined i,matrix_row F.walk_word_defined j,?_⟩
  rw [_root_.mul_one]
  refine ⟨_,g.formula,g.forward,g.backward,?_⟩
  intro z _ k hk e
  have h : k%(p*p) = k := by simpa using low_pack hk 0
  rwa [h]

end WordField

end CurveLabels

section ShortFields

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K N n i j a b t x y z u v c : V}

theorem short_field (pw : Pow2 w) (hp : Exponential w p) (short : Brief p) :
    Nonempty (WordField p) := by
  obtain ⟨X,d,_,top⟩ := short
  let Y := X+((2^fieldThreshold d : ℕ) : V)
  have large := (standard_power (V := V) (fieldThreshold d)).log_eq_of_exp.ge.trans
    (log_monotone (show ((2^fieldThreshold d : ℕ) : V) ≤ Y from le_add_self))
  have l : (2 : V)+((2^fieldFloor d : ℕ) : V) ≤ log Y := by
    simpa only [fieldThreshold,Nat.cast_add,Nat.cast_ofNat] using large
  have h : (2 : V) ≤ log Y := le_trans le_self_add l
  obtain ⟨U,hu,low,cap⟩ := ceiling_spec (one_lt_two.trans_le h)
  have size := ((standard_power (fieldFloor d)).monotone_le_iff hu).mpr
    (le_trans le_add_self (l.trans low))
  have floor : (4 : V)+11*(2*11+4)+2*(d : V) ≤ ceilingLog (log Y) := by
    simpa only [fieldFloor,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using size
  have left := le_trans le_self_add floor
  have four := le_trans le_self_add left
  have poly := (polynomial_lt_power hu 11 (by decide) (by
    simpa only [Nat.cast_ofNat] using le_trans le_add_self left)).le.trans cap
  have dl : (d : V) ≤ ceilingLog (log Y) := le_two_mul_left.trans (le_add_self.trans floor)
  have lx : log X ≤ U := (log_monotone (show X ≤ Y from le_self_add)).trans low
  have bound := (hp.monotone_le_iff (power_scale hu d)).mpr
    (top.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) lx d))
  have width : w ≤ ceilingLog (log Y)^2 := by
    rw [sq]
    exact bound.trans (Arithmetic.mul_le_mul_left dl)
  have pos : 0 < Y := zero_lt_two.trans_le (h.trans (log_le_self _))
  obtain ⟨_,_,hb,_⟩ := log_pos pos
  obtain ⟨A,⟨_,hA⟩,_⟩ := power_initial_segment hb (certificate_size four poly pw width)
  exact binary_field pw hp hA

lemma Brief.pow_nat (h : Brief p) (m : ℕ) : Brief (p^m) := by
  induction m with
  | zero => simpa using (standard_brief (V := V) 1)
  | succ m ih => rw [pow_succ]; exact ih.mul h

theorem walk_word_space (pw : Pow2 j) (hp : Exponential j p) (short : Brief p) :
    ∃ b, Exponential (4*(256*j)) b ∧ Brief b ∧ Nonempty (WordField b) := by
  have ex : Exponential (4*(256*j)) (p^1024) := by
    have e : 4*(256*j) = j*((1024 : ℕ) : V) := by rw [Nat.cast_ofNat]; grind only
    rw [e]
    exact power_scale hp 1024
  have h : Exponential (10 : V) 1024 := by
    simpa only [show (2^10 : ℕ) = 1024 by decide,Nat.cast_ofNat] using (standard_power (V := V) 10)
  have j2 := exponential_of_pow2 pw
  have w : Pow2 (4*(256*j)) := by
    rw [show 4*(256*j) = 1024*j by grind only]
    exact (h.add_mul j2).range_pow2
  exact ⟨_,ex,short.pow_nat _,short_field w ex (short.pow_nat _)⟩

end ShortFields

section CurveMixing

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}

variable {w t u v : V} {p q h k : V → V}

variable {l B : V} {P Q T : V → V → V}

variable {R : V}

variable {U : V → V → V} {x m : V}

variable {i L J d e M : V} {H A₁ A₂ : V → V → V → V}

variable {G B₁ B₂ : V → V → V → V} {δ τ : V}

variable {C₁ C₂ Z : V → V → Prop} {α β : V → V} {σ ρ : V}

theorem curve_mixing (hn : Exponential (2*l) N) (hl : 2 ≤ l)
    (pw : Pow2 J) (power : Exponential J K) (hk : Brief K) :
    let L := 256*J
    ∃ (b : V) (F : WordField b) (T : V → V → V) (d e σ ρ : V),
      Exponential (4*L) b ∧ Brief b ∧ ShiftFamily l N T ∧
      0 < d ∧ 0 < e ∧ 0 < σ ∧ 0 < ρ ∧ Brief d ∧ Brief e ∧ Brief σ ∧ Brief ρ ∧
      walkPrecision (2*l) K ≤ e ∧ 2*l*K ≤ ρ ∧
      ∀ c < b, ∀ i < c, ∀ j < c, i ≠ j →
      ∀ P Q (A C : V → Prop) (C₁ C₂ : V → V → Prop),
      WalkTest N L b T (flipAt hn) P → WalkTest N L b T (flipAt hn) Q →
      (∀ y < N, P 0 y = b*truthBit (A y)) → (∀ y < N, Q 0 y = b*truthBit (C y)) →
      Relativized.level.DefinableRel C₁ → Relativized.level.DefinableRel C₂ →
      (∀ y < N, P L y = tally b (fun i => C₁ i y)) →
      (∀ y < N, Q L y = tally b (fun i => C₂ i y)) →
      ∃ r s G,
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (A y)) r ∧
        MeanTree (2*l) N (b*d) (fun y => e*d*b*truthBit (C y)) s ∧
        FamilyTree (fun z y => C₁ (F.walkWord i z) y ∧ C₂ (F.walkWord j z) y)
          (2*l) N (b*b) σ ρ G ∧
        K*(e*d*b)^2*total (b*b) (fun z => G z (2*l) 0) ≤
          σ*(b*b)*(K*r (2*l) 0*s (2*l) 0+(12+2*L)*(e*d*b)^2) := by
  obtain ⟨b,hb,lb,⟨F⟩⟩ := walk_word_space pw power hk
  have one : Brief (1 : V) := by simpa using (standard_brief (V := V) 1)
  obtain ⟨T,d,e,σ,ρ,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,go⟩ :=
    intersection_mixing hn hl power hk lb one
  refine ⟨b,F,T,d,e,σ,ρ,hb,lb,sh,hd,he,hσ,hρ,ld,le,lσ,lρ,ae,hr,?_⟩
  intro c hc i hi j hj ne P Q A C C₁ C₂ p q a g u v x y
  simpa only [mul_one] using
    go _ _ P Q A C C₁ C₂ (F.uniform_walk_words hc hi hj ne) p q a g u v x y

end CurveMixing

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
