import BoundedPrimes.Sizes

/-!
Only the ambient parameter X remains in this summation formula. Numerical
bounds, including those for the two short machines, follow from §1.1 sizes.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def Restrict (F : V → V → Prop) (L t v : V) : Prop := v < L ∧ F t v

/-- All auxiliary power witnesses are bounded by X. -/
def PolySum (F : V → V → Prop) (a c : ℕ) (X m y : V) : Prop :=
  ∃ w ≤ X, ∃ S ≤ X, ∃ K ≤ X, Sizes X w S K ∧
    SumGraph (Restrict F (X ^ (c + 1))) (radix X) S K (radix X)
      (rounds a) (wordLength X c) ((2 * w) ^ (c + 1)) m y

variable {F A : V → V → Prop} {a c : ℕ} {X w S K N L B : V}

theorem polySum_iff (s : Sizes X w S K) (pos : 0 < X) (m y : V) :
    PolySum F a c X m y ↔
      SumGraph (Restrict F (X ^ (c + 1))) (radix X) S K (radix X)
        (rounds a) (wordLength X c) ((2 * w) ^ (c + 1)) m y := by
  obtain ⟨v, hv, T, ht, R, hr, size⟩ := sizes_exist pos
  obtain ⟨rfl, rfl, rfl⟩ := s.unique size
  constructor
  · rintro ⟨v, _, T, _, R, _, size', h⟩
    obtain ⟨rfl, rfl, rfl⟩ := s.unique size'
    exact h
  · exact fun h => ⟨_, hv, _, ht, _, hr, s, h⟩

lemma restrict_entries (rows : Entries F N L) (bound : L ≤ B) :
    Entries (Restrict F L) N B := by
  intro t ht
  obtain ⟨x, ⟨hx, h⟩, uniq⟩ := rows t ht
  exact ⟨x, ⟨lt_of_lt_of_le hx bound, hx, h⟩, fun z hz => uniq z hz.2⟩

lemma PrefixSum.of_restrict (p : PrefixSum (Restrict F L) N B A) (bound : L ≤ B) :
    PrefixSum F N L A :=
  ⟨p.total, p.zero, fun m hm x hx hf =>
    p.next m hm x (lt_of_lt_of_le hx bound) ⟨hx, hf⟩⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma PrefixSum.transfer {D : V → V → Prop} (p : PrefixSum F N L A)
    (e : ∀ m y, D m y ↔ A m y) : PrefixSum F N L D := by
  have he : D = A := by funext m y; exact propext (e m y)
  exact he.symm ▸ p

/-- Restrict the input graph using the first free variable X. -/
def restrictFormula (φ : ArithmeticSemiformula ℕ 2) (c : ℕ) :
    ArithmeticSemiformula ℕ 2 :=
  “t v. v < !(powerTerm (c + 1)) &0 ∧ !(Rew.shift ▹ φ) t v”

def polyFormula (φ : ArithmeticSemiformula ℕ 2) (a c : ℕ) :
    ArithmeticSemiformula ℕ 3 :=
  “X m y. ∃ H <⁺ X, !logDef H X ∧ ∃ q <⁺ X, !sqrtDef q H ∧
    ∃ w <⁺ X, ∃ S <⁺ X, ∃ K <⁺ X,
      (!exponentialDef H w ∧ !exponentialDef q S ∧ !exponentialDef (q * q) K) ∧
      !(expose (sumFormula (restrictFormula φ c) (rounds a)))
        X q S K q (!(powerTerm (c + 1)) (2 * w)) ((H + 1) * ↑(c + 1)) m y”

variable {φ : ArithmeticSemiformula ℕ 2}

lemma restrict_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (c : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (restrictFormula φ c) := by
  simp [restrictFormula, hφ]

theorem poly_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (polyFormula φ a c) := by
  simp [polyFormula, sum_bounded (restrict_bounded hφ c)]

lemma restrict_eval (φ : ArithmeticSemiformula ℕ 2) (c : ℕ) (X : V) (e : ℕ → V) :
    (fun t v => (restrictFormula φ c).Eval ![t,v] (X :>ₙ e)) =
      Restrict (fun t v => φ.Eval ![t,v] e) (X ^ (c + 1)) := by
  funext t v
  simp [restrictFormula, Semiterm.val_substs, val_powerTerm, Restrict]

theorem eval_polyFormula (φ : ArithmeticSemiformula ℕ 2) (a c : ℕ)
    (X m y : V) (e : ℕ → V) :
    (polyFormula φ a c).Eval ![X,m,y] e ↔
      PolySum (fun t v => φ.Eval ![t,v] e) a c X m y := by
  have sq : √(log X) ≤ X := (sqrt_le_self _).trans (log_le_self _)
  simp [polyFormula, Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'',
    eval_expose, eval_sumFormula, restrict_eval, PolySum, Sizes, radix, wordLength, sq, numeral_eq_natCast]

theorem poly_uniform (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (a c : ℕ) (X : V) (e : ℕ → V) :
    𝚺ᴬ₀.DefinableRel (PolySum (fun t v => φ.Eval ![t,v] e) a c X) := by
  let ψ : ArithmeticSemiformula ℕ 2 := “m y. !(Rew.shift ▹ polyFormula φ a c) &0 m y”
  have hd : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ := by simp [ψ, poly_bounded hφ]
  apply (Bounding.definableRel_of_hierarchy hd (X :>ₙ e)).of_iff
  intro v
  simp [ψ, eval_polyFormula]

theorem poly_correct (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (e : ℕ → V)
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : N ≤ (log X) ^ a)
    (rows : Entries (fun t v => φ.Eval ![t,v] e) N (X ^ (c + 1))) :
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (PolySum (fun t v => φ.Eval ![t,v] e) a c X) N (X ^ (c + 1)) := by
  obtain ⟨w, _, S, _, K, _, sz⟩ := sizes_exist pos
  obtain ⟨s, r, bound⟩ := sum_sizes big hn sz
  have ev := restrict_eval φ c X e
  have inputs := restrict_entries rows bound
  rw [← ev] at inputs
  have p := sum_statement (restrict_bounded hφ c) (rounds a) (X :>ₙ e)
    (radix X) S K (radix X) _ _ N s.positive s.states s.record r.word s.room s.steps r.steps inputs
  rw [ev] at p
  have q : PrefixSum _ _ _ (PolySum (fun t v => φ.Eval ![t,v] e) a c X) :=
    (p.1.of_restrict bound).transfer (polySum_iff sz pos)
  have := poly_uniform hφ a c X e
  exact ⟨q, fun _ hm _ hy => q.bound rows hm hy⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
