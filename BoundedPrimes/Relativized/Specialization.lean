import BoundedPrimes.Relativized.Interpretation
import BoundedPrimes.Relativized.Targets
import BoundedPrimes.PigeonStatements

/-!
Transfer to arithmetic using only the sentence definitions and their semantics.
No arithmetic pigeonhole theorem is invoked in these proofs.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Conservativity stated using Foundation's literal IΔ₀. -/
theorem conservative_idelta0 (σ : ArithmeticSentence) :
    (theory ⊢ Semiformula.lMap embed σ) ↔ (𝗜𝚫₀ ⊢ σ) :=
  (conservative σ).trans (idelta0_iff_isigma0 σ).symm

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V → V → Prop} {m b r : V} {a : ℕ}

/-- The arithmetic schema includes X = 0 and X = 1. At exponent zero
one can use X = 2 instead. At positive exponents the left side vanishes. -/
theorem relational_of_quantitative (h : theory ⊢ quantitative a)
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

/-- Same exponent and the original universal closure, with arbitrary
free number parameters in the binary formula. -/
theorem pigeon_idelta0_of_quantitative (h : theory ⊢ quantitative a)
    {φ : ArithmeticSemiformula ℕ 2} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚫₀ ⊢ pigeonSentence φ a := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro M _ _
  apply (models_pigeonSentence_iff φ a).mpr
  intro e m b X total disjoint
  exact relational_of_quantitative h (Bounding.definableRel_of_hierarchy hφ e)
    total disjoint X

/-- The doubling theorem alone gives the original collision schema. -/
theorem double_pigeonhole_idelta0_of_doubling (h : theory ⊢ doubling)
    {φ : ArithmeticSemiformula ℕ 2} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚫₀ ⊢ doublePigeon φ := by
  apply (idelta0_iff_isigma0 _).mpr
  apply Arithmetic.complete.{0}
  intro M _ _
  simp [models_iff, doublePigeon, Semiformula.eval_univCl, Semiformula.eval_substs]
  intro e b pos total
  let : Oracle M := ⟨fun x y => φ.Eval ![x,y] e⟩
  have d := Bounding.definableRel_of_hierarchy hφ e
  exact models_doubling.mp (interpret h d) b pos total

/-- Recover the model-level inequality used by the prime and four-square
applications, including an arbitrary short coefficient r. -/
theorem weak_pigeonhole_of_quantitative (h : ∀ a, theory ⊢ quantitative a)
    {f : V → V} (cf : Compression m b f) (short : Brief r) : r*m ≤ (r+1)*b := by
  rcases le_or_gt m b with le | lt
  · exact times_le le_self_add le
  obtain ⟨X,a,_,hr⟩ := short
  have d : 𝚺ᴬ₀.DefinableRel (fun x y => y = f x) := cf.graph.2.rel.retraction ![1,0]
  have bound := relational_of_quantitative (h a) d (m := m) (b := b)
    (fun x hx => ⟨f x, cf.range x hx, rfl⟩)
    (fun x hx z hz _ _ p q => cf.inj x hx z hz (p.symm.trans q)) X
  let u := (log X)^a - r
  have add : r + u = (log X)^a := add_tsub_self_of_le hr
  rw [← add] at bound
  have extra : u*b ≤ u*m := Arithmetic.mul_le_mul_left lt.le
  exact le_of_balance (add_le_add bound extra) (by grind only)

/-- The exponent-one instance already yields doubling in the expanded
language. The logarithm of 4 is 2 in every model. -/
theorem doubling_of_quantitative_one (h : theory ⊢ quantitative 1) :
    theory ⊢ doubling := by
  apply doubling_iff.mpr
  intro M _ _ _ _ b pos total
  by_contra no
  have two : (1 : M) < 2 * 2 :=
    one_lt_two.trans_le (le_mul_of_one_le_left (Arithmetic.zero_le _) one_lt_two.le)
  have bound := (quantitative_iff 1).mp h M (b+b) b (2*2) two total no
  rw [log_two_mul_of_pos zero_lt_two, log_two, one_add_one_eq_two, pow_one] at bound
  exact (lt_add_of_pos_right ((2+1)*b) pos).not_ge
    ((show (2+1)*b+b = 2*(b+b) by grind only).le.trans bound)

/-- Supplying the quantitative family leaves precisely the arguments of
the original theorem, in their original order. -/
theorem pigeon_schema_of_quantitative (h : ∀ a, theory ⊢ quantitative a)
    {φ : ArithmeticSemiformula ℕ 2} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚫₀ ⊢ pigeonSentence φ d :=
  pigeon_idelta0_of_quantitative (h d) hφ

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
