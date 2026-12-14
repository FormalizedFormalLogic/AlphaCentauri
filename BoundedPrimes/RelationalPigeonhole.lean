import BoundedPrimes.WeakPigeonhole

/-! Bounded choice by minimization and the relational form of the weak pigeonhole principle. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m p : V}
variable {R : V → V → Prop}

theorem bounded_pick (dR : 𝚺ᴬ₀.DefinableRel R) (p : V) :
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
  refine ⟨f,⟨bd,df⟩,?_⟩
  rintro x ⟨y,hy,h⟩
  exact (hf x).1.resolve_right ((least x y (.inl ⟨hy,h⟩)).trans_lt hy).ne

theorem relational_compression (dR : 𝚺ᴬ₀.DefinableRel R)
    (total : ∀ x < m, ∃ y < p, R x y)
    (disjoint : ∀ x < m, ∀ z < m, ∀ y < p, R x y → R z y → x = z) :
    ∃ f, Compression m p f := by
  obtain ⟨f,df,hf⟩ := bounded_pick dR p
  have hit (x) (hx : x < m) := hf x (total x hx)
  refine ⟨f,df,fun _ hx => (hit _ hx).1,?_⟩
  intro x hx z hz eq
  exact disjoint _ hx _ hz _ (hit _ hx).1 (hit _ hx).2 (eq.symm ▸ (hit _ hz).2)

theorem relational_weak_pigeonhole (dR : 𝚺ᴬ₀.DefinableRel R)
    (total : ∀ x < m, ∃ y < p, R x y)
    (disjoint : ∀ x < m, ∀ z < m, ∀ y < p, R x y → R z y → x = z)
    (X : V) (a : ℕ) : (log X)^a*m ≤ ((log X)^a+1)*p :=
  Relativized.relational_of_quantitative (Relativized.quantitative_provable a)
    dR total disjoint X

end FFL.FirstOrder.Arithmetic.BoundedPrimes
