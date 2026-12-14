import BoundedPrimes.Relativized.Language

/-!
Bounded substitution with oracle access. The graph may query the oracle.
The bound is still a term of pure arithmetic. Substitution binds one value
at a time, so only a standard number of quantifiers is introduced.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Bounding.HierarchySymbol

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {k l : ℕ}

/-- An oracle function with an arithmetic term bound. -/
structure FunctionGraph (f : (Fin k → V) → V) : Prop where
  bound : Bounded f
  graph : level.DefinableFunction f

namespace FunctionGraph

variable {f : (Fin k → V) → V} {P : (Fin k → V) → V → Prop}

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma rename (hf : FunctionGraph f) (ι : Fin k → Fin l) :
    FunctionGraph (fun v => f (fun i => v (ι i))) :=
  ⟨hf.bound.retraction ι, DefinableFunction.retraction hf.graph ι⟩

/-- Eliminate a defined value by one bounded existential on its graph. -/
lemma bind (hf : FunctionGraph f)
    (hp : level.Definable (fun w => P (w ·.succ) (w 0))) :
    level.Definable (fun v => P v (f v)) := by
  obtain ⟨t,ht⟩ := hf.bound.bounded
  have aux : level.Definable (fun v =>
      ∃ z < (t.lMap embed).val v id + 1, z = f v ∧ P v z) := by
    have d := Definable.bexs (R := Semiformula.Operator.LT.lt) (ℬ := ℬ[<,lang])
      (by rfl) (P := fun v z => z = f v ∧ P v z)
      (hf.graph.and hp) ‘!!(t.lMap embed) + 1’
    simpa using d
  apply aux.of_iff
  intro v
  rw [val_embed]
  exact ⟨fun h => ⟨f v, le_iff_lt_succ.mp (ht v), rfl, h⟩,
    by rintro ⟨z,_,rfl,h⟩; exact h⟩

/-- Prove substitution by replacing the first n coordinates. The remaining
coordinates still refer to variables of the current context via ι. -/
private lemma partial_subst {R : (Fin k → V) → Prop} (dR : level.Definable R)
    (n : ℕ) (hn : n ≤ k) (g : Fin k → (Fin l → V) → V) (hg : ∀ i, FunctionGraph (g i))
    (ι : ∀ i : Fin k, n ≤ i.val → Fin l) :
    level.Definable (fun v => R (fun i => if h : n ≤ i.val then v (ι i h) else g i v)) := by
  induction n generalizing l with
  | zero =>
    simpa using dR.retraction (fun i => ι i (Nat.zero_le _))
  | succ n ih =>
    let j : Fin k := ⟨n,hn⟩
    let shift : ∀ i : Fin k, n ≤ i.val → Fin (l+1) :=
      fun i _ => if h : n+1 ≤ i.val then (ι i h).succ else 0
    have d := ih (Nat.le_of_succ_le hn) _ (fun i => (hg i).rename Fin.succ) shift
    refine ((hg j).bind (P := fun v z =>
      R (fun i => if h : n+1 ≤ i.val then v (ι i h) else if i = j then z else g i v)) ?_).of_iff ?_
    · apply d.of_iff
      intro w
      apply iff_of_eq
      apply congrArg R
      funext i
      by_cases h : n+1 ≤ i.val
      · simp [shift,h,Nat.le_of_succ_le h]
      · by_cases hi : n ≤ i.val
        · have e : i = j := Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt h) hi)
          subst i
          simp [j,shift]
        · have ne : i ≠ j := by rintro rfl; exact hi (Nat.le_refl n)
          simp [h,hi,ne]
    · intro v
      apply iff_of_eq
      apply congrArg R
      funext i
      split
      · rfl
      · split
        · subst i; rfl
        · rfl

theorem subst {R : (Fin k → V) → Prop} (dR : level.Definable R)
    {g : Fin k → (Fin l → V) → V} (hg : ∀ i, FunctionGraph (g i)) :
    level.Definable (fun v => R (g · v)) := by
  have d := partial_subst dR k le_rfl g hg (fun i h => (i.isLt.not_ge h).elim)
  apply d.of_iff
  intro v
  apply iff_of_eq
  apply congrArg R
  funext i
  simp [i.isLt.not_ge]

lemma comp {F : (Fin k → V) → V} (hF : FunctionGraph F)
    {g : Fin k → (Fin l → V) → V} (hg : ∀ i, FunctionGraph (g i)) :
    FunctionGraph (fun v => F (g · v)) := by
  refine ⟨hF.bound.comp (fun i => (hg i).bound), ?_⟩
  have d := subst hF.graph (g := (· 0) :> fun i w => g i (w ·.succ)) (by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨Bounded.var 0, Definable.equal' 0 1⟩
    | succ i => exact (hg i).rename Fin.succ)
  simpa using d

end FunctionGraph

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
