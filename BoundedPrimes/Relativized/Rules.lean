import BoundedPrimes.Relativized.Substitution

/-!
Rules for Foundation's definability tactic in the language with one extra
predicate. Each rule uses a bounded graph or one bounded quantifier.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Bounding.HierarchySymbol

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {k : ℕ}

namespace FunctionGraph

@[simp] theorem var (i : Fin k) : FunctionGraph (fun v : Fin k → V => v i) :=
  ⟨Bounded.var i, Definable.equal' 0 i.succ⟩

@[simp] theorem const (c : V) : FunctionGraph (fun _ : Fin k → V => c) :=
  ⟨Bounded.const c, of_arithmetic (h := (DefinableBoundedFunction.const c).2)⟩

theorem apply₁ {F : V → V} {f₁ : (Fin k → V) → V}
    [b : Bounded₁ F] [d : level.DefinableFunction₁ F]
    (h₁ : FunctionGraph f₁) :
    FunctionGraph (fun v => F (f₁ v)) :=
  comp (F := fun u : Fin 1 → V => F (u 0)) ⟨b,d⟩
    (g := ![f₁]) (by simp [*])

theorem pred₁ {P : V → Prop} {f₁ : (Fin k → V) → V}
    [d : level.DefinablePred P]
    (h₁ : FunctionGraph f₁) :
    level.Definable (fun v => P (f₁ v)) :=
  subst d (g := ![f₁]) (by simp [*])

theorem apply₂ {F : V → V → V} {f₁ f₂ : (Fin k → V) → V}
    [b : Bounded₂ F] [d : level.DefinableFunction₂ F]
    (h₁ : FunctionGraph f₁) (h₂ : FunctionGraph f₂) :
    FunctionGraph (fun v => F (f₁ v) (f₂ v)) :=
  comp (F := fun u : Fin 2 → V => F (u 0) (u 1)) ⟨b,d⟩
    (g := ![f₁, f₂]) (by simp [Fin.forall_fin_succ, *])

theorem pred₂ {P : V → V → Prop} {f₁ f₂ : (Fin k → V) → V}
    [d : level.DefinableRel P]
    (h₁ : FunctionGraph f₁) (h₂ : FunctionGraph f₂) :
    level.Definable (fun v => P (f₁ v) (f₂ v)) :=
  subst d (g := ![f₁, f₂]) (by simp [Fin.forall_fin_succ, *])

theorem apply₃ {F : V → V → V → V} {f₁ f₂ f₃ : (Fin k → V) → V}
    [b : Bounded₃ F] [d : level.DefinableFunction₃ F]
    (h₁ : FunctionGraph f₁) (h₂ : FunctionGraph f₂) (h₃ : FunctionGraph f₃) :
    FunctionGraph (fun v => F (f₁ v) (f₂ v) (f₃ v)) :=
  comp (F := fun u : Fin 3 → V => F (u 0) (u 1) (u 2)) ⟨b,d⟩
    (g := ![f₁, f₂, f₃]) (by simp [Fin.forall_fin_succ, *])

theorem pred₃ {P : V → V → V → Prop} {f₁ f₂ f₃ : (Fin k → V) → V}
    [d : level.DefinableRel₃ P]
    (h₁ : FunctionGraph f₁) (h₂ : FunctionGraph f₂) (h₃ : FunctionGraph f₃) :
    level.Definable (fun v => P (f₁ v) (f₂ v) (f₃ v)) :=
  subst d (g := ![f₁, f₂, f₃]) (by simp [Fin.forall_fin_succ, *])

theorem pred₄ {P : V → V → V → V → Prop} {f₁ f₂ f₃ f₄ : (Fin k → V) → V}
    [d : level.DefinableRel₄ P]
    (h₁ : FunctionGraph f₁) (h₂ : FunctionGraph f₂) (h₃ : FunctionGraph f₃) (h₄ : FunctionGraph f₄) :
    level.Definable (fun v => P (f₁ v) (f₂ v) (f₃ v) (f₄ v)) :=
  subst d (g := ![f₁, f₂, f₃, f₄]) (by simp [Fin.forall_fin_succ, *])

variable {f : (Fin k → V) → V} {P : (Fin k → V) → V → Prop}

theorem all_lt (hf : FunctionGraph f)
    (hp : level.Definable (fun w => P (w ·.succ) (w 0))) :
    level.Definable (fun v => ∀ z < f v, P v z) := by
  apply hf.bind (P := fun v x => ∀ z < x, P v z)
  have h := Definable.ball (ℬ := ℬ[<,lang]) (R := Semiformula.Operator.LT.lt)
    (by rfl) (P := fun (w : Fin (k+1) → V) z => P (w ·.succ) z)
    (by simpa using hp.retraction (0 :> (·.succ.succ))) #0
  exact h

theorem all_le (hf : FunctionGraph f)
    (hp : level.Definable (fun w => P (w ·.succ) (w 0))) :
    level.Definable (fun v => ∀ z ≤ f v, P v z) := by
  apply hf.bind (P := fun v x => ∀ z ≤ x, P v z)
  have h := Definable.ball (ℬ := ℬ[<,lang]) (R := Semiformula.Operator.LT.lt)
    (by rfl) (P := fun (w : Fin (k+1) → V) z => P (w ·.succ) z)
    (by simpa using hp.retraction (0 :> (·.succ.succ))) ‘#0 + 1’
  simpa [lt_succ_iff_le] using h

theorem ex_lt (hf : FunctionGraph f)
    (hp : level.Definable (fun w => P (w ·.succ) (w 0))) :
    level.Definable (fun v => ∃ z < f v, P v z) := by
  apply hf.bind (P := fun v x => ∃ z < x, P v z)
  have h := Definable.bexs (ℬ := ℬ[<,lang]) (R := Semiformula.Operator.LT.lt)
    (by rfl) (P := fun (w : Fin (k+1) → V) z => P (w ·.succ) z)
    (by simpa using hp.retraction (0 :> (·.succ.succ))) #0
  exact h

theorem ex_le (hf : FunctionGraph f)
    (hp : level.Definable (fun w => P (w ·.succ) (w 0))) :
    level.Definable (fun v => ∃ z ≤ f v, P v z) := by
  apply hf.bind (P := fun v x => ∃ z ≤ x, P v z)
  have h := Definable.bexs (ℬ := ℬ[<,lang]) (R := Semiformula.Operator.LT.lt)
    (by rfl) (P := fun (w : Fin (k+1) → V) z => P (w ·.succ) z)
    (by simpa using hp.retraction (0 :> (·.succ.succ))) ‘#0 + 1’
  simpa [lt_succ_iff_le] using h

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
theorem neg {A : (Fin k → V) → Prop} (d : level.Definable A) :
    level.Definable (fun v => ¬A v) := .of_zero d.notSigma

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
theorem implies {A B : (Fin k → V) → Prop} (da : level.Definable A) (db : level.Definable B) :
    level.Definable (fun v => A v → B v) :=
  ((neg da).or db).of_iff (fun _ => imp_iff_not_or)

attribute [aesop 5 (rule_sets := [Definability]) safe] apply₁ apply₂ apply₃
attribute [aesop 6 (rule_sets := [Definability]) safe] pred₁ pred₂ pred₃ pred₄
attribute [aesop 8 (rule_sets := [Definability]) safe] all_lt all_le ex_lt ex_le
attribute [aesop 9 (rule_sets := [Definability]) safe] neg implies

end FunctionGraph

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
