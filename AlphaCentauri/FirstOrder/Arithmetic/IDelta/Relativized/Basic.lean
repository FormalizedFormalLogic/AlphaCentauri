import AlphaCentauri.FirstOrder.Arithmetic.IDelta.MissingMessage

/-! # Relativized basics

The language with one extra predicate, its models, substitution and definability rules, and interpretations of the predicate. -/

/-! ## Language -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

inductive Relation : ℕ → Type
  | old {n : ℕ} (r : Language.ORing.Rel n) : Relation n
  | query : Relation 2

abbrev lang : Language := ⟨Language.ORing.Func, Relation⟩

instance : Language.ORing lang where
  eq := .old .eq
  lt := .old .lt
  zero := .zero
  one := .one
  add := .add
  mul := .mul

def embed : ℒₒᵣ →ᵥ lang where
  func := id
  rel := Relation.old

abbrev level := 𝚺-[ℬ[<, lang], 0]

/-- Induction with parameters for precisely the bounded formulas of the expansion. -/
def scheme : Theory lang := InductionScheme lang (ℬ[<, lang].Hierarchy 𝚺 0)

/-- Include the usual equality axioms, also for the additional relation. -/
def theory : Theory lang := 𝗘𝗤 lang ∪ (Theory.lMap embed 𝗜𝚺₀ ∪ scheme)

class Oracle (V : Type*) where
  rel : V → V → Prop

export Oracle (rel)

variable {V : Type*} [ORingStructure V] [Oracle V]

instance expansion : Tarski.Structure lang V where
  func := (standardModel V).func
  rel := fun _ r => match r with
    | .old r => (standardModel V).rel r
    | .query => fun v => Oracle.rel (v 0) (v 1)

instance : Tarski.Structure.Eq lang V := ⟨fun _ _ => Iff.rfl⟩
instance : Tarski.Structure.LT lang V := ⟨fun _ _ => Iff.rfl⟩
instance : Tarski.Structure.Zero lang V := ⟨rfl⟩
instance : Tarski.Structure.One lang V := ⟨rfl⟩
instance : Tarski.Structure.Add lang V := ⟨fun _ _ => rfl⟩
instance : Tarski.Structure.Mul lang V := ⟨fun _ _ => rfl⟩

/-- An atomic query, available in the expanded hierarchy. -/
def atom {ξ : Type*} : Semiformula lang ξ 2 := .rel Relation.query ![#0, #1]

@[simp] theorem eval_atom {ξ : Type*} (v : Fin 2 → V) (e : ξ → V) :
    atom.Eval v e ↔ rel (v 0) (v 1) := Iff.rfl

instance query_defined : level.DefinableRel (rel : V → V → Prop) :=
  .mkPolarity (atom (ξ := V)) (show ℬ[<, lang].Hierarchy 𝚺 0 _ from .rel _ _ _ _) fun _ => Iff.rfl

/-- The arithmetic terms are unchanged on passing to the expansion. -/
theorem val_embed {n : ℕ} {ξ : Type*} (t : ArithmeticSemiterm ξ n)
    (v : Fin n → V) (e : ξ → V) : (t.lMap embed).val v e = t.val v e :=
  Semiterm.val_lMap embed expansion v e

theorem eval_embed {n : ℕ} {ξ : Type*} (φ : ArithmeticSemiformula ξ n)
    (v : Fin n → V) (e : ξ → V) : (Semiformula.lMap embed φ).Eval v e ↔ φ.Eval v e :=
  Semiformula.eval_lMap

private theorem map_lt {ξ : Type*} {n : ℕ} (t : ArithmeticSemiterm ξ (n+1)) :
    Semiformula.lMap embed (“#0 < !!t”) = (“#0 < !!(t.lMap embed)”) := by
  change Semiformula.lMap embed (.rel Language.ORing.Rel.lt ![#0,t]) =
    Semiformula.rel (Relation.old .lt) ![#0,t.lMap embed]
  rw [Semiformula.lMap_rel]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => have : i = 0 := Subsingleton.elim _ _; subst i; rfl

theorem lift_bounded {n : ℕ} {ξ : Type*} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (Semiformula.lMap embed φ) := by
  replace h := Bounding.Hierarchy.zero_iff_bounded.mp h
  induction h with
  | verum | falsum | rel | nrel | and | or => simp_all
  | @ball n R φ t hr ht _ ih =>
    obtain rfl : R = Semiformula.Operator.LT.lt := hr
    rw [Semiformula.lMap_ball]
    rw [map_lt]
    exact .arithmetic_ball (t := t.lMap embed) (by simpa using ht) ih
  | @bexs n R φ t hr ht _ ih =>
    obtain rfl : R = Semiformula.Operator.LT.lt := hr
    rw [Semiformula.lMap_bexs]
    rw [map_lt]
    exact .arithmetic_bexs (t := t.lMap embed) (by simpa using ht) ih

/-- Reuse any bounded arithmetic definition in the expanded language. -/
instance (priority := low) of_arithmetic {k : ℕ} {P : (Fin k → V) → Prop}
    [h : 𝚺ᴬ₀.Definable P] : level.Definable P := by
  obtain ⟨φ,hφ⟩ := h
  exact .mkPolarity _ (lift_bounded φ.sigma_prop)
    fun w => hφ.iff.symm.trans (eval_embed φ.val w id).symm

/-- Parameter enumeration reduces a semantic bounded predicate to one
instance of the first-order induction scheme. -/
@[elab_as_elim]
theorem succ_induction [hV : V↓[lang] ⊧* scheme] {P : V → Prop}
    (hP : level.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x+1)) : ∀ x, P x := by
  classical
  let : Inhabited V := ⟨0⟩
  obtain ⟨φ,hφ⟩ := hP
  let ψ := (Rew.rewriteMap φ.val.idxOfFVar) ▹ φ.val
  have hp : ℬ[<, lang].Hierarchy 𝚺 0 ψ := by simp [ψ]
  have h : V↓[lang] ⊧ .univCl (succInd ψ) :=
    Theory.models (T := scheme) V ⟨ψ,hp,rfl⟩
  have aux (e : ℕ → V) : ψ.Eval ![0] e →
      (∀ x, ψ.Eval ![x] e → ψ.Eval ![x+1] e) → ∀ x, ψ.Eval ![x] e := by
    revert e
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using h
  have step : P 0 → (∀ x, P x → P (x+1)) → ∀ x, P x := by
    simpa [ψ, Semiformula.eval_rewriteMap, hφ.iff] using aux φ.val.enumerateFVar
  exact step zero succ

/-- Bounded minimization in the expanded language. -/
theorem least_number [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme] {P : V → Prop}
    (hP : level.DefinablePred P) {x : V} (hx : P x) :
    ∃ y, P y ∧ ∀ z < y, ¬P z := by
  by_contra! no
  suffices ∀ a : V, ∀ z < a, ¬P z from this (x+1) x (by simp) hx
  apply succ_induction
  · have hn : level.DefinablePred (fun z => ¬P z) :=
      .of_zero hP.notSigma
    have d := Bounding.HierarchySymbol.Definable.ball (ℬ := ℬ[<, lang])
      (R := Semiformula.Operator.LT.lt) (by rfl)
      (P := fun (_ : Fin 1 → V) z => ¬P z)
      (hn.retraction ![0]) (#0)
    exact d
  · simp
  · intro a ih z hz h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hz) with lt | rfl
    · exact ih z lt h
    · obtain ⟨w, hw, hp⟩ := no _ h
      exact ih w hw hp

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

/-! ## Models -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

instance : 𝗘𝗤 lang ⪯ theory :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

theorem models_theory_iff (V : Type*) [ORingStructure V] [Oracle V] :
    V↓[lang] ⊧* theory ↔ V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ ∧ V↓[lang] ⊧* scheme := by
  have he : V↓[lang] ⊧* 𝗘𝗤 lang := inferInstance
  rw [theory, Semantics.ModelsSet.union_iff, Semantics.ModelsSet.union_iff,
    and_iff_right he]
  suffices V↓[lang] ⊧* Theory.lMap embed 𝗜𝚺₀ ↔ V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ by rw [this]
  rw [FirstOrder.models_theory_iff, FirstOrder.models_theory_iff]
  constructor
  · intro h φ hφ
    exact (Semiformula.models_lMap (Φ := embed) (s₂ := expansion)).mp
      (h _ ⟨φ,hφ,rfl⟩)
  · rintro h _ ⟨φ,hφ,rfl⟩
    exact (Semiformula.models_lMap (Φ := embed) (s₂ := expansion)).mpr (h _ hφ)

/-- Recover the arithmetic operations and the oracle in an arbitrary
first-order structure with actual equality. -/
private theorem unpack (M : Type*) (s : Tarski.Structure lang M)
    [Tarski.Structure.Eq lang M] :
    ∃ (_ : ORingStructure M) (_ : Oracle M), s = expansion := by
  let ops : ORingStructure M := {
    zero := s.func .zero ![]
    one := s.func .one ![]
    add := fun x y => s.func .add ![x,y]
    mul := fun x y => s.func .mul ![x,y]
    lt := fun x y => s.rel (.old .lt) ![x,y] }
  let o : Oracle M := ⟨fun x y => s.rel .query ![x,y]⟩
  refine ⟨ops,o,?_⟩
  apply Tarski.Structure.ext
  · apply funext₃
    intro k f v
    cases f with
    | zero | one => rw [Matrix.empty_eq v]; rfl
    | add | mul => rw [Matrix.fun_eq_vec_two v]; rfl
  · apply funext₃
    intro k r v
    cases r with
    | query => rw [Matrix.fun_eq_vec_two v]; rfl
    | old r =>
      cases r with
      | lt => rw [Matrix.fun_eq_vec_two v]; rfl
      | eq =>
        rw [Matrix.fun_eq_vec_two v]
        exact propext (Tarski.Structure.Eq.eq (L := lang) (v 0) (v 1))

/-- The semantics quantifies over all interpretations of the extra binary
symbol satisfying expanded bounded induction. -/
theorem provable_iff (σ : Sentence lang) :
    theory ⊢ σ ↔ ∀ (V : Type) [ORingStructure V] [Oracle V]
      [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme], V↓[lang] ⊧ σ := by
  constructor
  · intro h V _ _ hV hR
    exact Theory.Proof.sound h ((models_theory_iff V).mpr ⟨hV,hR⟩)
  · intro h
    apply Theory.Proof.complete
    apply consequence_iff_eq.mpr
    intro M _ s eq hs
    obtain ⟨ops,o,he⟩ := unpack M s
    subst s
    obtain ⟨_,_⟩ := (models_theory_iff M).mp hs
    exact h M

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

/-! ## Substitution -/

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

/-! ## Rules -/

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

/-! ## Interpretation -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] {ξ : Type*} {n k : ℕ}

/-- The two languages have exactly the same function symbols. -/
private lemma arithmetic_term (t : Semiterm lang ξ n) (e : ξ → V) :
    ∃ s : ArithmeticSemiterm V n, ∀ v : Fin n → V, s.val v id = t.val v e := by
  induction t with
  | bvar i => exact ⟨#i, fun _ => rfl⟩
  | fvar i => exact ⟨&(e i), fun _ => rfl⟩
  | func f t ih =>
    choose s hs using ih
    refine ⟨.func f s, ?_⟩
    intro v
    simp only [Semiterm.val_func', hs]
    rfl

private lemma atomic_defined (hR : 𝚺ᴬ₀.DefinableRel (rel : V → V → Prop))
    (r : Relation k) (t : Fin k → Semiterm lang ξ n) (e : ξ → V) :
    𝚺ᴬ₀.Definable (fun v => (Semiformula.rel (L := lang) r t).Eval v e) := by
  choose s hs using fun i => arithmetic_term (t i) e
  cases r with
  | old r =>
    have d : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (Semiformula.rel r s) := .rel _ _ _ _
    apply (Bounding.definable_of_hierarchy d id).of_iff
    intro v
    simp only [Semiformula.eval_rel', hs]
    rfl
  | query =>
    apply (hR.retractiont s).of_iff
    intro v
    change rel ((t 0).val v e) ((t 1).val v e) ↔ rel ((s 0).val v id) ((s 1).val v id)
    rw [hs, hs]

/-- Every bounded formula of the expansion defines a bounded arithmetic
predicate after the relation is interpreted. Its free parameters and
those of the relation can be chosen independently. -/
theorem eliminate_oracle (hR : 𝚺ᴬ₀.DefinableRel (rel : V → V → Prop))
    {φ : Semiformula lang ξ n} (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (e : ξ → V) :
    𝚺ᴬ₀.Definable (fun v => φ.Eval v e) := by
  replace hφ := Bounding.Hierarchy.zero_iff_bounded.mp hφ
  induction hφ with
  | verum | falsum => simp
  | rel => exact atomic_defined hR _ _ e
  | nrel =>
    rename_i _ _ r t
    apply (Bounding.HierarchySymbol.Definable.of_zero (ℌ := 𝚺ᴬ₀) (atomic_defined hR r t e).notSigma).of_iff
    intro v
    simp
  | and _ _ ih₁ ih₂ => exact ih₁.and ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.or ih₂
  | @ball n R φ t hr ht _ ih =>
    obtain rfl : R = Semiformula.Operator.LT.lt := hr
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨s, hs⟩ := arithmetic_term u e
    apply (Bounding.HierarchySymbol.Definable.arithmetic_ballCons ih s).of_iff
    intro v
    simp [hs]
  | @bexs n R φ t hr ht _ ih =>
    obtain rfl : R = Semiformula.Operator.LT.lt := hr
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨s, hs⟩ := arithmetic_term u e
    apply (Bounding.HierarchySymbol.Definable.arithmetic_bexsCons ih s).of_iff
    intro v
    simp [hs]

/-- Bounded definability of the chosen relation suffices for *every*
induction instance in the expanded language. -/
theorem scheme_of_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (hR : 𝚺ᴬ₀.DefinableRel (rel : V → V → Prop)) : V↓[lang] ⊧* scheme := by
  rw [FirstOrder.models_theory_iff]
  rintro _ ⟨φ,hφ,rfl⟩
  suffices ∀ e : ℕ → V, φ.Eval ![0] e →
      (∀ x, φ.Eval ![x] e → φ.Eval ![x+1] e) → ∀ x, φ.Eval ![x] e by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this
  intro e
  refine ISigma0.succ_induction (P := fun x => φ.Eval ![x] e) ?_
  apply (eliminate_oracle hR hφ e).of_iff
  intro v
  have hv : ![v 0] = v := by funext i; have : i = 0 := Subsingleton.elim _ _; subst i; rfl
  simp only [hv]

/-- Apply any first-order result of the expanded theory in an arithmetic
model with a bounded interpretation of the extra relation. -/
theorem interpret [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {σ : Sentence lang} (h : theory ⊢ σ)
    (hR : 𝚺ᴬ₀.DefinableRel (rel : V → V → Prop)) : V↓[lang] ⊧ σ :=
  Theory.Proof.sound h ((models_theory_iff V).mpr ⟨inferInstance, scheme_of_definable hR⟩)

/-- Adding the free predicate with bounded induction is conservative on
arithmetic sentences. In the forward direction use the empty relation. -/
theorem conservative (σ : ArithmeticSentence) :
    (theory ⊢ Semiformula.lMap embed σ) ↔ (𝗜𝚺₀ ⊢ σ) := by
  constructor
  · intro h
    apply Arithmetic.complete.{0}
    intro M _ _
    let : Oracle M := ⟨fun _ _ => False⟩
    have empty : 𝚺ᴬ₀.DefinableRel (rel : M → M → Prop) := by
      change 𝚺ᴬ₀.Definable (fun _ : Fin 2 → M => False)
      infer_instance
    exact (Semiformula.models_lMap (Φ := embed) (s₂ := expansion)).mp (interpret h empty)
  · intro h
    apply (provable_iff _).mpr
    intro M _ _ hM _
    exact (Semiformula.models_lMap (Φ := embed) (s₂ := expansion)).mpr (Theory.Proof.sound h hM)

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
