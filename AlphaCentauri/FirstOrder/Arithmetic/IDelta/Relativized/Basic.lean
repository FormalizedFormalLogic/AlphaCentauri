module

public import AlphaCentauri.FirstOrder.Arithmetic.IDelta.MissingMessage
/-! # Relativized basics

The language `language` with one extra binary relation, and bounded induction for it.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section Language

inductive Relation : ℕ → Type
  | old {n : ℕ} (r : Language.ORing.Rel n) : Relation n
  | query : Relation 2

abbrev language : Language := ⟨Language.ORing.Func, Relation⟩

instance : Language.ORing language where
  eq := .old .eq
  lt := .old .lt
  zero := .zero
  one := .one
  add := .add
  mul := .mul

def embed : ℒₒᵣ →ᵥ language where
  func := id
  rel := Relation.old

abbrev level := 𝚺-[ℬ[<, language], 0]

/-- Induction for the bounded formulas of `language`. -/
def scheme : Theory language := InductionScheme language (ℬ[<, language].Hierarchy 𝚺 0)

/-- `𝗜𝚺₀` together with bounded induction for `language`, over the equality axioms. -/
def theory : Theory language := 𝗘𝗤 language ∪ (Theory.lMap embed 𝗜𝚺₀ ∪ scheme)

class Oracle (V : Type*) where
  rel : V → V → Prop

export Oracle (rel)

variable {V : Type*} [ORingStructure V] [Oracle V]

instance expansion : Tarski.Structure language V where
  func := (standardModel V).func
  rel := fun _ r ↦ match r with
    | .old r => (standardModel V).rel r
    | .query => fun v ↦ Oracle.rel (v 0) (v 1)

instance : Tarski.Structure.Eq language V := ⟨fun _ _ ↦ Iff.rfl⟩
instance : Tarski.Structure.LT language V := ⟨fun _ _ ↦ Iff.rfl⟩
instance : Tarski.Structure.Zero language V := ⟨rfl⟩
instance : Tarski.Structure.One language V := ⟨rfl⟩
instance : Tarski.Structure.Add language V := ⟨fun _ _ ↦ rfl⟩
instance : Tarski.Structure.Mul language V := ⟨fun _ _ ↦ rfl⟩

/-- The atomic formula `rel #0 #1`. -/
def atom {ξ : Type*} : Semiformula language ξ 2 := .rel Relation.query ![#0, #1]

@[simp]
lemma eval_atom {ξ : Type*} (v : Fin 2 → V) (e : ξ → V) :
    atom.Eval v e ↔ rel (v 0) (v 1) := Iff.rfl

instance query_defined : level.DefinableRel (rel : V → V → Prop) :=
  .mkPolarity (atom (ξ := V)) (show ℬ[<, language].Hierarchy 𝚺 0 _ from .rel _ _ _ _)
    fun _ ↦ Iff.rfl

/-- Arithmetic terms have the same value in the expansion. -/
lemma val_embed {n : ℕ} {ξ : Type*} (t : ArithmeticSemiterm ξ n)
    (v : Fin n → V) (e : ξ → V) : (t.lMap embed).val v e = t.val v e :=
  Semiterm.val_lMap embed expansion v e

lemma eval_embed {n : ℕ} {ξ : Type*} (φ : ArithmeticSemiformula ξ n)
    (v : Fin n → V) (e : ξ → V) : (Semiformula.lMap embed φ).Eval v e ↔ φ.Eval v e :=
  Semiformula.eval_lMap

private lemma map_lt {ξ : Type*} {n : ℕ} (t : ArithmeticSemiterm ξ (n + 1)) :
    Semiformula.lMap embed (“#0 < !!t”) = (“#0 < !!(t.lMap embed)”) := by
  change Semiformula.lMap embed (.rel Language.ORing.Rel.lt ![#0,t]) =
    Semiformula.rel (Relation.old .lt) ![#0,t.lMap embed]
  rw [Semiformula.lMap_rel]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => have : i = 0 := Subsingleton.elim _ _; subst i; rfl

lemma lift_bounded {n : ℕ} {ξ : Type*} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    ℬ[<, language].Hierarchy 𝚺 0 (Semiformula.lMap embed φ) := by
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

/-- A bounded arithmetic definition is a bounded definition in `language`. -/
instance (priority := low) of_arithmetic {k : ℕ} {P : (Fin k → V) → Prop}
    [h : 𝚺ᴬ₀.Definable P] : level.Definable P := by
  obtain ⟨φ,hφ⟩ := h
  exact .mkPolarity _ (lift_bounded φ.sigma_prop)
    fun w ↦ hφ.iff.symm.trans (eval_embed φ.val w id).symm

/-- Induction for predicates definable by a bounded `language`-formula. -/
@[elab_as_elim]
lemma succ_induction [hV : V↓[language] ⊧* scheme] {P : V → Prop}
    (hP : level.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  classical
  let : Inhabited V := ⟨0⟩
  obtain ⟨φ,hφ⟩ := hP
  let ψ := (Rew.rewriteMap φ.val.idxOfFVar) ▹ φ.val
  have hp : ℬ[<, language].Hierarchy 𝚺 0 ψ := by simp [ψ]
  have h : V↓[language] ⊧ .univCl (succInd ψ) :=
    Theory.models (T := scheme) V ⟨ψ,hp,rfl⟩
  have aux (e : ℕ → V) : ψ.Eval ![0] e →
      (∀ x, ψ.Eval ![x] e → ψ.Eval ![x+1] e) → ∀ x, ψ.Eval ![x] e := by
    revert e
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using h
  have step : P 0 → (∀ x, P x → P (x+1)) → ∀ x, P x := by
    simpa [ψ, Semiformula.eval_rewriteMap, hφ.iff] using aux φ.val.enumerateFVar
  exact step zero succ

/-- The least number principle for predicates definable by a bounded `language`-formula. -/
lemma least_number [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[language] ⊧* scheme] {P : V → Prop}
    (hP : level.DefinablePred P) {x : V} (hx : P x) :
    ∃ y, P y ∧ ∀ z < y, ¬P z := by
  by_contra! no
  suffices ∀ a : V, ∀ z < a, ¬P z from this (x+1) x (by simp) hx
  apply succ_induction
  · have hn : level.DefinablePred (fun z ↦ ¬P z) :=
      .of_zero hP.notSigma
    have d := Bounding.HierarchySymbol.Definable.ball (ℬ := ℬ[<, language])
      (R := Semiformula.Operator.LT.lt) (by rfl)
      (P := fun (_ : Fin 1 → V) z ↦ ¬P z)
      (hn.retraction ![0]) (#0)
    exact d
  · simp
  · intro a ih z hz h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hz) with lt | rfl
    · exact ih z lt h
    · obtain ⟨w, hw, hp⟩ := no _ h
      exact ih w hw hp

end Language

section Models

instance : 𝗘𝗤 language ⪯ theory :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

lemma models_theory_iff (V : Type*) [ORingStructure V] [Oracle V] :
    V↓[language] ⊧* theory ↔ V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ ∧ V↓[language] ⊧* scheme := by
  have he : V↓[language] ⊧* 𝗘𝗤 language := inferInstance
  rw [theory, Semantics.ModelsSet.union_iff, Semantics.ModelsSet.union_iff,
    and_iff_right he]
  suffices V↓[language] ⊧* Theory.lMap embed 𝗜𝚺₀ ↔ V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ by rw [this]
  rw [FirstOrder.models_theory_iff, FirstOrder.models_theory_iff]
  constructor
  · intro h φ hφ
    exact (Semiformula.models_lMap (Φ := embed) (s₂ := expansion)).mp
      (h _ ⟨φ,hφ,rfl⟩)
  · rintro h _ ⟨φ,hφ,rfl⟩
    exact (Semiformula.models_lMap (Φ := embed) (s₂ := expansion)).mpr (h _ hφ)

/-- Every `language`-structure with equality is an arithmetic structure with an oracle. -/
private lemma unpack (M : Type*) (s : Tarski.Structure language M)
    [Tarski.Structure.Eq language M] :
    ∃ (_ : ORingStructure M) (_ : Oracle M), s = expansion := by
  let ops : ORingStructure M := {
    zero := s.func .zero ![]
    one := s.func .one ![]
    add := fun x y ↦ s.func .add ![x,y]
    mul := fun x y ↦ s.func .mul ![x,y]
    lt := fun x y ↦ s.rel (.old .lt) ![x,y] }
  let o : Oracle M := ⟨fun x y ↦ s.rel .query ![x,y]⟩
  use ops, o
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
        exact propext (Tarski.Structure.Eq.eq (L := language) (v 0) (v 1))

/-- `theory ⊢ σ` iff `σ` holds in every model of `𝗜𝚺₀` with an oracle satisfying `scheme`. -/
lemma provable_iff (σ : Sentence language) :
    theory ⊢ σ ↔ ∀ (V : Type) [ORingStructure V] [Oracle V]
      [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[language] ⊧* scheme], V↓[language] ⊧ σ := by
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

end Models

section Substitution

open Bounding.HierarchySymbol

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {k l : ℕ}

/-- A function bounded by an arithmetic term with a bounded `language`-definable graph. -/
structure FunctionGraph (f : (Fin k → V) → V) : Prop where
  bound : Bounded f
  graph : level.DefinableFunction f

namespace FunctionGraph

variable {f : (Fin k → V) → V} {P : (Fin k → V) → V → Prop}

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma rename (hf : FunctionGraph f) (ι : Fin k → Fin l) :
    FunctionGraph (fun v ↦ f (fun i ↦ v (ι i))) :=
  ⟨hf.bound.retraction ι, DefinableFunction.retraction hf.graph ι⟩

/-- Substituting a `FunctionGraph` function preserves definability. -/
lemma bind (hf : FunctionGraph f)
    (hp : level.Definable (fun w ↦ P (w ·.succ) (w 0))) :
    level.Definable (fun v ↦ P v (f v)) := by
  obtain ⟨t,ht⟩ := hf.bound.bounded
  have aux : level.Definable (fun v ↦
      ∃ z < (t.lMap embed).val v id + 1, z = f v ∧ P v z) := by
    have d := Definable.bexs (R := Semiformula.Operator.LT.lt) (ℬ := ℬ[<,language])
      (by rfl) (P := fun v z ↦ z = f v ∧ P v z)
      (hf.graph.and hp) ‘!!(t.lMap embed) + 1’
    simpa using d
  apply aux.of_iff
  intro v
  rw [val_embed]
  exact ⟨fun h ↦ ⟨f v, le_iff_lt_succ.mp (ht v), rfl, h⟩,
    by rintro ⟨z,_,rfl,h⟩; exact h⟩

/-- Substituting `FunctionGraph` functions for the first `n` coordinates preserves definability. -/
private lemma partial_subst {R : (Fin k → V) → Prop} (dR : level.Definable R)
    (n : ℕ) (hn : n ≤ k) (g : Fin k → (Fin l → V) → V) (hg : ∀ i, FunctionGraph (g i))
    (ι : ∀ i : Fin k, n ≤ i.val → Fin l) :
    level.Definable (fun v ↦ R (fun i ↦ if h : n ≤ i.val then v (ι i h) else g i v)) := by
  induction n generalizing l with
  | zero =>
    simpa using dR.retraction (fun i ↦ ι i (Nat.zero_le _))
  | succ n ih =>
    let j : Fin k := ⟨n,hn⟩
    let shift : ∀ i : Fin k, n ≤ i.val → Fin (l+1) :=
      fun i _ ↦ if h : n+1 ≤ i.val then (ι i h).succ else 0
    have d := ih (Nat.le_of_succ_le hn) _ (fun i ↦ (hg i).rename Fin.succ) shift
    refine ((hg j).bind (P := fun v z ↦
      R (fun i ↦ if h : n+1 ≤ i.val then v (ι i h) else if i = j then z else g i v)) ?_).of_iff ?_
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

lemma subst {R : (Fin k → V) → Prop} (dR : level.Definable R)
    {g : Fin k → (Fin l → V) → V} (hg : ∀ i, FunctionGraph (g i)) :
    level.Definable (fun v ↦ R (g · v)) := by
  have d := partial_subst dR k le_rfl g hg (fun i h ↦ (i.isLt.not_ge h).elim)
  apply d.of_iff
  intro v
  apply iff_of_eq
  apply congrArg R
  funext i
  simp [i.isLt.not_ge]

lemma comp {F : (Fin k → V) → V} (hF : FunctionGraph F)
    {g : Fin k → (Fin l → V) → V} (hg : ∀ i, FunctionGraph (g i)) :
    FunctionGraph (fun v ↦ F (g · v)) := by
  apply FunctionGraph.mk (hF.bound.comp (fun i ↦ (hg i).bound))
  have d := subst hF.graph (g := (· 0) :> fun i w ↦ g i (w ·.succ)) (by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨Bounded.var 0, Definable.equal' 0 1⟩
    | succ i => exact (hg i).rename Fin.succ)
  simpa using d

end FunctionGraph

end Substitution

section Rules

open Bounding.HierarchySymbol

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {k : ℕ}

namespace FunctionGraph

@[simp]
lemma var (i : Fin k) : FunctionGraph (fun v : Fin k → V ↦ v i) :=
  ⟨Bounded.var i, Definable.equal' 0 i.succ⟩

@[simp]
lemma const (c : V) : FunctionGraph (fun _ : Fin k → V ↦ c) :=
  ⟨Bounded.const c, of_arithmetic (h := (DefinableBoundedFunction.const c).right)⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma of_iff {f g : (Fin k → V) → V} (h : FunctionGraph f) (eq : ∀ v, f v = g v) :
    FunctionGraph g := by
  rw [← funext eq]
  exact h

lemma apply₁ {F : V → V} {f₁ : (Fin k → V) → V}
    [b : Bounded₁ F] [d : level.DefinableFunction₁ F]
    (h₁ : FunctionGraph f₁) :
    FunctionGraph (fun v ↦ F (f₁ v)) :=
  comp (F := fun u : Fin 1 → V ↦ F (u 0)) ⟨b,d⟩
    (g := ![f₁]) (by simp [*])

lemma pred₁ {P : V → Prop} {f₁ : (Fin k → V) → V}
    [d : level.DefinablePred P]
    (h₁ : FunctionGraph f₁) :
    level.Definable (fun v ↦ P (f₁ v)) :=
  subst d (g := ![f₁]) (by simp [*])

lemma apply₂ {F : V → V → V} {f₁ f₂ : (Fin k → V) → V}
    [b : Bounded₂ F] [d : level.DefinableFunction₂ F]
    (h₁ : FunctionGraph f₁) (h₂ : FunctionGraph f₂) :
    FunctionGraph (fun v ↦ F (f₁ v) (f₂ v)) :=
  comp (F := fun u : Fin 2 → V ↦ F (u 0) (u 1)) ⟨b,d⟩
    (g := ![f₁, f₂]) (by simp [Fin.forall_fin_succ, *])

lemma pred₂ {P : V → V → Prop} {f₁ f₂ : (Fin k → V) → V}
    [d : level.DefinableRel P]
    (h₁ : FunctionGraph f₁) (h₂ : FunctionGraph f₂) :
    level.Definable (fun v ↦ P (f₁ v) (f₂ v)) :=
  subst d (g := ![f₁, f₂]) (by simp [Fin.forall_fin_succ, *])

lemma apply₃ {F : V → V → V → V} {f₁ f₂ f₃ : (Fin k → V) → V}
    [b : Bounded₃ F] [d : level.DefinableFunction₃ F]
    (h₁ : FunctionGraph f₁) (h₂ : FunctionGraph f₂) (h₃ : FunctionGraph f₃) :
    FunctionGraph (fun v ↦ F (f₁ v) (f₂ v) (f₃ v)) :=
  comp (F := fun u : Fin 3 → V ↦ F (u 0) (u 1) (u 2)) ⟨b,d⟩
    (g := ![f₁, f₂, f₃]) (by simp [Fin.forall_fin_succ, *])

lemma pred₃ {P : V → V → V → Prop} {f₁ f₂ f₃ : (Fin k → V) → V}
    [d : level.DefinableRel₃ P]
    (h₁ : FunctionGraph f₁) (h₂ : FunctionGraph f₂) (h₃ : FunctionGraph f₃) :
    level.Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v)) :=
  subst d (g := ![f₁, f₂, f₃]) (by simp [Fin.forall_fin_succ, *])

lemma pred₄ {P : V → V → V → V → Prop} {f₁ f₂ f₃ f₄ : (Fin k → V) → V}
    [d : level.DefinableRel₄ P]
    (h₁ : FunctionGraph f₁) (h₂ : FunctionGraph f₂) (h₃ : FunctionGraph f₃)
    (h₄ : FunctionGraph f₄) :
    level.Definable (fun v ↦ P (f₁ v) (f₂ v) (f₃ v) (f₄ v)) :=
  subst d (g := ![f₁, f₂, f₃, f₄]) (by simp [Fin.forall_fin_succ, *])

variable {f : (Fin k → V) → V} {P : (Fin k → V) → V → Prop}

lemma all_lt (hf : FunctionGraph f)
    (hp : level.Definable (fun w ↦ P (w ·.succ) (w 0))) :
    level.Definable (fun v ↦ ∀ z < f v, P v z) := by
  apply hf.bind (P := fun v x ↦ ∀ z < x, P v z)
  have h := Definable.ball (ℬ := ℬ[<,language]) (R := Semiformula.Operator.LT.lt)
    (by rfl) (P := fun (w : Fin (k+1) → V) z ↦ P (w ·.succ) z)
    (by simpa using hp.retraction (0 :> (·.succ.succ))) #0
  exact h

lemma all_le (hf : FunctionGraph f)
    (hp : level.Definable (fun w ↦ P (w ·.succ) (w 0))) :
    level.Definable (fun v ↦ ∀ z ≤ f v, P v z) := by
  apply hf.bind (P := fun v x ↦ ∀ z ≤ x, P v z)
  have h := Definable.ball (ℬ := ℬ[<,language]) (R := Semiformula.Operator.LT.lt)
    (by rfl) (P := fun (w : Fin (k+1) → V) z ↦ P (w ·.succ) z)
    (by simpa using hp.retraction (0 :> (·.succ.succ))) ‘#0 + 1’
  simpa [lt_succ_iff_le] using h

lemma ex_lt (hf : FunctionGraph f)
    (hp : level.Definable (fun w ↦ P (w ·.succ) (w 0))) :
    level.Definable (fun v ↦ ∃ z < f v, P v z) := by
  apply hf.bind (P := fun v x ↦ ∃ z < x, P v z)
  have h := Definable.bexs (ℬ := ℬ[<,language]) (R := Semiformula.Operator.LT.lt)
    (by rfl) (P := fun (w : Fin (k+1) → V) z ↦ P (w ·.succ) z)
    (by simpa using hp.retraction (0 :> (·.succ.succ))) #0
  exact h

lemma ex_le (hf : FunctionGraph f)
    (hp : level.Definable (fun w ↦ P (w ·.succ) (w 0))) :
    level.Definable (fun v ↦ ∃ z ≤ f v, P v z) := by
  apply hf.bind (P := fun v x ↦ ∃ z ≤ x, P v z)
  have h := Definable.bexs (ℬ := ℬ[<,language]) (R := Semiformula.Operator.LT.lt)
    (by rfl) (P := fun (w : Fin (k+1) → V) z ↦ P (w ·.succ) z)
    (by simpa using hp.retraction (0 :> (·.succ.succ))) ‘#0 + 1’
  simpa [lt_succ_iff_le] using h

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma neg {A : (Fin k → V) → Prop} (d : level.Definable A) :
    level.Definable (fun v ↦ ¬A v) := .of_zero d.notSigma

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma implies {A B : (Fin k → V) → Prop} (da : level.Definable A) (db : level.Definable B) :
    level.Definable (fun v ↦ A v → B v) :=
  ((neg da).or db).of_iff (fun _ ↦ imp_iff_not_or)

attribute [aesop 5 (rule_sets := [Definability]) safe] apply₁ apply₂ apply₃
attribute [aesop 6 (rule_sets := [Definability]) safe] pred₁ pred₂ pred₃ pred₄
attribute [aesop 8 (rule_sets := [Definability]) safe] all_lt all_le ex_lt ex_le
attribute [aesop 9 (rule_sets := [Definability]) safe] neg implies

end FunctionGraph

abbrev Graph₁ (f : V → V) := FunctionGraph (k := 1) (fun v ↦ f (v 0))
abbrev Graph₂ (f : V → V → V) := FunctionGraph (k := 2) (fun v ↦ f (v 0) (v 1))
abbrev Graph₃ (f : V → V → V → V) := FunctionGraph (k := 3) (fun v ↦ f (v 0) (v 1) (v 2))

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] in
lemma iff_defined {A B : (Fin k → V) → Prop}
    (da : level.Definable A) (db : level.Definable B) :
    level.Definable (fun v ↦ A v ↔ B v) :=
  ((FunctionGraph.implies da db).and (FunctionGraph.implies db da)).of_iff
    (fun _ ↦ iff_iff_implies_and_implies)

attribute [aesop 1 (rule_sets := [Definability]) safe] iff_defined

end Rules

section Interpretation

variable {V : Type*} [ORingStructure V] [Oracle V] {ξ : Type*} {n k : ℕ}

/-- Every `language`-term evaluates as an arithmetic term. -/
private lemma arithmetic_term (t : Semiterm language ξ n) (e : ξ → V) :
    ∃ s : ArithmeticSemiterm V n, ∀ v : Fin n → V, s.val v id = t.val v e := by
  induction t with
  | bvar i => exact ⟨#i, fun _ ↦ rfl⟩
  | fvar i => exact ⟨&(e i), fun _ ↦ rfl⟩
  | func f t ih =>
    choose s hs using ih
    use .func f s
    intro v
    simp only [Semiterm.val_func', hs]
    rfl

private lemma atomic_defined (hR : 𝚺ᴬ₀.DefinableRel (rel : V → V → Prop))
    (r : Relation k) (t : Fin k → Semiterm language ξ n) (e : ξ → V) :
    𝚺ᴬ₀.Definable (fun v ↦ (Semiformula.rel (L := language) r t).Eval v e) := by
  choose s hs using fun i ↦ arithmetic_term (t i) e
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

/-- A bounded `language`-formula defines a `𝚺ᴬ₀` predicate if the oracle is `𝚺ᴬ₀`-definable. -/
lemma eliminate_oracle (hR : 𝚺ᴬ₀.DefinableRel (rel : V → V → Prop))
    {φ : Semiformula language ξ n} (hφ : ℬ[<, language].Hierarchy 𝚺 0 φ) (e : ξ → V) :
    𝚺ᴬ₀.Definable (fun v ↦ φ.Eval v e) := by
  replace hφ := Bounding.Hierarchy.zero_iff_bounded.mp hφ
  induction hφ with
  | verum | falsum => simp
  | rel => exact atomic_defined hR _ _ e
  | nrel =>
    rename_i _ _ r t
    apply (Bounding.HierarchySymbol.Definable.of_zero (ℌ := 𝚺ᴬ₀)
      (atomic_defined hR r t e).notSigma).of_iff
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

/-- An oracle with `𝚺ᴬ₀`-definable relation satisfies `scheme`. -/
lemma scheme_of_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (hR : 𝚺ᴬ₀.DefinableRel (rel : V → V → Prop)) : V↓[language] ⊧* scheme := by
  rw [FirstOrder.models_theory_iff]
  rintro _ ⟨φ,hφ,rfl⟩
  suffices ∀ e : ℕ → V, φ.Eval ![0] e →
      (∀ x, φ.Eval ![x] e → φ.Eval ![x+1] e) → ∀ x, φ.Eval ![x] e by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this
  intro e
  apply ISigma0.succ_induction (P := fun x ↦ φ.Eval ![x] e)
  apply (eliminate_oracle hR hφ e).of_iff
  intro v
  have hv : ![v 0] = v := by funext i; have : i = 0 := Subsingleton.elim _ _; subst i; rfl
  simp only [hv]

/-- Theorems of `theory` hold in every model of `𝗜𝚺₀` with a `𝚺ᴬ₀`-definable oracle. -/
lemma interpret [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {σ : Sentence language} (h : theory ⊢ σ)
    (hR : 𝚺ᴬ₀.DefinableRel (rel : V → V → Prop)) : V↓[language] ⊧ σ :=
  Theory.Proof.sound h ((models_theory_iff V).mpr ⟨inferInstance, scheme_of_definable hR⟩)

/-- `theory` is conservative over `𝗜𝚺₀` for arithmetic sentences. -/
lemma conservative (σ : ArithmeticSentence) : (theory ⊢ Semiformula.lMap embed σ) ↔ (𝗜𝚺₀ ⊢ σ) := by
  constructor
  · intro h
    apply Arithmetic.complete.{0}
    intro M _ _
    let : Oracle M := ⟨fun _ _ ↦ False⟩
    have empty : 𝚺ᴬ₀.DefinableRel (rel : M → M → Prop) := by
      change 𝚺ᴬ₀.Definable (fun _ : Fin 2 → M ↦ False)
      infer_instance
    exact (Semiformula.models_lMap (Φ := embed) (s₂ := expansion)).mp (interpret h empty)
  · intro h
    apply (provable_iff _).mpr
    intro M _ _ hM _
    exact (Semiformula.models_lMap (Φ := embed) (s₂ := expansion)).mpr (Theory.Proof.sound h hM)

end Interpretation

end FFL.FirstOrder.Arithmetic.Relativized
