module

public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Foundation.FirstOrder.Arithmetic.HFS.PRF
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.CourseOfValues

/-!
# Terms over `𝗜𝚺₁`-provably total functions

Terms whose function symbols are `𝚺ᴬ₁` graphs of `𝗜𝚺₁`-provably total functions, with their uniform
`𝚺ᴬ₁` graphs and their values in models of `𝗜𝚺₁`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- A `𝚺ᴬ₁` formula whose functionality `𝗜𝚺₁` proves, read as a function symbol. -/
structure TotalFunction (k : ℕ) where
  graph : 𝚺ᴬ₁.Semisentence (k + 1)
  provable_functionality : 𝗜𝚺₁ ⊢ functionality graph

/-- The language whose function symbols are the `𝗜𝚺₁`-provably total `𝚺ᴬ₁` graphs. -/
@[reducible]
def totalLanguage : Language where
  Func := TotalFunction
  Rel _ := PEmpty

/-- Terms in the language of total functions with `n` bound variables. -/
abbrev TotalTerm (n : ℕ) := Semiterm totalLanguage Empty n

namespace TotalFunction

variable {k : ℕ}

/-- The total function whose graph is `φ`, given a function it defines in each model. -/
def ofDefined (φ : 𝚺ᴬ₁.Semisentence (k + 1))
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      ∃ f : (Fin k → V) → V, 𝚺ᴬ₁.DefinedFunction f φ) : TotalFunction k where
  graph := φ
  provable_functionality := by
    apply complete
    intro V _ _
    apply (models_functionality φ).mpr
    intro v
    obtain ⟨f, hf⟩ := h V
    exact ⟨f v, by simp [hf.iff], by simp_all [hf.iff]⟩

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma exists_unique (f : TotalFunction k) (v : Fin k → V) :
    ∃ y, f.graph.val.Evalb (y :> v) ∧ ∀ z, f.graph.val.Evalb (z :> v) → z = y :=
  (models_functionality _).mp
    (consequence_iff'.mp (Theory.Proof.sound f.provable_functionality) V) v

/-- The value of a total function in a model of `𝗜𝚺₁`. -/
noncomputable def value (f : TotalFunction k) (v : Fin k → V) : V :=
  Classical.choose (f.exists_unique v)

lemma value_defined (f : TotalFunction k) : 𝚺ᴬ₁.DefinedFunction (f.value (V := V)) f.graph := by
  constructor
  intro v
  obtain ⟨y, x, rfl⟩ : ∃ y x, v = y :> x := ⟨v 0, _, (Fin.cons_self_tail v).symm⟩
  have := Classical.choose_spec (f.exists_unique x)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  grind [value]

lemma value_eq_of_defined {f : TotalFunction k} {g : (Fin k → V) → V}
    (hg : 𝚺ᴬ₁.DefinedFunction g f.graph) (v : Fin k → V) : f.value v = g v := by
  have h : f.graph.val.Evalb (g v :> v) := by simp [hg.iff]
  rw [(value_defined f).iff] at h
  simpa using h.symm

end TotalFunction

namespace TotalTerm

open TotalFunction

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n k : ℕ}

noncomputable instance : Tarski.Structure totalLanguage V where
  func _ f v := TotalFunction.value f v
  rel _ r _ := PEmpty.elim r

@[simp]
lemma func_eq (f : TotalFunction k) (v : Fin k → V) :
    Tarski.Structure.func (L := totalLanguage) f v = f.value v := rfl

/-- The `𝚺ᴬ₁` graph of a term, with the value as its first variable. -/
def graph (t : TotalTerm n) : 𝚺ᴬ₁.Semisentence (n + 1) :=
  match t with
  | #i => .mkSigma “y. y = !!#i.succ”
  | &x => x.elim
  | .func f v => compGraph f.graph fun j ↦ graph (v j)

lemma defined (t : TotalTerm n) :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin n → V ↦ t.valf v) t.graph := by
  induction t with
  | bvar i => exact .mk fun _ ↦ by simp [graph, Semiterm.val_bvar]
  | fvar x => exact x.elim
  | func f v ih =>
    exact (definedFunction_compGraph (value_defined f) ih).of_eq fun _ ↦ rfl

/-- The total function computed by a term. -/
def toFunction (t : TotalTerm n) : TotalFunction n :=
  ofDefined t.graph fun _ _ _ ↦ ⟨_, defined t⟩

lemma defined_of_eq {t : TotalTerm n} {f : (Fin n → V) → V} (h : ∀ v, t.valf v = f v) :
    𝚺ᴬ₁.DefinedFunction f t.toFunction.graph :=
  (defined t).of_eq h

@[simp]
lemma value_toFunction (t : TotalTerm n) (v : Fin n → V) : t.toFunction.value v = t.valf v :=
  value_eq_of_defined (f := t.toFunction) (defined t) v

end TotalTerm

/-! ### Primitive recursion -/

namespace TotalFunction

variable {k : ℕ}

/-- The blueprint of the recursion with base `g` and step `h`. -/
def precBlueprint (g : TotalFunction k) (h : TotalFunction (k + 2)) : PR.Blueprint k :=
  ⟨g.graph, h.graph.rew (Rew.subst (#0 :> #2 :> #1 :> (#·.succ.succ.succ)))⟩

/-- The construction of the recursion with base `g` and step `h`. -/
noncomputable def precConstruction (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (g : TotalFunction k) (h : TotalFunction (k + 2)) : PR.Construction V (precBlueprint g h) where
  zero := g.value
  succ v i z := h.value (i :> z :> v)
  zero_defined := value_defined g
  succ_defined := .mk fun v ↦ by
    simp [precBlueprint, Semiformula.eval_rew, Empty.eq_elim, (value_defined h).iff,
      Matrix.comp_vecCons']

/-- The function defined by primitive recursion on its first argument. -/
def prec (g : TotalFunction k) (h : TotalFunction (k + 2)) : TotalFunction (k + 1) :=
  ofDefined (precBlueprint g h).resultDef fun V _ _ ↦ ⟨_, (precConstruction V g h).result_defined⟩

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
  (g : TotalFunction k) (h : TotalFunction (k + 2))

lemma value_prec (v : Fin k → V) (n : V) :
    (prec g h).value (n :> v) = (precConstruction V g h).result v n := by
  simpa using value_eq_of_defined (f := prec g h) (precConstruction V g h).result_defined (n :> v)

@[simp]
lemma value_prec_zero (v : Fin k → V) : (prec g h).value (0 :> v) = g.value v := by
  simp [value_prec, precConstruction]

@[simp]
lemma value_prec_succ (v : Fin k → V) (n : V) :
    (prec g h).value ((n + 1) :> v) = h.value (n :> (prec g h).value (n :> v) :> v) := by
  simp [value_prec, precConstruction]

end TotalFunction

/-! ### Course-of-values recursion -/

namespace TotalFunction

variable {k : ℕ}

/-- The blueprint of the course-of-values recursion with step `h`. -/
def courseOfValuesBlueprint (h : TotalFunction (k + 2)) : CourseOfValues.Blueprint k :=
  ⟨h.graph.rew (Rew.subst (#0 :> #2 :> #1 :> (#·.succ.succ.succ)))⟩

/-- The construction of the course-of-values recursion with step `h`. -/
noncomputable def courseOfValuesConstruction (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (h : TotalFunction (k + 2)) : CourseOfValues.Construction V (courseOfValuesBlueprint h) where
  val v n T := h.value (n :> T :> v)
  val_defined := .mk fun v ↦ by
    simp [courseOfValuesBlueprint, Semiformula.eval_rew, Empty.eq_elim, (value_defined h).iff,
      Matrix.comp_vecCons']

/-- The function defined by course-of-values recursion on its first argument: `h` takes the
argument, the sequence of the values below it, and the parameters. -/
def courseOfValues (h : TotalFunction (k + 2)) : TotalFunction (k + 1) :=
  ofDefined (courseOfValuesBlueprint h).resultDef fun V _ _ ↦
    ⟨_, (courseOfValuesConstruction V h).result_defined⟩

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (h : TotalFunction (k + 2))

lemma value_courseOfValues (v : Fin k → V) (n : V) :
    (courseOfValues h).value (n :> v) = (courseOfValuesConstruction V h).result v n := by
  simpa using value_eq_of_defined (f := courseOfValues h)
    (courseOfValuesConstruction V h).result_defined (n :> v)

lemma value_courseOfValues_eq (v : Fin k → V) (n : V) :
    (courseOfValues h).value (n :> v) =
      h.value (n :> (courseOfValuesConstruction V h).table v n :> v) := by
  rw [value_courseOfValues, CourseOfValues.Construction.result_eq]
  rfl

lemma znth_courseOfValuesTable {v : Fin k → V} {m n : V} (hm : m < n) :
    znth ((courseOfValuesConstruction V h).table v n) m = (courseOfValues h).value (m :> v) := by
  rw [value_courseOfValues, CourseOfValues.Construction.znth_table _ hm]

end TotalFunction

/-! ### Basic symbols -/

namespace TotalFunction

/-- Addition. -/
def add : TotalFunction 2 :=
  ofDefined (.mkSigma “y x₁ x₂. y = x₁ + x₂”) fun _ _ _ ↦ ⟨fun v ↦ v 0 + v 1, .mk fun _ ↦ by simp⟩

/-- Multiplication. -/
def mul : TotalFunction 2 :=
  ofDefined (.mkSigma “y x₁ x₂. y = x₁ * x₂”) fun _ _ _ ↦ ⟨fun v ↦ v 0 * v 1, .mk fun _ ↦ by simp⟩

/-- The numeral `m`. -/
def numeral (m : ℕ) : TotalFunction 0 :=
  ofDefined (.mkSigma “y. y = ↑m”) fun _ _ _ ↦
    ⟨fun _ ↦ m, .mk fun _ ↦ by simp [numeral_eq_natCast]⟩

/-- Truncated subtraction. -/
def sub : TotalFunction 2 :=
  ofDefined (subDef.ofZero _) fun _ _ _ ↦ ⟨fun v ↦ v 0 - v 1, sub_defined.of_zero⟩

/-- `ifEq a b c d` is `c` if `a = b` and `d` otherwise. -/
def ifEq : TotalFunction 4 :=
  ofDefined (.mkSigma “y a b c d. (a = b ∧ y = c) ∨ (a ≠ b ∧ y = d)”) fun _ _ _ ↦
    ⟨fun v ↦ if v 0 = v 1 then v 2 else v 3, .mk fun v ↦ by by_cases h : v 1 = v 2 <;> simp [h]⟩

/-- `ifLt a b c d` is `c` if `a < b` and `d` otherwise. -/
def ifLt : TotalFunction 4 :=
  ofDefined (.mkSigma “y a b c d. (a < b ∧ y = c) ∨ (¬a < b ∧ y = d)”) fun _ _ _ ↦
    ⟨fun v ↦ if v 0 < v 1 then v 2 else v 3, .mk fun v ↦ by by_cases h : v 1 < v 2 <;> simp [h]⟩

end TotalFunction

namespace TotalTerm

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ} {b : Fin n → V} {e : Empty → V}

instance : Add (TotalTerm n) := ⟨fun t u ↦ .func TotalFunction.add ![t, u]⟩

instance : Sub (TotalTerm n) := ⟨fun t u ↦ .func TotalFunction.sub ![t, u]⟩

instance : Mul (TotalTerm n) := ⟨fun t u ↦ .func TotalFunction.mul ![t, u]⟩

/-- The numeral `m`. -/
def numeral (m : ℕ) : TotalTerm n := .func (TotalFunction.numeral m) ![]

/-- `ifEq a b t u` is `t` if `a = b` and `u` otherwise. -/
def ifEq (a b t u : TotalTerm n) : TotalTerm n := .func TotalFunction.ifEq ![a, b, t, u]

/-- `ifLt a b t u` is `t` if `a < b` and `u` otherwise. -/
def ifLt (a b t u : TotalTerm n) : TotalTerm n := .func TotalFunction.ifLt ![a, b, t, u]

lemma val_func_of_defined {k : ℕ} {f : TotalFunction k} {g : (Fin k → V) → V}
    (hg : 𝚺ᴬ₁.DefinedFunction g f.graph) (v : Fin k → TotalTerm n) :
    (Semiterm.func f v).val b e = g fun i ↦ (v i).val b e :=
  TotalFunction.value_eq_of_defined hg _

@[simp]
lemma val_add (t u : TotalTerm n) : (t + u).val b e = t.val b e + u.val b e :=
  val_func_of_defined (g := fun v ↦ v 0 + v 1)
    (.mk fun _ ↦ by simp [TotalFunction.add, TotalFunction.ofDefined]) _

@[simp]
lemma val_mul (t u : TotalTerm n) : (t * u).val b e = t.val b e * u.val b e :=
  val_func_of_defined (g := fun v ↦ v 0 * v 1)
    (.mk fun _ ↦ by simp [TotalFunction.mul, TotalFunction.ofDefined]) _

@[simp]
lemma val_numeral (m : ℕ) : (numeral m : TotalTerm n).val b e = m :=
  val_func_of_defined (g := fun _ ↦ (m : V))
    (.mk fun _ ↦ by simp [TotalFunction.numeral, TotalFunction.ofDefined, numeral_eq_natCast]) _

@[simp]
lemma val_sub (t u : TotalTerm n) : (t - u).val b e = t.val b e - u.val b e :=
  val_func_of_defined (g := fun v ↦ v 0 - v 1) sub_defined.of_zero _

@[simp]
lemma val_ifEq (a c t u : TotalTerm n) :
    (ifEq a c t u).val b e = if a.val b e = c.val b e then t.val b e else u.val b e :=
  val_func_of_defined (g := fun v ↦ if v 0 = v 1 then v 2 else v 3)
    (.mk fun v ↦ by
      by_cases h : v 1 = v 2 <;> simp [TotalFunction.ifEq, TotalFunction.ofDefined, h]) _

@[simp]
lemma val_ifLt (a c t u : TotalTerm n) :
    (ifLt a c t u).val b e = if a.val b e < c.val b e then t.val b e else u.val b e :=
  val_func_of_defined (g := fun v ↦ if v 0 < v 1 then v 2 else v 3)
    (.mk fun v ↦ by
      by_cases h : v 1 < v 2 <;> simp [TotalFunction.ifLt, TotalFunction.ofDefined, h]) _

end TotalTerm

end FFL.FirstOrder.Arithmetic
