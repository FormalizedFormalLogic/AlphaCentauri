module

public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Foundation.FirstOrder.Arithmetic.HFS.PRF
public import Foundation.FirstOrder.Arithmetic.HFS.Vec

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
def totalLanguage : Language where
  Func := TotalFunction
  Rel _ := PEmpty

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

/-! ### Basic symbols -/

namespace TotalFunction

/-- The constant `0`. -/
def zero : TotalFunction 0 :=
  ofDefined (.mkSigma “y. y = 0”) fun _ _ _ ↦ ⟨fun _ ↦ 0, .mk fun _ ↦ by simp⟩

/-- The constant `1`. -/
def one : TotalFunction 0 :=
  ofDefined (.mkSigma “y. y = 1”) fun _ _ _ ↦ ⟨fun _ ↦ 1, .mk fun _ ↦ by simp⟩

/-- Addition. -/
def add : TotalFunction 2 :=
  ofDefined (.mkSigma “y x₁ x₂. y = x₁ + x₂”) fun _ _ _ ↦ ⟨fun v ↦ v 0 + v 1, .mk fun _ ↦ by simp⟩

/-- Truncated subtraction. -/
def sub : TotalFunction 2 :=
  ofDefined (subDef.ofZero _) fun _ _ _ ↦ ⟨fun v ↦ v 0 - v 1, sub_defined.of_zero⟩

/-- `ifEq a b c d` is `c` if `a = b` and `d` otherwise. -/
def ifEq : TotalFunction 4 :=
  ofDefined (.mkSigma “y a b c d. (a = b ∧ y = c) ∨ (a ≠ b ∧ y = d)”) fun _ _ _ ↦
    ⟨fun v ↦ if v 0 = v 1 then v 2 else v 3, .mk fun v ↦ by by_cases h : v 1 = v 2 <;> simp [h]⟩

/-- Pairing. -/
def pair : TotalFunction 2 :=
  ofDefined (pairDef.ofZero _) fun _ _ _ ↦ ⟨fun v ↦ ⟪v 0, v 1⟫, pair_defined.of_zero⟩

/-- The first projection of pairing. -/
def pi₁ : TotalFunction 1 :=
  ofDefined (pi₁Def.ofZero _) fun _ _ _ ↦ ⟨fun v ↦ π₁ (v 0), pi₁_defined.of_zero⟩

/-- The second projection of pairing. -/
def pi₂ : TotalFunction 1 :=
  ofDefined (pi₂Def.ofZero _) fun _ _ _ ↦ ⟨fun v ↦ π₂ (v 0), pi₂_defined.of_zero⟩

/-- The head of a vector. -/
def fstIdx : TotalFunction 1 :=
  ofDefined (fstIdxDef.ofZero _) fun _ _ _ ↦
    ⟨fun v ↦ Arithmetic.fstIdx (v 0), fstIdx_defined.of_zero⟩

/-- The tail of a vector. -/
def sndIdx : TotalFunction 1 :=
  ofDefined (sndIdxDef.ofZero _) fun _ _ _ ↦
    ⟨fun v ↦ Arithmetic.sndIdx (v 0), sndIdx_defined.of_zero⟩

/-- Adjoining an element to a vector. -/
def adjoin : TotalFunction 2 :=
  ofDefined (adjoinDef.ofZero _) fun _ _ _ ↦ ⟨fun v ↦ v 0 ∷ v 1, adjoin_defined.of_zero⟩

end TotalFunction

namespace TotalTerm

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ} {b : Fin n → V} {e : Empty → V}

instance : Zero (TotalTerm n) := ⟨.func TotalFunction.zero ![]⟩

instance : One (TotalTerm n) := ⟨.func TotalFunction.one ![]⟩

instance : Add (TotalTerm n) := ⟨fun t u ↦ .func TotalFunction.add ![t, u]⟩

instance : Sub (TotalTerm n) := ⟨fun t u ↦ .func TotalFunction.sub ![t, u]⟩

/-- `ifEq a b t u` is `t` if `a = b` and `u` otherwise. -/
def ifEq (a b t u : TotalTerm n) : TotalTerm n := .func TotalFunction.ifEq ![a, b, t, u]

def pair (t u : TotalTerm n) : TotalTerm n := .func TotalFunction.pair ![t, u]

def pi₁ (t : TotalTerm n) : TotalTerm n := .func TotalFunction.pi₁ ![t]

def pi₂ (t : TotalTerm n) : TotalTerm n := .func TotalFunction.pi₂ ![t]

def fstIdx (t : TotalTerm n) : TotalTerm n := .func TotalFunction.fstIdx ![t]

def sndIdx (t : TotalTerm n) : TotalTerm n := .func TotalFunction.sndIdx ![t]

def adjoin (t u : TotalTerm n) : TotalTerm n := .func TotalFunction.adjoin ![t, u]

lemma val_func_of_defined {k : ℕ} {f : TotalFunction k} {g : (Fin k → V) → V}
    (hg : 𝚺ᴬ₁.DefinedFunction g f.graph) (v : Fin k → TotalTerm n) :
    (Semiterm.func f v).val b e = g fun i ↦ (v i).val b e :=
  TotalFunction.value_eq_of_defined hg _

@[simp]
lemma val_zero : (0 : TotalTerm n).val b e = 0 :=
  val_func_of_defined (g := fun _ ↦ 0)
    (.mk fun _ ↦ by simp [TotalFunction.zero, TotalFunction.ofDefined]) _

@[simp]
lemma val_one : (1 : TotalTerm n).val b e = 1 :=
  val_func_of_defined (g := fun _ ↦ 1)
    (.mk fun _ ↦ by simp [TotalFunction.one, TotalFunction.ofDefined]) _

@[simp]
lemma val_add (t u : TotalTerm n) : (t + u).val b e = t.val b e + u.val b e :=
  val_func_of_defined (g := fun v ↦ v 0 + v 1)
    (.mk fun _ ↦ by simp [TotalFunction.add, TotalFunction.ofDefined]) _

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
lemma val_pair (t u : TotalTerm n) : (pair t u).val b e = ⟪t.val b e, u.val b e⟫ :=
  val_func_of_defined (g := fun v ↦ ⟪v 0, v 1⟫) pair_defined.of_zero _

@[simp]
lemma val_pi₁ (t : TotalTerm n) : (pi₁ t).val b e = π₁ (t.val b e) :=
  val_func_of_defined (g := fun v ↦ π₁ (v 0)) pi₁_defined.of_zero _

@[simp]
lemma val_pi₂ (t : TotalTerm n) : (pi₂ t).val b e = π₂ (t.val b e) :=
  val_func_of_defined (g := fun v ↦ π₂ (v 0)) pi₂_defined.of_zero _

@[simp]
lemma val_fstIdx (t : TotalTerm n) : (fstIdx t).val b e = Arithmetic.fstIdx (t.val b e) :=
  val_func_of_defined (g := fun v ↦ Arithmetic.fstIdx (v 0)) fstIdx_defined.of_zero _

@[simp]
lemma val_sndIdx (t : TotalTerm n) : (sndIdx t).val b e = Arithmetic.sndIdx (t.val b e) :=
  val_func_of_defined (g := fun v ↦ Arithmetic.sndIdx (v 0)) sndIdx_defined.of_zero _

@[simp]
lemma val_adjoin (t u : TotalTerm n) : (adjoin t u).val b e = t.val b e ∷ u.val b e :=
  val_func_of_defined (g := fun v ↦ v 0 ∷ v 1) adjoin_defined.of_zero _

end TotalTerm

end FFL.FirstOrder.Arithmetic
