module

public import AlphaCentauri.ToMathlib.Computability.PrimrecCode.Arithmetic
public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Foundation.FirstOrder.Arithmetic.HFS.PRF

/-!
# Primitive recursive codes in models of `𝗜𝚺₁`

Each code of a primitive recursive function has a `𝚺ᴬ₁` graph, defined by recursion on the code,
which defines a total function in every model of `𝗜𝚺₁`.
-/

@[expose] public section

namespace PrimrecCode

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bounding Bounding.HierarchySymbol

variable {k : ℕ}

/-- The `𝚺ᴬ₁` graph of the function coded by `e`, with the value as its first variable. -/
def graph : {k : ℕ} → PrimrecCode k → 𝚺ᴬ₁.Semisentence (k + 1)
  | _, zero => .mkSigma “y. y = 0”
  | _, succ => .mkSigma “y x. y = x + 1”
  | _, proj i => .mkSigma “y. y = !!#i.succ”
  | _, comp g h => compGraph g.graph fun j ↦ (h j).graph
  | _, prec g h => PR.Blueprint.resultDef
      ⟨g.graph, h.graph.rew (Rew.subst (#0 :> #2 :> #1 :> (#·.succ.succ.succ)))⟩

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- In a model of `𝗜𝚺₁`, the graph of a code defines a total function.
- [HP98, Theorem I.1.54] -/
lemma exists_definedFunction_graph (e : PrimrecCode k) :
    ∃ f : (Fin k → V) → V, 𝚺ᴬ₁.DefinedFunction f e.graph := by
  induction e with
  | zero => exact ⟨fun _ ↦ 0, .mk fun _ ↦ by simp [graph]⟩
  | succ => exact ⟨fun v ↦ v 0 + 1, .mk fun _ ↦ by simp [graph]⟩
  | proj i => exact ⟨fun v ↦ v i, .mk fun _ ↦ by simp [graph]⟩
  | comp g h ihg ihh =>
    obtain ⟨f, hf⟩ := ihg
    choose F hF using ihh
    exact ⟨_, definedFunction_compGraph hf hF⟩
  | prec g h ihg ihh =>
    obtain ⟨f, hf⟩ := ihg
    obtain ⟨F, hF⟩ := ihh
    let c : PR.Construction V
        ⟨g.graph, h.graph.rew (Rew.subst (#0 :> #2 :> #1 :> (#·.succ.succ.succ)))⟩ :=
      { zero := f
        succ v i z := F (i :> z :> v)
        zero_defined := hf
        succ_defined := .mk fun v ↦ by
          simp [Semiformula.eval_rew, Empty.eq_elim, hF.iff, Matrix.comp_vecCons'] }
    exact ⟨_, c.result_defined⟩

variable (V) in
/-- The function coded by `e` in a model of `𝗜𝚺₁`. -/
noncomputable def value (e : PrimrecCode k) : (Fin k → V) → V :=
  Classical.choose (exists_definedFunction_graph e)

lemma value_defined (e : PrimrecCode k) : 𝚺ᴬ₁.DefinedFunction (value V e) e.graph :=
  Classical.choose_spec (exists_definedFunction_graph e)

lemma value_eq_of_defined {e : PrimrecCode k} {f : (Fin k → V) → V}
    (hf : 𝚺ᴬ₁.DefinedFunction f e.graph) (v : Fin k → V) : value V e v = f v := by
  have h : e.graph.val.Evalb (f v :> v) := by simp [hf.iff]
  rw [(value_defined e).iff] at h
  simpa using h.symm

@[simp]
lemma value_zero (v : Fin 0 → V) : value V zero v = 0 :=
  value_eq_of_defined (f := fun _ ↦ 0) (.mk fun _ ↦ by simp [graph]) v

@[simp]
lemma value_succ (v : Fin 1 → V) : value V succ v = v 0 + 1 :=
  value_eq_of_defined (f := fun v ↦ v 0 + 1) (.mk fun _ ↦ by simp [graph]) v

@[simp]
lemma value_proj (i : Fin k) (v : Fin k → V) : value V (proj i) v = v i :=
  value_eq_of_defined (f := fun v ↦ v i) (.mk fun _ ↦ by simp [graph]) v

@[simp]
lemma value_comp {m} (g : PrimrecCode m) (h : Fin m → PrimrecCode k) (v : Fin k → V) :
    value V (comp g h) v = value V g fun j ↦ value V (h j) v :=
  value_eq_of_defined (f := fun v ↦ value V g fun j ↦ value V (h j) v)
    (definedFunction_compGraph (value_defined g) fun j ↦ value_defined (h j)) v

section prec

variable (g : PrimrecCode k) (h : PrimrecCode (k + 2))

private noncomputable def precConstruction : PR.Construction V
    ⟨g.graph, h.graph.rew (Rew.subst (#0 :> #2 :> #1 :> (#·.succ.succ.succ)))⟩ where
  zero := value V g
  succ v i z := value V h (i :> z :> v)
  zero_defined := value_defined g
  succ_defined := .mk fun v ↦ by
    simp [Semiformula.eval_rew, Empty.eq_elim, (value_defined h).iff, Matrix.comp_vecCons']

private lemma value_prec_eq (v : Fin k → V) (n : V) :
    value V (prec g h) (n :> v) = (precConstruction g h).result v n := by
  simpa using value_eq_of_defined (e := prec g h) (precConstruction g h).result_defined (n :> v)

@[simp]
lemma value_prec_zero (v : Fin k → V) : value V (prec g h) (0 :> v) = value V g v := by
  rw [value_prec_eq]
  simp [precConstruction]

@[simp]
lemma value_prec_succ (v : Fin k → V) (n : V) :
    value V (prec g h) ((n + 1) :> v) = value V h (n :> value V (prec g h) (n :> v) :> v) := by
  rw [value_prec_eq, value_prec_eq]
  simp [precConstruction]

/-- A `𝚺ᴬ₁`-definable function satisfying the recursion equations of `prec g h` is its value. -/
lemma value_prec_eq_of_definable {f : (Fin (k + 1) → V) → V} (hf : 𝚺ᴬ₁.DefinableFunction f)
    (zero : ∀ v, f (0 :> v) = value V g v)
    (succ : ∀ v n, f ((n + 1) :> v) = value V h (n :> f (n :> v) :> v)) (v : Fin (k + 1) → V) :
    value V (prec g h) v = f v := by
  rw [← Matrix.cons_head_tail v]
  induction Matrix.vecHead v using ISigma1.sigma1_succ_induction
  · have hd {F : (Fin (k + 1) → V) → V} (hF : 𝚺ᴬ₁.DefinableFunction F) :
        𝚺ᴬ₁.DefinableFunction fun u : Fin 1 → V ↦ F (u 0 :> Matrix.vecTail v) :=
      (hF.retractiont (#0 :> fun j ↦ &(Matrix.vecTail v j))).of_eq _ fun u ↦ by
        congr 1
        funext i
        cases i using Fin.cases <;> simp
    exact Definable.comp₂ (P := Eq) (hd (value_defined _).to_definable) (hd hf)
  case zero => simp [zero]
  case succ n ih => simp [succ, ih]

end prec

/-- In the standard model, the function coded by `e` is `e.eval`. -/
lemma value_nat : {k : ℕ} → (e : PrimrecCode k) → (v : Fin k → ℕ) → value ℕ e v = e.eval v
  | _, zero, _ => by simp
  | _, succ, _ => by simp
  | _, proj _, _ => by simp
  | _, comp g h, v => by simp [value_nat g, value_nat (h _)]
  | _, prec g h, v => by
    rw [← Matrix.cons_head_tail v]
    induction Matrix.vecHead v with
    | zero => simp [value_nat g]
    | succ n ih => simp [value_nat h, ih]

private lemma value_comp_swap (g : PrimrecCode 2) (v : Fin 2 → V) :
    value V (comp g ![proj 1, proj 0]) v = value V g ![v 1, v 0] := by
  simp [Matrix.fun_eq_vec_two (fun j ↦ value V (![proj 1, proj 0] j) v)]

@[simp]
lemma value_add (v : Fin 2 → V) : value V add v = v 0 + v 1 := by
  rw [add, value_comp_swap]
  exact value_prec_eq_of_definable (proj 0) (comp succ ![proj 1]) (f := fun v ↦ v 1 + v 0)
    (by definability) (by simp) (by simp [add_assoc]) _

@[simp]
lemma value_mul (v : Fin 2 → V) : value V mul v = v 0 * v 1 := by
  rw [mul, value_comp_swap]
  exact value_prec_eq_of_definable (comp zero ![]) (comp add ![proj 1, proj 2])
    (f := fun v ↦ v 1 * v 0) (by definability) (by simp) (by simp [mul_add]) _

@[simp]
lemma value_pred (v : Fin 1 → V) : value V pred v = v 0 - 1 := by
  rw [← Matrix.cons_head_tail v, Matrix.vecTail, Subsingleton.elim (v ∘ Fin.succ) ![]]
  rcases zero_or_succ (Matrix.vecHead v) with h | ⟨b, h⟩ <;> simp [pred, h]

@[simp]
lemma value_tsub (v : Fin 2 → V) : value V tsub v = v 0 - v 1 := by
  rw [tsub, value_comp_swap]
  exact value_prec_eq_of_definable (proj 0) (comp pred ![proj 1]) (f := fun v ↦ v 1 - v 0)
    (by definability) (by simp) (by simp [Arithmetic.sub_sub]) _

end PrimrecCode
