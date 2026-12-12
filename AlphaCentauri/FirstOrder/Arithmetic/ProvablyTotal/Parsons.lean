module

public import AlphaCentauri.FirstOrder.LK.Induction.Forcing
public import AlphaCentauri.FirstOrder.LK.Induction.Witnessing
public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Definability
public import Foundation.FirstOrder.Arithmetic.ISigma1.Function
public import Mathlib.Computability.Ackermann

/-!
# Parsons' theorem

The `𝗜𝚺₁`-provably total functions are the primitive recursive functions.

- [Bus98A, Theorem 3.1.1, Section 3.1.3]
- [HP98, Theorem I.1.54, Lemma I.1.55, Corollary IV.3.7]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open Arithmetic Bounding.HierarchySymbol

variable {k : ℕ}

namespace Arithmetic

open ArithmeticTheory

/-! ## From a proof of totality to an anchored derivation -/

namespace LKI.Canonical

open LK.Derivation Rewriting

variable {k : ℕ} {φ : 𝚺ᴬ₁.Semisentence (k + 1)}

/-- The graph of `φ` at the free variables `&0 … &(k-1)` is a block of existential quantifiers over
a bounded formula. -/
lemma prenexBlock_embSubsts_exs (hφ : ℬ[<, ℒₒᵣ].PrenexBlock 𝚺 φ.val) :
    ℬ[<, ℒₒᵣ].PrenexBlock 𝚺
      (Rew.embSubsts (fun i : Fin k ↦ (&i : ArithmeticTerm ℕ)) ▹ (∃¹ φ.val)) :=
  Bounding.PrenexBlock.rew _ hφ.exs

/-- A proof of totality in `𝗜𝚺₁` becomes an anchored derivation of the graph of `φ` at the
free variables `&0 … &(k-1)`.

- [Bus98A, Section 3.1.3] -/
theorem nonempty_anchored_instance_of_provable_totality (h : 𝗜𝚺₁ ⊢ isProvablyTotal φ) :
    ⊢ᴸᴷᴵ[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1,
      fun ψ ↦ ℬ[<, ℒₒᵣ].PrenexBlock 𝚺 ψ ∨ ℬ[<, ℒₒᵣ].PrenexBlock 𝚷 ψ]
      ⦃Rew.embSubsts (fun i : Fin k ↦ (&i : ArithmeticTerm ℕ)) ▹ (∃¹ φ.val)⦄ := by
  obtain ⟨Δ, hΔ, ⟨d⟩⟩ := Theory.Proof.provable_iff.mp h
  have dcut : ⊢ᴸᴷ¹ ⦃Rew.embSubsts (fun i : Fin k ↦ (&i : ArithmeticTerm ℕ)) ▹ (∃¹ φ.val)⦄
      + ∼LK.Sequent.embed Δ :=
    (cut (φ := (isProvablyTotal φ : ArithmeticProposition)) (Γ := ∼LK.Sequent.embed Δ)
      (Δ := ⦃Rew.embSubsts (fun i : Fin k ↦ (&i : ArithmeticTerm ℕ)) ▹ (∃¹ φ.val)⦄)
      (d.cast (by simp [add_comm]))
      ((specializeMany (∃¹ φ.val) fun i ↦ &i).cast
        (by simp [isProvablyTotal, add_comm]))).cast (by simp [add_comm])
  exact nonempty_anchored_of_derivation
    (fun _ hη _ ↦ .inl (Bounding.PrenexBlock.rew _ hη.prenexBlock))
    (fun τ hτ ↦ .inr (Bounding.PrenexBlock.rew _ (PeanoMinus.prenexBlock τ hτ))) hΔ dcut

end LKI.Canonical

/-! ## Recovering the value by a bounded search -/

section

open Rewriting LKI LKI.Canonical

variable {k : ℕ} {f : (Fin k → ℕ) → ℕ} {φ : 𝚺ᴬ₁.Semisentence (k + 1)}

/-- Substituting terms with free variables into a sentence reads the values of those terms as the
assignment to the bound variables. -/
private lemma evalBound_embSubsts {n : ℕ} {χ : ArithmeticSemisentence n}
    {w : Fin n → ArithmeticTerm ℕ} {ε : ℕ → ℕ} {b : ℕ} :
    EvalBound ![] ε b (Rew.embSubsts w ▹ χ) ↔
      EvalBound (fun i ↦ Semiterm.val ![] ε (w i)) Empty.elim b χ := by
  rw [evalBound_rew]
  simp [Function.comp_def, Empty.eq_elim]

/-- The graph of `φ` at the free variables `&0 … &(k-1)` is approximated by the graph at the
arguments themselves. -/
private lemma evalBound_instance {v : Fin k → ℕ} {b : ℕ} :
    EvalBound ![] ((List.ofFn v).getD · 0) b
        (Rew.embSubsts (fun i : Fin k ↦ (&i : ArithmeticTerm ℕ)) ▹ (∃¹ φ.val)) ↔
      ∃ y < b, EvalBound (y :> v) Empty.elim b φ.val := by
  rw [evalBound_embSubsts]
  simp

/-- The graph of `φ` with the value at `&0` and the arguments at `&1 … &k` is approximated by the
graph at the value and the arguments themselves. -/
private lemma evalBound_graph {v : Fin k → ℕ} {y b : ℕ} :
    EvalBound ![] ((y :: List.ofFn v).getD · 0) b
        (Rew.embSubsts (&0 :> fun i : Fin k ↦ (&i.succ : ArithmeticTerm ℕ)) ▹ φ.val) ↔
      EvalBound (y :> v) Empty.elim b φ.val := by
  have e : (fun j : Fin (k + 1) ↦ Semiterm.val ![] ((y :: List.ofFn v).getD · 0)
      ((&0 :> fun i : Fin k ↦ (&i.succ : ArithmeticTerm ℕ)) j)) = y :> v := by
    funext j; cases j using Fin.cases <;> simp
  rw [evalBound_embSubsts, e]

/-- A `𝗜𝚺₁`-proof of totality yields a primitive recursive bound on the witness of the graph.

- [Bus98A, Section 3.1.3] -/
private lemma exists_primrec_bound (hφ : ℬ[<, ℒₒᵣ].PrenexBlock 𝚺 φ.val)
    (h : 𝗜𝚺₁ ⊢ isProvablyTotal φ) :
    ∃ g : List ℕ → ℕ → ℕ, Primrec₂ g ∧ ∀ v : Fin k → ℕ,
      ∃ y < g (List.ofFn v) 0, EvalBound (y :> v) Empty.elim (g (List.ofFn v) 0) φ.val := by
  obtain ⟨d, hd⟩ := Classical.choice (nonempty_anchored_instance_of_provable_totality h)
  obtain ⟨g, hg, H⟩ := exists_witnesses d hd
    (by simpa using Or.inl (prenexBlock_embSubsts_exs hφ))
  refine ⟨g, hg, fun v ↦ ?_⟩
  obtain ⟨χ, hχ, -, hbnd⟩ := H (List.ofFn v) 0 fun ψ hψ hn ↦ by
    rw [Multiset.mem_singleton.mp hψ] at hn
    exact absurd (prenexBlock_embSubsts_exs hφ) hn
  rw [Multiset.mem_singleton.mp hχ] at hbnd
  exact evalBound_instance.mp hbnd

/-- Every function defined by a graph that is a block of existential quantifiers over a bounded
formula, whose totality `𝗜𝚺₁` proves, is primitive recursive.

- [Bus98A, Theorem 3.1.1]
- [HP98, Corollary IV.3.7] -/
theorem primrec_of_isProvablyTotal (hφ : ℬ[<, ℒₒᵣ].PrenexBlock 𝚺 φ.val)
    (hf : Bounding.HierarchySymbol.DefinedFunction (V := ℕ) f φ) (h : 𝗜𝚺₁ ⊢ isProvablyTotal φ) :
    Primrec fun v : List.Vector ℕ k ↦ f v.get := by
  classical
  obtain ⟨g, hg, hgb⟩ := exists_primrec_bound hφ h
  set χ : ArithmeticProposition :=
    Rew.embSubsts (&0 :> fun i : Fin k ↦ (&i.succ : ArithmeticTerm ℕ)) ▹ φ.val
  have huniq : ∀ (v : Fin k → ℕ) (b y : ℕ),
      EvalBound ![] ((y :: List.ofFn v).getD · 0) b χ → y = f v := fun v b y hy ↦ by
    simpa using hf.iff.mp (eval_of_evalBound (evalBound_graph.mp hy))
  have hval : ∀ v : Fin k → ℕ,
      maxBelow (fun y ↦ if EvalBound ![] ((y :: List.ofFn v).getD · 0) (g (List.ofFn v) 0) χ
        then y else 0) (g (List.ofFn v) 0) = f v := fun v ↦ by
    obtain ⟨y, hy, hby⟩ := hgb v
    obtain rfl := huniq v _ y (evalBound_graph.mpr hby)
    exact maxBelow_ite_eq (evalBound_graph.mpr hby) hy (huniq v _)
  have hB : Primrec fun w : List.Vector ℕ k ↦ g w.toList 0 := by primrec
  have hstep : Primrec₂ fun (w : List.Vector ℕ k) (y : ℕ) ↦
      if EvalBound ![] ((y :: w.toList).getD · 0) (g w.toList 0) χ then y else 0 := by
    have := Bounding.PrenexBlock.rew
      (Rew.embSubsts (&0 :> fun i : Fin k ↦ (&i.succ : ArithmeticTerm ℕ))) hφ
    primrec
  refine (primrec_maxBelow hstep hB).of_eq fun w ↦ ?_
  have e : List.ofFn w.get = w.toList := by
    rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  rw [← e]
  exact hval w.get

/-- `primrec_of_isProvablyTotal`, in `Nat.Primrec'` form.

- [Bus98A, Theorem 3.1.1]
- [HP98, Corollary IV.3.7] -/
theorem primrec'_of_isProvablyTotal (hφ : ℬ[<, ℒₒᵣ].PrenexBlock 𝚺 φ.val)
    (hf : Bounding.HierarchySymbol.DefinedFunction (V := ℕ) f φ) (h : 𝗜𝚺₁ ⊢ isProvablyTotal φ) :
    Nat.Primrec' fun v : List.Vector ℕ k ↦ f v.get :=
  Nat.Primrec'.prim_iff.mpr (primrec_of_isProvablyTotal hφ hf h)

end

/-! ## Normalising the graph to a strict `𝚺ᴬ₁` formula -/

section

open _root_.FFL.Entailment

/-- The reading of a provable equivalence of graph formulas in a model. -/
private lemma models_allClosure_iff_evalb {k : ℕ} {φ ψ : ArithmeticSemisentence (k + 1)}
    {V : Type*} [ORingStructure V] :
    V↓[ℒₒᵣ] ⊧ (∀¹* (φ 🡘 ψ) : ArithmeticSentence) ↔
      ∀ v : Fin (k + 1) → V, φ.Evalb v ↔ ψ.Evalb v := by
  simp [models_iff]

/-- An `𝗜𝚺₁`-provably total function has a strict `𝚺ᴬ₁` graph whose totality `𝗜𝚺₁` proves.
- [HP98, Theorem I.2.5(3), Lemma I.2.9] -/
theorem exists_prenexHierarchy_isProvablyTotal {k : ℕ} {f : (Fin k → ℕ) → ℕ}
    (h : 𝗜𝚺₁.IsProvablyTotalFunction f) :
    ∃ φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty (k + 1),
      Bounding.HierarchySymbol.DefinedFunction (V := ℕ) f (.mkSigma φ.val φ.val_hierarchy) ∧
        𝗜𝚺₁ ⊢ isProvablyTotal (.mkSigma φ.val φ.val_hierarchy) := by
  have : 𝗕𝚺₁ ⪯ 𝗜𝚺₁ := BSigma_weakerThan_ISigma
  obtain ⟨φ, hf, h⟩ := isProvablyTotalFunction_iff.mp h
  obtain ⟨ψ, hprov⟩ := exists_prenex_of_hierarchy 𝗜𝚺₁ φ.sigma_prop
  have heval : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      ∀ v : Fin (k + 1) → V, φ.val.Evalb v ↔ ψ.val.Evalb v := fun V _ _ ↦
    models_allClosure_iff_evalb.mp (consequence_iff'.mp (Theory.Proof.sound hprov) V)
  use ψ
  constructor
  · exact .mk fun v ↦ (heval ℕ v).symm.trans hf.iff
  · exact Arithmetic.complete _ _ fun (V : Type) _ _ ↦
      (models_isProvablyTotal _).mpr fun v ↦
        have ⟨y, hy⟩ :=
          (models_isProvablyTotal φ).mp (consequence_iff'.mp (Theory.Proof.sound h) V) v
        ⟨y, (heval V (y :> v)).mp hy⟩

end

/-! ## Parsons' theorem -/

/-- Every `𝗜𝚺₁`-provably total function is primitive recursive.
- [HP98, Corollary IV.3.7] -/
theorem primrec'_of_isProvablyTotalFunction {k : ℕ} {f : List.Vector ℕ k → ℕ}
    (hf : 𝗜𝚺₁.IsProvablyTotalFunction (fun v ↦ f (.ofFn v))) : Nat.Primrec' f :=
  have ⟨φ, hd, h⟩ := exists_prenexHierarchy_isProvablyTotal hf
  (primrec'_of_isProvablyTotal (φ := .mkSigma φ.val φ.val_hierarchy)
    φ.val_prenexHierarchy.prenexBlock hd h).of_eq fun v ↦ by simp

/-- **Parsons' theorem**: the `𝗜𝚺₁`-provably total functions are exactly the primitive recursive
functions.
- [HP98, Corollary IV.3.7] -/
theorem primrec'_iff_isProvablyTotalFunction {k : ℕ} (f : List.Vector ℕ k → ℕ) :
    Nat.Primrec' f ↔ 𝗜𝚺₁.IsProvablyTotalFunction (fun v ↦ f (.ofFn v)) :=
  ⟨isProvablyTotalFunction_of_primrec', primrec'_of_isProvablyTotalFunction⟩

/-- **Parsons' theorem**, under its usual name. -/
alias parsons := primrec'_iff_isProvablyTotalFunction

/-- **Parsons' theorem** in class form: the class of `𝗜𝚺₁`-provably total functions of arity `k`
is the class of primitive recursive functions of arity `k`.
- [HP98, Corollary IV.3.7] -/
theorem provablyTotalFunctions_ISigma1 :
    𝗜𝚺₁.provablyTotalFunctions k = {f | Nat.Primrec' fun v : List.Vector ℕ k ↦ f v.get} := by
  ext f
  have e : (fun v : Fin k → ℕ ↦ f (List.Vector.ofFn v).get) = f :=
    funext fun v ↦ congrArg f (funext (List.Vector.get_ofFn v))
  simpa [e] using
    (primrec'_iff_isProvablyTotalFunction fun v : List.Vector ℕ k ↦ f v.get).symm

/-- In Mathlib's `Primrec` form, the `𝗜𝚺₁`-provably total functions are exactly the primitive
recursive functions.
- [HP98, Corollary IV.3.7] -/
theorem primrec_iff_isProvablyTotalFunction {k : ℕ} (f : List.Vector ℕ k → ℕ) :
    Primrec f ↔ 𝗜𝚺₁.IsProvablyTotalFunction (fun v ↦ f (.ofFn v)) :=
  Nat.Primrec'.prim_iff.symm.trans (primrec'_iff_isProvablyTotalFunction f)

/-- **Parsons' theorem** in Mathlib's `Primrec` form, under its usual name. -/
alias parsons_primrec := primrec_iff_isProvablyTotalFunction

/-- The Ackermann function is not `𝗜𝚺₁`-provably total.
- [HP98, Corollary IV.3.7] -/
theorem not_isProvablyTotalFunction_ackermann :
    ¬𝗜𝚺₁.IsProvablyTotalFunction (fun v : Fin 2 → ℕ ↦ _root_.ack (v 0) (v 1)) := by
  intro h
  have hp : Primrec fun w : List.Vector ℕ 2 ↦ _root_.ack (w.get 0) (w.get 1) :=
    Nat.Primrec'.prim_iff.mp ((primrec'_iff_isProvablyTotalFunction _).mpr (by simpa using h))
  have hc : Primrec fun p : ℕ × ℕ ↦ (p.1 ::ᵥ p.2 ::ᵥ List.Vector.nil : List.Vector ℕ 2) := by
    primrec
  exact not_primrec₂_ack ((hp.comp hc).of_eq (by intro p; rfl))

end Arithmetic

end FFL.FirstOrder
