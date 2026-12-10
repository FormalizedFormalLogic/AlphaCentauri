module

public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness
public import Foundation.FirstOrder.LK.Completeness
public import AlphaCentauri.ToFoundation.FirstOrder.Hierarchy
public import AlphaCentauri.Calculus.Induction.Basic
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Schemata

/-!
# Provably total functions

Provably total functions and their closure under composition.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)

namespace FFL.FirstOrder

namespace Arithmetic

variable {k l : ℕ} {V : Type*} [ORingStructure V]

@[simp]
lemma hierarchy_isProvablyTotal (φ : 𝚺ᴬ₁.Semisentence (k + 1)) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 (isProvablyTotal φ) :=
  Bounding.Hierarchy.allClosure_iff.mpr (Bounding.Hierarchy.accum φ.sigma_prop.exs 𝚷)

lemma definablePred_evalb (φ : 𝚺ᴬ₁.Semisentence (k + 1)) (v : Fin k → V) :
    𝚺ᴬ₁-Predicate fun y ↦ φ.val.Evalb (y :> v) :=
  HierarchySymbol.Definable.mkPolarity (Γ := 𝚺) (m := 1)
    (Rew.bind (#0 :> fun i ↦ &(v i)) Empty.elim ▹ φ.val)
    (Bounding.Hierarchy.rew _ (by simp)) fun w ↦ by
      simp [Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons', Empty.eq_elim]

/-- `φ` refined so that the value is the least witness: `φ(y, x⃗) ∧ ∀ y' < y, ¬φ(y', x⃗)`.
- [HP98, Lemma IV.3.4] -/
def leastGraph (φ : 𝚺ᴬ₁.Semisentence (k + 1)) : ArithmeticSemisentence (k + 1) :=
  φ.val ⋏ (∀¹[“#0 < #1”] ∼(Rew.subst (#0 :> fun i : Fin k ↦ #i.succ.succ) ▹ φ.val))

@[simp]
lemma eval_leastGraph (φ : 𝚺ᴬ₁.Semisentence (k + 1)) (w : Fin (k + 1) → V) :
    (leastGraph φ).Evalb w ↔ φ.val.Evalb w ∧ ∀ y < w 0, ¬φ.val.Evalb (y :> (w ·.succ)) := by
  simp [leastGraph, Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons', Empty.eq_elim]

/-- The unique-existence form of totality, `∀ x⃗, ∃! y, φ*(y, x⃗)`, where `φ*` is the least-witness
refinement `leastGraph φ`.
- [HP98, Definition I.1.51, Lemma IV.3.4] -/
def uniqueTotalitySentence (φ : 𝚺ᴬ₁.Semisentence (k + 1)) : ArithmeticSentence :=
  ∀¹* ((∃¹ leastGraph φ) ⋏ (∀¹ ∀¹
    (((Rew.subst (#1 :> fun i : Fin k ↦ #i.succ.succ) ▹ leastGraph φ) ⋏
      (Rew.subst (#0 :> fun i : Fin k ↦ #i.succ.succ) ▹ leastGraph φ)) 🡒 “#1 = #0”)))

lemma models_uniqueTotalitySentence_iff {φ : 𝚺ᴬ₁.Semisentence (k + 1)} :
    V↓[ℒₒᵣ] ⊧ uniqueTotalitySentence φ ↔ ∀ v : Fin k → V,
      (∃ y, (leastGraph φ).Evalb (y :> v)) ∧
        ∀ y y', (leastGraph φ).Evalb (y :> v) → (leastGraph φ).Evalb (y' :> v) → y = y' := by
  simp [uniqueTotalitySentence, models_iff, Semiformula.eval_rew, Function.comp_def,
    Matrix.comp_vecCons', Empty.eq_elim]

end Arithmetic

open Arithmetic

namespace ArithmeticTheory

variable {T U : ArithmeticTheory} {k : ℕ} {f : (Fin k → ℕ) → ℕ} {φ : 𝚺ᴬ₁.Semisentence (k + 1)}

/-- `f` is `T`-provably total via `φ` iff `φ` defines the graph of `f` over `ℕ` and `T` proves its
totality sentence.
- [HP98, Definition I.1.51, Definition IV.3.1] -/
structure ProvablyTotalVia (T : ArithmeticTheory) (f : (Fin k → ℕ) → ℕ)
    (φ : 𝚺ᴬ₁.Semisentence (k + 1)) : Prop where
  defined : HierarchySymbol.DefinedFunction (V := ℕ) f φ
  total : T ⊢ isProvablyTotal φ

/-- `f` is `T`-provably total: some `𝚺ᴬ₁` formula witnesses `T.ProvablyTotalVia f`.
- [HP98, Definition I.1.51, Definition IV.3.1]
- [AB05, §10.2] -/
def ProvablyTotal (T : ArithmeticTheory) (f : (Fin k → ℕ) → ℕ) : Prop :=
  ∃ φ, T.ProvablyTotalVia f φ

namespace ProvablyTotalVia

lemma graph_iff (h : T.ProvablyTotalVia f φ) {v : Fin (k + 1) → ℕ} :
    φ.val.Evalb v ↔ v 0 = f (v ·.succ) := h.defined.iff

lemma mono (h : T.ProvablyTotalVia f φ) (hT : T ⪯ U) : U.ProvablyTotalVia f φ :=
  ⟨h.defined, hT.pbl h.total⟩

/-- Provable totality depends only on the `𝚷ᴬ₂` consequences of the theory.
- [AB05, §10.2] -/
lemma of_Pi2 (h : T.ProvablyTotalVia f φ)
    (H : T ⪯[fun σ ↦ ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 σ] U) :
    U.ProvablyTotalVia f φ :=
  ⟨h.defined, H _ (by simp) h.total⟩

lemma models (h : T.ProvablyTotalVia f φ)
    (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* T] (v : Fin k → V) : ∃ y, φ.val.Evalb (y :> v) :=
  (models_isProvablyTotal φ).mp (consequence_iff'.mp (Theory.Proof.sound h.total) V) v

lemma of_models [𝗘𝗤 ℒₒᵣ ⪯ T] (hf : HierarchySymbol.DefinedFunction (V := ℕ) f φ)
    (H : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* T], ∀ v : Fin k → V,
      ∃ y, φ.val.Evalb (y :> v)) : T.ProvablyTotalVia f φ :=
  ⟨hf, Arithmetic.complete T _ fun V _ _ ↦ (models_isProvablyTotal φ).mpr (H V)⟩

/-- Over `ℕ`, the least-witness refinement of `φ` defines the same graph of `f`.
- [HP98, Lemma IV.3.4] -/
lemma leastGraph_iff (h : T.ProvablyTotalVia f φ) {v : Fin (k + 1) → ℕ} :
    (leastGraph φ).Evalb v ↔ v 0 = f (v ·.succ) := by
  simp [h.graph_iff]
  omega

/-- Over a theory containing `𝗟𝚺₁`, the `∃` form of totality implies the stronger `∃!` form
stating that the least witness of `φ` exists and is unique in every model of `T`.
- [HP98, Lemma IV.3.4] -/
lemma exists_unique [𝗟𝚺₁ ⪯ T] (h : T.ProvablyTotalVia f φ) : T ⊢ uniqueTotalitySentence φ := by
  have : 𝗣𝗔⁻ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗟𝚺₁) inferInstance inferInstance;
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance;
  have : 𝗟𝚺⁺1 ⪯ T := (LSigma_equiv_LBroadSigma 1).symm.le.trans inferInstance;
  apply Arithmetic.complete.{0};
  intro (V : Type) _ _;
  have : V↓[ℒₒᵣ] ⊧* 𝗟𝚺⁺1 := ModelsTheory.of_provably_subtheory V 𝗟𝚺⁺1 T inferInstance;
  apply models_uniqueTotalitySentence_iff.mpr;
  intro v;
  constructor
  · obtain ⟨y, hy⟩ := h.models V v
    obtain ⟨y₀, h₀, hmin⟩ := LeastNumberOnHierarchy.least_number 𝚺 1 (definablePred_evalb φ v) hy
    use y₀;
    simp_all;
  · intro y y' hy hy'
    simp only [eval_leastGraph, Matrix.cons_val_zero, Matrix.cons_val_succ] at hy hy'
    grind;

variable {l : ℕ} {g : (Fin l → ℕ) → ℕ} {h : Fin l → (Fin k → ℕ) → ℕ}
  {ψ : 𝚺ᴬ₁.Semisentence (l + 1)} {χ : Fin l → 𝚺ᴬ₁.Semisentence (k + 1)}

/-- The `T`-provably total functions are closed under composition.
- [HP98, Lemma I.1.53] -/
lemma comp [𝗘𝗤 ℒₒᵣ ⪯ T] (hg : T.ProvablyTotalVia g ψ) (hh : ∀ i, T.ProvablyTotalVia (h i) (χ i)) :
    T.ProvablyTotalVia (fun v ↦ g fun i ↦ h i v) (compGraph ψ χ) := by
  apply of_models (definedFunction_compGraph hg.defined fun i ↦ (hh i).defined)
  intro V _ _ v
  choose z hz using fun i ↦ (hh i).models V v
  obtain ⟨y, hy⟩ := hg.models V z
  exact ⟨y, by simpa using ⟨z, hy, hz⟩⟩

end ProvablyTotalVia

namespace ProvablyTotal

lemma mono (h : T.ProvablyTotal f) (hT : T ⪯ U) : U.ProvablyTotal f :=
  have ⟨_, h⟩ := h; ⟨_, h.mono hT⟩

/-- Provable totality depends only on the `𝚷ᴬ₂` consequences of the theory.
- [AB05, §10.2] -/
lemma of_Pi2 (h : T.ProvablyTotal f)
    (H : T ⪯[fun σ ↦ ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 σ] U) : U.ProvablyTotal f :=
  have ⟨_, h⟩ := h; ⟨_, h.of_Pi2 H⟩

section
variable [𝗘𝗤 ℒₒᵣ ⪯ T] {l : ℕ} {g : (Fin l → ℕ) → ℕ} {h : Fin l → (Fin k → ℕ) → ℕ}

/-- The `T`-provably total functions are closed under composition.
- [HP98, Lemma I.1.53] -/
lemma comp (hg : T.ProvablyTotal g) (hh : ∀ i, T.ProvablyTotal (h i)) :
    T.ProvablyTotal fun v ↦ g fun i ↦ h i v :=
  have ⟨_, hg⟩ := hg
  have ⟨_, hh⟩ := Classical.skolem.mp hh
  ⟨_, hg.comp hh⟩

end

/-- Over a theory containing `𝗟𝚺₁`, the `∃` form of totality implies the stronger `∃!` form.
- [HP98, Lemma IV.3.4] -/
lemma exists_unique [𝗟𝚺₁ ⪯ T] (h : T.ProvablyTotal f) :
    ∃ φ, T.ProvablyTotalVia f φ ∧ T ⊢ uniqueTotalitySentence φ :=
  have ⟨_, h⟩ := h; ⟨_, h, h.exists_unique⟩

end ProvablyTotal

/-- Over a theory containing `𝗕𝚺₁`, `f` is provably total iff it is provably total via a graph
that the theory proves single-valued.
- [Bek99, §1] -/
theorem provablyTotal_iff_isProvablyTotalFunction [𝗕𝚺₁ ⪯ T] :
    T.ProvablyTotal f ↔ T.IsProvablyTotalFunction f := by
  rw [isProvablyTotalFunction_iff]
  exact ⟨fun ⟨φ, h⟩ ↦ ⟨φ, h.defined, h.total⟩, fun ⟨φ, hf, h⟩ ↦ ⟨φ, hf, h⟩⟩

end ArithmeticTheory

end FFL.FirstOrder
