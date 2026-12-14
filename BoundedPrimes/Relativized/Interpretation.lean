import BoundedPrimes.Relativized.Models

/-!
Interpret the new symbol by an arbitrary bounded arithmetic relation with
parameters. This module imports neither pigeonhole proof. The essential
point is to verify the whole expanded induction scheme in this expansion.
-/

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
