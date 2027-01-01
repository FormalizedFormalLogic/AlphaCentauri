module

public import AlphaCentauri.FirstOrder.Incompleteness.Interpretability
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.CutFree

/-!
# Interpretability from consistency for derivations of bounded complexity

An extension of `𝗣𝗔` interprets an r.e. theory if it proves, for every number `n`, that the theory
is not refuted by a derivation in which every formula has complexity at most `n`.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.Entailment

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable] {S W : Theory L} [S.Presentation 𝚺 1]

/-- For a finite set `W` of axioms of `S` there is a number `n` such that `𝗜𝚺₁` proves: if `S` is
not refuted by a derivation in which every formula has complexity at most `n`, then `W` is
consistent. -/
theorem exists_provable_consistent_of_not_boundedProvable (hWS : W ⊆ S) (hW : W.Finite) :
    let _ := Theory.Presentation.ofFinite W hW
    ∃ n : ℕ, 𝗜𝚺₁ ⊢ ∼((boundedProvable S).val ⇜ ![↑n, ⌜(⊥ : Sentence L)⌝]) 🡒 W.consistent.val := by
  intro _
  obtain ⟨n, hn⟩ := (hW.image Semiformula.complexity).bddAbove
  use n
  apply complete 𝗜𝚺₁ _
  intro (V : Type) _ _
  suffices ¬BoundedProvable S (n : V) ⌜(⊥ : Sentence L)⌝ → W.Consistent V by
    simpa [models_iff, Semiformula.eval_substs, Matrix.comp_vecCons',
      Matrix.constant_eq_singleton] using this
  apply mt
  intro h
  apply h.boundedProvable (by simp)
  intro p hp hσ
  obtain ⟨σ, hσW, rfl⟩ := (mem_axiomClass_ofFinite_iff hW p).mp hp
  apply BoundedProvable.of_mem_axiomClass hσ (Theory.quote_mem_axiomClass <| hWS hσW)
  simpa using hn <| Set.mem_image_of_mem _ hσW

/-- An extension of `𝗣𝗔` interprets an r.e. theory `S` if it proves, for every number `n`, that `S`
is not refuted by a derivation in which every formula has complexity at most `n`. -/
theorem interpretable_of_forall_provable_not_boundedProvable {T : ArithmeticTheory} [𝗣𝗔 ⪯ T]
    [L.Eq] [𝗘𝗤 L ⪯ S]
    (h : ∀ n : ℕ, T ⊢ ∼((boundedProvable S).val ⇜ ![↑n, ⌜(⊥ : Sentence L)⌝])) : T ⊳ S := by
  apply interpretable_of_forall_provable_consistent
  intro W hWS hW _
  obtain ⟨n, hn⟩ := exists_provable_consistent_of_not_boundedProvable hWS hW
  have : 𝗜𝚺₁ ⪯ T := (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔).trans inferInstance
  exact WeakerThan.pbl hn ⨀ h n

end FFL.FirstOrder.Arithmetic
