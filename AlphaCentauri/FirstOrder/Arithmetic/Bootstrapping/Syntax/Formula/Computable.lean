module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding

/-!
# Computability of syntactic operations on formulas
-/

@[expose] public section

namespace FFL.FirstOrder

open Encodable Arithmetic Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The language in which every number is the code of a symbol of every arity. -/
private abbrev codeLanguage : Language := ⟨fun _ ↦ ℕ, fun _ ↦ ℕ⟩

private noncomputable instance : codeLanguage.Encodable where
  func _ := inferInstanceAs (Encodable ℕ)
  rel _ := inferInstanceAs (Encodable ℕ)

private noncomputable instance : codeLanguage.LORDefinable where
  func := .mkSigma “k c. ⊤”
  rel := .mkSigma “k c. ⊤”
  func_iff {_ c} := by simp
  rel_iff {_ c} := by simp

namespace Semiformula

variable {L : Language} [L.Encodable] {ξ : Type*} {n m : ℕ}

private abbrev symbolCode (L : Language) [L.Encodable] : L →ᵥ codeLanguage where
  func f := encode f
  rel r := encode r

private def toCode [Encodable ξ] (φ : Semiformula L ξ n) : Semiproposition codeLanguage n :=
  Rew.rewriteMap encode ▹ Semiformula.lMap (symbolCode L) φ

private lemma quote_toCode [Encodable ξ] (φ : Semiformula L ξ n) : (⌜toCode φ⌝ : ℕ) = encode φ := by
  rw [quote_eq_encode_nat, toCode, encode_rewriteMap (f := (encode : ξ → ℕ)) fun _ ↦ rfl,
    encode_lMap (fun _ ↦ rfl) fun _ ↦ rfl]

variable [L.Primcodable] [Primcodable ξ]

lemma computable_neg : Computable fun φ : Semiformula L ξ n ↦ ∼φ := by
  apply computable_iff_sigma1_simulate (f := Bootstrapping.neg codeLanguage) (by definability)
  intro φ
  have h : toCode (∼φ) = ∼toCode φ := by simp [toCode]
  simp [← quote_toCode, h, quote_def]

lemma computable_rew (ω : Rew L Empty n ξ m) :
    Computable fun σ : Semisentence L n ↦ ω ▹ σ := by
  let w (i : Fin n) : SyntacticSemiterm codeLanguage m :=
    Rew.rewriteMap encode (Semiterm.lMap (symbolCode L) (ω #i))
  apply computable_iff_sigma1_simulate
    (f := Bootstrapping.subst codeLanguage (matrixToVec fun i ↦ ⌜w i⌝)) (by definability)
  intro σ
  have h : toCode (ω ▹ σ) = toCode σ ⇜ w := by
    rw [toCode, Rew.eq_bind ω, lMap_bind]
    simp only [toCode, Rewriting.subst, ← TransitiveRewriting.comp_app]
    apply Rewriting.smul_ext'
    apply Rew.ext
    · intro i
      simp [Rew.comp_app, w]
    · intro x
      exact x.elim
  rw [← quote_toCode, ← quote_toCode, h, quote_def, quote_def, typed_quote_substs]
  rfl

end Semiformula

end FFL.FirstOrder
