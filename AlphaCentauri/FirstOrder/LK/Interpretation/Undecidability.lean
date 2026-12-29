module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Translation
public import AlphaCentauri.FirstOrder.LK.Interpretation.LocallyFinitelySatisfiable
public import Foundation.FirstOrder.Incompleteness.Essentially

/-!
# Undecidability and direct interpretations
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic

namespace FFL.FirstOrder

open FFL.Entailment

namespace DirectTranslation

open Arithmetic Arithmetic.Bootstrapping

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.Primcodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.Primcodable] [L₂.LORDefinable] [L₂.Eq] [L₂.Finite] {T : Theory L₁} [𝗘𝗤 _ ⪯ T]

/-- Every direct translation of a finite language is computable on semisentences. -/
theorem computable_translate (π : DirectTranslation T L₂) {n : ℕ} :
    Computable fun σ : Semisentence L₂ n ↦ (π.translate σ : Semisentence L₁ n) := by
  obtain ⟨tbl, h⟩ := exists_isTableOf (V := ℕ) π
  apply computable_iff_sigma1_simulate (f := Bootstrapping.translate L₁ L₂ tbl) (by definability)
  intro σ
  rw [← Sentence.quote_eq_encode_nat, h.translate_quote_sentence, Sentence.quote_eq_encode_nat]

end DirectTranslation

namespace DirectInterpretation

section pullback

variable {L₁ L₂ : Language} [L₁.Eq] [L₂.Eq] {T : Theory L₁} [𝗘𝗤 _ ⪯ T] {U : Theory L₂}

/-- The theory of the sentences whose translation `T` proves. -/
def pullback (π : T ⊳! U) : Theory L₂ := {σ | T ⊢ π σ}

variable {π : T ⊳! U} {σ : Sentence L₂}

@[simp]
lemma mem_pullback_iff : σ ∈ π.pullback ↔ T ⊢ π σ := Iff.rfl

variable (π) in
/-- The interpretation of the theory `π.pullback` by the translation of `π`. -/
abbrev interpretPullback : T ⊳! π.pullback where
  trln := π.trln
  interpret_theory _ h := h

lemma provable_pullback_iff : π.pullback ⊢ σ ↔ T ⊢ π σ :=
  ⟨π.interpretPullback.sound, fun h ↦ by_axm h⟩

instance : U ⪯ π.pullback := weakerThan_iff.mpr fun h ↦ by_axm (π.sound h)

instance [Consistent T] : Consistent π.pullback :=
  π.interpretPullback.consistent

end pullback

section

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.Primcodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.Primcodable] [L₂.LORDefinable] [L₂.Eq] [L₂.Finite] {T : Theory L₁} [𝗘𝗤 _ ⪯ T]
  {U : Theory L₂} (π : T ⊳! U)

lemma undecidable_of_undecidable_pullback (h : Undecidable π.pullback) :
    Undecidable T := by
  rintro ⟨hT⟩
  apply h
  constructor
  apply ComputablePred.computable_of_manyOneReducible _ hT
  use π.translate, π.trln.computable_translate
  exact fun _ ↦ provable_pullback_iff

instance [L₁.DecidableEq] [T.RE] : π.pullback.RE :=
  ⟨(Theory.rePred_theory (T := T)).comp π.trln.computable_translate⟩

include π

/-- A consistent theory directly interpreting an essentially undecidable theory is undecidable.
- [Sve08, §1] -/
theorem undecidable [EssentiallyUndecidable U] [Consistent T] : Undecidable T :=
  π.undecidable_of_undecidable_pullback <|
    EssentiallyUndecidable.essentially_undec (𝓢 := U) _ inferInstance inferInstance

/-- A theory directly interpreting an essentially undecidable theory is essentially undecidable.
- [Sve08, §1] -/
theorem essentiallyUndecidable [EssentiallyUndecidable U] : EssentiallyUndecidable T where
  essentially_undec T' hT _ :=
    have : 𝗘𝗤 L₁ ⪯ T' := WeakerThan.trans (inferInstanceAs (𝗘𝗤 L₁ ⪯ T)) hT
    (π.ofWeakerThanLeft (T' := T')).undecidable

/-- A consistent recursively enumerable theory directly interpreting an essentially undecidable
theory is incomplete.
- [Sve08, §1] -/
theorem incomplete [L₁.DecidableEq] [T.RE] [EssentiallyUndecidable U] [Consistent T] :
    Incomplete T := by
  by_contra h
  exact π.undecidable ⟨Theory.computablePred_theory_of_complete (not_incomplete_iff_complete.mp h)⟩

end

/--
A theory none of whose finite subsets is essentially undecidable interprets no finitely
axiomatizable essentially undecidable theory.
- [Sve08, §3.3]
-/
theorem notInterprets_of_forall_finite_not_essentiallyUndecidable {L₁ L₂ : Language}
    [L₁.Encodable] [L₁.Primcodable] [L₁.LORDefinable] [L₁.Eq] [L₁.Finite] [L₂.Encodable]
    [L₂.Primcodable] [L₂.LORDefinable] [L₂.Eq] [L₂.Finite] {T : Theory L₁} [𝗘𝗤 _ ⪯ T]
    {U : Theory L₂} [EssentiallyUndecidable U] (hU : FiniteAxiomatizable U)
    (h : ∀ F ⊆ T, F.Finite → ¬EssentiallyUndecidable F) : T ⋫ U :=
  ⟨fun π ↦
    let ⟨F, hF, hfin, _, ⟨ρ⟩⟩ := π.exists_finite_subset hU
    h F hF hfin ρ.essentiallyUndecidable⟩

end DirectInterpretation

end FFL.FirstOrder
