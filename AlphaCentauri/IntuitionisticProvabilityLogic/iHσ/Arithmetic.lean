module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Sigma1Preservativity
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Sigma1Preservativity.Weakening
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.Sigma1
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Arithmetic
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.TNNIL

/-!
# Arithmetical soundness of `𝐢𝐇𝛔`

Under every `𝚺ᴬ₁`-realization, the relation `▶` between modal formulas is interpreted as
`𝚺ᴬ₁`-preservativity provable in `𝗛𝗔`, and every theorem of `𝐢𝐇𝛔` is provable in `𝗛𝗔`.

- [AM18]
- [Moj22]
- [Vis02]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FirstOrder FirstOrder.ProvabilityAbstraction FirstOrder.Arithmetic.Bootstrapping
  FirstOrder.Arithmetic.HeytingArithmetic Preservativityᵢ
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {α : Type*} {A B : Formula α} {f : Sigma1Realization α}

local notation "𝔅" => Theoryᵢ.standardProvability 𝗛𝗔

namespace Formula

@[simp, grind .]
lemma isWeakening_interpret_bracket :
    IsWeakening {σ | IsSigma1 σ} (B.interpret f.toRealization 𝔅) (A.interpret f.toRealization 𝔅)
      ((B.bracket A).interpret f.toRealization 𝔅) := by
  induction A with
  | and _ _ ihA ihB => exact .and ihA ihB
  | or _ _ ihA ihB => exact .or ihA ihB
  | imp => exact .imp _
  | _ => exact .of_mem <| isSigma1_interpret f (by simp)

private lemma provable_sigma1Preservativity_interpret_disjBracket
    (X : List (Formula α × Formula α)) (hB : B = ⋀(X.map fun p ↦ p.1 🡒 p.2)) :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity ((B 🡒 A).interpret f.toRealization 𝔅)
      ((⋁((X.map Prod.fst ++ [A]).map B.bracket)).interpret f.toRealization 𝔅) := by
  classical
  have h (C) (hC : C ∈ X.map Prod.fst ++ [A]) :
      𝗛𝗔 ⊢ (B.bracket C).interpret f.toRealization 𝔅 🡒
        (⋁((X.map Prod.fst ++ [A]).map B.bracket)).interpret f.toRealization 𝔅 := by
    rw [interpret_disj₂, List.map_map]
    exact right_Disj₂_intro _ <| List.mem_map_of_mem hC
  apply provable_sigma1Preservativity_of_isWeakening (s := X.toFinset)
    (ε := fun p ↦ p.1.interpret f.toRealization 𝔅) (φ := fun p ↦ p.2.interpret f.toRealization 𝔅)
  · rw [hB, interpret_conj₂, List.map_map]
    apply E_intro
    · apply right_Fconj'_intro
      intro p hp
      exact left_Conj₂_intro <| List.mem_map.mpr ⟨p, List.mem_toFinset.mp hp, rfl⟩
    · apply right_Conj₂_intro
      intro σ hσ
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hσ
      exact left_Fconj'_intro _ <| List.mem_toFinset.mpr hp
  · intro p hp
    have hp : p.1 ∈ X.map Prod.fst := List.mem_map_of_mem <| List.mem_toFinset.mp hp
    exact ⟨_, isWeakening_interpret_bracket, h _ <| List.mem_append_left _ hp⟩
  · exact ⟨_, isWeakening_interpret_bracket, h _ <| by simp⟩

/-- If `A ▶ B`, then `𝗛𝗔` proves that the interpretation of `A` under a `𝚺ᴬ₁`-realization
preserves that of `B`.

- [Vis02]
-/
@[grind ←]
theorem SigmaRel.provable_sigma1Preservativity (h : A ▶ B) :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (A.interpret f.toRealization 𝔅)
      (B.interpret f.toRealization 𝔅) := by
  induction h with
  | ofProvable h =>
    exact of_provable_imp <| Logic.iGL.arithmetical_soundness (T₀ := 𝗛𝗔) (T := 𝗛𝗔) <|
      Logic.normalOf.of_subset Set.subset_union_left h
  | trans _ _ ih₁ ih₂ => exact cut' ih₁ ih₂
  | andIntro _ _ ih₁ ih₂ => exact conj' ih₁ ih₂
  | box _ ih => exact of_provable_imp <| box_imp ⨀ ih
  | orElim _ _ ih₁ ih₂ => exact disj' ih₁ ih₂
  | disjBracket X => exact provable_sigma1Preservativity_interpret_disjBracket X rfl
  | atomImp _ _ ih =>
    exact (isSigma1_interpret f impModalized_atom).provable_sigma1Preservativity_imp_imp ⨀ ih
  | boxImp _ _ ih =>
    exact (isSigma1_interpret f impModalized_box).provable_sigma1Preservativity_imp_imp ⨀ ih

/-- - [Vis02] -/
@[grind ←]
theorem SigmaRel.provable_standardProvability_imp (h : A ▶ B) :
    𝗛𝗔 ⊢ 𝔅 (A.interpret f.toRealization 𝔅) 🡒 𝔅 (B.interpret f.toRealization 𝔅) :=
  box_imp ⨀ h.provable_sigma1Preservativity

/-- `𝗛𝗔` proves that the interpretation of `A` under a `𝚺ᴬ₁`-realization preserves that of
`A.leivant`.

- [Moj22]
-/
@[simp, grind .]
theorem provable_sigma1Preservativity_interpret_leivant :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (A.interpret f.toRealization 𝔅)
      (A.leivant.interpret f.toRealization 𝔅) := by
  have h {A : Formula α} (hA : 𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (A.interpret f.toRealization 𝔅)
      (A.leivant.interpret f.toRealization 𝔅)) :
      𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (A.interpret f.toRealization 𝔅)
        ((A.leivant ⋏ □A.leivant).interpret f.toRealization 𝔅) :=
    conj' hA <| cut' hA preserves_box
  induction A with
  | and A B ihA ihB =>
    exact conj' (cut' (of_provable_imp and₁) ihA) (cut' (of_provable_imp and₂) ihB)
  | or A B ihA ihB =>
    exact disj' (cut' (h ihA) <| of_provable_imp or₁) (cut' (h ihB) <| of_provable_imp or₂)
  | imp A B _ ihB =>
    by_cases hA : A.ImpModalized
    · rw [leivant_imp_of_impModalized hA]
      exact (isSigma1_interpret f hA).provable_sigma1Preservativity_imp_imp ⨀ ihB
    · rw [leivant_imp_of_not_impModalized hA]
      exact Preservativityᵢ.refl
  | _ => exact Preservativityᵢ.refl

end Formula

namespace Logic.iHσ

/-- Every theorem of `𝐢𝐇𝛔` is provable in `𝗛𝗔` under every `𝚺ᴬ₁`-realization.

- [AM18]
-/
theorem arithmetical_soundness (h : 𝐢𝐇𝛔 ⊢ A) : 𝗛𝗔 ⊢ A.interpret f.toRealization 𝔅 := by
  apply normalOf.arithmetical_soundness _ h
  rintro _ ((((⟨A, rfl⟩ | ⟨A, rfl⟩) | ⟨a, rfl⟩) | ⟨A, rfl⟩) | ⟨A, B, h, rfl⟩)
  · exact iGL.arithmetical_soundness (T := 𝗛𝗔) iGL.axiom4
  · exact iGL.arithmetical_soundness (T := 𝗛𝗔) iGL.axiomL
  · exact Formula.provable_interpret_imp_standardProvability f Formula.impModalized_atom
  · exact box_imp ⨀ Formula.provable_sigma1Preservativity_interpret_leivant
  · exact h.provable_standardProvability_imp

/-- `𝐢𝐇𝛔` is contained in the `𝚺ᴬ₁`-provability logic of `𝗛𝗔` relative to every extension of `𝗛𝗔`.

- [AM18]
-/
theorem subset_provabilityLogicRelativeToOn_sigma1 {U : ArithmeticTheoryᵢ} [𝗛𝗔 ⪯ U] :
    (𝐢𝐇𝛔 : Logic α) ⊆
      𝗛𝗔.provabilityLogicRelativeToOn 𝗛𝗔.standardProvability U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) :=
  fun _ h _ ↦ WeakerThan.pbl (arithmetical_soundness h)

/-- `𝐢𝐇𝛔` is contained in the `𝚺ᴬ₁`-provability logic of `𝗛𝗔`.

- [AM18]
-/
theorem subset_provabilityLogicOn_sigma1 :
    (𝐢𝐇𝛔 : Logic α) ⊆
      𝗛𝗔.provabilityLogicOn 𝗛𝗔.standardProvability (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) :=
  subset_provabilityLogicRelativeToOn_sigma1

end Logic.iHσ

/-! ### The TNNIL approximations -/

namespace Formula

variable [DecidableEq α]

/-- - [AM18] -/
@[simp, grind .]
theorem provable_interpret_iff_tnnilBoxApprox :
    𝗛𝗔 ⊢ A.interpret f.toRealization 𝔅 🡘 A.tnnilBoxApprox.interpret f.toRealization 𝔅 :=
  Logic.iHσ.arithmetical_soundness Logic.iHσ.provable_iff_tnnilBoxApprox

/-- - [AM18] -/
@[simp, grind .]
theorem provable_standardProvability_iff_tnnilApprox :
    𝗛𝗔 ⊢ 𝔅 (A.interpret f.toRealization 𝔅) 🡘 𝔅 (A.tnnilApprox.interpret f.toRealization 𝔅) :=
  Logic.iHσ.arithmetical_soundness Logic.iHσ.provable_box_iff_box_tnnilApprox

/-- Under every `𝚺ᴬ₁`-realization, `𝗛𝗔` proves a formula if and only if it proves its TNNIL
approximation.

- [AM18]
-/
@[simp, grind =]
theorem provable_interpret_tnnilApprox_iff :
    𝗛𝗔 ⊢ A.tnnilApprox.interpret f.toRealization 𝔅 ↔ 𝗛𝗔 ⊢ A.interpret f.toRealization 𝔅 := by
  constructor
  · exact (Logic.iHσ.arithmetical_soundness Logic.iHσ.provable_tnnilApprox_imp ⨀ ·)
  · intro h
    have h : 𝗛𝗔 ⊢ 𝔅 (A.tnnilApprox.interpret f.toRealization 𝔅) :=
      K_left provable_standardProvability_iff_tnnilApprox ⨀ Provabilityᵢ.D1 h
    exact Provabilityᵢ.Reflection.refl h

end Formula

end FFL.IntuitionisticProvabilityLogic

end
