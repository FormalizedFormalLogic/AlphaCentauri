module

public import AlphaCentauri.IntuitionisticProvabilityLogic.BoxTranslation
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσStar.Basic

/-!
# Box translation from `𝐢𝐇𝛔*` to `𝐢𝐇𝛔`

The relation `▶*` is closed under the box translation, which sends the theorems of `𝐢𝐇𝛔*` to
theorems of `𝐢𝐇𝛔`.

- [AM19]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FiniteContext Formula

variable {α : Type*} {A B : Formula α}

namespace Logic.iK4

open normalOf

@[simp, grind .]
lemma provable_boxTranslation_bracket : 𝐢𝐊𝟒 ⊢ □A.boxTranslation 🡒
    ((A.bracket B).boxTranslation 🡘 A.boxTranslation.bracket B.boxTranslation) := by
  classical
  induction B with
  | atom | falsum | box => exact C_of_conseq E_id
  | and B C ihB ihC => exact deduct' <| EKK_of_E_of_E (deductInv' ihB) (deductInv' ihC)
  | or B C ihB ihC => exact deduct' <| EAA_of_E_of_E (deductInv' ihB) (deductInv' ihC)
  | imp B C =>
    simp only [bracket_imp, boxTranslation_imp, bracket_and, bracket_box]
    generalize A.boxTranslation = A
    generalize B.boxTranslation 🡒 C.boxTranslation = D
    have h₁ : 𝐢𝐊𝟒 ⊢ □(A 🡒 ⊡D) 🡒 □A 🡒 □D := C_trans (box_mono <| CCC_of_C_right and₁) axiomK
    have h₂ : 𝐢𝐊𝟒 ⊢ □D 🡒 □(A 🡒 ⊡D) :=
      C_trans (CK_of_C_of_C C_id axiom4) <| C_trans box_and <| box_mono Entailment.implyK
    int_prover 256 [h₁, h₂]

end Logic.iK4

namespace Formula.SigmaRelStar

open Logic.iK4 Logic.normalOf

private lemma provable_boxTranslation_conj₂_imp : ∀ X : List (Formula α × Formula α),
    𝐢𝐊𝟒 ⊢ (⋀(X.map fun p ↦ p.1 🡒 p.2) : Formula α).boxTranslation 🡘
      ⊡(⋀(X.map fun p ↦ p.1.boxTranslation 🡒 p.2.boxTranslation))
  | [] => E_id
  | [_] => E_id
  | p :: q :: X => by
    classical
    have h (C D : Formula α) : 𝐢𝐊𝟒 ⊢ (⊡C) ⋏ (⊡D) 🡘 ⊡(C ⋏ D) := by
      have h₁ : 𝐢𝐊𝟒 ⊢ □C ⋏ □D 🡒 □(C ⋏ D) := box_and
      have h₂ : 𝐢𝐊𝟒 ⊢ □(C ⋏ D) 🡒 □C := box_mono and₁
      have h₃ : 𝐢𝐊𝟒 ⊢ □(C ⋏ D) 🡒 □D := box_mono and₂
      int_prover [h₁, h₂, h₃]
    exact E_trans (EKK_of_E_of_E E_id <| provable_boxTranslation_conj₂_imp (q :: X)) (h _ _)

/-- - [AM19] -/
@[grind ←]
protected theorem boxTranslation (h : A ▶* B) : A.boxTranslation ▶* B.boxTranslation := by
  classical
  induction h with
  | ofProvable h => exact ofProvable <| K_left <| boxTranslation_iK4 h
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | andIntro _ _ ih₁ ih₂ => exact andIntro ih₁ ih₂
  | box _ ih => exact box ih
  | orElim _ _ ih₁ ih₂ => exact orElim ih₁ ih₂
  | atomImp a _ ih => exact and_and (atom_and_box_imp a ih) (box <| atom_and_box_imp a ih)
  | boxImp C _ ih => exact and_and (boxImp _ ih) (box <| boxImp _ ih)
  | disjBracket X C =>
    have h := disjBracket (X.map fun p ↦ (p.1.boxTranslation, p.2.boxTranslation)) C.boxTranslation
    have h₁ := provable_boxTranslation_conj₂_imp X
    have h₂ : (X.map fun p ↦ (p.1.boxTranslation, p.2.boxTranslation)).map Prod.fst ++
        [C.boxTranslation] = (X.map Prod.fst ++ [C]).map Formula.boxTranslation := by simp
    rw [h₂] at h
    simp only [List.map_map, Function.comp_def] at h
    generalize X.map Prod.fst ++ [C] = Γ at h ⊢
    generalize ⋀(X.map fun p ↦ p.1 🡒 p.2) = B at h₁ ⊢
    generalize ⋀(X.map fun p ↦ p.1.boxTranslation 🡒 p.2.boxTranslation) = B' at h h₁
    have h₃ : 𝐢𝐊𝟒 ⊢ □B.boxTranslation 🡒 □B' := box_mono <| C_trans (K_left h₁) and₁
    have h₄ : 𝐢𝐊𝟒 ⊢ □B' 🡒 □B.boxTranslation :=
      C_trans (C_trans (CK_of_C_of_C C_id axiom4) box_and) <| box_mono <| K_right h₁
    have h₅ : 𝐢𝐊𝟒 ⊢ □B' 🡒 (B.boxTranslation 🡘 B') := by int_prover [h₁]
    have h₆ : 𝐢𝐊𝟒 ⊢ ((B 🡒 C) ⋏ □B).boxTranslation 🡒 (B' 🡒 C.boxTranslation) ⋏ □B' := by
      simp only [boxTranslation_and, boxTranslation_imp, boxTranslation_box]
      int_prover [h₁, h₃]
    have h₇ (E : Formula α) :
        𝐢𝐊𝟒 ⊢ □B' 🡒 ((B.bracket E).boxTranslation 🡘 B'.bracket E.boxTranslation) :=
      deduct' <| E_trans (deductInv' <| C_trans h₄ provable_boxTranslation_bracket)
        (deductInv' <| C_trans h₅ provable_bracket_congr)
    apply trans (ofProvable h₆) <| trans (andIntro h <| ofProvable and₂) <| ofProvable _
    rw [boxTranslation_disj₂]
    apply CK_iff_CC.mpr
    apply left_Disj₂_intro
    intro D hD
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
    exact C_trans (C_swap <| C_trans (h₇ E) and₂) <| CCC_of_C_right <|
      right_Disj₂_intro _ <| List.mem_map_of_mem <| List.mem_map_of_mem hE

end Formula.SigmaRelStar

namespace Logic.iHσ

open normalOf

/-- The box translation sends the theorems of `𝐢𝐇𝛔*` to theorems of `𝐢𝐇𝛔`. -/
@[grind ←]
theorem boxTranslation_of_iHσStar (h : 𝐢𝐇𝛔* ⊢ A) : 𝐢𝐇𝛔 ⊢ A.boxTranslation := by
  have h4 (B : Formula α) : 𝐢𝐇𝛔 ⊢ □B 🡒 □□B := of_iGL iGL.axiom4
  apply boxTranslation h4 _ h
  rintro _ ((hB | ⟨B, rfl⟩) | ⟨B, C, hBC, rfl⟩)
  · exact of_iGL <| iGL.boxTranslation <| axm hB
  · exact provable_boxTranslation_axiomCP h4
  · exact boxTranslation_imp_of_imp <| box_imp_box_of_sigmaRel hBC.boxTranslation.sigmaRel

end Logic.iHσ

end FFL.IntuitionisticProvabilityLogic

end
