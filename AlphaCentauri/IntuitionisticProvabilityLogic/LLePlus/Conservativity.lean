module

public import AlphaCentauri.IntuitionisticProvabilityLogic.BoxTranslation
public import AlphaCentauri.IntuitionisticProvabilityLogic.LLePlus.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.TNNIL

/-!
# TNNIL-conservativity of `iGLC` over `LLe⁺`

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic

open Entailment Formula normalOf

variable {α : Type*} {A : Formula α}

namespace normalOf

variable {𝔸 : Set (Formula α)} (h4 : ∀ B, normalOf 𝔸 ⊢ □B 🡒 □□B)
  (hCPa : ∀ a, normalOf 𝔸 ⊢ atom a 🡒 □(atom a))

include h4 hCPa

lemma provable_imp_box_of_impModalized (hA : A.ImpModalized) : normalOf 𝔸 ⊢ A 🡒 □A := by
  induction A with
  | atom a => exact hCPa a
  | falsum => exact efq
  | and A B ihA ihB => exact C_trans (CKK_of_C_of_C (ihA hA.left) (ihB hA.right)) box_and
  | or A B ihA ihB =>
    exact left_A_intro (C_trans (ihA hA.left) <| box_mono or₁)
      (C_trans (ihB hA.right) <| box_mono or₂)
  | imp => simp at hA
  | box A => exact h4 A

lemma provable_imp_boxdot_leivant_of_impModalized (hA : A.ImpModalized) :
    normalOf 𝔸 ⊢ A 🡒 A.leivant ⋏ □A.leivant := by
  have h {B : Formula α} (hB : B.ImpModalized) (h : normalOf 𝔸 ⊢ B 🡒 B.leivant) :
      normalOf 𝔸 ⊢ B 🡒 B.leivant ⋏ □B.leivant :=
    CK_of_C_of_C h <| C_trans (provable_imp_box_of_impModalized h4 hCPa hB) <| box_mono h
  induction A with
  | atom | falsum | box => exact h hA C_id
  | and A B ihA ihB =>
    exact h hA <| CKK_of_C_of_C (C_trans (ihA hA.left) and₁) (C_trans (ihB hA.right) and₁)
  | or A B ihA ihB => exact h hA <| CAA_of_C_of_C (ihA hA.left) (ihB hA.right)
  | imp => simp at hA

end normalOf

namespace LLePlus

@[grind ←]
lemma provable_boxdot_leivant_iff_boxTranslation (hA : A.TNNIL) :
    𝐋𝐋𝐞⁺ ⊢ A.leivant ⋏ □A.leivant 🡘 A.boxTranslation := by
  have h4 (B : Formula α) : 𝐋𝐋𝐞⁺ ⊢ □B 🡒 □□B := axiom4
  have hCPa (a : α) : 𝐋𝐋𝐞⁺ ⊢ atom a 🡒 □(atom a) := axiomCPa
  have hbox (B : Formula α) : 𝐋𝐋𝐞⁺ ⊢ □B 🡒 □(B ⋏ □B) :=
    C_trans (CK_of_C_of_C C_id axiom4) box_and
  induction A with
  | atom a => exact E_id
  | falsum => exact E_intro and₁ normalOf.efq
  | and A B ihA ihB =>
    have h : 𝐋𝐋𝐞⁺ ⊢ (A ⋏ B).leivant ⋏ □(A ⋏ B).leivant 🡘
        (A.leivant ⋏ □A.leivant) ⋏ (B.leivant ⋏ □B.leivant) :=
      E_intro (CK_of_C_of_C (CKK_of_C_of_C and₁ <| box_mono and₁)
          (CKK_of_C_of_C and₂ <| box_mono and₂))
        (CK_of_C_of_C (CKK_of_C_of_C and₁ and₁) <| C_trans (CKK_of_C_of_C and₂ and₂) box_and)
    exact E_trans h <| EKK_of_E_of_E (ihA hA.left) (ihB hA.right)
  | or A B ihA ihB =>
    have h : 𝐋𝐋𝐞⁺ ⊢ (A ⋎ B).leivant 🡘 (A ⋎ B).boxTranslation :=
      EAA_of_E_of_E (ihA hA.left) (ihB hA.right)
    exact E_intro (C_trans and₁ <| K_left h) <| CK_of_C_of_C (K_right h) <|
      C_trans (boxTranslation_imp_box h4 _) <| box_mono <| K_right h
  | imp A B ihA ihB =>
    obtain ⟨hA, hA', hB⟩ := hA
    have h₁ : 𝐋𝐋𝐞⁺ ⊢ A 🡒 A.boxTranslation :=
      C_trans (provable_imp_boxdot_leivant_of_impModalized h4 hCPa hA) <| K_left <| ihA hA'
    have h₂ : 𝐋𝐋𝐞⁺ ⊢ A.boxTranslation 🡒 A :=
      C_trans (K_right <| ihA hA') <| C_trans and₁ provable_leivant_imp
    have h₃ : 𝐋𝐋𝐞⁺ ⊢ A 🡒 □A := provable_imp_box_of_impModalized h4 hCPa hA
    have h₄ : 𝐋𝐋𝐞⁺ ⊢ □(A 🡒 B.leivant) 🡒 □A 🡒 □B.leivant := axiomK
    have h₅ : 𝐋𝐋𝐞⁺ ⊢ (A 🡒 B.leivant) ⋏ □(A 🡒 B.leivant) 🡒 A 🡒 B.leivant ⋏ □B.leivant := by
      classical int_prover [h₃, h₄]
    have h₆ := C_trans h₅ <| C_trans (CCC_of_C_left h₂) <| CCC_of_C_right <| K_left <| ihB hB
    have h₇ := C_trans (CCC_of_C_left h₁) <| CCC_of_C_right <| C_trans (K_right <| ihB hB) and₁
    rw [leivant_imp_of_impModalized hA, boxTranslation_imp]
    exact E_intro (CK_of_C_of_C h₆ <| C_trans and₂ <| C_trans (hbox _) <| box_mono h₆)
      (CKK_of_C_of_C h₇ <| box_mono h₇)
  | box A ih =>
    have h : 𝐋𝐋𝐞⁺ ⊢ □A.boxTranslation 🡒 □A :=
      box_mono <| C_trans (K_right <| ih hA) <| C_trans and₁ provable_leivant_imp
    exact E_intro
      (C_trans and₁ <| C_trans axiomLePlus <| C_trans (hbox _) <| box_mono <| K_left <| ih hA)
      (CK_of_C_of_C h <| C_trans h axiom4)

/-- - [AM18] -/
theorem of_iGLC_of_tnnil (hA : A.TNNIL) (h : 𝐢𝐆𝐋𝐂 ⊢ A) : 𝐋𝐋𝐞⁺ ⊢ A :=
  C_trans and₁ provable_leivant_imp ⨀
    (K_right (provable_boxdot_leivant_iff_boxTranslation hA) ⨀
      of_iGL (iGL.provable_axiomCP_iff.mp h))

end LLePlus

/-- - [AM18] -/
theorem iGLC.provable_iff_LLePlus_of_tnnil (hA : A.TNNIL) : 𝐢𝐆𝐋𝐂 ⊢ A ↔ 𝐋𝐋𝐞⁺ ⊢ A :=
  ⟨LLePlus.of_iGLC_of_tnnil hA, of_LLePlus⟩

end FFL.IntuitionisticProvabilityLogic.Logic

end
