module

public import AlphaCentauri.IntuitionisticProvabilityLogic.LLePlus.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.Calculus
public import AlphaCentauri.IntuitionisticProvabilityLogic.SigmaRelation
public import AlphaCentauri.IntuitionisticProvabilityLogic.TNNIL
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCa.Basic
public import AlphaCentauri.Propositional.NNILPreservativity

/-!
# The TNNIL algorithm and preservativity

The TNNIL algorithm in normal logics, and its effect on the least σ-relation and on the calculus for
preservativity, both of which it turns into provable implication in `𝐢𝐆𝐋𝐂`.

- [AM18]
- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

variable {α : Type*} {A B C E : Formula α}

namespace Formula

@[simp, grind =]
lemma tnnilBoxApprox_bracket [DecidableEq α] :
    (B.bracket E).tnnilBoxApprox = B.tnnilBoxApprox.bracket E.tnnilBoxApprox := by
  induction E <;> simp_all

/-- Visser's scheme for atoms, boxed formulas and `⊥` holds for the least σ-relation. -/
lemma SigmaRel.of_mem_visserAxioms {Δ : Set (Formula α)} (hΔ : Δ ⊆ atomsOrBoxes)
    (h : (A, B) ∈ Logic.visserAxioms Δ) : A ▶ B := by
  obtain ⟨X, Y, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  apply (SigmaRel.disjBracket X (⋁Y)).trans <| .ofProvable <| left_Disj₂_intro _ _
  set C := ⋀(X.map fun p ↦ p.1 🡒 p.2)
  have h₁ {E} (hE : E ∈ X.map Prod.fst ++ Y) : 𝐢𝐊𝟒 ⊢ C.bracket E 🡒
      ⋁((X.map Prod.fst ++ Y).map (impUnlessMem Δ C)) := by
    apply C_trans _ <| right_Disj₂_intro _ <| List.mem_map_of_mem hE
    by_cases hE : E ∈ Δ
    · simp [hE, impModalized_of_mem_atomsOrBoxes <| hΔ hE]
    · simp [hE]
  intro D hD
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
  rcases List.mem_append.mp hE with hE | hE
  · exact h₁ <| List.mem_append_left _ hE
  · rw [List.mem_singleton.mp hE, bracket_disj₂]
    apply left_Disj₂_intro
    intro D hD
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
    exact h₁ <| List.mem_append_right _ hE

end Formula

namespace Logic

open Propositional.Formula (isNNIL_nnilApprox provable_nnilApprox_imp)

open PreservativityDerivable in
/-- - [Moj22] -/
theorem PreservativityDerivable.leivant {T : Logic α} [Entailment.Minimal T]
    {𝔸 : Set (Formula α × Formula α)} (h𝔸 : leAxioms ⊆ 𝔸) (A : Formula α) :
    T.PreservativityDerivable atomsOrBoxes 𝔸 A A.leivant := by
  have h {B : Formula α} (h : T.PreservativityDerivable atomsOrBoxes 𝔸 B B.leivant) :
      T.PreservativityDerivable atomsOrBoxes 𝔸 B (⊡B.leivant) :=
    h.conj <| h.cut <| axm <| h𝔸 rfl
  induction A with
  | atom | falsum | box => exact .refl _
  | and A B ihA ihB => exact conj (cut (imp and₁) ihA) (cut (imp and₂) ihB)
  | or A B ihA ihB => exact disj (cut (h ihA) <| imp or₁) (cut (h ihB) <| imp or₂)
  | imp A B _ ihB =>
    by_cases hA : A.ImpModalized
    · simpa [hA] using mont_of_impModalized subset_rfl hA ihB
    · simp [hA]

/-! ### The TNNIL algorithm in normal logics -/

namespace normalOf

variable [DecidableEq α] {𝔸 𝔹 : Set (Formula α)}

lemma provable_imp_tnnilApprox (hE : E.toPropositional.IsNNIL)
    (h : 𝐈𝐧𝐭 ⊢ (E 🡒 A.tnnilBoxApprox).toPropositional) : normalOf 𝔸 ⊢ E 🡒 A.tnnilApprox := by
  apply of_toPropositional
  simpa using hE.provable_imp_nnilApprox_iff.mpr h

lemma provable_tnnilApprox (h : 𝐈𝐧𝐭 ⊢ A.tnnilBoxApprox.toPropositional) :
    normalOf 𝔸 ⊢ A.tnnilApprox :=
  provable_imp_tnnilApprox (E := ⊤) (by simp) (C_of_conseq h) ⨀ verum

@[simp, grind .]
lemma provable_tnnilApprox_mdp :
    normalOf 𝔸 ⊢ (A 🡒 B).tnnilApprox 🡒 A.tnnilApprox 🡒 B.tnnilApprox := by
  apply CK_iff_CC.mp <| provable_imp_tnnilApprox (by simp [isNNIL_nnilApprox]) _
  simpa using CK_iff_CC.mpr <|
    C_trans (provable_nnilApprox_imp _) <| CCC_of_C_left <| provable_nnilApprox_imp _

lemma provable_tnnilApprox_imp_iff (hA : A.ImpModalized) :
    normalOf 𝔸 ⊢ (A 🡒 B).tnnilApprox 🡘 (A.tnnilBoxApprox 🡒 B.tnnilApprox) := by
  have hA' : A.tnnilBoxApprox.toPropositional.ImpFree := by simpa using hA
  apply E_intro
  · apply CK_iff_CC.mp <| provable_imp_tnnilApprox (by simp [isNNIL_nnilApprox, hA'.isNNIL]) _
    simpa using CK_iff_CC.mpr <| provable_nnilApprox_imp _
  · apply provable_imp_tnnilApprox (by simp [isNNIL_nnilApprox, hA'])
    simpa using CCC_of_C_right <| provable_nnilApprox_imp _

lemma provable_tnnilApprox_imp_congr (hC : C.ImpModalized)
    (h : normalOf 𝔸 ⊢ A.tnnilApprox 🡒 B.tnnilApprox) :
    normalOf 𝔸 ⊢ (C 🡒 A).tnnilApprox 🡒 (C 🡒 B).tnnilApprox :=
  C_trans (K_left <| provable_tnnilApprox_imp_iff hC) <| C_trans (CCC_of_C_right h) <|
    K_right <| provable_tnnilApprox_imp_iff hC

@[grind ←]
lemma provable_tnnilApprox_box_imp_box (h : normalOf 𝔸 ⊢ A.tnnilApprox 🡒 B.tnnilApprox) :
    normalOf 𝔸 ⊢ (□A 🡒 □B).tnnilApprox :=
  K_right (provable_tnnilApprox_imp_iff impModalized_box) ⨀ by simpa using box_mono h

/-- If the TNNIL approximations of the axioms of a normal logic are provable, then so are those of
its theorems.

- [AM18] -/
theorem tnnilApprox (h𝔸 : ∀ B ∈ 𝔸, normalOf 𝔹 ⊢ B.tnnilApprox) (h : normalOf 𝔸 ⊢ A) :
    normalOf 𝔹 ⊢ A.tnnilApprox := by
  induction h with
  | axm hA => exact h𝔸 _ hA
  | mdp _ _ ih₁ ih₂ => exact provable_tnnilApprox_mdp ⨀ ih₁ ⨀ ih₂
  | nec _ ih => simpa using nec ih
  | axiomK =>
    apply K_right (provable_tnnilApprox_imp_iff impModalized_box) ⨀ _
    apply C_trans _ <| K_right (provable_tnnilApprox_imp_iff impModalized_box)
    simpa using C_trans (box_mono provable_tnnilApprox_mdp) axiomK
  | _ => exact provable_tnnilApprox <| by simp

lemma provable_tnnilBoxApprox_iff_tnnilApprox_of_isTNNIL (hA : A.IsTNNIL) :
    normalOf 𝔸 ⊢ A.tnnilBoxApprox 🡘 A.tnnilApprox := by
  have h : A.tnnilBoxApprox.toPropositional.IsNNIL := by
    induction A <;> simp_all
  exact E_intro (provable_imp_tnnilApprox h C_id) provable_tnnilApprox_imp_tnnilBoxApprox

lemma provable_iff_tnnilBoxApprox_of_isTNNILBox (hA : A.IsTNNILBox) :
    normalOf 𝔸 ⊢ A 🡘 A.tnnilBoxApprox := by
  induction A with
  | atom | falsum => exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E (ihA hA.1) (ihB hA.2)
  | or A B ihA ihB => exact EAA_of_E_of_E (ihA hA.1) (ihB hA.2)
  | imp A B ihA ihB => exact ECC_of_E_of_E (ihA hA.1) (ihB hA.2)
  | box A ih =>
    have h := E_trans (ih <| IsTNNIL.isTNNILBox hA) <|
      provable_tnnilBoxApprox_iff_tnnilApprox_of_isTNNIL hA
    exact E_intro (box_mono <| K_left h) (box_mono <| K_right h)

/-- A formula in `TNNIL` is equivalent to its TNNIL approximation.

- [AM18] -/
theorem provable_iff_tnnilApprox_of_isTNNIL (hA : A.IsTNNIL) :
    normalOf 𝔸 ⊢ A 🡘 A.tnnilApprox :=
  E_trans (provable_iff_tnnilBoxApprox_of_isTNNILBox hA.isTNNILBox) <|
    provable_tnnilBoxApprox_iff_tnnilApprox_of_isTNNIL hA

end normalOf

/-! ### The TNNIL algorithm in `𝐢𝐆𝐋𝐂` -/

namespace iGLC

open normalOf

variable [DecidableEq α]

lemma provable_tnnilApprox_of_iGLCa (h : 𝐢𝐆𝐋𝐂𝐚 ⊢ A) : 𝐢𝐆𝐋𝐂 ⊢ A.tnnilApprox := by
  apply normalOf.tnnilApprox _ h
  have h₁ {B C : Formula α} : 𝐢𝐆𝐋𝐂 ⊢ (□B 🡒 C).tnnilApprox 🡘 (□B.tnnilApprox 🡒 C.tnnilApprox) :=
    provable_tnnilApprox_imp_iff impModalized_box
  rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩)
  · exact K_right h₁ ⨀ by simp
  · exact K_right h₁ ⨀ by simpa using C_trans (box_mono <| K_left h₁) axiomL
  · exact K_right (provable_tnnilApprox_imp_iff impModalized_atom) ⨀ by simp

/-- The TNNIL algorithm turns the least σ-relation into provable implication in `𝐢𝐆𝐋𝐂`.

- [AM18] -/
theorem provable_tnnilApprox_imp_tnnilApprox_of_sigmaRel (h : A ▶ B) :
    𝐢𝐆𝐋𝐂 ⊢ A.tnnilApprox 🡒 B.tnnilApprox := by
  induction h with
  | ofProvable h =>
    exact provable_tnnilApprox_mdp ⨀ provable_tnnilApprox_of_iGLCa (of_subset (by grind) h)
  | trans _ _ ih₁ ih₂ => exact C_trans ih₁ ih₂
  | andIntro _ _ ih₁ ih₂ => simpa using CK_of_C_of_C ih₁ ih₂
  | box _ ih => simpa using box_mono ih
  | orElim _ _ ih₁ ih₂ => simpa using left_A_intro ih₁ ih₂
  | disjBracket X C =>
    apply provable_imp_tnnilApprox (by simp [isNNIL_nnilApprox])
    have h := Propositional.Formula.SigmaRel.disjBracket
      (X.map fun p ↦ (p.1.tnnilBoxApprox.toPropositional, p.2.tnnilBoxApprox.toPropositional))
      C.tnnilBoxApprox.toPropositional
    simpa [Function.comp_def] using Propositional.Formula.sigmaRel_iff_provable_nnilApprox_imp.mp h
  | atomImp a _ ih => exact provable_tnnilApprox_imp_congr impModalized_atom ih
  | boxImp C _ ih => exact provable_tnnilApprox_imp_congr impModalized_box ih

/-- The TNNIL algorithm turns the calculus for preservativity over `𝐢𝐆𝐋𝐂𝐚` into provable
implication in `𝐢𝐆𝐋𝐂`. -/
theorem provable_tnnilApprox_imp_tnnilApprox_of_preservativityDerivable
    (h : 𝐢𝐆𝐋𝐂𝐚.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes ∪ leAxioms) A B) :
    𝐢𝐆𝐋𝐂 ⊢ A.tnnilApprox 🡒 B.tnnilApprox := by
  induction h with
  | imp h => exact provable_tnnilApprox_mdp ⨀ provable_tnnilApprox_of_iGLCa h
  | axm h =>
    rcases h with h | h
    · exact provable_tnnilApprox_imp_tnnilApprox_of_sigmaRel <|
        .of_mem_visserAxioms subset_rfl h
    · obtain rfl := mem_leAxioms_iff.mp h
      simp
  | conj _ _ ih₁ ih₂ => simpa using CK_of_C_of_C ih₁ ih₂
  | cut _ _ ih₁ ih₂ => exact C_trans ih₁ ih₂
  | disj _ _ ih₁ ih₂ => simpa using left_A_intro ih₁ ih₂
  | mont hC _ ih => exact provable_tnnilApprox_imp_congr (impModalized_of_mem_atomsOrBoxes hC) ih

end iGLC

end Logic

end FFL.IntuitionisticProvabilityLogic

end
