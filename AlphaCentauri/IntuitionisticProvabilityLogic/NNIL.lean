module

public import AlphaCentauri.IntuitionisticProvabilityLogic.GödelTranslation
public import AlphaCentauri.Propositional.Formula.NNIL

/-!
# NNIL modal formulas

Modal formulas with no nesting of implications to the left outside of boxes, and those of them that
are self-complete.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

variable {ν π : Type*}

namespace Formula

variable {A B : Formula (ν ⊕ π)}

@[simp, grind =]
lemma impFree_outer : A.outer.ImpFree ↔ A.ImpModalized := by
  induction A with
  | atom a => cases a <;> simp
  | _ => simp_all

/-- The class `NNIL` of modal formulas: outside of boxes, no implication occurs in the antecedent of
an implication.

- [Moj22] -/
def NNIL (A : Formula (ν ⊕ π)) : Prop := A.outer.NNIL

@[simp, grind .]
lemma nnil_atom {a : ν ⊕ π} : (atom a).NNIL := by cases a <;> exact Propositional.Formula.nnil_atom
@[simp, grind .]
lemma nnil_bot : (⊥ : Formula (ν ⊕ π)).NNIL := Propositional.Formula.nnil_bot
@[simp, grind .]
lemma nnil_top : (⊤ : Formula (ν ⊕ π)).NNIL := Propositional.Formula.nnil_top
@[simp, grind =] lemma nnil_and : (A ⋏ B).NNIL ↔ A.NNIL ∧ B.NNIL := Iff.rfl
@[simp, grind =] lemma nnil_or : (A ⋎ B).NNIL ↔ A.NNIL ∧ B.NNIL := Iff.rfl
@[simp, grind =]
lemma nnil_imp : (A 🡒 B).NNIL ↔ A.ImpModalized ∧ B.NNIL := by simp [NNIL]
@[simp, grind =] lemma nnil_neg : (∼A).NNIL ↔ A.ImpModalized := by simp [NNIL]
@[simp, grind .] lemma nnil_box : (□A).NNIL := Propositional.Formula.nnil_atom

@[grind →]
lemma ImpModalized.nnil (h : A.ImpModalized) : A.NNIL := (impFree_outer.mpr h).nnil

@[simp, grind =]
lemma nnil_gödelTranslation : A.gödelTranslation.NNIL ↔ A.NNIL := by
  induction A with
  | atom a => cases a <;> simp
  | _ => simp_all

/-! ### Self-complete NNIL formulas -/

/-- The self-complete `NNIL` formulas, written `SN` in the literature.

- [Moj22] -/
def selfCompleteNNIL : Set (Formula (ν ⊕ π)) := {A ∈ selfComplete | A.NNIL}

/-- The self-complete `NNIL` formulas in which no variable occurs outside of boxes, written `SN(pb)`
in the literature.

- [Moj22] -/
def outerClosedSelfCompleteNNIL : Set (Formula (ν ⊕ π)) := {A ∈ selfCompleteNNIL | A.OuterClosed}

@[simp, grind =]
lemma mem_selfCompleteNNIL : A ∈ selfCompleteNNIL ↔ A ∈ selfComplete ∧ A.NNIL := Iff.rfl

@[simp, grind =]
lemma mem_outerClosedSelfCompleteNNIL :
    A ∈ outerClosedSelfCompleteNNIL ↔ A ∈ selfCompleteNNIL ∧ A.OuterClosed := Iff.rfl

@[simp↓]
lemma gödelTranslation_mem_selfCompleteNNIL : A.gödelTranslation ∈ selfCompleteNNIL ↔ A.NNIL := by
  grind

@[simp↓]
lemma gödelTranslation_mem_outerClosedSelfCompleteNNIL :
    A.gödelTranslation ∈ outerClosedSelfCompleteNNIL ↔ A.NNIL ∧ A.OuterClosed := by grind

lemma selfCompleteNNIL_eq_image :
    (selfCompleteNNIL : Set (Formula (ν ⊕ π))) = gödelTranslation '' {A | A.NNIL} := by
  ext A
  grind [selfComplete]

lemma outerClosedSelfCompleteNNIL_eq_image :
    (outerClosedSelfCompleteNNIL : Set (Formula (ν ⊕ π))) =
      gödelTranslation '' {A | A.NNIL ∧ A.OuterClosed} := by
  ext A
  grind [selfComplete]

lemma and_mem_selfCompleteNNIL (hA : A ∈ selfCompleteNNIL) (hB : B ∈ selfCompleteNNIL) :
    A ⋏ B ∈ selfCompleteNNIL := by grind

lemma or_mem_selfCompleteNNIL :
    A ⋎ B ∈ selfCompleteNNIL ↔ A ∈ selfCompleteNNIL ∧ B ∈ selfCompleteNNIL := by grind

lemma and_mem_outerClosedSelfCompleteNNIL (hA : A ∈ outerClosedSelfCompleteNNIL)
    (hB : B ∈ outerClosedSelfCompleteNNIL) : A ⋏ B ∈ outerClosedSelfCompleteNNIL := by grind

lemma or_mem_outerClosedSelfCompleteNNIL : A ⋎ B ∈ outerClosedSelfCompleteNNIL ↔
    A ∈ outerClosedSelfCompleteNNIL ∧ B ∈ outerClosedSelfCompleteNNIL := by grind

lemma top_and_box_top_mem_outerClosedSelfCompleteNNIL :
    (⊤ ⋏ □⊤ : Formula (ν ⊕ π)) ∈ outerClosedSelfCompleteNNIL := by simp

end Formula

open Formula

namespace Logic

variable {A : Formula (ν ⊕ π)}

lemma gödelTranslation_imp_self_of_nnil {T : Logic (ν ⊕ π)} [Entailment.Minimal T]
    (hT : ∀ x, ¬A.ModalizedIn (.inl x) → T ⊢ atom (.inl x) 🡒 □(atom (.inl x))) (hA : A.NNIL) :
    T ⊢ A.gödelTranslation 🡒 A := by
  induction A with
  | atom a => cases a <;> simp
  | and A B ihA ihB => exact CKK_of_C_of_C (ihA (by grind) hA.1) (ihB (by grind) hA.2)
  | or A B ihA ihB => exact CAA_of_C_of_C (ihA (by grind) hA.1) (ihB (by grind) hA.2)
  | imp A B _ ihB =>
    obtain ⟨hA, hB⟩ := nnil_imp.mp hA
    have h₁ : T ⊢ A 🡒 A.gödelTranslation :=
      K_left <| iff_gödelTranslation_of_impModalized (by grind) hA
    exact C_trans and₁ <| C_trans (CCC_of_C_left h₁) <| CCC_of_C_right <| ihB (by grind) hB
  | _ => exact C_id

/-- - [Moj22] -/
theorem IPC.gödelTranslation_imp_self_of_nnil (hA : A.NNIL) (hA' : A.OuterClosed) :
    (Logic.IPC : Logic (ν ⊕ π)) ⊢ A.gödelTranslation 🡒 A :=
  Logic.gödelTranslation_imp_self_of_nnil
    (fun x h ↦ (h <| outerClosed_iff_forall_modalizedIn.mp hA' x).elim) hA

/-- - [Moj22] -/
theorem iK4Ca.gödelTranslation_imp_self_of_nnil (hA : A.NNIL) : 𝐢𝐊𝟒𝐂𝐚 ⊢ A.gödelTranslation 🡒 A :=
  Logic.gödelTranslation_imp_self_of_nnil (fun _ _ ↦ axiomCPa) hA

end Logic

end FFL.IntuitionisticProvabilityLogic

end
