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
def IsNNIL (A : Formula (ν ⊕ π)) : Prop := A.outer.IsNNIL

@[simp, grind .]
lemma isNNIL_atom {a : ν ⊕ π} : (atom a).IsNNIL := by
  cases a <;> exact Propositional.Formula.isNNIL_atom
@[simp, grind .]
lemma isNNIL_bot : (⊥ : Formula (ν ⊕ π)).IsNNIL := Propositional.Formula.isNNIL_bot
@[simp, grind .]
lemma isNNIL_top : (⊤ : Formula (ν ⊕ π)).IsNNIL := Propositional.Formula.isNNIL_top
@[simp, grind =] lemma isNNIL_and : (A ⋏ B).IsNNIL ↔ A.IsNNIL ∧ B.IsNNIL := Iff.rfl
@[simp, grind =] lemma isNNIL_or : (A ⋎ B).IsNNIL ↔ A.IsNNIL ∧ B.IsNNIL := Iff.rfl
@[simp, grind =]
lemma isNNIL_imp : (A 🡒 B).IsNNIL ↔ A.ImpModalized ∧ B.IsNNIL := by simp [IsNNIL]
@[simp, grind =] lemma isNNIL_neg : (∼A).IsNNIL ↔ A.ImpModalized := by simp [IsNNIL]
@[simp, grind .] lemma isNNIL_box : (□A).IsNNIL := Propositional.Formula.isNNIL_atom

@[grind →]
lemma ImpModalized.isNNIL (h : A.ImpModalized) : A.IsNNIL := (impFree_outer.mpr h).isNNIL

@[simp, grind =]
lemma isNNIL_gödelTranslation : A.gödelTranslation.IsNNIL ↔ A.IsNNIL := by
  induction A with
  | atom a => cases a <;> simp
  | _ => simp_all

@[grind =>]
lemma OuterClosed.impModalized_substVar {θ : VarSubstitution ν π} (h : A.OuterClosed) :
    (A.substVar θ).ImpModalized ↔ A.ImpModalized := by
  simp [outerClosed_iff_forall_modalizedIn.mp h]

@[grind =>]
lemma OuterClosed.isNNIL_substVar {θ : VarSubstitution ν π} (h : A.OuterClosed) :
    (A.substVar θ).IsNNIL ↔ A.IsNNIL := by
  induction A with
  | atom a => cases a <;> simp_all
  | imp A B _ ihB => simp [h.1.impModalized_substVar, ihB h.2]
  | _ => simp_all

/-! ### Self-complete NNIL formulas -/

/-- The self-complete `NNIL` formulas, written `SN` in the literature.

- [Moj22] -/
def selfCompleteNNIL : Set (Formula (ν ⊕ π)) := {A ∈ selfComplete | A.IsNNIL}

/-- The self-complete `NNIL` formulas in which no variable occurs outside of boxes, written `SN(pb)`
in the literature.

- [Moj22] -/
def outerClosedSelfCompleteNNIL : Set (Formula (ν ⊕ π)) := {A ∈ selfCompleteNNIL | A.OuterClosed}

@[simp, grind =]
lemma mem_selfCompleteNNIL : A ∈ selfCompleteNNIL ↔ A ∈ selfComplete ∧ A.IsNNIL := Iff.rfl

@[simp, grind =]
lemma mem_outerClosedSelfCompleteNNIL :
    A ∈ outerClosedSelfCompleteNNIL ↔ A ∈ selfCompleteNNIL ∧ A.OuterClosed := Iff.rfl

@[simp↓]
lemma gödelTranslation_mem_selfCompleteNNIL : A.gödelTranslation ∈ selfCompleteNNIL ↔ A.IsNNIL := by
  grind

@[simp↓]
lemma gödelTranslation_mem_outerClosedSelfCompleteNNIL :
    A.gödelTranslation ∈ outerClosedSelfCompleteNNIL ↔ A.IsNNIL ∧ A.OuterClosed := by grind

lemma selfCompleteNNIL_eq_image :
    (selfCompleteNNIL : Set (Formula (ν ⊕ π))) = gödelTranslation '' {A | A.IsNNIL} := by
  ext A
  grind [selfComplete]

lemma outerClosedSelfCompleteNNIL_eq_image :
    (outerClosedSelfCompleteNNIL : Set (Formula (ν ⊕ π))) =
      gödelTranslation '' {A | A.IsNNIL ∧ A.OuterClosed} := by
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

lemma boxdot_imp_mem_outerClosedSelfCompleteNNIL (hA : A ∈ outerClosedSelfCompleteNNIL)
    (hA' : A.ImpModalized) (hB : B ∈ outerClosedSelfCompleteNNIL) :
    ⊡(A 🡒 B) ∈ outerClosedSelfCompleteNNIL := by grind

lemma conj₂_mem_outerClosedSelfCompleteNNIL : ∀ {Γ : List (Formula (ν ⊕ π))}, Γ ≠ [] →
    (∀ A ∈ Γ, A ∈ outerClosedSelfCompleteNNIL) → ⋀Γ ∈ outerClosedSelfCompleteNNIL
  | [A], _, h => h A (by simp)
  | A :: B :: Γ, _, h => and_mem_outerClosedSelfCompleteNNIL (h A <| by simp) <|
    conj₂_mem_outerClosedSelfCompleteNNIL (by simp) fun C hC ↦ h C (.tail _ hC)

lemma boxdot_top_mem_outerClosedSelfCompleteNNIL :
    (⊡⊤ : Formula (ν ⊕ π)) ∈ outerClosedSelfCompleteNNIL := by simp

end Formula

/-- The class `NNIL` of modal formulas.

- [Moj22] -/
abbrev NNILFormula (ν π : Type*) := {A : Formula (ν ⊕ π) // A.IsNNIL}

open Formula

namespace Logic

variable {A : Formula (ν ⊕ π)}

lemma gödelTranslation_imp_self_of_isNNIL {T : Logic (ν ⊕ π)} [Entailment.Minimal T]
    (hT : ∀ x, ¬A.ModalizedIn (.inl x) → T ⊢ atom (.inl x) 🡒 □(atom (.inl x))) (hA : A.IsNNIL) :
    T ⊢ A.gödelTranslation 🡒 A := by
  induction A with
  | atom a => cases a <;> simp
  | and A B ihA ihB => exact CKK_of_C_of_C (ihA (by grind) hA.1) (ihB (by grind) hA.2)
  | or A B ihA ihB => exact CAA_of_C_of_C (ihA (by grind) hA.1) (ihB (by grind) hA.2)
  | imp A B _ ihB =>
    obtain ⟨hA, hB⟩ := isNNIL_imp.mp hA
    have h₁ : T ⊢ A 🡒 A.gödelTranslation :=
      K_left <| iff_gödelTranslation_of_impModalized (by grind) hA
    exact C_trans and₁ <| C_trans (CCC_of_C_left h₁) <| CCC_of_C_right <| ihB (by grind) hB
  | _ => exact C_id

/-- - [Moj22] -/
theorem IPC.gödelTranslation_imp_self_of_isNNIL (hA : A.IsNNIL) (hA' : A.OuterClosed) :
    (Logic.IPC : Logic (ν ⊕ π)) ⊢ A.gödelTranslation 🡒 A :=
  Logic.gödelTranslation_imp_self_of_isNNIL
    (fun x h ↦ (h <| outerClosed_iff_forall_modalizedIn.mp hA' x).elim) hA

/-- - [Moj22] -/
theorem iK4Ca.gödelTranslation_imp_self_of_isNNIL (hA : A.IsNNIL) :
    𝐢𝐊𝟒𝐂𝐚 ⊢ A.gödelTranslation 🡒 A :=
  Logic.gödelTranslation_imp_self_of_isNNIL (fun _ _ ↦ axiomCPa) hA

end Logic

end FFL.IntuitionisticProvabilityLogic

end
