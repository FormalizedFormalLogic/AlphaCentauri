module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCa.Basic
public import Foundation.Meta.IntProver

/-!
# Gödel translation outside of boxes

The translation that joins the variables and the implications outside of boxes with their own boxes,
the closure of logics under it, and the self-complete formulas, which are its values.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

variable {ν π : Type*}

namespace Formula

variable {A B : Formula (ν ⊕ π)} {x : ν} {p : π}

/-- Every variable and every implication outside of boxes is joined with its own box. Unlike the box
translation, it does not translate inside boxes.

- [Moj22] -/
def gödelTranslation : Formula (ν ⊕ π) → Formula (ν ⊕ π)
  | .atom (.inl x) => ⊡(atom (.inl x))
  | .atom (.inr p) => atom (.inr p)
  | .falsum        => ⊥
  | .and A B       => A.gödelTranslation ⋏ B.gödelTranslation
  | .or A B        => A.gödelTranslation ⋎ B.gödelTranslation
  | .imp A B       => ⊡(A.gödelTranslation 🡒 B.gödelTranslation)
  | .box A         => □A

/-- The variant of `Formula.gödelTranslation` that leaves the variables unchanged.

- [Moj22] -/
def gödelTranslationImp : Formula (ν ⊕ π) → Formula (ν ⊕ π)
  | .atom a  => atom a
  | .falsum  => ⊥
  | .and A B => A.gödelTranslationImp ⋏ B.gödelTranslationImp
  | .or A B  => A.gödelTranslationImp ⋎ B.gödelTranslationImp
  | .imp A B => ⊡(A.gödelTranslationImp 🡒 B.gödelTranslationImp)
  | .box A   => □A

@[simp, grind =]
lemma gödelTranslation_atom_inl :
    (atom (.inl x) : Formula (ν ⊕ π)).gödelTranslation = ⊡(atom (.inl x)) := rfl
@[simp, grind =]
lemma gödelTranslation_atom_inr :
    (atom (.inr p) : Formula (ν ⊕ π)).gödelTranslation = atom (.inr p) := rfl
@[simp, grind =] lemma gödelTranslation_bot : (⊥ : Formula (ν ⊕ π)).gödelTranslation = ⊥ := rfl
@[simp, grind =]
lemma gödelTranslation_top : (⊤ : Formula (ν ⊕ π)).gödelTranslation = ⊡⊤ := rfl
@[simp, grind =]
lemma gödelTranslation_and :
    (A ⋏ B).gödelTranslation = A.gödelTranslation ⋏ B.gödelTranslation := rfl
@[simp, grind =]
lemma gödelTranslation_or :
    (A ⋎ B).gödelTranslation = A.gödelTranslation ⋎ B.gödelTranslation := rfl
@[simp, grind =]
lemma gödelTranslation_imp :
    (A 🡒 B).gödelTranslation = ⊡(A.gödelTranslation 🡒 B.gödelTranslation) := rfl
@[simp, grind =]
lemma gödelTranslation_neg :
    (∼A).gödelTranslation = ⊡(∼A.gödelTranslation) := rfl
@[simp, grind =] lemma gödelTranslation_box : (□A).gödelTranslation = □A := rfl

@[simp, grind =]
lemma gödelTranslationImp_atom {a : ν ⊕ π} : (atom a).gödelTranslationImp = atom a := rfl
@[simp, grind =]
lemma gödelTranslationImp_bot : (⊥ : Formula (ν ⊕ π)).gödelTranslationImp = ⊥ := rfl
@[simp, grind =]
lemma gödelTranslationImp_top : (⊤ : Formula (ν ⊕ π)).gödelTranslationImp = ⊡⊤ := rfl
@[simp, grind =]
lemma gödelTranslationImp_and :
    (A ⋏ B).gödelTranslationImp = A.gödelTranslationImp ⋏ B.gödelTranslationImp := rfl
@[simp, grind =]
lemma gödelTranslationImp_or :
    (A ⋎ B).gödelTranslationImp = A.gödelTranslationImp ⋎ B.gödelTranslationImp := rfl
@[simp, grind =]
lemma gödelTranslationImp_imp :
    (A 🡒 B).gödelTranslationImp = ⊡(A.gödelTranslationImp 🡒 B.gödelTranslationImp) := rfl
@[simp, grind =]
lemma gödelTranslationImp_neg :
    (∼A).gödelTranslationImp = ⊡(∼A.gödelTranslationImp) := rfl
@[simp, grind =] lemma gödelTranslationImp_box : (□A).gödelTranslationImp = □A := rfl

@[simp, grind =]
lemma gödelTranslation_eq_gödelTranslationImp_iff :
    A.gödelTranslation = A.gödelTranslationImp ↔ A.OuterClosed := by
  induction A with
  | atom a => cases a <;> simp
  | _ => simp_all

@[simp]
lemma gödelTranslation_eq_self_iff :
    A.gödelTranslation = A ↔ A.ImpModalized ∧ A.OuterClosed := by
  induction A with
  | atom a => cases a <;> simp
  | and A B ihA ihB | or A B ihA ihB => simp [ihA, ihB, and_and_and_comm]
  | _ => simp

@[simp, grind =]
lemma outerClosed_gödelTranslation : A.gödelTranslation.OuterClosed ↔ A.OuterClosed := by
  induction A with
  | atom a => cases a <;> simp
  | _ => simp_all

@[simp, grind =]
lemma impModalized_gödelTranslation : A.gödelTranslation.ImpModalized ↔ A.ImpModalized := by
  induction A with
  | atom a => cases a <;> simp
  | _ => simp_all

@[simp, grind =]
lemma modalizedIn_gödelTranslation {a : ν ⊕ π} :
    A.gödelTranslation.ModalizedIn a ↔ A.ModalizedIn a := by
  induction A with
  | atom b => cases b <;> simp
  | _ => simp_all

/-! ### Self-complete formulas -/

/-- The self-complete formulas: the values of `Formula.gödelTranslation`.

- [Moj22] -/
def selfComplete : Set (Formula (ν ⊕ π)) := Set.range gödelTranslation

@[simp↓, grind .]
lemma gödelTranslation_mem_selfComplete : A.gödelTranslation ∈ selfComplete := Set.mem_range_self A

@[simp, grind .]
lemma atom_inl_notMem_selfComplete : (atom (.inl x) : Formula (ν ⊕ π)) ∉ selfComplete := by
  rintro ⟨A, h⟩
  cases A with
  | atom a => cases a <;> simp at h
  | _ => simp at h

@[simp, grind .]
lemma boxdot_atom_inl_mem_selfComplete :
    (⊡(atom (.inl x)) : Formula (ν ⊕ π)) ∈ selfComplete := ⟨atom (.inl x), rfl⟩

@[simp, grind .]
lemma atom_inr_mem_selfComplete : (atom (.inr p) : Formula (ν ⊕ π)) ∈ selfComplete :=
  ⟨atom (.inr p), rfl⟩

@[simp, grind .]
lemma bot_mem_selfComplete : (⊥ : Formula (ν ⊕ π)) ∈ selfComplete := ⟨⊥, rfl⟩

@[simp, grind .]
lemma boxdot_top_mem_selfComplete : (⊡⊤ : Formula (ν ⊕ π)) ∈ selfComplete := ⟨⊤, rfl⟩

@[simp, grind .]
lemma box_mem_selfComplete : □A ∈ selfComplete := ⟨□A, rfl⟩

@[grind ←]
lemma and_mem_selfComplete (hA : A ∈ selfComplete) (hB : B ∈ selfComplete) :
    A ⋏ B ∈ selfComplete := by
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  exact ⟨A ⋏ B, rfl⟩

@[simp, grind =]
lemma or_mem_selfComplete : A ⋎ B ∈ selfComplete ↔ A ∈ selfComplete ∧ B ∈ selfComplete := by
  constructor
  · rintro ⟨C, h⟩
    cases C with
    | atom a => cases a <;> simp at h
    | or C D => grind
    | _ => simp at h
  · rintro ⟨⟨A, rfl⟩, ⟨B, rfl⟩⟩
    exact ⟨A ⋎ B, rfl⟩

@[grind ←]
lemma boxdot_imp_mem_selfComplete (hA : A ∈ selfComplete) (hB : B ∈ selfComplete) :
    ⊡(A 🡒 B) ∈ selfComplete := by
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  exact ⟨A 🡒 B, rfl⟩

@[simp, grind .]
lemma imp_notMem_selfComplete : A 🡒 B ∉ selfComplete := by
  rintro ⟨C, h⟩
  cases C with
  | atom a => cases a <;> simp at h
  | _ => simp at h

end Formula

open Formula

namespace Logic

variable {A B : Formula (ν ⊕ π)}

lemma iff_gödelTranslation_of_impModalized {T : Logic (ν ⊕ π)} [Entailment.Minimal T]
    (hT : ∀ x, ¬A.ModalizedIn (.inl x) → T ⊢ atom (.inl x) 🡒 □(atom (.inl x)))
    (hA : A.ImpModalized) : T ⊢ A 🡘 A.gödelTranslation := by
  induction A with
  | atom a =>
    rcases a with x | p
    · exact E_intro (CK_of_C_of_C C_id <| hT x (by simp)) and₁
    · exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E (ihA (by grind) hA.1) (ihB (by grind) hA.2)
  | or A B ihA ihB => exact EAA_of_E_of_E (ihA (by grind) hA.1) (ihB (by grind) hA.2)
  | imp => exact hA.elim
  | _ => exact E_id

namespace normalOf

variable {𝔸 : Set (Formula (ν ⊕ π))}

/-! ### Closure of logics under the translation -/

section

variable (h4 : ∀ B, normalOf 𝔸 ⊢ □B 🡒 □□B)
  (hCPp : ∀ p, normalOf 𝔸 ⊢ atom (.inr p) 🡒 □(atom (.inr p)))

include h4 hCPp

lemma gödelTranslation_imp_box (A : Formula (ν ⊕ π)) :
    normalOf 𝔸 ⊢ A.gödelTranslation 🡒 □A.gödelTranslation := by
  induction A with
  | atom a =>
    rcases a with x | p
    · exact boxdot_imp_box_boxdot (h4 _)
    · exact hCPp p
  | falsum => exact efq
  | and A B ihA ihB => exact C_trans (CKK_of_C_of_C ihA ihB) box_and
  | or A B ihA ihB => exact left_A_intro (C_trans ihA <| box_mono or₁) (C_trans ihB <| box_mono or₂)
  | imp A B => exact boxdot_imp_box_boxdot (h4 _)
  | box A => exact h4 A

lemma gödelTranslation_curry {C : Formula (ν ⊕ π)}
    (h : normalOf 𝔸 ⊢ (A ⋏ B).gödelTranslation 🡒 C.gödelTranslation) :
    normalOf 𝔸 ⊢ A.gödelTranslation 🡒 (B 🡒 C).gödelTranslation :=
  imp_boxdot_of_and_imp (gödelTranslation_imp_box h4 hCPp A) h

end

@[grind ←]
lemma gödelTranslation_imp_of_imp (h : normalOf 𝔸 ⊢ A.gödelTranslation 🡒 B.gödelTranslation) :
    normalOf 𝔸 ⊢ (A 🡒 B).gödelTranslation := K_intro h (nec h)

/-- - [Moj22] -/
theorem gödelTranslation (h4 : ∀ B, normalOf 𝔸 ⊢ □B 🡒 □□B)
    (hCPp : ∀ p, normalOf 𝔸 ⊢ atom (.inr p) 🡒 □(atom (.inr p)))
    (h𝔸 : ∀ B ∈ 𝔸, normalOf 𝔸 ⊢ B.gödelTranslation) (h : normalOf 𝔸 ⊢ A) :
    normalOf 𝔸 ⊢ A.gödelTranslation := by
  classical
  have curry {A B C : Formula (ν ⊕ π)} := gödelTranslation_curry (A := A) (B := B) (C := C) h4 hCPp
  induction h with
  | axm hA => exact h𝔸 _ hA
  | mdp _ _ ih₁ ih₂ => exact K_left ih₁ ⨀ ih₂
  | nec h _ => exact nec h
  | verum => exact gödelTranslation_imp_of_imp C_id
  | implyK => exact gödelTranslation_imp_of_imp <| curry and₁
  | implyS =>
    apply gödelTranslation_imp_of_imp
    apply curry
    apply curry
    simp only [gödelTranslation_and, gödelTranslation_imp]
    int_prover
  | andElimL => exact gödelTranslation_imp_of_imp and₁
  | andElimR => exact gödelTranslation_imp_of_imp and₂
  | andIntro => exact gödelTranslation_imp_of_imp <| curry C_id
  | orIntroL => exact gödelTranslation_imp_of_imp or₁
  | orIntroR => exact gödelTranslation_imp_of_imp or₂
  | orElim =>
    apply gödelTranslation_imp_of_imp
    apply curry
    apply curry
    simp only [gödelTranslation_and, gödelTranslation_imp, gödelTranslation_or]
    int_prover
  | efq => exact gödelTranslation_imp_of_imp efq
  | axiomK => exact gödelTranslation_imp_of_imp <| curry <| CK_iff_CC.mpr axiomK

lemma gödelTranslationImp_iff_gödelTranslation
    (h : ∀ x, normalOf 𝔸 ⊢ atom (.inl x) 🡒 □(atom (.inl x))) :
    normalOf 𝔸 ⊢ A.gödelTranslationImp 🡘 A.gödelTranslation := by
  induction A with
  | atom a =>
    rcases a with x | p
    · exact E_intro (CK_of_C_of_C C_id <| h x) and₁
    · exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
  | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
  | imp A B ihA ihB =>
    have h₁ := ECC_of_E_of_E ihA ihB
    exact EKK_of_E_of_E h₁ <| E_intro (box_mono <| K_left h₁) (box_mono <| K_right h₁)
  | _ => exact E_id

end normalOf

/-! ### Logics with completeness axioms -/

namespace iK4Cp

open normalOf

/-- - [Moj22] -/
theorem gödelTranslation (h : 𝐢𝐊𝟒𝐂𝐩 ⊢ A) : 𝐢𝐊𝟒𝐂𝐩 ⊢ A.gödelTranslation := by
  apply normalOf.gödelTranslation (fun _ ↦ axiom4) (fun _ ↦ axiomCPp) _ h
  rintro _ (⟨B, rfl⟩ | ⟨p, rfl⟩)
  · exact gödelTranslation_imp_of_imp axiom4
  · exact gödelTranslation_imp_of_imp axiomCPp

/-- - [Moj22] -/
theorem gödelTranslation_of_IPC (h : (Logic.IPC : Logic (ν ⊕ π)) ⊢ A) :
    𝐢𝐊𝟒𝐂𝐩 ⊢ A.gödelTranslation := gödelTranslation <| IPC.subset_normalOf _ h

lemma gödelTranslation_imp_box : 𝐢𝐊𝟒𝐂𝐩 ⊢ A.gödelTranslation 🡒 □A.gödelTranslation :=
  normalOf.gödelTranslation_imp_box (fun _ ↦ axiom4) (fun _ ↦ axiomCPp) A

end iK4Cp

/-- The formulas that imply their own box in `T`, called self-provable in `T`.

- [Moj22] -/
def selfProvable {α : Type*} (T : Logic α) : Set (Formula α) := {A | T ⊢ A 🡒 □A}

@[simp, grind =]
lemma mem_selfProvable {α : Type*} {T : Logic α} {A : Formula α} :
    A ∈ T.selfProvable ↔ T ⊢ A 🡒 □A := Iff.rfl

/-- - [Moj22] -/
theorem selfComplete_subset_selfProvable {T : Logic (ν ⊕ π)} (hT : 𝐢𝐊𝟒𝐂𝐩 ⊆ T) :
    selfComplete ⊆ T.selfProvable := by
  rintro _ ⟨A, rfl⟩
  exact hT iK4Cp.gödelTranslation_imp_box

open normalOf in
/-- - [Moj22] -/
theorem iGLCp.gödelTranslation (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ A) : 𝐢𝐆𝐋𝐂𝐩 ⊢ A.gödelTranslation := by
  apply normalOf.gödelTranslation (fun _ ↦ axiom4) (fun _ ↦ axiomCPp) _ h
  rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨p, rfl⟩)
  · exact gödelTranslation_imp_of_imp axiom4
  · exact gödelTranslation_imp_of_imp axiomL
  · exact gödelTranslation_imp_of_imp axiomCPp

open normalOf in
/-- - [Moj22] -/
theorem iGLCa.gödelTranslation (h : 𝐢𝐆𝐋𝐂𝐚 ⊢ A) : 𝐢𝐆𝐋𝐂𝐚 ⊢ A.gödelTranslation := by
  apply normalOf.gödelTranslation (fun _ ↦ axiom4) (fun _ ↦ axiomCPa) _ h
  rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨x | p, rfl⟩)
  · exact gödelTranslation_imp_of_imp axiom4
  · exact gödelTranslation_imp_of_imp axiomL
  · exact gödelTranslation_imp_of_imp and₂
  · exact gödelTranslation_imp_of_imp axiomCPa

namespace iK4Ca

lemma gödelTranslationImp_iff_gödelTranslation :
    𝐢𝐊𝟒𝐂𝐚 ⊢ A.gödelTranslationImp 🡘 A.gödelTranslation :=
  normalOf.gödelTranslationImp_iff_gödelTranslation fun _ ↦ axiomCPa

lemma iff_gödelTranslation_of_impModalized (hA : A.ImpModalized) :
    𝐢𝐊𝟒𝐂𝐚 ⊢ A 🡘 A.gödelTranslation :=
  Logic.iff_gödelTranslation_of_impModalized (fun _ _ ↦ axiomCPa) hA

end iK4Ca

end Logic

end FFL.IntuitionisticProvabilityLogic

end
