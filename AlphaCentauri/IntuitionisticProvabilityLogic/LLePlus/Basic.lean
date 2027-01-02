module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLC.Basic

/-!
# The logic `𝐋𝐋𝐞⁺`

Leivant's translation, and the extension of `𝐢𝐆𝐋` by the completeness principle for atoms and by
Leivant's principle in the form given by the translation.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment

variable {α : Type*}

namespace Formula

variable {A B : Formula α}

/-- Leivant's translation, written `Aˡ` in the literature. It acts neither inside boxes nor in the
antecedents of implications, and it leaves an implication unchanged if its antecedent has an
implication outside of boxes.

- [AM18]
-/
def leivant : Formula α → Formula α
  | #a       => #a
  | ⊥        => ⊥
  | .and A B => A.leivant ⋏ B.leivant
  | .or A B  => (A.leivant ⋏ □A.leivant) ⋎ (B.leivant ⋏ □B.leivant)
  | .imp A B => if A.ImpModalized then A 🡒 B.leivant else A 🡒 B
  | .box A   => □A

@[simp, grind =] lemma leivant_atom {a : α} : (#a).leivant = #a := rfl
@[simp, grind =] lemma leivant_bot : (⊥ : Formula α).leivant = ⊥ := rfl
@[simp, grind =] lemma leivant_and : (A ⋏ B).leivant = A.leivant ⋏ B.leivant := rfl
@[simp, grind =]
lemma leivant_or : (A ⋎ B).leivant = (A.leivant ⋏ □A.leivant) ⋎ (B.leivant ⋏ □B.leivant) := rfl
@[simp, grind =]
lemma leivant_imp_of_impModalized (h : A.ImpModalized) : (A 🡒 B).leivant = A 🡒 B.leivant :=
  ite_eq_left h
@[simp, grind =]
lemma leivant_imp_of_not_impModalized (h : ¬A.ImpModalized) : (A 🡒 B).leivant = A 🡒 B :=
  ite_eq_right h
@[simp, grind =] lemma leivant_neg : (∼A).leivant = ∼A := ite_self _
@[simp, grind =] lemma leivant_top : (⊤ : Formula α).leivant = ⊤ := leivant_neg
@[simp, grind =] lemma leivant_box : (□A).leivant = □A := rfl

end Formula

namespace Logic

open normalOf

variable {𝔸 : Set (Formula α)} {A : Formula α} {a : α}

/-- - [AM18] -/
@[simp, grind .]
theorem normalOf.provable_leivant_imp : normalOf 𝔸 ⊢ A.leivant 🡒 A := by
  induction A with
  | atom | falsum | box => exact C_id
  | and A B ihA ihB => exact CKK_of_C_of_C ihA ihB
  | or A B ihA ihB => exact CAA_of_C_of_C (C_trans and₁ ihA) (C_trans and₁ ihB)
  | imp A B _ ihB =>
    by_cases h : A.ImpModalized
    · simpa [h] using CCC_of_C_right ihB
    · simp [h]

@[simp, grind .]
lemma iGLC.provable_imp_leivant : 𝐢𝐆𝐋𝐂 ⊢ A 🡒 A.leivant := by
  induction A with
  | atom | falsum | box => exact C_id
  | and A B ihA ihB => exact CKK_of_C_of_C ihA ihB
  | or A B ihA ihB =>
    exact CAA_of_C_of_C (CK_of_C_of_C ihA <| C_trans ihA axiomCP)
      (CK_of_C_of_C ihB <| C_trans ihB axiomCP)
  | imp A B _ ihB =>
    by_cases h : A.ImpModalized
    · simpa [h] using CCC_of_C_right ihB
    · simp [h]

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A`, `□(□A 🡒 A) 🡒 □A`,
`#a 🡒 □#a` for atoms `a`, and `□A 🡒 □A.leivant`.

- [AM18]
-/
abbrev LLePlus : Logic α :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {#a 🡒 □#a | a} ∪ {□A 🡒 □A.leivant | A})

notation "𝐋𝐋𝐞⁺" => LLePlus

namespace LLePlus

@[simp, grind .] lemma axiom4 : 𝐋𝐋𝐞⁺ ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .] lemma axiomL : 𝐋𝐋𝐞⁺ ⊢ □(□A 🡒 A) 🡒 □A := axm (by simp)

@[simp, grind .] lemma axiomCPa : 𝐋𝐋𝐞⁺ ⊢ #a 🡒 □#a := axm (by simp)

@[simp, grind .] lemma axiomLePlus : 𝐋𝐋𝐞⁺ ⊢ □A 🡒 □A.leivant := axm (by simp)

lemma of_iGL (h : 𝐢𝐆𝐋 ⊢ A) : 𝐋𝐋𝐞⁺ ⊢ A := of_subset (by grind) h

end LLePlus

/-- - [AM18] -/
theorem iGLC.of_LLePlus (h : 𝐋𝐋𝐞⁺ ⊢ A) : 𝐢𝐆𝐋𝐂 ⊢ A := by
  apply of_forall_axm _ h
  rintro _ (((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩) | ⟨B, rfl⟩)
  · exact axiom4
  · exact axiomL
  · exact axiomCP
  · exact box_mono provable_imp_leivant

end Logic

end FFL.IntuitionisticProvabilityLogic

end
