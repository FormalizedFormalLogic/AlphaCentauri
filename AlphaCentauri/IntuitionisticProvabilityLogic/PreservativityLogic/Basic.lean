module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.Axiomatization
public import AlphaCentauri.IntuitionisticProvabilityLogic.PreservativityLogic.Formula

/-!
# Preservativity logics

The logics in the language with `▷` that are given by axioms and the principles of preservativity
for a set of formulas, the logics `𝐢𝐏𝐇` and `𝐢𝐏𝐇𝛔`, the Löb preservativity principle, and the
containment of `𝐢𝐆𝐋𝐂𝐚𝐇𝛔` in `𝐢𝐏𝐇𝛔`.

- [Iem01A]
- [Moj22]
-/

@[expose] public section

namespace FFL.PreservativityLogic

open Entailment Formula
open IntuitionisticProvabilityLogic.Formula (toPreservativity)
open IntuitionisticProvabilityLogic.Logic (normalOf visserAxioms leAxioms mem_leAxioms_iff
  exists_mem_visserAxioms_map iGLCa.goodCompleteCa)

variable {α ν π : Type*}

namespace Formula

/-- The atoms, the formulas `□A` and `⊥`, written `vpb` in the literature. -/
def atomsOrBoxes : Set (Formula α) := {A | A = ⊥ ∨ (∃ a, A = atom a) ∨ ∃ B, A = □B}

/-- The parameters, the formulas `□A` and `⊥`, written `pb` in the literature. -/
def parametersOrBoxes : Set (Formula (ν ⊕ π)) :=
  {A | A = ⊥ ∨ (∃ p, A = atom (.inr p)) ∨ ∃ B, A = □B}

section

variable {A : Formula α} {a : α}

@[simp, grind .] lemma bot_mem_atomsOrBoxes : (⊥ : Formula α) ∈ atomsOrBoxes := .inl rfl
@[simp, grind .]
lemma atom_mem_atomsOrBoxes : atom a ∈ atomsOrBoxes := .inr <| .inl ⟨a, rfl⟩
@[simp, grind .] lemma box_mem_atomsOrBoxes : □A ∈ atomsOrBoxes := .inr <| .inr ⟨A, rfl⟩

end

section

variable {A : Formula (ν ⊕ π)} {p : π}

@[simp, grind .]
lemma bot_mem_parametersOrBoxes : (⊥ : Formula (ν ⊕ π)) ∈ parametersOrBoxes := .inl rfl
@[simp, grind .]
lemma atom_inr_mem_parametersOrBoxes : (atom (.inr p) : Formula (ν ⊕ π)) ∈ parametersOrBoxes :=
  .inr <| .inl ⟨p, rfl⟩
@[simp, grind .]
lemma box_mem_parametersOrBoxes : □A ∈ parametersOrBoxes := .inr <| .inr ⟨A, rfl⟩

end

end Formula

abbrev Logic (α : Type*) := Set (Formula α)

instance : Entailment (Logic α) (Formula α) := ⟨fun L A ↦ A ∈ L⟩

/-- The derivability predicate of `Logic.preservativityOf`. -/
inductive Logic.PreservativityOf (𝔸 Δ : Set (Formula α)) : Formula α → Prop
  | axm {A}            : A ∈ 𝔸 → PreservativityOf 𝔸 Δ A
  | mdp {A B}          :
    PreservativityOf 𝔸 Δ (A 🡒 B) → PreservativityOf 𝔸 Δ A → PreservativityOf 𝔸 Δ B
  | rhd_of_imp {A B}   : PreservativityOf 𝔸 Δ (A 🡒 B) → PreservativityOf 𝔸 Δ (A ▷ B)
  | verum              : PreservativityOf 𝔸 Δ Axioms.Verum
  | implyK {A B}       : PreservativityOf 𝔸 Δ (Axioms.ImplyK A B)
  | implyS {A B C}     : PreservativityOf 𝔸 Δ (Axioms.ImplyS A B C)
  | andElimL {A B}     : PreservativityOf 𝔸 Δ (Axioms.AndElim₁ A B)
  | andElimR {A B}     : PreservativityOf 𝔸 Δ (Axioms.AndElim₂ A B)
  | andIntro {A B}     : PreservativityOf 𝔸 Δ (Axioms.AndInst A B)
  | orIntroL {A B}     : PreservativityOf 𝔸 Δ (Axioms.OrInst₁ A B)
  | orIntroR {A B}     : PreservativityOf 𝔸 Δ (Axioms.OrInst₂ A B)
  | orElim {A B C}     : PreservativityOf 𝔸 Δ (Axioms.OrElim A B C)
  | efq {A}            : PreservativityOf 𝔸 Δ (Axioms.EFQ A)
  | axiomK {A B}       : PreservativityOf 𝔸 Δ (□(A 🡒 B) 🡒 □A 🡒 □B)
  | visser {A B}       : (A, B) ∈ visserAxioms Δ → PreservativityOf 𝔸 Δ (A ▷ B)
  | montagna {A B C}   : C ∈ Δ → PreservativityOf 𝔸 Δ (A ▷ B 🡒 (C 🡒 A) ▷ (C 🡒 B))
  | rhd_box {A}        : PreservativityOf 𝔸 Δ (A ▷ □A)
  | rhd_disj {A B C}   : PreservativityOf 𝔸 Δ (B ▷ A ⋏ C ▷ A 🡒 (B ⋎ C) ▷ A)
  | rhd_conj {A B C}   : PreservativityOf 𝔸 Δ (A ▷ B ⋏ A ▷ C 🡒 A ▷ (B ⋏ C))
  | rhd_cut {A B C}    : PreservativityOf 𝔸 Δ (A ▷ B ⋏ B ▷ C 🡒 A ▷ C)

/-- The smallest logic in the language with `▷` that contains `𝔸`, the axioms of intuitionistic
propositional logic, the axiom `K`, Visser's scheme and Montagna's principle for `Δ`, the principles
`A ▷ □A`, and the principles of disjunction, conjunction and cut for `▷`, and that is closed under
modus ponens and the rule from `A 🡒 B` to `A ▷ B`. It is written `{{T, Δ}}` in the literature, where
`T` is the logic with the axioms `𝔸`.

- [Moj22] -/
def Logic.preservativityOf (𝔸 Δ : Set (Formula α)) : Logic α :=
  Set.ofPred (Logic.PreservativityOf 𝔸 Δ)

/-- The preservativity logic with the axioms of `𝐢𝐆𝐋𝐂𝐩`, and Visser's scheme and Montagna's
principle for the parameters, the formulas `□A` and `⊥`.

- [Moj22] -/
abbrev Logic.iPH {ν π : Type*} : Logic (ν ⊕ π) :=
  preservativityOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom (.inr a) 🡒 □atom (.inr a) | a})
    parametersOrBoxes

notation "𝐢𝐏𝐇" => Logic.iPH

/-- The preservativity logic with the axioms of `𝐢𝐆𝐋𝐂𝐚`, and Visser's scheme and Montagna's
principle for the atoms, the formulas `□A` and `⊥`.

- [Moj22] -/
abbrev Logic.iPHσ {α : Type*} : Logic α :=
  preservativityOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom a 🡒 □atom a | a}) atomsOrBoxes

notation "𝐢𝐏𝐇𝛔" => Logic.iPHσ

namespace Logic

namespace preservativityOf

variable {𝔸 Δ : Set (Formula α)} {A B C : Formula α}

@[grind ←]
lemma axm (h : A ∈ 𝔸) : preservativityOf 𝔸 Δ ⊢ A := PreservativityOf.axm h

@[grind →]
lemma mdp (h₁ : preservativityOf 𝔸 Δ ⊢ A 🡒 B) (h₂ : preservativityOf 𝔸 Δ ⊢ A) :
    preservativityOf 𝔸 Δ ⊢ B := PreservativityOf.mdp h₁ h₂

@[grind ←]
lemma rhd_of_imp (h : preservativityOf 𝔸 Δ ⊢ A 🡒 B) : preservativityOf 𝔸 Δ ⊢ A ▷ B :=
  PreservativityOf.rhd_of_imp h

instance : ModusPonens (preservativityOf 𝔸 Δ) := ⟨mdp⟩
instance : HasAxiomImplyK (preservativityOf 𝔸 Δ) := ⟨PreservativityOf.implyK⟩
instance : HasAxiomImplyS (preservativityOf 𝔸 Δ) := ⟨PreservativityOf.implyS⟩
instance : HasAxiomAndInst (preservativityOf 𝔸 Δ) := ⟨PreservativityOf.andIntro⟩

instance : Entailment.Minimal (preservativityOf 𝔸 Δ) where
  verum := PreservativityOf.verum
  and₁ := PreservativityOf.andElimL
  and₂ := PreservativityOf.andElimR
  or₁ := PreservativityOf.orIntroL
  or₂ := PreservativityOf.orIntroR
  or₃ := PreservativityOf.orElim

instance : Entailment.Int (preservativityOf 𝔸 Δ) where
  efq := PreservativityOf.efq

@[simp, grind .]
lemma axiomK : preservativityOf 𝔸 Δ ⊢ □(A 🡒 B) 🡒 □A 🡒 □B := PreservativityOf.axiomK

@[grind ←]
lemma visser (h : (A, B) ∈ visserAxioms Δ) : preservativityOf 𝔸 Δ ⊢ A ▷ B :=
  PreservativityOf.visser h

@[grind ←]
lemma montagna (h : C ∈ Δ) : preservativityOf 𝔸 Δ ⊢ A ▷ B 🡒 (C 🡒 A) ▷ (C 🡒 B) :=
  PreservativityOf.montagna h

@[simp, grind .]
lemma rhd_box : preservativityOf 𝔸 Δ ⊢ A ▷ □A := PreservativityOf.rhd_box

@[simp, grind .]
lemma rhd_disj : preservativityOf 𝔸 Δ ⊢ B ▷ A ⋏ C ▷ A 🡒 (B ⋎ C) ▷ A := PreservativityOf.rhd_disj

@[simp, grind .]
lemma rhd_conj : preservativityOf 𝔸 Δ ⊢ A ▷ B ⋏ A ▷ C 🡒 A ▷ (B ⋏ C) := PreservativityOf.rhd_conj

@[simp, grind .]
lemma rhd_cut : preservativityOf 𝔸 Δ ⊢ A ▷ B ⋏ B ▷ C 🡒 A ▷ C := PreservativityOf.rhd_cut

@[grind ←]
lemma nec (h : preservativityOf 𝔸 Δ ⊢ A) : preservativityOf 𝔸 Δ ⊢ □A :=
  rhd_of_imp <| C_of_conseq h

lemma rhd_trans (h₁ : preservativityOf 𝔸 Δ ⊢ A ▷ B) (h₂ : preservativityOf 𝔸 Δ ⊢ B ▷ C) :
    preservativityOf 𝔸 Δ ⊢ A ▷ C := rhd_cut ⨀ K_intro h₁ h₂

lemma box_imp_box_of_rhd (h : preservativityOf 𝔸 Δ ⊢ A ▷ B) : preservativityOf 𝔸 Δ ⊢ □A 🡒 □B :=
  C_trans (CK_of_C_of_C C_id <| C_of_conseq h) rhd_cut

/-- The Löb preservativity principle follows from Löb's axiom.

- [Moj22] -/
theorem box_imp_rhd (h : preservativityOf 𝔸 Δ ⊢ □(□A 🡒 A) 🡒 □A) :
    preservativityOf 𝔸 Δ ⊢ (□A 🡒 A) ▷ A :=
  have h₁ := rhd_trans rhd_box <| rhd_of_imp h
  rhd_trans (rhd_conj ⨀ K_intro h₁ (rhd_of_imp C_id)) <| rhd_of_imp inner_mdp

/-! ### Modal formulas -/

section

variable {𝔹 Δ' : Set (IntuitionisticProvabilityLogic.Formula α)}
  {A B : IntuitionisticProvabilityLogic.Formula α}

lemma toPreservativity_of_normalOf (h𝔹 : ∀ B ∈ 𝔹, preservativityOf 𝔸 Δ ⊢ B.toPreservativity)
    (h : normalOf 𝔹 ⊢ A) :
    preservativityOf 𝔸 Δ ⊢ A.toPreservativity := by
  induction h with
  | axm hA => exact h𝔹 _ hA
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | nec _ ih => exact nec ih
  | verum => exact Entailment.verum
  | implyK => exact Entailment.implyK
  | implyS => exact Entailment.implyS
  | andElimL => exact and₁
  | andElimR => exact and₂
  | andIntro => exact and₃
  | orIntroL => exact or₁
  | orIntroR => exact or₂
  | orElim => exact or₃
  | efq => exact Entailment.efq
  | axiomK => exact axiomK

/-- The statements derivable in the preservativity calculus for `T` and `Δ'` are theorems of a
preservativity logic that contains `T` and has the axioms for `Δ'`.

- [Moj22] -/
theorem rhd_of_preservativityDerivable {T : IntuitionisticProvabilityLogic.Logic α}
    (hT : ∀ A, T ⊢ A → preservativityOf 𝔸 Δ ⊢ A.toPreservativity)
    (hΔ : ∀ C ∈ Δ', C.toPreservativity ∈ Δ)
    (h : T.PreservativityDerivable Δ' (visserAxioms Δ' ∪ leAxioms) A B) :
    preservativityOf 𝔸 Δ ⊢ A.toPreservativity ▷ B.toPreservativity := by
  induction h with
  | imp h => exact rhd_of_imp <| hT _ h
  | axm h =>
    rcases h with h | h
    · obtain ⟨C, hC, h⟩ := exists_mem_visserAxioms_map (T := preservativityOf 𝔸 Δ)
        ⟨toPreservativity, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ hΔ h
      exact rhd_trans (visser hC) <| rhd_of_imp h
    · obtain rfl := mem_leAxioms_iff.mp h
      exact rhd_box
  | conj _ _ ih₁ ih₂ => exact rhd_conj ⨀ K_intro ih₁ ih₂
  | cut _ _ ih₁ ih₂ => exact rhd_trans ih₁ ih₂
  | disj _ _ ih₁ ih₂ => exact rhd_disj ⨀ K_intro ih₁ ih₂
  | mont hC _ ih => exact montagna (hΔ _ hC) ⨀ ih

end

end preservativityOf

open preservativityOf

namespace iPH

variable {A B : Formula (ν ⊕ π)} {a : π}

@[simp, grind .] lemma axiom4 : 𝐢𝐏𝐇 ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .] lemma axiomL : 𝐢𝐏𝐇 ⊢ □(□A 🡒 A) 🡒 □A := axm (by simp)

@[simp, grind .]
lemma axiomCPp : (𝐢𝐏𝐇 : Logic (ν ⊕ π)) ⊢ atom (.inr a) 🡒 □atom (.inr a) := axm (by simp)

/-- The Löb preservativity principle.

- [Iem01A]
- [Moj22] -/
@[simp, grind .]
theorem box_imp_rhd : 𝐢𝐏𝐇 ⊢ (□A 🡒 A) ▷ A := preservativityOf.box_imp_rhd axiomL

/-- - [Moj22] -/
@[grind →]
theorem of_iGLCp {A : IntuitionisticProvabilityLogic.Formula (ν ⊕ π)} (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ A) :
    𝐢𝐏𝐇 ⊢ A.toPreservativity := by
  apply toPreservativity_of_normalOf _ h
  rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩) <;> simp

end iPH

namespace iPHσ

variable {A B : Formula α} {a : α}

@[simp, grind .] lemma axiom4 : 𝐢𝐏𝐇𝛔 ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .] lemma axiomL : 𝐢𝐏𝐇𝛔 ⊢ □(□A 🡒 A) 🡒 □A := axm (by simp)

@[simp, grind .] lemma axiomCPa : 𝐢𝐏𝐇𝛔 ⊢ atom a 🡒 □atom a := axm (by simp)

@[simp, grind .]
lemma box_imp_rhd : 𝐢𝐏𝐇𝛔 ⊢ (□A 🡒 A) ▷ A := preservativityOf.box_imp_rhd axiomL

/-- - [Moj22] -/
@[grind →]
theorem of_iGLCa {A : IntuitionisticProvabilityLogic.Formula α} (h : 𝐢𝐆𝐋𝐂𝐚 ⊢ A) :
    𝐢𝐏𝐇𝛔 ⊢ A.toPreservativity := by
  apply toPreservativity_of_normalOf _ h
  rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩) <;> simp

/-- Every theorem of `𝐢𝐆𝐋𝐂𝐚𝐇𝛔` is a theorem of `𝐢𝐏𝐇𝛔`.

- [Moj22] -/
@[grind →]
theorem of_iGLCaHσ {A : IntuitionisticProvabilityLogic.Formula (ν ⊕ π)} (h : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ A) :
    𝐢𝐏𝐇𝛔 ⊢ A.toPreservativity := by
  apply toPreservativity_of_normalOf _ h
  rintro _ (hB | ⟨B, C, h, rfl⟩)
  · exact of_iGLCa hB
  · apply box_imp_box_of_rhd
    apply rhd_of_preservativityDerivable (fun _ ↦ of_iGLCa) _ <|
      iGLCa.goodCompleteCa.preserves_iff_preservativityDerivable.mp h
    rintro _ (rfl | ⟨a, rfl⟩ | ⟨D, rfl⟩) <;> simp

end iPHσ

end Logic

end FFL.PreservativityLogic

end
