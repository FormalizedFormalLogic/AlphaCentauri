module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Formula
public import Foundation.Propositional.Entailment.Int

/-!
# Intuitionistic modal logics

A logic is a set of formulas, regarded as an `Entailment` via membership. `Logic.normalOf 𝔸` is the
smallest normal intuitionistic modal logic containing the formulas `𝔸`.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

abbrev Logic (α : Type*) := Set (Formula α)

open Entailment Formula

variable {α : Type*}

instance : Entailment (Logic α) (Formula α) := ⟨fun L A ↦ A ∈ L⟩

/-- The derivability predicate of `Logic.normalOf`. -/
inductive Logic.NormalOf (𝔸 : Set (Formula α)) : Formula α → Prop
  | axm {A}        : A ∈ 𝔸 → NormalOf 𝔸 A
  | mdp {A B}      : NormalOf 𝔸 (A 🡒 B) → NormalOf 𝔸 A → NormalOf 𝔸 B
  | nec {A}        : NormalOf 𝔸 A → NormalOf 𝔸 (□A)
  | verum          : NormalOf 𝔸 Axioms.Verum
  | implyK {A B}   : NormalOf 𝔸 (Axioms.ImplyK A B)
  | implyS {A B C} : NormalOf 𝔸 (Axioms.ImplyS A B C)
  | andElimL {A B} : NormalOf 𝔸 (Axioms.AndElim₁ A B)
  | andElimR {A B} : NormalOf 𝔸 (Axioms.AndElim₂ A B)
  | andIntro {A B} : NormalOf 𝔸 (Axioms.AndInst A B)
  | orIntroL {A B} : NormalOf 𝔸 (Axioms.OrInst₁ A B)
  | orIntroR {A B} : NormalOf 𝔸 (Axioms.OrInst₂ A B)
  | orElim {A B C} : NormalOf 𝔸 (Axioms.OrElim A B C)
  | efq {A}        : NormalOf 𝔸 (Axioms.EFQ A)
  | axiomK {A B}   : NormalOf 𝔸 (□(A 🡒 B) 🡒 □A 🡒 □B)

/-- The smallest normal intuitionistic modal logic containing `𝔸`. -/
def Logic.normalOf (𝔸 : Set (Formula α)) : Logic α := Set.ofPred (Logic.NormalOf 𝔸)

namespace Logic.normalOf

variable {𝔸 : Set (Formula α)} {A B C : Formula α}

@[grind →]
lemma axm (h : A ∈ 𝔸) : normalOf 𝔸 ⊢ A := NormalOf.axm h

@[grind →]
lemma mdp (h₁ : normalOf 𝔸 ⊢ A 🡒 B) (h₂ : normalOf 𝔸 ⊢ A) : normalOf 𝔸 ⊢ B :=
  NormalOf.mdp h₁ h₂

@[grind ←]
lemma nec (h : normalOf 𝔸 ⊢ A) : normalOf 𝔸 ⊢ □A := NormalOf.nec h

@[simp, grind .]
lemma verum : normalOf 𝔸 ⊢ Axioms.Verum := NormalOf.verum

@[simp, grind .]
lemma implyK : normalOf 𝔸 ⊢ Axioms.ImplyK A B := NormalOf.implyK

@[simp, grind .]
lemma implyS : normalOf 𝔸 ⊢ Axioms.ImplyS A B C := NormalOf.implyS

@[simp, grind .]
lemma andElimL : normalOf 𝔸 ⊢ Axioms.AndElim₁ A B := NormalOf.andElimL

@[simp, grind .]
lemma andElimR : normalOf 𝔸 ⊢ Axioms.AndElim₂ A B := NormalOf.andElimR

@[simp, grind .]
lemma andIntro : normalOf 𝔸 ⊢ Axioms.AndInst A B := NormalOf.andIntro

@[simp, grind .]
lemma orIntroL : normalOf 𝔸 ⊢ Axioms.OrInst₁ A B := NormalOf.orIntroL

@[simp, grind .]
lemma orIntroR : normalOf 𝔸 ⊢ Axioms.OrInst₂ A B := NormalOf.orIntroR

@[simp, grind .]
lemma orElim : normalOf 𝔸 ⊢ Axioms.OrElim A B C := NormalOf.orElim

@[simp, grind .]
lemma efq : normalOf 𝔸 ⊢ Axioms.EFQ A := NormalOf.efq

@[simp, grind .]
lemma axiomK : normalOf 𝔸 ⊢ □(A 🡒 B) 🡒 □A 🡒 □B := NormalOf.axiomK

instance : ModusPonens (normalOf 𝔸) := ⟨mdp⟩
instance : HasAxiomImplyK (normalOf 𝔸) := ⟨implyK⟩
instance : HasAxiomImplyS (normalOf 𝔸) := ⟨implyS⟩
instance : HasAxiomAndInst (normalOf 𝔸) := ⟨andIntro⟩

instance : Entailment.Minimal (normalOf 𝔸) where
  verum := verum
  and₁ := andElimL
  and₂ := andElimR
  or₁ := orIntroL
  or₂ := orIntroR
  or₃ := orElim

instance : Entailment.Int (normalOf 𝔸) where
  efq := efq

/-- `normalOf 𝔸` is contained in every `T` that contains `𝔸`, the axiom `K` and the theorems of
intuitionistic propositional logic, and is closed under modus ponens and necessitation. -/
lemma minimal {T : Logic α} [Entailment.Int T] (h𝔸 : ∀ A ∈ 𝔸, T ⊢ A)
    (hK : ∀ A B, T ⊢ □(A 🡒 B) 🡒 □A 🡒 □B) (hN : ∀ A, normalOf 𝔸 ⊢ A → T ⊢ A → T ⊢ □A)
    (h : normalOf 𝔸 ⊢ A) : T ⊢ A := by
  induction h with
  | axm hA => exact h𝔸 _ hA
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | nec hA ih => exact hN _ hA ih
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
  | axiomK => exact hK _ _

lemma of_subset {𝔹 : Set (Formula α)} (h𝔸 : 𝔸 ⊆ 𝔹) (h : normalOf 𝔸 ⊢ A) : normalOf 𝔹 ⊢ A :=
  minimal (fun _ hA ↦ axm <| h𝔸 hA) (fun _ _ ↦ axiomK) (fun _ _ ↦ nec) h

lemma box_mono (h : normalOf 𝔸 ⊢ A 🡒 B) : normalOf 𝔸 ⊢ □A 🡒 □B := axiomK ⨀ nec h

lemma box_and : normalOf 𝔸 ⊢ □A ⋏ □B 🡒 □(A ⋏ B) := CK_iff_CC.mpr <| C_trans (box_mono and₃) axiomK

variable [DecidableEq α]

lemma box_conj {Γ : FormulaFinset α} : normalOf 𝔸 ⊢ Γ.box.conj 🡒 □Γ.conj := by
  induction Γ using Finset.induction_on with
  | empty =>
    have : normalOf 𝔸 ⊢ (∅ : FormulaFinset α).conj := by simp [Finset.conj]
    exact C_of_conseq (nec this)
  | insert A Γ _ ih =>
    have h₁ :
        normalOf 𝔸 ⊢ (insert (□A) (FormulaFinset.box Γ)).conj 🡒 □A ⋏ (FormulaFinset.box Γ).conj :=
      CinsertFConjKFConj
    have h₂ : normalOf 𝔸 ⊢ □A ⋏ □Γ.conj 🡒 □(A ⋏ Γ.conj) := box_and
    have h₃ : normalOf 𝔸 ⊢ □(A ⋏ Γ.conj) 🡒 □(insert A Γ).conj := box_mono CKFConjinsertFConj
    rw [FormulaFinset.box_insert]
    exact C_trans h₁ <| C_trans (CK_of_C_of_C and₁ (C_trans and₂ ih)) <| C_trans h₂ h₃

/-! ### Sequent rules as implications from a conjunction to a disjunction -/

variable {Γ Δ : FormulaFinset α}

lemma conj_imp_disj_andL (h : normalOf 𝔸 ⊢ (insert A (insert B Γ)).conj 🡒 Δ.disj) :
    normalOf 𝔸 ⊢ (insert (A ⋏ B) Γ).conj 🡒 Δ.disj := by
  have hAB : normalOf 𝔸 ⊢ (insert (A ⋏ B) Γ).conj 🡒 A ⋏ B :=
    left_Fconj_intro <| Finset.mem_insert_self _ _
  apply C_trans (right_Fconj_intro _ _ _) h
  intro C hC
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact C_trans hAB and₁
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact C_trans hAB and₂
  · exact left_Fconj_intro <| Finset.mem_insert_of_mem hC

lemma conj_imp_disj_andR (h₁ : normalOf 𝔸 ⊢ Γ.conj 🡒 (insert A Δ).disj)
    (h₂ : normalOf 𝔸 ⊢ Γ.conj 🡒 (insert B Δ).disj) :
    normalOf 𝔸 ⊢ Γ.conj 🡒 (insert (A ⋏ B) Δ).disj := by
  have hΔ : normalOf 𝔸 ⊢ Δ.disj 🡒 (insert (A ⋏ B) Δ).disj :=
    CFDisjFDisj_of_subset <| Finset.subset_insert _ _
  have hAB : normalOf 𝔸 ⊢ A ⋏ B 🡒 (insert (A ⋏ B) Δ).disj :=
    right_Fdisj_intro _ <| Finset.mem_insert_self _ _
  have h₃ : normalOf 𝔸 ⊢ A 🡒 B ⋎ Δ.disj 🡒 (insert (A ⋏ B) Δ).disj :=
    C_swap <| left_A_intro (C_swap <| CK_iff_CC.mp hAB) (C_trans hΔ implyK)
  have h₄ : normalOf 𝔸 ⊢ A ⋎ Δ.disj 🡒 B ⋎ Δ.disj 🡒 (insert (A ⋏ B) Δ).disj :=
    left_A_intro h₃ (C_trans hΔ implyK)
  exact C_trans (C_trans h₁ CinsertFDisjAFDisj) h₄ ⨀₁ C_trans h₂ CinsertFDisjAFDisj

lemma conj_imp_disj_orL (h₁ : normalOf 𝔸 ⊢ (insert A Γ).conj 🡒 Δ.disj)
    (h₂ : normalOf 𝔸 ⊢ (insert B Γ).conj 🡒 Δ.disj) :
    normalOf 𝔸 ⊢ (insert (A ⋎ B) Γ).conj 🡒 Δ.disj := by
  have h₃ : normalOf 𝔸 ⊢ A 🡒 Γ.conj 🡒 Δ.disj := CK_iff_CC.mp <| C_trans CKFConjinsertFConj h₁
  have h₄ : normalOf 𝔸 ⊢ B 🡒 Γ.conj 🡒 Δ.disj := CK_iff_CC.mp <| C_trans CKFConjinsertFConj h₂
  have hAB : normalOf 𝔸 ⊢ (insert (A ⋎ B) Γ).conj 🡒 A ⋎ B :=
    left_Fconj_intro <| Finset.mem_insert_self _ _
  exact C_trans hAB (left_A_intro h₃ h₄) ⨀₁ CFConjFConj_of_subset (Finset.subset_insert _ _)

lemma conj_imp_disj_orR (h : normalOf 𝔸 ⊢ Γ.conj 🡒 (insert A (insert B Δ)).disj) :
    normalOf 𝔸 ⊢ Γ.conj 🡒 (insert (A ⋎ B) Δ).disj := by
  have hAB : normalOf 𝔸 ⊢ A ⋎ B 🡒 (insert (A ⋎ B) Δ).disj :=
    right_Fdisj_intro _ <| Finset.mem_insert_self _ _
  apply C_trans h <| left_Fdisj_intro _ _
  intro C hC
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact C_trans or₁ hAB
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact C_trans or₂ hAB
  · exact right_Fdisj_intro _ <| Finset.mem_insert_of_mem hC

lemma conj_imp_disj_impL (h₁ : normalOf 𝔸 ⊢ Γ.conj 🡒 (insert A Δ).disj)
    (h₂ : normalOf 𝔸 ⊢ (insert B Γ).conj 🡒 Δ.disj) :
    normalOf 𝔸 ⊢ (insert (A 🡒 B) Γ).conj 🡒 Δ.disj := by
  have hΓ : normalOf 𝔸 ⊢ (insert (A 🡒 B) Γ).conj 🡒 Γ.conj :=
    CFConjFConj_of_subset <| Finset.subset_insert _ _
  have hB : normalOf 𝔸 ⊢ (insert (A 🡒 B) Γ).conj ⋏ A 🡒 B :=
    CK_iff_CC.mpr <| left_Fconj_intro <| Finset.mem_insert_self _ _
  have h₃ : normalOf 𝔸 ⊢ (insert (A 🡒 B) Γ).conj ⋏ A 🡒 Δ.disj :=
    C_trans (CK_of_C_of_C hB (C_trans and₁ hΓ)) <| C_trans CKFConjinsertFConj h₂
  have h₄ : normalOf 𝔸 ⊢ A ⋎ Δ.disj 🡒 (insert (A 🡒 B) Γ).conj 🡒 Δ.disj :=
    left_A_intro (C_swap <| CK_iff_CC.mp h₃) implyK
  exact C_trans (C_trans hΓ <| C_trans h₁ CinsertFDisjAFDisj) h₄ ⨀₁ C_id

lemma conj_imp_disj_impR (h : normalOf 𝔸 ⊢ (insert A Γ).conj 🡒 B) :
    normalOf 𝔸 ⊢ Γ.conj 🡒 A 🡒 B :=
  C_swap <| CK_iff_CC.mp <| C_trans CKFConjinsertFConj h

end Logic.normalOf

/-! ### Axiomatizing sets -/

/-- `Δ` is `L`-axiomatizing: `L` is the closure, under modus ponens and necessitation, of the
theorems of intuitionistic propositional logic and some `X ⊆ Δ`.

- [Moj22]
-/
def Logic.IsAxiomatizing (L : Logic α) (Δ : Set (Formula α)) : Prop :=
  ∃ X ⊆ Δ, IsLeast {T : Logic α | X ⊆ T ∧ Entailment.Int T ∧ ∀ A, T ⊢ A → T ⊢ □A} L

namespace Logic

variable {L T : Logic α} {𝔸 Γ Δ : Set (Formula α)} {A : Formula α}

lemma IsAxiomatizing.of_subset (h : Γ ⊆ Δ) (hΓ : L.IsAxiomatizing Γ) : L.IsAxiomatizing Δ :=
  let ⟨X, hX, hL⟩ := hΓ
  ⟨X, hX.trans h, hL⟩

lemma IsAxiomatizing.provable_of [Entailment.Int T] (hΔ : L.IsAxiomatizing Δ)
    (hT : ∀ A ∈ Δ, L ⊢ A → T ⊢ A) (hN : ∀ A, T ⊢ A → T ⊢ □A) (h : L ⊢ A) : T ⊢ A := by
  obtain ⟨X, hX, hL⟩ := hΔ
  exact hL.2 ⟨fun B hB ↦ hT B (hX hB) (hL.1.1 hB), inferInstance, hN⟩ h

lemma isAxiomatizing_normalOf (h𝔸 : 𝔸 ⊆ Δ) (hK : ∀ A B, □(A 🡒 B) 🡒 □A 🡒 □B ∈ Δ) :
    (normalOf 𝔸).IsAxiomatizing Δ := by
  use 𝔸 ∪ {□(A 🡒 B) 🡒 □A 🡒 □B | (A) (B)}
  and_intros
  · rintro _ (hA | ⟨A, B, rfl⟩)
    · exact h𝔸 hA
    · exact hK A B
  · rintro _ (hA | ⟨A, B, rfl⟩)
    · exact normalOf.axm hA
    · exact normalOf.axiomK
  · infer_instance
  · exact fun _ ↦ normalOf.nec
  · rintro T ⟨hT, _, hN⟩ A hA
    exact normalOf.minimal (fun _ hB ↦ hT <| .inl hB) (fun A B ↦ hT <| .inr ⟨A, B, rfl⟩)
      (fun A _ ↦ hN A) hA

end Logic

end FFL.IntuitionisticProvabilityLogic

end
