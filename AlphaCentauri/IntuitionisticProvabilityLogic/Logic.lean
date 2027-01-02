module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Formula
public import AlphaCentauri.Propositional.Entailment.Minimal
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

lemma subst {β : Type*} {𝔹 : Set (Formula β)} {s : Substitution α β}
    (h𝔸 : ∀ B ∈ 𝔸, normalOf 𝔹 ⊢ B⟦s⟧) (h : normalOf 𝔸 ⊢ A) : normalOf 𝔹 ⊢ A⟦s⟧ := by
  induction h with
  | axm hA => exact h𝔸 _ hA
  | mdp _ _ ih₁ ih₂ => exact mdp ih₁ ih₂
  | nec _ ih => exact nec ih
  | verum => exact verum
  | implyK => exact implyK
  | implyS => exact implyS
  | andElimL => exact andElimL
  | andElimR => exact andElimR
  | andIntro => exact andIntro
  | orIntroL => exact orIntroL
  | orIntroR => exact orIntroR
  | orElim => exact orElim
  | efq => exact efq
  | axiomK => exact axiomK

lemma of_forall_axm {𝔹 : Set (Formula α)} (h𝔸 : ∀ B ∈ 𝔸, normalOf 𝔹 ⊢ B) (h : normalOf 𝔸 ⊢ A) :
    normalOf 𝔹 ⊢ A := by
  simpa using subst (s := atom) (by simpa using h𝔸) h

lemma of_subset {𝔹 : Set (Formula α)} (h𝔸 : 𝔸 ⊆ 𝔹) (h : normalOf 𝔸 ⊢ A) : normalOf 𝔹 ⊢ A := by
  simpa using subst (s := atom) (fun B hB ↦ by simpa using axm (h𝔸 hB)) h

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

@[simp, grind .]
lemma imp_box_verum : normalOf 𝔸 ⊢ A 🡒 □⊤ := C_of_conseq <| nec verum

lemma box_mono (h : normalOf 𝔸 ⊢ A 🡒 B) : normalOf 𝔸 ⊢ □A 🡒 □B := axiomK ⨀ nec h

lemma box_and : normalOf 𝔸 ⊢ □A ⋏ □B 🡒 □(A ⋏ B) := CK_iff_CC.mpr <| C_trans (box_mono and₃) axiomK

lemma box_iff_box (h : normalOf 𝔸 ⊢ A 🡘 B) : normalOf 𝔸 ⊢ □A 🡘 □B :=
  E_intro (box_mono <| K_left h) (box_mono <| K_right h)

lemma subst_iff_subst {β : Type*} {A : Formula β} {s t : Substitution β α}
    (h : ∀ a, normalOf 𝔸 ⊢ s a 🡘 t a) : normalOf 𝔸 ⊢ A⟦s⟧ 🡘 A⟦t⟧ := by
  induction A with
  | atom a => exact h a
  | falsum => exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
  | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
  | imp A B ihA ihB => exact ECC_of_E_of_E ihA ihB
  | box A ih => exact box_iff_box ih

lemma boxdot_imp_box_boxdot (h : normalOf 𝔸 ⊢ □A 🡒 □□A) : normalOf 𝔸 ⊢ ⊡A 🡒 □⊡A :=
  C_trans (C_trans and₂ <| CK_of_C_of_C C_id h) box_and

lemma imp_boxdot_of_and_imp (hA : normalOf 𝔸 ⊢ A 🡒 □A) (h : normalOf 𝔸 ⊢ A ⋏ B 🡒 C) :
    normalOf 𝔸 ⊢ A 🡒 ⊡(B 🡒 C) :=
  CK_of_C_of_C (CK_iff_CC.mp h) <| C_trans hA <| box_mono <| CK_iff_CC.mp h

/-- If `A` is derivable from formulas whose boxes are derivable from `X`, then `□A` is derivable
from `X`. -/
lemma context_box {X Y : Set (Formula α)} (h : Y *⊢[normalOf 𝔸] A)
    (hY : ∀ B ∈ Y, X *⊢[normalOf 𝔸] □B) : X *⊢[normalOf 𝔸] □A := by
  obtain ⟨l, hl, h⟩ := h
  induction l generalizing A with
  | nil => exact Context.of <| nec <| FiniteContext.emptyPrf h
  | cons B l ih =>
    have h₁ : X *⊢[normalOf 𝔸] □(B 🡒 A) :=
      ih (fun C hC ↦ hl C <| List.mem_cons_of_mem _ hC) (FiniteContext.deduct h)
    exact Context.of axiomK ⨀ h₁ ⨀ hY B (hl B List.mem_cons_self)

/-- Additional axioms internalize: `A` is provable from them iff it follows from finitely many of
the formulas `⊡B` for additional axioms `B`.

- [Moj22] -/
theorem provable_union_iff {𝔹 : Set (Formula α)} (h4 : ∀ B, normalOf 𝔸 ⊢ □B 🡒 □□B) :
    normalOf (𝔸 ∪ 𝔹) ⊢ A ↔ ((fun B ↦ ⊡B) '' 𝔹) *⊢[normalOf 𝔸] A := by
  constructor
  · intro h
    induction h with
    | axm hA =>
      rcases hA with hA | hA
      · exact Context.of <| axm hA
      · exact K_left <| Context.by_axm <| Set.mem_image_of_mem _ hA
    | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
    | nec _ ih =>
      apply Context.provable_map (f := (□·)) _ (fun _ h ↦ Context.of <| nec h) _ ih
      · exact fun _ _ h₁ h₂ ↦ Context.of axiomK ⨀ h₁ ⨀ h₂
      · rintro _ ⟨B, hB, rfl⟩
        have h : normalOf 𝔸 ⊢ ⊡B 🡒 □⊡B :=
          C_trans (C_trans and₂ <| CK_of_C_of_C C_id (h4 B)) box_and
        exact Context.of h ⨀ (Context.by_axm <| Set.mem_image_of_mem _ hB)
    | _ => exact Context.of (by simp)
  · apply Context.provable_map (fun _ _ ↦ mdp) fun _ ↦ of_subset Set.subset_union_left
    rintro _ ⟨B, hB, rfl⟩
    have h : normalOf (𝔸 ∪ 𝔹) ⊢ B := axm <| .inr hB
    exact K_intro h <| nec h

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

omit [DecidableEq α] in
lemma box_conj' {ι : Type*} {s : Finset ι} {A : ι → Formula α} :
    normalOf 𝔸 ⊢ (⩕ i ∈ s, □A i) 🡒 □(⩕ i ∈ s, A i) := by
  classical
  have h₁ : normalOf 𝔸 ⊢ (⩕ i ∈ s, □A i) 🡒 (FormulaFinset.box (s.image A)).conj := by
    apply right_Fconj_intro
    simpa using fun i hi ↦ left_Fconj'_intro (fun i ↦ □A i) hi
  have h₂ : normalOf 𝔸 ⊢ (s.image A).conj 🡒 ⩕ i ∈ s, A i :=
    right_Fconj'_intro _ _ _ fun i hi ↦ left_Fconj_intro <| Finset.mem_image_of_mem A hi
  exact C_trans h₁ <| C_trans box_conj <| box_mono h₂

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

end FFL.IntuitionisticProvabilityLogic

end
