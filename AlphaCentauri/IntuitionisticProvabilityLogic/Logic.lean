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

lemma box_mono (h : normalOf 𝔸 ⊢ A 🡒 B) : normalOf 𝔸 ⊢ □A 🡒 □B := axiomK ⨀ nec h

lemma box_and : normalOf 𝔸 ⊢ □A ⋏ □B 🡒 □(A ⋏ B) := CK_iff_CC.mpr <| C_trans (box_mono and₃) axiomK

lemma boxdot_imp_box_boxdot (h : normalOf 𝔸 ⊢ □A 🡒 □□A) : normalOf 𝔸 ⊢ ⊡A 🡒 □⊡A :=
  C_trans (C_trans and₂ <| CK_of_C_of_C C_id h) box_and

lemma imp_boxdot_of_and_imp (hA : normalOf 𝔸 ⊢ A 🡒 □A) (h : normalOf 𝔸 ⊢ A ⋏ B 🡒 C) :
    normalOf 𝔸 ⊢ A 🡒 ⊡(B 🡒 C) :=
  CK_of_C_of_C (CK_iff_CC.mp h) <| C_trans hA <| box_mono <| CK_iff_CC.mp h

private lemma imp_box_and_box_imp : normalOf 𝔸 ⊢ A 🡒 □(A ⋏ □A) 🡒 A ⋏ □A :=
  C_swap <| CK_iff_CC.mp <| CK_of_C_of_C and₂ <| C_trans and₁ <| box_mono and₁

lemma axiom4_of_axiomL (h : ∀ B, normalOf 𝔸 ⊢ □(□B 🡒 B) 🡒 □B) : normalOf 𝔸 ⊢ □A 🡒 □□A :=
  C_trans (box_mono imp_box_and_box_imp) <| C_trans (h _) <| box_mono and₂

lemma axiomCP_of_axiomSL (h : ∀ B, normalOf 𝔸 ⊢ (□B 🡒 B) 🡒 B) : normalOf 𝔸 ⊢ A 🡒 □A :=
  C_trans imp_box_and_box_imp <| C_trans (h _) and₂

/-- If `A` is derivable from formulas whose boxes are derivable from `X`, then `□A` is derivable
from `X`. -/
lemma context_box {X Y : Set (Formula α)} (h : Y *⊢[normalOf 𝔸] A)
    (hY : ∀ B ∈ Y, X *⊢[normalOf 𝔸] □B) : X *⊢[normalOf 𝔸] □A :=
  Context.provable_map (f := (□·)) (fun _ _ h₁ h₂ ↦ Context.of axiomK ⨀ h₁ ⨀ h₂)
    (fun _ h ↦ Context.of <| nec h) hY h

/-- Additional axioms internalize: `A` is provable from them iff it follows from finitely many of
the formulas `⊡B` for additional axioms `B`.

- [Moj22] -/
theorem provable_union_iff {𝔹 : Set (Formula α)} (h4 : ∀ B, normalOf 𝔸 ⊢ □B 🡒 □□B) :
    normalOf (𝔸 ∪ 𝔹) ⊢ A ↔ ((⊡·) '' 𝔹) *⊢[normalOf 𝔸] A := by
  constructor
  · intro h
    induction h with
    | axm hA =>
      rcases hA with hA | hA
      · exact Context.of <| axm hA
      · exact K_left <| Context.by_axm <| Set.mem_image_of_mem _ hA
    | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
    | nec _ ih =>
      exact context_box ih <| by
        rintro _ ⟨B, hB, rfl⟩
        exact Context.of (boxdot_imp_box_boxdot <| h4 B) ⨀
          (Context.by_axm <| Set.mem_image_of_mem _ hB)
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

lemma box_conj_union {Γ : FormulaFinset α} (h4 : ∀ B, normalOf 𝔸 ⊢ □B 🡒 □□B) :
    normalOf 𝔸 ⊢ Γ.box.conj 🡒 □(Γ ∪ Γ.box).conj := by
  have h₁ : normalOf 𝔸 ⊢ Γ.box.conj 🡒 Γ.box.box.conj := by
    apply right_Fconj_intro
    intro B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hC
    exact C_trans (left_Fconj_intro hC) (h4 D)
  exact C_trans (CK_of_C_of_C box_conj <| C_trans h₁ box_conj) <|
    C_trans box_and <| box_mono CKFconjFconjUnion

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

/-! ### Logics containing intuitionistic propositional logic -/

lemma Logic.int_of_forall_iff {S : Type*} [Entailment S (Formula α)] {𝓢 : S} [Entailment.Int 𝓢]
    {L : Logic α} (h : ∀ A, L ⊢ A ↔ 𝓢 ⊢ A) : Entailment.Int L where
  mdp h₁ h₂ := (h _).mpr <| (h _).mp h₁ ⨀ (h _).mp h₂
  verum := (h _).mpr verum
  implyK := (h _).mpr implyK
  implyS := (h _).mpr implyS
  and₁ := (h _).mpr and₁
  and₂ := (h _).mpr and₂
  and₃ := (h _).mpr and₃
  or₁ := (h _).mpr or₁
  or₂ := (h _).mpr or₂
  or₃ := (h _).mpr or₃
  efq := (h _).mpr efq
  neg_equiv := (h _).mpr neg_equiv

instance {L T : Logic α} [Entailment.Int L] [Entailment.Int T] :
    Entailment.Int (L ∩ T : Logic α) where
  mdp h₁ h₂ := ⟨(show L ⊢ _ from h₁.1) ⨀ h₂.1, (show T ⊢ _ from h₁.2) ⨀ h₂.2⟩
  verum := ⟨verum (𝓢 := L), verum (𝓢 := T)⟩
  implyK := ⟨implyK (𝓢 := L), implyK (𝓢 := T)⟩
  implyS := ⟨implyS (𝓢 := L), implyS (𝓢 := T)⟩
  and₁ := ⟨and₁ (𝓢 := L), and₁ (𝓢 := T)⟩
  and₂ := ⟨and₂ (𝓢 := L), and₂ (𝓢 := T)⟩
  and₃ := ⟨and₃ (𝓢 := L), and₃ (𝓢 := T)⟩
  or₁ := ⟨or₁ (𝓢 := L), or₁ (𝓢 := T)⟩
  or₂ := ⟨or₂ (𝓢 := L), or₂ (𝓢 := T)⟩
  or₃ := ⟨or₃ (𝓢 := L), or₃ (𝓢 := T)⟩
  efq := ⟨efq (𝓢 := L), efq (𝓢 := T)⟩
  neg_equiv := ⟨neg_equiv (𝓢 := L), neg_equiv (𝓢 := T)⟩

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
