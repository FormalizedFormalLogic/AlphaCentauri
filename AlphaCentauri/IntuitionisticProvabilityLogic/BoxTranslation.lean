module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Basic
public import Foundation.Meta.IntProver

/-!
# Box translation of intuitionistic modal formulas

The box translation, and the closure of normal logics under it.

- [AM18]
- [AM19]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

variable {α : Type*}

namespace Formula

variable {A B : Formula α}

/-- The box translation: every atom and every implication is joined with its own box. It also
translates inside boxes.

- [AM18]
- [AM19]
-/
def boxTranslation : Formula α → Formula α
  | #a       => ⊡#a
  | ⊥        => ⊥
  | .and A B => A.boxTranslation ⋏ B.boxTranslation
  | .or A B  => A.boxTranslation ⋎ B.boxTranslation
  | .imp A B => ⊡(A.boxTranslation 🡒 B.boxTranslation)
  | .box A   => □A.boxTranslation

@[simp, grind =]
lemma boxTranslation_atom {a : α} : (#a).boxTranslation = ⊡#a := rfl

@[simp, grind =]
lemma boxTranslation_bot : (⊥ : Formula α).boxTranslation = ⊥ := rfl

@[simp, grind =]
lemma boxTranslation_top : (⊤ : Formula α).boxTranslation = ⊡⊤ := rfl

@[simp, grind =]
lemma boxTranslation_and :
    (A ⋏ B).boxTranslation = A.boxTranslation ⋏ B.boxTranslation := rfl

@[simp, grind =]
lemma boxTranslation_or :
    (A ⋎ B).boxTranslation = A.boxTranslation ⋎ B.boxTranslation := rfl

@[simp, grind =]
lemma boxTranslation_imp :
    (A 🡒 B).boxTranslation = ⊡(A.boxTranslation 🡒 B.boxTranslation) := rfl

@[simp, grind =]
lemma boxTranslation_neg : (∼A).boxTranslation = ⊡(∼A.boxTranslation) := rfl

@[simp, grind =]
lemma boxTranslation_box : (□A).boxTranslation = □A.boxTranslation := rfl

@[simp, grind =]
lemma boxTranslation_disj₂ :
    ∀ Γ : List (Formula α), (⋁Γ).boxTranslation = ⋁(Γ.map boxTranslation)
  | [] => rfl
  | [_] => rfl
  | A :: B :: Γ => congrArg (A.boxTranslation ⋎ ·) <| boxTranslation_disj₂ (B :: Γ)

end Formula

open Entailment Formula

namespace Logic.normalOf

variable {𝔸 𝔹 : Set (Formula α)} {A B C : Formula α}

@[grind ←]
lemma boxTranslation_imp_of_imp (h : normalOf 𝔸 ⊢ A.boxTranslation 🡒 B.boxTranslation) :
    normalOf 𝔸 ⊢ (A 🡒 B).boxTranslation := K_intro h (nec h)

section

variable (h4 : ∀ B, normalOf 𝔸 ⊢ □B 🡒 □□B)

include h4

/-- - [AM18] -/
theorem boxTranslation_imp_box (A : Formula α) :
    normalOf 𝔸 ⊢ A.boxTranslation 🡒 □A.boxTranslation := by
  have h (B) : normalOf 𝔸 ⊢ ⊡B 🡒 □⊡B :=
    C_trans (C_trans and₂ <| CK_of_C_of_C C_id (h4 B)) box_and
  induction A with
  | atom a => exact h #a
  | falsum => exact efq
  | and A B ihA ihB =>
    exact C_trans (CK_of_C_of_C (C_trans and₁ ihA) (C_trans and₂ ihB)) box_and
  | or A B ihA ihB =>
    exact left_A_intro (C_trans ihA <| box_mono or₁) (C_trans ihB <| box_mono or₂)
  | imp A B => exact h (A.boxTranslation 🡒 B.boxTranslation)
  | box A => exact h4 _

lemma boxTranslation_and_box_iff (A : Formula α) :
    normalOf 𝔸 ⊢ ⊡A.boxTranslation 🡘 A.boxTranslation :=
  E_intro and₁ <| CK_of_C_of_C C_id (boxTranslation_imp_box h4 A)

lemma boxTranslation_curry (h : normalOf 𝔸 ⊢ (A ⋏ B).boxTranslation 🡒 C.boxTranslation) :
    normalOf 𝔸 ⊢ A.boxTranslation 🡒 (B 🡒 C).boxTranslation :=
  CK_of_C_of_C (CK_iff_CC.mp h) <|
    C_trans (boxTranslation_imp_box h4 A) <| box_mono <| CK_iff_CC.mp h

lemma provable_boxTranslation_axiom4 : normalOf 𝔸 ⊢ (□A 🡒 □□A).boxTranslation :=
  boxTranslation_imp_of_imp <| h4 _

lemma provable_boxTranslation_axiomCP : normalOf 𝔸 ⊢ (A 🡒 □A).boxTranslation :=
  boxTranslation_imp_of_imp <| boxTranslation_imp_box h4 A

end

lemma provable_boxTranslation_axiomL (hL : ∀ B, normalOf 𝔸 ⊢ □(□B 🡒 B) 🡒 □B) :
    normalOf 𝔸 ⊢ (□(□A 🡒 A) 🡒 □A).boxTranslation :=
  boxTranslation_imp_of_imp <| C_trans (box_mono and₁) (hL _)

/-- - [AM18]
- [AM19] -/
theorem boxTranslation (h4 : ∀ B, normalOf 𝔹 ⊢ □B 🡒 □□B)
    (h : ∀ B ∈ 𝔸, normalOf 𝔹 ⊢ B.boxTranslation) (hA : normalOf 𝔸 ⊢ A) :
    normalOf 𝔹 ⊢ A.boxTranslation := by
  classical
  induction hA with
  | axm hA => exact h _ hA
  | mdp _ _ ih₁ ih₂ => exact K_left ih₁ ⨀ ih₂
  | nec _ ih => exact nec ih
  | verum => exact boxTranslation_imp_of_imp C_id
  | implyK => exact boxTranslation_imp_of_imp <| boxTranslation_curry h4 and₁
  | implyS =>
    apply boxTranslation_imp_of_imp
    apply boxTranslation_curry h4
    apply boxTranslation_curry h4
    simp only [boxTranslation_and, boxTranslation_imp]
    int_prover
  | andElimL => exact boxTranslation_imp_of_imp and₁
  | andElimR => exact boxTranslation_imp_of_imp and₂
  | andIntro => exact boxTranslation_imp_of_imp <| boxTranslation_curry h4 C_id
  | orIntroL => exact boxTranslation_imp_of_imp or₁
  | orIntroR => exact boxTranslation_imp_of_imp or₂
  | orElim =>
    apply boxTranslation_imp_of_imp
    apply boxTranslation_curry h4
    apply boxTranslation_curry h4
    simp only [boxTranslation_and, boxTranslation_imp, boxTranslation_or]
    int_prover
  | efq => exact boxTranslation_imp_of_imp efq
  | axiomK =>
    apply boxTranslation_imp_of_imp
    apply boxTranslation_curry h4
    apply C_trans box_and
    apply box_mono
    simp only [boxTranslation_imp]
    int_prover

theorem iff_boxTranslation (hCP : ∀ B, normalOf 𝔸 ⊢ B 🡒 □B) (A : Formula α) :
    normalOf 𝔸 ⊢ A 🡘 A.boxTranslation := by
  induction A with
  | atom a => exact E_intro (CK_of_C_of_C C_id <| hCP _) and₁
  | falsum => exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
  | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
  | imp A B ihA ihB =>
    exact E_trans (ECC_of_E_of_E ihA ihB) <| E_intro (CK_of_C_of_C C_id <| hCP _) and₁
  | box A ih => exact E_intro (box_mono <| K_left ih) (box_mono <| K_right ih)

/-- Adding `B 🡒 □B` for every `B` gives the formulas whose box translation is already provable.

- [AM18]
-/
theorem provable_union_axiomCP_iff (h4 : ∀ B, normalOf 𝔸 ⊢ □B 🡒 □□B)
    (h : ∀ B ∈ 𝔸, normalOf 𝔸 ⊢ B.boxTranslation) :
    normalOf (𝔸 ∪ {B 🡒 □B | B}) ⊢ A ↔ normalOf 𝔸 ⊢ A.boxTranslation := by
  constructor
  · apply boxTranslation h4
    rintro _ (hB | ⟨B, rfl⟩)
    · exact h _ hB
    · exact provable_boxTranslation_axiomCP h4
  · intro hA
    exact K_right (iff_boxTranslation (fun B ↦ axm (by simp)) A) ⨀
      of_subset Set.subset_union_left hA

lemma boxTranslation_union (h4 : ∀ B, normalOf 𝔸 ⊢ □B 🡒 □□B)
    (h : ∀ B ∈ 𝔸, normalOf 𝔸 ⊢ B.boxTranslation) (h𝔹 : 𝔹 ⊆ {B 🡒 □B | B})
    (hA : normalOf (𝔸 ∪ 𝔹) ⊢ A) : normalOf (𝔸 ∪ 𝔹) ⊢ A.boxTranslation :=
  of_subset Set.subset_union_left <| (provable_union_axiomCP_iff h4 h).mp <|
    of_subset (Set.union_subset_union_right _ h𝔹) hA

/-! ### Extensions of `𝐢𝐊𝟒` -/

/-- - [AM19] -/
theorem boxTranslation_iK4 (h : normalOf {□B 🡒 □□B | B} ⊢ A) :
    normalOf {□B 🡒 □□B | B} ⊢ A.boxTranslation := by
  have h4 (B : Formula α) : normalOf {□B 🡒 □□B | B} ⊢ □B 🡒 □□B := axm (by simp)
  apply boxTranslation h4 _ h
  rintro _ ⟨B, rfl⟩
  exact provable_boxTranslation_axiom4 h4

/-- - [AM19] -/
theorem boxTranslation_iK4_axiomCPa (h : normalOf ({□B 🡒 □□B | B} ∪ {#a 🡒 □#a | a}) ⊢ A) :
    normalOf ({□B 🡒 □□B | B} ∪ {#a 🡒 □#a | a}) ⊢ A.boxTranslation :=
  boxTranslation_union (fun _ ↦ axm (by simp)) (fun _ hB ↦ boxTranslation_iK4 <| axm hB)
    (by grind) h

/-- - [AM19] -/
theorem boxTranslation_iK4_axiomCP (h : normalOf ({□B 🡒 □□B | B} ∪ {B 🡒 □B | B}) ⊢ A) :
    normalOf ({□B 🡒 □□B | B} ∪ {B 🡒 □B | B}) ⊢ A.boxTranslation :=
  boxTranslation_union (fun _ ↦ axm (by simp)) (fun _ hB ↦ boxTranslation_iK4 <| axm hB)
    subset_rfl h

theorem provable_iK4_axiomCP_iff : normalOf ({□B 🡒 □□B | B} ∪ {B 🡒 □B | B}) ⊢ A ↔
    normalOf {□B 🡒 □□B | B} ⊢ A.boxTranslation :=
  provable_union_axiomCP_iff (fun _ ↦ axm (by simp)) fun _ hB ↦ boxTranslation_iK4 <| axm hB

theorem iK4_axiomCP_iff_boxTranslation (A : Formula α) :
    normalOf ({□B 🡒 □□B | B} ∪ {B 🡒 □B | B}) ⊢ A 🡘 A.boxTranslation :=
  iff_boxTranslation (fun _ ↦ axm (by simp)) A

end Logic.normalOf

/-! ### Extensions of `𝐢𝐆𝐋` -/

namespace Logic.iGL

open normalOf

variable {A : Formula α}

/-- - [AM18] -/
theorem boxTranslation (h : 𝐢𝐆𝐋 ⊢ A) : 𝐢𝐆𝐋 ⊢ A.boxTranslation := by
  apply normalOf.boxTranslation (fun _ ↦ axiom4) _ h
  rintro _ (⟨B, rfl⟩ | ⟨B, rfl⟩)
  · exact provable_boxTranslation_axiom4 fun _ ↦ axiom4
  · exact provable_boxTranslation_axiomL fun _ ↦ axiomL

/-- - [AM19] -/
theorem boxTranslation_axiomCPa
    (h : normalOf ({□B 🡒 □□B | B} ∪ {□(□B 🡒 B) 🡒 □B | B} ∪ {#a 🡒 □#a | a}) ⊢ A) :
    normalOf ({□B 🡒 □□B | B} ∪ {□(□B 🡒 B) 🡒 □B | B} ∪ {#a 🡒 □#a | a}) ⊢ A.boxTranslation :=
  boxTranslation_union (fun _ ↦ axiom4) (fun _ hB ↦ iGL.boxTranslation <| axm hB) (by grind) h

/-- - [AM19] -/
theorem boxTranslation_axiomCP
    (h : normalOf ({□B 🡒 □□B | B} ∪ {□(□B 🡒 B) 🡒 □B | B} ∪ {B 🡒 □B | B}) ⊢ A) :
    normalOf ({□B 🡒 □□B | B} ∪ {□(□B 🡒 B) 🡒 □B | B} ∪ {B 🡒 □B | B}) ⊢ A.boxTranslation :=
  boxTranslation_union (fun _ ↦ axiom4) (fun _ hB ↦ iGL.boxTranslation <| axm hB) subset_rfl h

/-- - [AM18] -/
theorem provable_axiomCP_iff :
    normalOf ({□B 🡒 □□B | B} ∪ {□(□B 🡒 B) 🡒 □B | B} ∪ {B 🡒 □B | B}) ⊢ A ↔
      𝐢𝐆𝐋 ⊢ A.boxTranslation :=
  provable_union_axiomCP_iff (fun _ ↦ axiom4) fun _ hB ↦ iGL.boxTranslation <| axm hB

end Logic.iGL

end FFL.IntuitionisticProvabilityLogic

end
