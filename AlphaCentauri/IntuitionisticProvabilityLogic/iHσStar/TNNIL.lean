module

public import AlphaCentauri.IntuitionisticProvabilityLogic.TNNIL
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσStar.BoxTranslation

/-!
# TNNIL normal forms of box translations

The box translation of every modal formula is equivalent with respect to `▶*` to a formula in
`TNNIL`, and every modal formula is equivalent in `𝐢𝐇𝛔*` to a formula in `TNNIL□`.

- [AM19]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Logic Logic.normalOf

variable {α β : Type*} {A B C : Formula α}

namespace Formula

private lemma provable_boxTranslation_imp_of_imp (h : 𝐢𝐊𝟒 ⊢ A 🡒 B 🡒 C) :
    𝐢𝐊𝟒 ⊢ (□B 🡒 A).boxTranslation 🡒 (B 🡒 C).boxTranslation := by
  have h₁ := CK_iff_CC.mp <| K_left <| boxTranslation_iK4 <| CK_iff_CC.mpr h
  have h₂ : 𝐢𝐊𝟒 ⊢ B.boxTranslation 🡒 □B.boxTranslation :=
    boxTranslation_imp_box (fun _ ↦ iK4.axiom4) B
  have h₃ : 𝐢𝐊𝟒 ⊢ (□B.boxTranslation 🡒 A.boxTranslation) 🡒 B.boxTranslation 🡒 C.boxTranslation :=
    C_trans (CCC_of_C_left h₂) <| Entailment.implyS ⨀ C_swap h₁
  exact CK_of_C_of_C (C_trans and₁ h₃) (C_trans and₂ <| box_mono h₃)

section

open Propositional.Formula hiding Substitution atom

variable {s : Substitution β α} {D E : Propositional.Formula β}

private lemma toModal_bracket_subst (hs : ∀ b, (∃ a, s b = atom a) ∨ ∃ A, s b = □A) :
    (D.bracket E).toModal⟦s⟧ = D.toModal⟦s⟧.bracket (E.toModal⟦s⟧) := by
  induction E with
  | atom b => rcases hs b with ⟨a, h⟩ | ⟨A, h⟩ <;> simp [h]
  | falsum | imp => rfl
  | and E₁ E₂ ih₁ ih₂ | or E₁ E₂ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma sigmaRelStar_disj₂_bracketReplace [DecidableEq β]
    (hs : ∀ b, (∃ a, s b = atom a) ∨ ∃ A, s b = □A)
    {X : List (Propositional.Formula β × Propositional.Formula β)}
    (hX : X.map (fun p ↦ p.1 🡒 p.2) = D.conjuncts) :
    (D 🡒 E).toModal⟦s⟧ ⋏ □D.toModal⟦s⟧ ▶*
      (⋁((X.map Prod.fst ++ [E]).map D.bracketReplace)).toModal⟦s⟧ := by
  have h := SigmaRelStar.disjBracket
    (X.map fun q ↦ (q.1.toModal⟦s⟧, q.2.toModal⟦s⟧)) (E.toModal⟦s⟧)
  have h₁ : ⋀((X.map fun q ↦ (q.1.toModal⟦s⟧, q.2.toModal⟦s⟧)).map fun p ↦ p.1 🡒 p.2) =
      (⋀D.conjuncts).toModal⟦s⟧ := by
    rw [← hX]
    simp [Function.comp_def]
  have h₂ : ⋁(((X.map fun q ↦ (q.1.toModal⟦s⟧, q.2.toModal⟦s⟧)).map Prod.fst ++
      [E.toModal⟦s⟧]).map ((⋀D.conjuncts).toModal⟦s⟧).bracket) =
      (⋁((X.map Prod.fst ++ [E]).map (⋀D.conjuncts).bracket)).toModal⟦s⟧ := by
    simp [Function.comp_def, toModal_bracket_subst hs]
  rw [h₁, h₂] at h
  have h₃ : 𝐢𝐊𝟒 ⊢ D.toModal⟦s⟧ 🡘 (⋀D.conjuncts).toModal⟦s⟧ :=
    provable_toModal_subst provable_iff_conj₂_conjuncts s
  exact .trans (.and_and (.ofProvable <| CCC_of_C_left <| K_right h₃)
    (.box <| .ofProvable <| K_left h₃)) <| .trans h <|
    .ofProvable <| provable_toModal_subst provable_disj₂_bracket_conjuncts_imp s

end

/-- The box translation of `A` is equivalent with respect to `▶*` to a formula in `TNNIL`. -/
private def HasNormalForm (A : Formula α) : Prop :=
  ∃ T : TNNILFormula α, A.boxTranslation ▶* T ∧ T ▶* A.boxTranslation

namespace HasNormalForm

private lemma of_sigmaRelStar (h₁ : A.boxTranslation ▶* B.boxTranslation)
    (h₂ : B.boxTranslation ▶* A.boxTranslation) : B.HasNormalForm → A.HasNormalForm
  | ⟨T, hT₁, hT₂⟩ => ⟨T, .trans h₁ hT₁, .trans hT₂ h₂⟩

private lemma bot : (⊥ : Formula α).HasNormalForm := ⟨⟨⊥, by simp⟩, .refl _, .refl _⟩

private lemma top : (⊤ : Formula α).HasNormalForm := ⟨⟨⊡⊤, by simp⟩, .refl _, .refl _⟩

private lemma atom (a : α) : (atom a).HasNormalForm := ⟨⟨⊡(.atom a), by simp⟩, .refl _, .refl _⟩

private lemma and : A.HasNormalForm → B.HasNormalForm → (A ⋏ B).HasNormalForm
  | ⟨⟨T, hT⟩, h₁, h₂⟩, ⟨⟨U, hU⟩, h₃, h₄⟩ =>
    ⟨⟨T ⋏ U, hT, hU⟩, .and_and h₁ h₃, .and_and h₂ h₄⟩

private lemma or : A.HasNormalForm → B.HasNormalForm → (A ⋎ B).HasNormalForm
  | ⟨⟨T, hT⟩, h₁, h₂⟩, ⟨⟨U, hU⟩, h₃, h₄⟩ =>
    ⟨⟨T ⋎ U, hT, hU⟩, .or_or h₁ h₃, .or_or h₂ h₄⟩

private lemma box : A.HasNormalForm → (□A).HasNormalForm
  | ⟨⟨T, hT⟩, h₁, h₂⟩ => ⟨⟨□T, hT⟩, .box h₁, .box h₂⟩

private lemma conj₂ : ∀ {Γ : List (Formula α)}, (∀ A ∈ Γ, A.HasNormalForm) → (⋀Γ).HasNormalForm
  | [], _ => top
  | [A], h => h A (by simp)
  | A :: B :: Γ, h => and (h A (by simp)) <| conj₂ fun C hC ↦ h C (List.mem_cons_of_mem _ hC)

private lemma imp {T : Formula α} (hT : T.IsTNNIL)
    (h₁ : A.boxTranslation 🡒 B.boxTranslation ▶* T)
    (h₂ : T ▶* A.boxTranslation 🡒 B.boxTranslation) : (A 🡒 B).HasNormalForm :=
  ⟨⟨⊡T, hT, hT⟩, .and_and h₁ (.box h₁), .and_and h₂ (.box h₂)⟩

private lemma atom_imp (a : α) : A.HasNormalForm → (.atom a 🡒 A).HasNormalForm
  | ⟨⟨T, hT⟩, h₁, h₂⟩ =>
    imp (T := ⊡(.atom a) 🡒 T) (by simpa) (.atom_and_box_imp a h₁) (.atom_and_box_imp a h₂)

private lemma box_imp : A.HasNormalForm → B.HasNormalForm → (□A 🡒 B).HasNormalForm
  | ⟨⟨T, hT⟩, h₁, h₂⟩, ⟨⟨U, hU⟩, h₃, h₄⟩ =>
    imp (T := □T 🡒 U) (by simp [hT, hU]) (.trans (.imp_of_box <| .box h₂) (.boxImp T h₃))
      (.trans (.imp_of_box <| .box h₁) (.boxImp _ h₄))

/-! ### Substitutions in propositional formulas -/

section

open Propositional.Formula hiding Substitution atom

variable {s : Substitution β α} {C D : Propositional.Formula β}

private lemma of_provable_iff (h : (𝐈𝐧𝐭 : Propositional.Logic β) ⊢ C 🡘 D)
    (hD : D.toModal⟦s⟧.HasNormalForm) : C.toModal⟦s⟧.HasNormalForm :=
  of_sigmaRelStar (.boxTranslation <| .ofProvable <| provable_toModal_subst (K_left h) s)
    (.boxTranslation <| .ofProvable <| provable_toModal_subst (K_right h) s) hD

private lemma imp_of_conjuncts [DecidableEq β]
    (hs : ∀ b, (∃ a, s b = .atom a) ∨ ∃ A, s b = □A) (h₁ : C.splitOr? = none)
    (h₂ : ⊥ ∉ C.conjuncts) (h₃ : C.conjuncts.findSome? atom? = none)
    (hC : C.toModal⟦s⟧.HasNormalForm)
    (ih₁ : ∀ q ∈ C.conjuncts.filterMap imp?, (⋀(C.conjuncts.map fun G ↦
      if G = q.1 🡒 q.2 then q.2 else G) 🡒 D).toModal⟦s⟧.HasNormalForm)
    (ih₂ : (⋁(((C.conjuncts.filterMap imp?).map Prod.fst ++ [D]).map
      C.bracketReplace)).toModal⟦s⟧.HasNormalForm) : (C 🡒 D).toModal⟦s⟧.HasNormalForm := by
  have h₄ := provable_conj₂_and_disj₂_bracketReplace_imp (B := C) (C := D)
  have h₅ := sigmaRelStar_disj₂_bracketReplace (E := D) hs <|
    map_filterMap_imp?_conjuncts h₁ h₂ h₃
  set E₁ := ⋀((C.conjuncts.filterMap imp?).map fun q ↦
    ⋀(C.conjuncts.map fun G ↦ if G = q.1 🡒 q.2 then q.2 else G) 🡒 D) with hE₁
  set E₂ := ⋁(((C.conjuncts.filterMap imp?).map Prod.fst ++ [D]).map C.bracketReplace)
  have h₆ : E₁.toModal⟦s⟧.HasNormalForm := by
    rw [hE₁, toModal_conj₂, subst_conj₂]
    apply conj₂
    simpa using ih₁
  have h₇ : (𝐈𝐧𝐭 : Propositional.Logic β) ⊢ (C 🡒 D) 🡒 E₁ := by
    apply right_Conj₂_intro
    intro _ hG
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hG
    exact CCC_of_C_left provable_conj₂_map_conjuncts_imp
  have h₈ : (C 🡒 D).toModal⟦s⟧ ▶* □C.toModal⟦s⟧ 🡒 (E₁ ⋏ E₂).toModal⟦s⟧ :=
    .trans (.ofProvable Entailment.implyK) <| .boxImp_of_and <|
      .andIntro (.ofProvable <| C_trans and₁ <| provable_toModal_subst h₇ s) h₅
  exact of_sigmaRelStar h₈.boxTranslation
    (.ofProvable <| provable_boxTranslation_imp_of_imp <| provable_toModal_subst h₄ s)
    (box_imp hC <| and h₆ ih₂)

private lemma toModal_subst (hs : ∀ b, (∃ a, s b = .atom a) ∨ ∃ A, s b = □A ∧ A.HasNormalForm)
    (C : Propositional.Formula β) : C.toModal⟦s⟧.HasNormalForm := by
  classical
  apply (InvImage.wf nnilMeasure wellFounded_lt).induction C
  intro C ih
  cases C with
  | atom b =>
    rcases hs b with ⟨a, h⟩ | ⟨A, h, hA⟩
    · simpa [h] using atom a
    · simpa [h] using box hA
  | falsum => exact bot
  | and C D => exact and (ih C nnilMeasure_and_left) (ih D nnilMeasure_and_right)
  | or C D => exact or (ih C nnilMeasure_or_left) (ih D nnilMeasure_or_right)
  | imp C D =>
    cases h₁ : D.splitAnd? with
    | some p =>
      have h := nnilMeasure_splitAnd? (B := C) h₁
      exact of_provable_iff (provable_imp_iff_of_splitAnd? h₁) <| and (ih _ h.left) (ih _ h.right)
    | none =>
    cases h₂ : C.splitOr? with
    | some p =>
      have h := nnilMeasure_splitOr? (C := D) h₂
      exact of_provable_iff (provable_imp_iff_of_splitOr? h₂) <| and (ih _ h.left) (ih _ h.right)
    | none =>
    by_cases h₃ : ⊥ ∈ C.conjuncts
    · have h : (𝐈𝐧𝐭 : Propositional.Logic β) ⊢ (C 🡒 D) 🡘 ⊤ :=
        E_intro CV <| C_of_conseq <| provable_imp_of_bot_mem_conjuncts h₃
      exact of_provable_iff h top
    cases h₄ : C.conjuncts.findSome? atom? with
    | some b =>
      obtain ⟨_, hb, e⟩ := List.exists_of_findSome?_eq_some h₄
      obtain rfl := atom?_eq_some.mp e
      have h (E : Propositional.Formula β) (hE : E.toModal⟦s⟧.HasNormalForm) :
          (.atom b 🡒 E).toModal⟦s⟧.HasNormalForm := by
        rcases hs b with ⟨a, h⟩ | ⟨A, h, hA⟩
        · simpa [h] using atom_imp a hE
        · simpa [h] using box_imp hA hE
      by_cases h₅ : C.conjuncts.filter (· ≠ .atom b) = []
      · exact of_provable_iff (provable_imp_iff_of_mem_conjuncts_of_filter_eq_nil hb h₅) <|
          h _ <| ih _ nnilMeasure_consequent
      · exact of_provable_iff (provable_imp_iff_of_mem_conjuncts hb) <|
          h _ <| ih _ <| nnilMeasure_filter_conjuncts hb h₅
    | none =>
      apply imp_of_conjuncts (fun b ↦ (hs b).imp_right fun ⟨A, h, _⟩ ↦ ⟨A, h⟩) h₂ h₃ h₄
        (ih _ nnilMeasure_antecedent) _ (ih _ nnilMeasure_disj₂_bracketReplace_conjuncts)
      intro q hq
      exact ih _ <| nnilMeasure_map_conjuncts (by simpa using hq)

end

private lemma of_formula (A : Formula α) : A.HasNormalForm := by
  let β := {B : Formula α // (∃ a, B = .atom a) ∨ ∃ C, B = □C ∧ C.HasNormalForm}
  have h (C : Propositional.Formula β) : C.toModal⟦Subtype.val⟧.HasNormalForm :=
    toModal_subst Subtype.property C
  suffices ∃ C : Propositional.Formula β, C.toModal⟦Subtype.val⟧ = A by
    obtain ⟨C, rfl⟩ := this
    exact h C
  induction A with
  | atom a => exact ⟨.atom ⟨.atom a, .inl ⟨a, rfl⟩⟩, rfl⟩
  | falsum => exact ⟨⊥, rfl⟩
  | and A B ihA ihB =>
    obtain ⟨⟨C, rfl⟩, ⟨D, rfl⟩⟩ := ihA, ihB
    exact ⟨C ⋏ D, rfl⟩
  | or A B ihA ihB =>
    obtain ⟨⟨C, rfl⟩, ⟨D, rfl⟩⟩ := ihA, ihB
    exact ⟨C ⋎ D, rfl⟩
  | imp A B ihA ihB =>
    obtain ⟨⟨C, rfl⟩, ⟨D, rfl⟩⟩ := ihA, ihB
    exact ⟨C 🡒 D, rfl⟩
  | box A ih =>
    obtain ⟨C, rfl⟩ := ih
    exact ⟨.atom ⟨□C.toModal⟦Subtype.val⟧, .inr ⟨_, rfl, h C⟩⟩, rfl⟩

end HasNormalForm

/-- The box translation of every formula is equivalent with respect to `▶*` to a formula in `TNNIL`.

- [AM19]
-/
theorem exists_tnnil_sigmaRelStar (A : Formula α) :
    ∃ B : TNNILFormula α, A.boxTranslation ▶* B ∧ B ▶* A.boxTranslation :=
  HasNormalForm.of_formula A

private lemma exists_tnnilBox_provable_boxTranslation_iff (A : Formula α) :
    ∃ B : TNNILBoxFormula α, ∀ {𝔸 : Set (Formula α)}, (∀ C, normalOf 𝔸 ⊢ □C 🡒 □□C) →
      (∀ {C D}, C ▶* D → normalOf 𝔸 ⊢ □C 🡒 □D) → normalOf 𝔸 ⊢ A.boxTranslation 🡘 B := by
  induction A with
  | atom a => exact ⟨⟨⊡(.atom a), by simp⟩, fun _ _ ↦ E_id⟩
  | falsum => exact ⟨⟨⊥, by simp⟩, fun _ _ ↦ E_id⟩
  | and A B ihA ihB =>
    obtain ⟨⟨⟨C, hC⟩, h₁⟩, ⟨⟨D, hD⟩, h₂⟩⟩ := ihA, ihB
    exact ⟨⟨C ⋏ D, hC, hD⟩, fun h4 h ↦ EKK_of_E_of_E (h₁ h4 h) (h₂ h4 h)⟩
  | or A B ihA ihB =>
    obtain ⟨⟨⟨C, hC⟩, h₁⟩, ⟨⟨D, hD⟩, h₂⟩⟩ := ihA, ihB
    exact ⟨⟨C ⋎ D, hC, hD⟩, fun h4 h ↦ EAA_of_E_of_E (h₁ h4 h) (h₂ h4 h)⟩
  | imp A B ihA ihB =>
    obtain ⟨⟨⟨C, hC⟩, h₁⟩, ⟨⟨D, hD⟩, h₂⟩⟩ := ihA, ihB
    obtain ⟨⟨E, hE⟩, h₃, h₄⟩ := exists_tnnil_sigmaRelStar (A 🡒 B)
    use ⟨(C 🡒 D) ⋏ □E, ⟨hC, hD⟩, hE⟩
    intro 𝔸 h4 h
    have h₅ (F : Formula α) : normalOf 𝔸 ⊢ □F 🡘 □⊡F :=
      E_intro (C_trans (CK_of_C_of_C C_id (h4 F)) box_and) (box_mono and₁)
    exact EKK_of_E_of_E (ECC_of_E_of_E (h₁ h4 h) (h₂ h4 h)) <|
      E_trans (h₅ _) <| E_intro (h h₃) (h h₄)
  | box A =>
    obtain ⟨⟨B, hB⟩, h₁, h₂⟩ := exists_tnnil_sigmaRelStar A
    exact ⟨⟨□B, hB⟩, fun _ h ↦ E_intro (h h₁) (h h₂)⟩

/-- Every formula is equivalent in `𝐢𝐇𝛔*` to a formula in `TNNIL□`, which is equivalent in `𝐢𝐇𝛔` to
its box translation.

- [AM19]
-/
theorem exists_tnnilBox_provable_iff (A : Formula α) :
    ∃ B : TNNILBoxFormula α, 𝐢𝐇𝛔* ⊢ A 🡘 B ∧ 𝐢𝐇𝛔 ⊢ A.boxTranslation 🡘 B := by
  obtain ⟨B, h⟩ := exists_tnnilBox_provable_boxTranslation_iff A
  use B
  and_intros
  · exact E_trans (iff_boxTranslation (fun _ ↦ iHσStar.of_iGLC iGLC.axiomCP) A) <|
      h (fun _ ↦ iHσStar.of_iGL iGL.axiom4) iHσStar.box_imp_box_of_sigmaRelStar
  · exact h (fun _ ↦ iHσ.of_iGL iGL.axiom4) fun h ↦ iHσ.box_imp_box_of_sigmaRel h.sigmaRel

end Formula

end FFL.IntuitionisticProvabilityLogic

end
