module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLC.Decidability
public import AlphaCentauri.IntuitionisticProvabilityLogic.iHσ.Completeness

/-!
# Decidability of the `𝚺ᴬ₁`-provability logic of `𝗛𝗔`

The relation `▶` is recursively enumerable. A modal formula `A` is a theorem of `𝐢𝐇𝛔` iff `B ▶ A`
for some theorem `B` of `𝐢𝐆𝐋𝐂` in `TNNIL`, and it is not one iff `A ▶ B` for some `B` in `TNNIL`
that is not a theorem of `𝐢𝐆𝐋𝐂`. Since `𝐢𝐆𝐋𝐂` is decidable, so is `𝐢𝐇𝛔`.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

namespace Formula

variable {α : Type*} [Denumerable α]

private lemma primrec₂_and {γ β : Type*} [Primcodable γ] [Primcodable β] :
    Primrec₂ fun (_ : γ) (x : β × Bool × Bool) ↦ x.2.1 && x.2.2 :=
  Primrec.and.comp (Primrec.fst.comp <| Primrec.snd.comp .snd)
    (Primrec.snd.comp <| Primrec.snd.comp .snd)

lemma primrecPred_impModalized : PrimrecPred (ImpModalized (α := α)) := by
  have h : Primrec₂ fun (_ : Unit) (A : Formula α) ↦ decide A.ImpModalized := by
    apply primrec₂_of_rec (g₃ := fun _ _ ↦ false) (g₄ := fun _ _ ↦ true)
      ((Primrec.const true).of_eq fun _ ↦ by simp) ((Primrec.const true).of_eq fun _ ↦ by simp)
      primrec₂_and primrec₂_and (.const _) (.const _)
    all_goals simp
  exact Primrec.primrecPred <| h.comp (.const ()) .id

lemma primrecPred_isTNNIL : PrimrecPred (IsTNNIL (α := α)) := by
  classical
  have h : Primrec₂ fun (_ : Unit) (A : Formula α) ↦ decide A.IsTNNIL := by
    apply primrec₂_of_rec (g₃ := fun _ x ↦ decide x.1.1.ImpModalized && (x.2.1 && x.2.2))
      (g₄ := fun _ x ↦ x.2) ((Primrec.const true).of_eq fun _ ↦ by simp)
      ((Primrec.const true).of_eq fun _ ↦ by simp) primrec₂_and primrec₂_and
      (Primrec.and.comp (primrecPred_impModalized.decide.comp <|
        Primrec.fst.comp <| Primrec.fst.comp .snd) primrec₂_and) (Primrec.snd.comp .snd)
    all_goals simp
  exact Primrec.primrecPred <| h.comp (.const ()) .id

lemma primrec₂_bracket : Primrec₂ (bracket (α := α)) := by
  have h₁ : Primrec fun x : Formula α × (Formula α × Formula α) × Formula α × Formula α ↦ x.2.2 :=
    Primrec.snd.comp .snd
  have h₂ : Primrec fun x : Formula α × (Formula α × Formula α) × Formula α × Formula α ↦ x.2.1 :=
    Primrec.fst.comp .snd
  apply primrec₂_of_rec (g₁ := fun _ x ↦ x.2.1 ⋏ x.2.2) (g₂ := fun _ x ↦ x.2.1 ⋎ x.2.2)
    (g₃ := fun B x ↦ B 🡒 x.1.1 🡒 x.1.2) (g₄ := fun _ x ↦ □x.1)
  · exact primrec_atom .snd
  · exact .const _
  · exact primrec_and (Primrec.fst.comp h₁) (Primrec.snd.comp h₁)
  · exact primrec_or (Primrec.fst.comp h₁) (Primrec.snd.comp h₁)
  · exact primrec_imp .fst <| primrec_imp (Primrec.fst.comp h₂) (Primrec.snd.comp h₂)
  · exact primrec_box <| Primrec.fst.comp .snd
  all_goals intros; rfl

/-- The rules of `▶` other than that for provable implications and `disjBracket`. -/
private def sigmaRelRules (A B C : Formula α) (a : α) :
    List (List (Formula α × Formula α) × Formula α × Formula α) :=
  [([(A, B), (B, C)], A, C), ([(C, A), (C, B)], C, A ⋏ B), ([(A, B)], □A, □B),
    ([(A, C), (B, C)], A ⋎ B, C), ([(A, B)], atom a 🡒 A, atom a 🡒 B), ([(A, B)], □C 🡒 A, □C 🡒 B)]

private lemma primrec_sigmaRelRules :
    Primrec fun x : Formula α × Formula α × Formula α × α ↦
      sigmaRelRules x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hA : Primrec fun x : Formula α × Formula α × Formula α × α ↦ x.1 := .fst
  have hB : Primrec fun x : Formula α × Formula α × Formula α × α ↦ x.2.1 := Primrec.fst.comp .snd
  have hC : Primrec fun x : Formula α × Formula α × Formula α × α ↦ x.2.2.1 :=
    Primrec.fst.comp <| Primrec.snd.comp .snd
  have ha : Primrec fun x : Formula α × Formula α × Formula α × α ↦ atom x.2.2.2 :=
    primrec_atom <| Primrec.snd.comp <| Primrec.snd.comp .snd
  have h₁ {f g : Formula α × Formula α × Formula α × α → Formula α × Formula α}
      (hf : Primrec f) (hg : Primrec g) : Primrec fun x ↦ ([f x], g x) :=
    (Primrec.list_cons.comp hf <| .const []).pair hg
  have h₂ {f g h : Formula α × Formula α × Formula α × α → Formula α × Formula α}
      (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) : Primrec fun x ↦ ([f x, g x], h x) :=
    (Primrec.list_cons.comp hf <| Primrec.list_cons.comp hg <| .const []).pair hh
  exact Primrec.list_cons.comp (h₂ (hA.pair hB) (hB.pair hC) (hA.pair hC)) <|
    Primrec.list_cons.comp (h₂ (hC.pair hA) (hC.pair hB) (hC.pair <| primrec_and hA hB)) <|
    Primrec.list_cons.comp (h₁ (hA.pair hB) ((primrec_box hA).pair <| primrec_box hB)) <|
    Primrec.list_cons.comp (h₂ (hA.pair hC) (hB.pair hC) ((primrec_or hA hB).pair hC)) <|
    Primrec.list_cons.comp (h₁ (hA.pair hB) ((primrec_imp ha hA).pair <| primrec_imp ha hB)) <|
    Primrec.list_cons.comp (h₁ (hA.pair hB) ((primrec_imp (primrec_box hC) hA).pair <|
      primrec_imp (primrec_box hC) hB)) <| .const []

omit [Denumerable α] in
/-- The two sides of the rule `disjBracket` of `▶`. -/
private def sigmaRelDisjBracket (x : List (Formula α × Formula α) × Formula α) :
    Formula α × Formula α :=
  ((⋀(x.1.map fun p ↦ p.1 🡒 p.2)) 🡒 x.2,
    ⋁((x.1.map Prod.fst ++ [x.2]).map (bracket (⋀(x.1.map fun p ↦ p.1 🡒 p.2)))))

private lemma primrec_sigmaRelDisjBracket : Primrec (sigmaRelDisjBracket (α := α)) := by
  have h₁ : Primrec fun x : List (Formula α × Formula α) × Formula α ↦
      ⋀(x.1.map fun p ↦ p.1 🡒 p.2) :=
    primrec_conj₂.comp <| Primrec.list_map .fst <|
      (primrec_imp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  have h₂ : Primrec fun x : List (Formula α × Formula α) × Formula α ↦
      x.1.map Prod.fst ++ [x.2] :=
    Primrec.list_append.comp (Primrec.list_map .fst (Primrec.fst.comp .snd).to₂) <|
      Primrec.list_cons.comp .snd <| .const []
  exact (primrec_imp h₁ .snd).pair <| primrec_disj₂.comp <| Primrec.list_map h₂ <|
    (primrec₂_bracket.comp (h₁.comp .fst) .snd).to₂

theorem rePred_sigmaRel : REPred fun x : Formula α × Formula α ↦ x.1 ▶ x.2 := by
  let r (l : List (Formula α × Formula α)) (x : Formula α × Formula α) : Prop :=
    (l = [] ∧ 𝐢𝐊𝟒 ⊢ x.1 🡒 x.2) ∨
    (∃ t : Formula α × Formula α × Formula α × α,
      (l, x) ∈ sigmaRelRules t.1 t.2.1 t.2.2.1 t.2.2.2) ∨
    ∃ t : List (Formula α × Formula α) × Formula α, l = [] ∧ x = sigmaRelDisjBracket t
  have h₁ : PrimrecPred fun x : List (Formula α × Formula α) × Formula α × Formula α ↦ x.1 = [] :=
    Primrec.eq.comp .fst <| .const []
  have hr : REPred fun x : List (Formula α × Formula α) × Formula α × Formula α ↦ r x.1 x.2 := by
    have h₂ : REPred ((𝐢𝐊𝟒 : Logic α) ⊢ ·) := by
      apply Logic.normalOf.rePred_provable
      exact (ComputablePred.rePred_exists (p := fun A B : Formula α ↦ □B 🡒 □□B = A) <|
        PrimrecPred.computablePred <| Primrec.eq.comp (primrec_imp (primrec_box .snd) <|
          primrec_box <| primrec_box .snd) .fst)
    apply (h₁.computablePred.to_re.and <| h₂.comp <| Primrec.to_comp <|
      primrec_imp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).or
    exact (ComputablePred.rePred_exists
      (p := fun (x : List (Formula α × Formula α) × Formula α × Formula α)
        (t : Formula α × Formula α × Formula α × α) ↦
          x ∈ sigmaRelRules t.1 t.2.1 t.2.2.1 t.2.2.2) <|
        PrimrecPred.computablePred <| PrimrecRel.list_mem.comp .fst <|
          primrec_sigmaRelRules.comp .snd).or <|
      ComputablePred.rePred_exists
        (p := fun (x : List (Formula α × Formula α) × Formula α × Formula α) t ↦ x.1 = [] ∧
          x.2 = sigmaRelDisjBracket t) <|
        PrimrecPred.computablePred <| (h₁.comp .fst).and <|
          Primrec.eq.comp (Primrec.snd.comp .fst) <| primrec_sigmaRelDisjBracket.comp .snd
  apply REPred.of_rules hr
  · rintro l ⟨A, B⟩ (⟨rfl, h⟩ | ⟨⟨C, D, E, a⟩, h⟩ | ⟨⟨X, C⟩, rfl, h⟩) hl
    · exact .ofProvable h
    · simp only [sigmaRelRules, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp only [List.forall_mem_cons] at hl
      · exact .trans hl.1 hl.2.1
      · exact .andIntro hl.1 hl.2.1
      · exact .box hl.1
      · exact .orElim hl.1 hl.2.1
      · exact .atomImp _ hl.1
      · exact .boxImp _ hl.1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .disjBracket X C
  · rintro q hq ⟨A, B⟩ (h : A ▶ B)
    have ⟨a₀⟩ : Nonempty α := inferInstance
    have h₂ {l : List (Formula α × Formula α)} {x : Formula α × Formula α} (A B C : Formula α)
        (a : α) (h : (l, x) ∈ sigmaRelRules A B C a) : (∀ y ∈ l, q y) → q x :=
      hq l x <| .inr <| .inl ⟨(A, B, C, a), h⟩
    induction h with
    | ofProvable h => exact hq [] _ (.inl ⟨rfl, h⟩) <| by simp
    | @trans A B C _ _ ih₁ ih₂ =>
      exact h₂ (l := [(A, B), (B, C)]) A B C a₀ (by simp [sigmaRelRules]) <| by simp_all
    | @andIntro A B C _ _ ih₁ ih₂ =>
      exact h₂ (l := [(C, A), (C, B)]) A B C a₀ (by simp [sigmaRelRules]) <| by simp_all
    | @box A B _ ih => exact h₂ (l := [(A, B)]) A B ⊥ a₀ (by simp [sigmaRelRules]) <| by simp_all
    | @orElim A B C _ _ ih₁ ih₂ =>
      exact h₂ (l := [(A, C), (B, C)]) A B C a₀ (by simp [sigmaRelRules]) <| by simp_all
    | disjBracket X C => exact hq [] _ (.inr <| .inr ⟨(X, C), rfl, rfl⟩) <| by simp
    | @atomImp a A B _ ih =>
      exact h₂ (l := [(A, B)]) A B ⊥ a (by simp [sigmaRelRules]) <| by simp_all
    | @boxImp C A B _ ih =>
      exact h₂ (l := [(A, B)]) A B C a₀ (by simp [sigmaRelRules]) <| by simp_all

end Formula

namespace Logic.iHσ

variable {α : Type*}

lemma provable_iff_exists {A : Formula α} : 𝐢𝐇𝛔 ⊢ A ↔ ∃ B, B.IsTNNIL ∧ B ▶ A ∧ 𝐢𝐆𝐋𝐂 ⊢ B := by
  classical
  constructor
  · intro h
    exact ⟨A.tnnilApprox, by simp, by simp, provable_iff_iGLC_tnnilApprox.mp h⟩
  · rintro ⟨B, hB, h, hB'⟩
    exact provable_iff_iGLC_tnnilApprox.mpr <|
      iGLC.provable_tnnilApprox_imp_tnnilApprox_of_sigmaRel h ⨀
        provable_iff_iGLC_tnnilApprox.mp ((provable_iff_iGLC_of_isTNNIL hB).mpr hB')

lemma unprovable_iff_exists {A : Formula α} : 𝐢𝐇𝛔 ⊬ A ↔ ∃ B, B.IsTNNIL ∧ A ▶ B ∧ 𝐢𝐆𝐋𝐂 ⊬ B := by
  classical
  constructor
  · intro h
    exact ⟨A.tnnilApprox, by simp, by simp, provable_iff_iGLC_tnnilApprox.not.mp h⟩
  · rintro ⟨B, hB, h, hB'⟩ hA
    exact hB' <| (provable_iff_iGLC_of_isTNNIL hB).mp <| provable_iff_iGLC_tnnilApprox.mpr <|
      iGLC.provable_tnnilApprox_imp_tnnilApprox_of_sigmaRel h ⨀ provable_iff_iGLC_tnnilApprox.mp hA

variable [Denumerable α]

/-- `𝐢𝐇𝛔` is decidable.

- [AM18] -/
theorem computablePred_provable : ComputablePred ((𝐢𝐇𝛔 : Logic α) ⊢ ·) := by
  have h := ComputablePred.computable_iff_re_compl_re'.mp <|
    iGLC.computablePred_provable (α := α)
  have h₁ : REPred fun x : Formula α × Formula α ↦ x.2.IsTNNIL :=
    (primrecPred_isTNNIL.comp .snd).computablePred.to_re
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  constructor
  · exact (h₁.and <| (rePred_sigmaRel.comp <| Computable.snd.pair .fst).and <|
      h.1.comp .snd).projection.of_eq fun _ ↦ provable_iff_exists.symm
  · exact (h₁.and <| rePred_sigmaRel.and <| h.2.comp .snd).projection.of_eq fun _ ↦
      unprovable_iff_exists.symm

instance : Entailment.Decidable (𝐢𝐇𝛔 : Logic α) := ⟨computablePred_provable⟩

open FirstOrder
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The `𝚺ᴬ₁`-provability logic of `𝗛𝗔` is decidable.

- [AM18] -/
theorem computablePred_provabilityLogicOn_sigma1 : ComputablePred fun A : Formula α ↦
    𝗛𝗔.provabilityLogicOn 𝗛𝗔.standardProvability (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) ⊢ A := by
  rw [provabilityLogicOn_sigma1_eq]
  exact computablePred_provable

end Logic.iHσ

end FFL.IntuitionisticProvabilityLogic

end
