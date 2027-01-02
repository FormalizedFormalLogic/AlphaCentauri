module

public import AlphaCentauri.ProvabilityLogic.GL.Decidability
public import Foundation.ProvabilityLogic.A.Basic
public import Foundation.ProvabilityLogic.D.Basic
public import Foundation.ProvabilityLogic.GLPlusBoxBot.Arithmetic
public import Foundation.ProvabilityLogic.Grz.Boxdot
public import Foundation.ProvabilityLogic.S.Arithmetic
public import Mathlib.Computability.Reduce

/-!
# Decidability of provability logics

The logics that reduce to `𝐆𝐋`, and the provability logics of arithmetical theories.

- [AB05]
- [CZ97]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

namespace Logic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {A : Formula α}

private lemma GL.provable_congr {A B : Formula α}
    (h : ∀ {κ : Type u} [Nonempty κ] (M : Model κ α) (x : M.World), x ⊩ A ↔ x ⊩ B) :
    𝐆𝐋 ⊢ A ↔ 𝐆𝐋 ⊢ B := by
  simp [GL.iff_valid_finite, Model.models_iff, h]

private lemma computablePred_provable_of_GL [Denumerable α] {L : Logic α}
    {f : Formula α → Formula α} (hf : Primrec f) (h : ∀ A, L ⊢ A ↔ 𝐆𝐋 ⊢ f A) :
    ComputablePred (L ⊢ ·) :=
  ComputablePred.computable_of_manyOneReducible ⟨f, hf.to_comp, h⟩ GL.computablePred_provable

/-! ### The logic `𝐒` -/

lemma S.iff_provable_GL_boxedSubfmls :
    𝐒 ⊢ A ↔ 𝐆𝐋 ⊢ ⋀(A.boxedSubfmls.map fun B ↦ □B 🡒 B) 🡒 A := by
  classical
  apply S.iff_provable_GL.trans
  apply GL.provable_congr
  intro _ _ M x
  simp [forces_imp, forces_conj₂, rflSubfmls]

/-- `𝐒` is decidable.

- [AB05] -/
theorem S.computablePred_provable [Denumerable α] : ComputablePred ((𝐒 : Logic α) ⊢ ·) := by
  apply computablePred_provable_of_GL _ fun _ ↦ S.iff_provable_GL_boxedSubfmls
  exact primrec_imp (primrec_conj₂.comp <| Primrec.list_map primrec_boxedSubfmls <|
    primrec_imp (primrec_box .snd) .snd) .id

instance [Denumerable α] : Entailment.Decidable (𝐒 : Logic α) := ⟨S.computablePred_provable⟩

/-! ### The logic `𝐃` -/

lemma D.iff_provable_GL_boxedSubfmls :
    𝐃 ⊢ A ↔ 𝐆𝐋 ⊢ ⋀(A.boxedSubfmls.sublists'.map fun l ↦ □⋁(l.map (□·)) 🡒 ⋁(l.map (□·))) 🡒 A := by
  classical
  apply D.iff_provable_GL.trans
  apply GL.provable_congr
  intro _ _ M x
  have h₁ {l : List (Formula α)} {Γ : FormulaFinset α} (h : ∀ B, B ∈ l ↔ B ∈ Γ) :
      x ⊩ □⋁(l.map (□·)) 🡒 ⋁(l.map (□·)) ↔ x ⊩ □Γ.box.disj 🡒 Γ.box.disj := by
    simp [forces_imp, forces_box, forces_disj₂, h]
  have h₂ : x ⊩ A.dSubfmls.conj ↔
      x ⊩ ⋀(A.boxedSubfmls.sublists'.map fun l ↦ □⋁(l.map (□·)) 🡒 ⋁(l.map (□·))) := by
    simp only [forces_conj, forces_conj₂, dSubfmls, Finset.forall_mem_image, List.forall_mem_map,
      Finset.mem_powerset, List.mem_sublists']
    constructor
    · intro h l hl
      apply (h₁ (Γ := l.toFinset) <| by simp).mpr
      apply h
      intro B hB
      simpa using hl.subset <| List.mem_toFinset.mp hB
    · intro h Γ hΓ
      apply (h₁ (l := A.boxedSubfmls.filter (· ∈ Γ)) _).mp <| h _ List.filter_sublist
      intro B
      simpa using fun hB ↦ FormulaFinset.mem_prebox.mp <| hΓ hB
  simp only [forces_imp, h₂]

/-- `𝐃` is decidable. -/
theorem D.computablePred_provable [Denumerable α] : ComputablePred ((𝐃 : Logic α) ⊢ ·) := by
  apply computablePred_provable_of_GL _ fun _ ↦ D.iff_provable_GL_boxedSubfmls
  have h : Primrec fun l : List (Formula α) ↦ ⋁(l.map (□·)) :=
    primrec_disj₂.comp <| Primrec.list_map .id <| primrec_box .snd
  exact primrec_imp (primrec_conj₂.comp <|
    Primrec.list_map (Primrec.list_sublists'.comp primrec_boxedSubfmls) <|
      primrec_imp (primrec_box <| h.comp .snd) (h.comp .snd)) .id

instance [Denumerable α] : Entailment.Decidable (𝐃 : Logic α) := ⟨D.computablePred_provable⟩

/-! ### The logic `𝐀` -/

lemma A.iff_provable_GL_boxedSubfmls :
    𝐀 ⊢ A ↔ 𝐆𝐋 ⊢ ∼□^[A.boxedSubfmls.length + 1]⊥ 🡒 A := by
  classical
  constructor
  · intro h
    have h₁ : (∅ ⟹ {A} : Sequent α).subfmls.prebox.card ≤ A.boxedSubfmls.length := by
      apply (Finset.card_le_card _).trans A.boxedSubfmls.toFinset_card_le
      intro B
      simp [Sequent.subfmls, FormulaFinset.subfmls]
    have h₂ := ProvabilityLogic.A.Gentzen.GL_of_forces_graft (Γ := ∅) (Δ := {A})
      fun M _ a _ ↦ ⟨A, by simp, Logic.A.iff_forces_graft.mp h M a⟩
    apply GL.iff_valid_finite.mpr
    intro _ _ M _ x hx
    obtain ⟨B, hB, hxB⟩ := GL.Gentzen.sound M h₂ x (by simp)
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact absurd (forces_boxItr_bot_of_le (by omega) hxB) hx
    · exact Finset.mem_singleton.mp hB ▸ hxB
  · exact fun h ↦ Logic.A.iff_provable_GL.mpr ⟨_, h⟩

/-- `𝐀` is decidable. -/
theorem A.computablePred_provable [Denumerable α] : ComputablePred ((𝐀 : Logic α) ⊢ ·) := by
  apply computablePred_provable_of_GL _ fun _ ↦ A.iff_provable_GL_boxedSubfmls
  exact primrec_imp (primrec_neg <| primrec_boxItr
    (Primrec.succ.comp <| Primrec.list_length.comp primrec_boxedSubfmls) <| .const ⊥) .id

instance [Denumerable α] : Entailment.Decidable (𝐀 : Logic α) := ⟨Logic.A.computablePred_provable⟩

/-! ### The logic `𝐆𝐫𝐳` -/

/-- `𝐆𝐫𝐳` is decidable.

- [CZ97] -/
theorem Grz.computablePred_provable [Denumerable α] : ComputablePred ((𝐆𝐫𝐳 : Logic α) ⊢ ·) :=
  computablePred_provable_of_GL primrec_boxdotTranslate fun _ ↦ Grz.iff_boxdotTranslate_GL

instance [Denumerable α] : Entailment.Decidable (𝐆𝐫𝐳 : Logic α) := ⟨Grz.computablePred_provable⟩

/-! ### The logics `GLPlusBoxBot n` -/

/-- `GLPlusBoxBot n` is decidable. -/
theorem GLPlusBoxBot.computablePred_provable [Denumerable α] :
    ∀ n : ℕ∞, ComputablePred ((GLPlusBoxBot n : Logic α) ⊢ ·)
  | .some _ => computablePred_provable_of_GL (primrec_imp (.const _) .id) fun _ ↦ iff_provable_GL
  | .none => GL.computablePred_provable

instance [Denumerable α] (n : ℕ∞) : Entailment.Decidable (GLPlusBoxBot n : Logic α) :=
  ⟨GLPlusBoxBot.computablePred_provable n⟩

/-! ### Provability logics of arithmetical theories -/

section

open FirstOrder

variable [Denumerable α] (T : ArithmeticTheory) [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T]

/-- The provability logic of a theory is decidable.

- [AB05] -/
theorem GLPlusBoxBot.computablePred_provabilityLogic :
    ComputablePred (T.provabilityLogic (α := α) ⊢ ·) :=
  eq_provabilityLogic (T := T) ▸ computablePred_provable _

/-- The truth provability logic of a sound theory is decidable.

- [AB05] -/
theorem S.computablePred_provabilityLogicRelativeTo_TA [ℕ↓[ℒₒᵣ] ⊧* T] :
    ComputablePred (T.provabilityLogicRelativeTo 𝗧𝗔 (α := α) ⊢ ·) :=
  eq_provabilityLogicRelativeTo_TA (T := T) ▸ computablePred_provable

end

end Logic

end FFL.ProvabilityLogic

end
