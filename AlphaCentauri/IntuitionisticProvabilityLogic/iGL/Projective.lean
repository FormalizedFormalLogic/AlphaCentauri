module

public import AlphaCentauri.IntuitionisticProvabilityLogic.OfPropositional
public import AlphaCentauri.IntuitionisticProvabilityLogic.Projective
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Fixedpoint

/-!
# Inner projectivity in extensions of `𝐢𝐆𝐋`

If a modal formula `A` is projective outside of boxes in intuitionistic propositional logic, then
`⊡A` is projective inside of boxes in every extension of `𝐢𝐆𝐋`. Hence the three kinds of
projectivity coincide for formulas that imply their own box.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FiniteContext Formula
open scoped FFL.Propositional.Formula

namespace Logic

variable {ν π : Type*} {T T' : Logic (ν ⊕ π)} {θ γ : VarSubstitution ν π}
  {A B : Formula (ν ⊕ π)}

/-! ### Self-nested substitutions -/

/-- Every boxed formula that occurs in some `γ x` outside of boxes is equivalent in `T` to `γ(□C)`
for some `C`.

- [Moj22] -/
def SelfNested (T : Logic (ν ⊕ π)) (γ : VarSubstitution ν π) : Prop :=
  ∀ x B, .inr (.inr B) ∈ (γ x).outer.atoms → ∃ C : Formula (ν ⊕ π), T ⊢ □B 🡘 (□C).substVar γ

lemma SelfNested.mono (h : T.SelfNested γ) (hT : T ⊆ T') : T'.SelfNested γ := by
  intro x B hB
  obtain ⟨C, hC⟩ := h x B hB
  exact ⟨C, hT hC⟩

lemma InnerProjectsTo.mono (h : T.InnerProjectsTo θ A B) (hT : T ⊆ T') :
    T'.InnerProjectsTo θ A B :=
  ⟨h.outerClosed, hT h.imp_box, hT h.target_imp_box, fun x ↦ hT <| h.var x, hT h.subst⟩

namespace iGL

lemma exists_iff_substInner (hθ : {B | ∃ x, .inr (.inr B) ∈ (θ x).outer.atoms}.Finite) :
    ∃ γ, 𝐢𝐆𝐋.SelfNested γ ∧ ∀ x, 𝐢𝐆𝐋 ⊢ γ x 🡘 (θ x).substInner γ := by
  classical
  let S := {B | ∃ x, .inr (.inr B) ∈ (θ x).outer.atoms}
  have : Finite S := hθ
  let r (B : Formula (ν ⊕ π)) : Formula ((ν ⊕ π) ⊕ S) :=
    B.outer.toModal⟦Sum.elim (fun x ↦ #(.inl (.inl x))) <| Sum.elim (fun p ↦ #(.inl (.inr p)))
      fun B ↦ if h : B ∈ S then #(.inr ⟨B, h⟩) else ⊥⟧
  obtain ⟨D, -, hD⟩ := exists_simultaneous_fixpoint
    (E := fun B : S ↦ □(B.val⟦Sum.elim (fun x ↦ r (θ x)) fun p ↦ #(.inl (.inr p))⟧)) (by simp)
  let δ : VarSubstitution ν π := fun x ↦ (r (θ x))⟦Sum.elim atom D⟧
  have h₁ (B : S) : 𝐢𝐆𝐋 ⊢ D B 🡘 □(B.val.substVar δ) := by
    convert hD B using 2
    rw [subst_box, subst_subst, substVar]
    congr 2
    funext a
    cases a <;> simp [δ]
  have h₂ (C : Formula (ν ⊕ π)) (hC : ∀ B, .inr (.inr B) ∈ C.outer.atoms → B ∈ S) :
      𝐢𝐆𝐋 ⊢ (r C)⟦Sum.elim atom D⟧ 🡘 C.substInner δ := by
    induction C with
    | atom a => cases a <;> exact E_id
    | falsum => exact E_id
    | and A B ihA ihB => exact EKK_of_E_of_E (ihA <| by grind) (ihB <| by grind)
    | or A B ihA ihB => exact EAA_of_E_of_E (ihA <| by grind) (ihB <| by grind)
    | imp A B ihA ihB => exact ECC_of_E_of_E (ihA <| by grind) (ihB <| by grind)
    | box B =>
      have hB : B ∈ S := hC B <| by simp
      simpa [r, hB] using h₁ ⟨B, hB⟩
  have h₃ (x) : 𝐢𝐆𝐋 ⊢ δ x 🡘 (θ x).substInner δ := h₂ _ fun B hB ↦ ⟨x, hB⟩
  have h₄ (B : Formula (ν ⊕ π)) :
      𝐢𝐆𝐋 ⊢ □(B.substVar δ) 🡘 □(B.substVar fun x ↦ (θ x).substInner δ) :=
    normalOf.box_iff_box <| normalOf.subst_iff_subst <| Sum.rec h₃ fun _ ↦ E_id
  use fun x ↦ (θ x).substInner δ
  constructor
  · intro x B hB
    rw [outer_substInner, Propositional.Formula.atoms_subst] at hB
    obtain ⟨y | p | C, -, hC⟩ := Multiset.mem_bind.mp hB
    · simp at hC
    · simp at hC
    · obtain rfl : B = C.substVar δ := by simpa using hC
      exact ⟨C, h₄ C⟩
  · intro x
    induction θ x with
    | atom | falsum => exact E_id
    | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
    | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
    | imp A B ihA ihB => exact ECC_of_E_of_E ihA ihB
    | box B => exact h₄ B

end iGL

namespace OuterProjectsTo

lemma exists_finite (h : Logic.IPC.OuterProjectsTo θ A B) :
    ∃ θ', Logic.IPC.OuterProjectsTo θ' A B ∧
      {C | ∃ x, .inr (.inr C) ∈ (θ' x).outer.atoms}.Finite := by
  classical
  obtain ⟨E, rfl⟩ := outerClosed_iff_exists_ofOuter_ofParam.mp h.outerClosed
  obtain ⟨t, F, h₁, h₂, -, h₃, h₄, -⟩ := (IPC.outerProjectsTo_iff.mp h).exists_atoms_mem
  have h₅ : Sum.elim (fun x ↦ (ofOuter (t (.inl x))).outer) (fun a ↦ .atom (.inr a)) = t := by
    funext a
    cases a <;> simp [h₁.param]
  have h₆ := IPC.outerProjectsTo_iff.mpr <| h₅ ▸ h₁
  use fun x ↦ ofOuter (t (.inl x))
  constructor
  · use h.outerClosed, h₆.var
    exact E_trans h₆.subst <| by simpa using Propositional.Logic.Int.provable_subst (E_symm h₂)
  · apply (A.outer.atoms.toFinset.finite_toSet.preimage
      (f := fun C ↦ .inr (.inr C)) (by simp [Set.InjOn])).subset
    rintro C ⟨x, hC⟩
    rw [outer_ofOuter] at hC
    by_cases hx : .inl x ∈ A.outer.atoms
    · simpa using h₃ x hx _ hC
    · simp [h₄ x hx] at hC

/-- A projection of `A` outside of boxes in `Logic.IPC` gives one of `⊡A` inside of boxes in every
extension of `𝐢𝐆𝐋`.

- [Moj22] -/
theorem exists_innerProjectsTo_boxdot (h : Logic.IPC.OuterProjectsTo θ A B) (hT : 𝐢𝐆𝐋 ⊆ T) :
    ∃ γ, 𝐢𝐆𝐋.SelfNested γ ∧ T.InnerProjectsTo γ (⊡A) (B ⋏ □A) := by
  obtain ⟨θ', hθ, hθ'⟩ := h.exists_finite
  obtain ⟨γ, hγ, h₁⟩ := iGL.exists_iff_substInner hθ'
  have h₂ {C : Formula (ν ⊕ π)} (hC : Logic.IPC ⊢ C) : 𝐢𝐆𝐋 ⊢ C.substInner γ :=
    IPC.subset_normalOf _ <| IPC.substInner hC γ
  have h₃ (C : Formula (ν ⊕ π)) : 𝐢𝐆𝐋 ⊢ C.substVar γ 🡘 (C.substOuter θ').substInner γ := by
    induction C with
    | atom a =>
      rcases a with x | p
      · exact h₁ x
      · exact E_id
    | falsum | box => exact E_id
    | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
    | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
    | imp A B ihA ihB => exact ECC_of_E_of_E ihA ihB
  have h₄ : 𝐢𝐆𝐋 ⊢ □A 🡒 □⊡A :=
    C_trans (CK_of_C_of_C C_id iGL.axiom4) normalOf.box_and
  use γ, hγ
  apply InnerProjectsTo.mono _ hT
  constructor
  · exact ⟨hθ.outerClosed, outerClosed_box⟩
  · exact C_trans and₂ h₄
  · exact C_trans and₂ h₄
  · intro x
    exact C_trans and₁ <| deduct' <| E_trans (of' <| h₁ x) <| deductInv' <| h₂ <| hθ.var x
  · have h₅ := h₂ hθ.subst
    have h₆ : 𝐢𝐆𝐋 ⊢ A.substVar γ 🡘 B.substVar γ := by
      rw [← hθ.outerClosed.substInner_eq]
      exact E_trans (h₃ A) h₅
    exact EKK_of_E_of_E h₆ E_id

/-- An outer projection of `A` in `T` gives one in `Logic.IPC` of `A ⋏ E` for a theorem `E` of `T`.
The substitution is made the identity on the variables that do not occur in `A` outside of boxes.

- [Moj22] -/
theorem exists_IPC_outerProjectsTo_and (h : T.OuterProjectsTo θ A B)
    (hT : T.OuterClosedAxiomatizable) :
    ∃ θ' E, (∀ x, .inl x ∈ A.outer.atoms → θ' x = θ x) ∧
      (∀ x, .inl x ∉ A.outer.atoms → θ' x = atom (.inl x)) ∧
        E.OuterClosed ∧ T ⊢ E ∧ Logic.IPC.OuterProjectsTo θ' (A ⋏ E) (B ⋏ E) := by
  classical
  let S := {x | .inl x ∈ A.outer.atoms}
  have hS : S.Finite := (A.outer.atoms.toFinset.finite_toSet.preimage
    Sum.inl_injective.injOn).subset fun _ ↦ Multiset.mem_toFinset.mpr
  obtain ⟨E, hE, h₁, h₂⟩ := hT.exists_outerClosed_imp
    (X := insert (A.substOuter θ 🡘 B) ((fun x ↦ A 🡒 (θ x 🡘 atom (.inl x))) '' S))
    ((hS.image _).insert _) <| by
      rintro C (rfl | ⟨x, -, rfl⟩)
      · exact h.subst
      · exact h.var x
  let θ' : VarSubstitution ν π := fun x ↦ if x ∈ S then θ x else atom (.inl x)
  have h₃ : A.substOuter θ' = A.substOuter θ := by
    apply outer_bijective.injective
    rw [outer_substOuter, outer_substOuter]
    apply Propositional.Formula.subst_congr
    rintro (x | a) hx
    · have hx : x ∈ S := hx
      simp [θ', hx]
    · rfl
  use θ', E
  and_intros
  · exact fun x hx ↦ ite_eq_left hx
  · exact fun x hx ↦ ite_eq_right hx
  · exact hE
  · exact h₁
  · constructor
    · exact ⟨h.outerClosed, hE⟩
    · intro x
      by_cases hx : x ∈ S
      · simpa only [θ', ite_eq_left hx] using
          CK_iff_CC.mpr <| C_swap <| h₂ _ <| .inr <| Set.mem_image_of_mem _ hx
      · simpa only [θ', ite_eq_right hx] using C_of_conseq E_id
    · rw [substOuter_and, hE.substOuter_eq, h₃]
      have h₄ := h₂ _ <| .inl rfl
      exact E_intro
        (CK_of_C_of_C (C_trans and₂ (C_trans h₄ and₁) ⨀₁ and₁) and₂)
        (CK_of_C_of_C (C_trans and₂ (C_trans h₄ and₂) ⨀₁ and₁) and₂)

variable (hnec : ∀ C, T ⊢ C → T ⊢ □C) (hinner : ∀ C, T ⊢ C → ∀ θ, T ⊢ C.substInner θ)
  (hT : T.OuterClosedAxiomatizable) (h : T.OuterProjectsTo θ A B) (hA : T ⊢ A 🡒 □A)

include hnec hinner hT h hA

/-- - [Moj22] -/
theorem exists_innerProjectsTo (hGL : 𝐢𝐆𝐋 ⊆ T) :
    ∃ γ, 𝐢𝐆𝐋.SelfNested γ ∧ T.InnerProjectsTo γ A B := by
  have := hT.minimal
  obtain ⟨θ', E, -, -, -, hE, h₁⟩ := h.exists_IPC_outerProjectsTo_and hT
  obtain ⟨γ, hγ, h₂⟩ := h₁.exists_innerProjectsTo_boxdot hGL
  have hB : T ⊢ B 🡒 □A := C_trans (K_right h.subst) <| hT.substOuter hA θ
  have h₃ {C} (hC : T ⊢ C 🡒 □A) : T ⊢ C 🡒 □(A ⋏ E) :=
    C_trans (CK_of_C_of_C hC <| C_of_conseq <| hnec E hE) <| hGL normalOf.box_and
  have h₄ : T ⊢ A 🡘 ⊡(A ⋏ E) :=
    E_intro (CK_of_C_of_C (CK_of_C_of_C C_id <| C_of_conseq hE) <| h₃ hA) <| C_trans and₁ and₁
  have h₅ : T ⊢ B 🡘 (B ⋏ E) ⋏ □(A ⋏ E) :=
    E_intro (CK_of_C_of_C (CK_of_C_of_C C_id <| C_of_conseq hE) <| h₃ hB) <| C_trans and₁ and₁
  have h₆ {C} (hC : T ⊢ C) : T ⊢ C.substVar γ :=
    substOuter_substInner (A := C) ▸ hT.substOuter (hinner C hC γ) γ
  use γ, hγ
  constructor
  · exact h.outerClosed
  · exact hA
  · exact hB
  · exact fun x ↦ C_trans (K_left <| hinner _ h₄ γ) <| h₂.var x
  · exact E_trans (h₆ h₄) <| E_trans h₂.subst <| E_symm <| h₆ h₅

/-- An outer projection of a formula that implies its own box gives a self-nested substitution which
is both an inner and a relative projection to the same formula.

- [Moj22] -/
theorem exists_innerProjectsTo_and_relativelyProjectsTo (hGL : 𝐢𝐆𝐋𝐂𝐩 ⊆ T) :
    ∃ γ, T.SelfNested γ ∧ T.InnerProjectsTo γ A B ∧ T.RelativelyProjectsTo γ A B := by
  have := hT.minimal
  have hGL' : 𝐢𝐆𝐋 ⊆ T := fun _ hC ↦ hGL <| iGLCp.of_iGL hC
  obtain ⟨γ, hγ, h₁⟩ := h.exists_innerProjectsTo hnec hinner hT hA hGL'
  exact ⟨γ, hγ.mono hGL', h₁, h₁.relativelyProjectsTo hGL hnec⟩

end OuterProjectsTo

/-- The three kinds of projectivity coincide for formulas that imply their own box.

- [Moj22] -/
theorem projective_tfae {Γ : Set (Formula (ν ⊕ π))} (hGL : 𝐢𝐆𝐋𝐂𝐩 ⊆ T)
    (hnec : ∀ C, T ⊢ C → T ⊢ □C) (hinner : ∀ C, T ⊢ C → ∀ θ, T ⊢ C.substInner θ)
    (hT : T.OuterClosedAxiomatizable) (hA : T ⊢ A 🡒 □A) :
    [A ∈ T.innerProjective Γ, A ∈ T.relativelyProjective Γ, A ∈ T.outerProjective Γ].TFAE := by
  have := hT.minimal
  tfae_have 1 → 2 := (innerProjective_subset_relativelyProjective hGL hnec ·)
  tfae_have 2 → 3 := (relativelyProjective_subset_outerProjective
    (fun _ hC ↦ hGL <| iGLCp.of_iK4Cp hC) hnec (fun _ hC ↦ hT.substOuter hC) ·)
  tfae_have 3 → 1 := by
    rintro ⟨θ, B, hB, h⟩
    obtain ⟨γ, -, hγ⟩ := h.exists_innerProjectsTo hnec hinner hT hA fun _ hC ↦
      hGL <| iGLCp.of_iGL hC
    exact ⟨γ, B, hB, hγ⟩
  tfae_finish

end Logic

end FFL.IntuitionisticProvabilityLogic

end
