module

public import AlphaCentauri.Propositional.Entailment.Preservativity
public import AlphaCentauri.Propositional.Kripke.PrimeFactors
public import AlphaCentauri.Propositional.Kripke.Submodel
public import AlphaCentauri.Propositional.NNILApprox

/-!
# NNIL-preservativity

The relation `▶` is preservativity for `NNIL` formulas in `𝐈𝐧𝐭`, and `NNILApprox A` is the greatest
`NNIL` formula below `A`.

- [AM18]
- [Vis02]
-/

@[expose] public section

namespace FFL.Propositional.Formula

open FFL.Entailment
open Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {A B C N : Formula α} {a : α}

/-- Every `NNIL` formula which implies `A` in `𝐈𝐧𝐭` implies `B`.

- [Vis02]
-/
def NNILPreserves (A B : Formula α) : Prop :=
  ∀ N : NNILFormula α, 𝐈𝐧𝐭 ⊢ N.val 🡒 A → 𝐈𝐧𝐭 ⊢ N.val 🡒 B

lemma NNILPreserves_iff_preserves : A.NNILPreserves B ↔ Preserves 𝐈𝐧𝐭 {N | N.IsNNIL} A B :=
  Subtype.forall

namespace NNILPreserves

lemma of_provable (h : 𝐈𝐧𝐭 ⊢ A 🡒 B) : A.NNILPreserves B := fun _ hA ↦ C_trans hA h

@[refl, simp, grind .]
protected lemma refl (A : Formula α) : A.NNILPreserves A := fun _ ↦ id

@[trans]
lemma trans (h₁ : A.NNILPreserves B) (h₂ : B.NNILPreserves C) : A.NNILPreserves C :=
  fun N ↦ h₂ N ∘ h₁ N

lemma and_intro (h₁ : C.NNILPreserves A) (h₂ : C.NNILPreserves B) : C.NNILPreserves (A ⋏ B) :=
  fun N h ↦ CK_of_C_of_C (h₁ N h) (h₂ N h)

lemma or_elim (h₁ : A.NNILPreserves C) (h₂ : B.NNILPreserves C) : (A ⋎ B).NNILPreserves C := by
  classical
  intro ⟨N, hN⟩ h
  apply provable_imp_iff_forall_primeFactors.mpr
  intro D hD
  have h₃ : 𝐈𝐧𝐭 ⊢ D 🡒 A ⋎ B := provable_imp_iff_forall_primeFactors.mp h D hD
  exact ((provable_imp_or_iff_of_mem_primeFactors hD).mp h₃).elim
    (h₁ ⟨D, hN.of_mem_primeFactors hD⟩) (h₂ ⟨D, hN.of_mem_primeFactors hD⟩)

lemma atom_imp (h : A.NNILPreserves B) : (#a 🡒 A).NNILPreserves (#a 🡒 B) := by
  intro ⟨N, hN⟩ hA
  have h₁ := h ⟨N ⋏ #a, hN, isNNIL_atom⟩ <| CK_iff_CC.mpr hA
  exact CK_iff_CC.mp h₁

lemma disj_bracket (X : List (Formula α × Formula α)) (C : Formula α) :
    NNILPreserves ((⋀(X.map fun p ↦ p.1 🡒 p.2)) 🡒 C)
      (⋁((X.map Prod.fst ++ [C]).map (bracket (⋀(X.map fun p ↦ p.1 🡒 p.2))))) := by
  set B := ⋀(X.map fun p ↦ p.1 🡒 p.2)
  intro ⟨N, hN⟩ h
  apply Logic.Int.provable_iff_forall_kripke.mpr
  intro κ M _ x _ hx
  by_contra hc
  replace hc : ∀ E ∈ X.map Prod.fst ++ [C], x ⊮ B.bracket E :=
    fun E hE hE' ↦ hc <| forces_disj₂.mpr ⟨_, List.mem_map_of_mem hE, hE'⟩
  let s : Set κ := {y | y = x ∨ y ⊩[M] B}
  have hs {y : (M.submodel s).World} {A : Formula α} (hy : y.val ⊩[M] B) :
      y ⊩[M.submodel s] A ↔ y.val ⊩[M] A :=
    forces_submodel_iff fun z Ryz ↦ .inr (hy.mono Ryz)
  let x' : (M.submodel s).World := ⟨x, .inl rfl⟩
  have h₁ : ∀ E : Formula α, x' ⊩[M.submodel s] E → x ⊩ B.bracket E := by
    intro E hE
    induction E with
    | atom | falsum => exact hE
    | and E₁ E₂ ih₁ ih₂ => exact ⟨ih₁ hE.left, ih₂ hE.right⟩
    | or E₁ E₂ ih₁ ih₂ => exact hE.imp ih₁ ih₂
    | imp E₁ E₂ =>
      intro y Rxy hy
      exact (hs (y := ⟨y, .inr hy⟩) hy).mp <| hE.mono Rxy
  have h₂ : x' ⊩[M.submodel s] B := by
    apply forces_conj₂.mpr
    intro D hD
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hD
    intro y Rxy hy
    rcases y with ⟨y, rfl | hyB⟩
    · exact (hc p.1 (by grind) (h₁ _ hy)).elim
    · have h₃ := forces_conj₂.mp ((hs (y := ⟨y, .inr hyB⟩) hyB).mpr hyB) _ hD
      exact h₃ _ ((M.submodel s).rel_refl _) hy
  have h₃ := Logic.Int.kripke_sound (M.submodel s) h x' x' ((M.submodel s).rel_refl x')
    (forces_submodel_of_isNNIL hN hx)
  exact hc C (by simp) <| h₁ C <| h₃ x' ((M.submodel s).rel_refl x') h₂

end NNILPreserves

lemma SigmaRel.NNILPreserves (h : A ▶ B) : A.NNILPreserves B := by
  induction h with
  | ofProvable h => exact .of_provable h
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | andIntro _ _ ih₁ ih₂ => exact ih₁.and_intro ih₂
  | orElim _ _ ih₁ ih₂ => exact ih₁.or_elim ih₂
  | disjBracket X C => exact .disj_bracket X C
  | atomImp a _ ih => exact ih.atom_imp

variable [DecidableEq α]

/-- The relation `A ▶ B`, `NNIL`-preservativity and the provability of `NNILApprox A 🡒 B` in `𝐈𝐧𝐭`
are equivalent.

- [Vis02]
- [Moj22]
-/
theorem sigmaRel_TFAE (A B : Formula α) :
    [A ▶ B, A.NNILPreserves B, 𝐈𝐧𝐭 ⊢ NNILApprox A 🡒 B].TFAE := by
  tfae_have 1 → 2 := SigmaRel.NNILPreserves
  tfae_have 2 → 3 := fun h ↦ h ⟨_, isNNIL_NNILApprox A⟩ (provable_NNILApprox_imp A)
  tfae_have 3 → 1 := fun h ↦ (sigmaRel_NNILApprox A).trans (.ofProvable h)
  tfae_finish

omit [DecidableEq α] in
theorem sigmaRel_iff_NNILPreserves : A ▶ B ↔ A.NNILPreserves B := by
  classical
  exact (sigmaRel_TFAE A B).out 1 2

theorem sigmaRel_iff_provable_NNILApprox_imp : A ▶ B ↔ 𝐈𝐧𝐭 ⊢ NNILApprox A 🡒 B :=
  (sigmaRel_TFAE A B).out 1 3

/-- An `NNIL` formula implies `A` iff it implies `NNILApprox A`.

- [AM18]
-/
theorem IsNNIL.provable_imp_NNILApprox_iff (hN : N.IsNNIL) :
    𝐈𝐧𝐭 ⊢ N 🡒 NNILApprox A ↔ 𝐈𝐧𝐭 ⊢ N 🡒 A :=
  ⟨fun h ↦ C_trans h (provable_NNILApprox_imp A), (sigmaRel_NNILApprox A).NNILPreserves ⟨N, hN⟩⟩

lemma isGreatestLowerBound_NNILApprox (A : Formula α) :
    IsGreatestLowerBound 𝐈𝐧𝐭 {N | N.IsNNIL} A (NNILApprox A) :=
  ⟨isNNIL_NNILApprox A, provable_NNILApprox_imp A, fun _ hN ↦ hN.provable_imp_NNILApprox_iff.mpr⟩

/-- The NNIL algorithm is monotone.

- [AM18]
-/
theorem provable_NNILApprox_imp_NNILApprox (h : 𝐈𝐧𝐭 ⊢ A 🡒 B) :
    𝐈𝐧𝐭 ⊢ NNILApprox A 🡒 NNILApprox B :=
  (isNNIL_NNILApprox A).provable_imp_NNILApprox_iff.mpr <| C_trans (provable_NNILApprox_imp A) h

/-- The NNIL algorithm respects equivalence in `𝐈𝐧𝐭`.

- [AM18]
-/
theorem provable_NNILApprox_iff_NNILApprox (h : 𝐈𝐧𝐭 ⊢ A 🡘 B) :
    𝐈𝐧𝐭 ⊢ NNILApprox A 🡘 NNILApprox B :=
  K_intro (provable_NNILApprox_imp_NNILApprox (K_left h))
    (provable_NNILApprox_imp_NNILApprox (K_right h))

/-- An `NNIL` formula is equivalent to the result of the NNIL algorithm.

- [AM18]
-/
theorem IsNNIL.provable_iff_NNILApprox (hA : A.IsNNIL) : 𝐈𝐧𝐭 ⊢ A 🡘 NNILApprox A :=
  K_intro (hA.provable_imp_NNILApprox_iff.mpr C_id) (provable_NNILApprox_imp A)

end FFL.Propositional.Formula

end
