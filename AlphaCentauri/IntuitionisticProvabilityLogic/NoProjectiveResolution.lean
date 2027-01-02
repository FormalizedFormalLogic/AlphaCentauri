module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.Calculus
public import AlphaCentauri.IntuitionisticProvabilityLogic.Projective
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCp.Good
public import AlphaCentauri.Propositional.NoProjectiveResolution

/-!
# Modal formulas without projective resolutions

For variables `p`, `q`, `r` and a parameter `a`, the formulas `#a 🡒 #p ⋎ #q` and `□#r 🡒 #p ⋎ #q`
have neither a projective resolution in `𝐢𝐆𝐋𝐂𝐩` relative to the self-complete `NNIL` formulas nor a
greatest lower bound among the disjunctions of formulas that are projective relative to these, and
the former has no outer projective resolution in `Logic.IPC` relative to the `NNIL` formulas.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

variable {ν π : Type*} {p q r : ν} {a : π} {Γ : Set (Formula (ν ⊕ π))} {B : Formula (ν ⊕ π)}

/-! ### Outer projectivity in intuitionistic propositional logic -/

/-- No disjunction of formulas that are outer projective in `Logic.IPC` both implies
`#a 🡒 #p ⋎ #q` and is admissible from it for outer substitutions relative to the `NNIL` formulas. -/
theorem Logic.IPC.not_outerAdmissible_of_mem_disjClosure_outerProjective (hpq : p ≠ q)
    (hB : B ∈ disjClosure (Logic.IPC.outerProjective Γ))
    (h : Logic.IPC ⊢ B 🡒 atom (.inr a) 🡒 atom (.inl p) ⋎ atom (.inl q)) :
    ¬Logic.IPC.OuterAdmissible {C | C.IsNNIL}
      (atom (.inr a) 🡒 atom (.inl p) ⋎ atom (.inl q)) B := by
  intro hAB
  have h₁ : B.outer ∈
      disjClosure {D | D.ProjectiveIn {E : Propositional.Formula _ | ofOuter E.ofParam ∈ Γ}} := by
    clear h hAB
    induction hB with
    | of_mem hB => exact .of_mem <| IPC.mem_outerProjective_iff.mp hB
    | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  apply Propositional.Formula.not_admissibleIn_of_mem_disjClosure_projectiveIn hpq h₁ h
  apply (IPC.outerAdmissible_iff.mp hAB).mono
  intro C hC
  have h₂ : (C.ofParam : Propositional.Formula (ν ⊕ (π ⊕ Formula (ν ⊕ π)))).IsNNIL :=
    hC.subst fun _ ↦ Propositional.Formula.impFree_atom
  simpa [IsNNIL] using h₂

/-! ### The models -/

namespace Logic.iGLCp

open Kripke Kripke.Model Kripke.Model.World

/-- Worlds with `0 ≼ 1`, `0 ≼ 2`, which all see `3`. The variable `p` holds at `1`, `q` at `2`, all
variables at `3`, and the parameters in `V i` at `i`. -/
private abbrev forkModel (p q : ν) (V : Fin 4 → Set π) (hV : ∀ i, V 0 ⊆ V i) :
    Model (Fin 4) (ν ⊕ π) where
  IRel' i j := i = j ∨ i = 0 ∧ j ≠ 3
  MRel' i j := i ≠ 3 ∧ j = 3
  Val' i := Sum.elim (fun x ↦ i = 1 ∧ x = p ∨ i = 2 ∧ x = q ∨ i = 3) (· ∈ V i)
  iRel_refl _ := .inl rfl
  iRel_trans _ _ := by omega
  val_persistent := by
    rintro i j (x | x) (rfl | ⟨rfl, -⟩) h
    · exact h
    · simp at h
    · exact h
    · exact hV j h
  mRel_of_iRel_mRel _ _ := by omega

section

variable {V : Fin 4 → Set π} {hV : ∀ i, V 0 ⊆ V i}

private lemma isFiniteGL_forkModel : (forkModel p q V hV).IsFiniteGL where
  trans _ _ _ h h' := ⟨h.1, h'.2⟩
  irrefl _ h := h.1 h.2

private lemma ascendingOn_forkModel (h : ∀ i, V i ⊆ V 3) :
    (forkModel p q V hV).AscendingOn (Set.range Sum.inr) := by
  rintro _ ⟨d, rfl⟩ i _ ⟨-, rfl⟩ hd
  exact h i hd

end

/-- The model `forkModel` with the same parameters at all worlds. -/
private abbrev constModel (p q : ν) (V : Set π) : Model (Fin 4) (ν ⊕ π) :=
  forkModel p q (fun _ ↦ V) fun _ ↦ subset_rfl

private lemma forces_constModel_iff_of_outerClosed {V : Set π} {E : Formula (ν ⊕ π)}
    (hE : E.OuterClosed) {i : Fin 4} (hi : i ≠ 3) :
    i ⊩[constModel p q V] E ↔ (0 : Fin 4) ⊩[constModel p q V] E := by
  induction E generalizing i with
  | atom d =>
    cases d with
    | inl => exact hE.elim
    | inr => rfl
  | falsum => rfl
  | and E F ihE ihF => exact and_congr (ihE hE.1 hi) (ihF hE.2 hi)
  | or E F ihE ihF => exact or_congr (ihE hE.1 hi) (ihF hE.2 hi)
  | imp E F ihE ihF =>
    have h {i : Fin 4} (hi : i ≠ 3) : i ⊩[constModel p q V] E 🡒 F ↔
        ((0 : Fin 4) ⊩[constModel p q V] E → (0 : Fin 4) ⊩[constModel p q V] F) := by
      constructor
      · intro h hE'
        exact (ihF hE.2 hi).mp <| h i (.inl rfl) <| (ihE hE.1 hi).mpr hE'
      · intro h j Rij hE'
        have hj : j ≠ 3 := by
          rintro rfl
          grind
        exact (ihF hE.2 hj).mpr <| h <| (ihE hE.1 hj).mp hE'
    rw [h hi, h (by decide)]
  | box E =>
    constructor
    · rintro h _ ⟨-, rfl⟩
      exact h 3 ⟨hi, rfl⟩
    · rintro h _ ⟨-, rfl⟩
      exact h 3 ⟨by decide, rfl⟩

variable {G H H' D E : Formula (ν ⊕ π)} {V : Set π} {θ : VarSubstitution ν π}

/-- A formula below `G 🡒 #p ⋎ #q` that is projective fails at `1` or `2` if `G` holds at `0`. -/
private lemma not_forces_of_relativelyProjectsTo (hpq : p ≠ q)
    (hG : G.OuterClosed) (hG' : (0 : Fin 4) ⊩[constModel p q V] G)
    (hD : 𝐢𝐆𝐋𝐂𝐩.RelativelyProjectsTo θ D E)
    (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ D 🡒 G 🡒 atom (.inl p) ⋎ atom (.inl q)) :
    ¬((1 : Fin 4) ⊩[constModel p q V] D ∧ (2 : Fin 4) ⊩[constModel p q V] D) := by
  rintro ⟨hD₁, hD₂⟩
  let N := constModel p q V
  have : N.IsFiniteGL := isFiniteGL_forkModel
  have hN {A} (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ A) (i : Fin 4) : i ⊩[N] A :=
    iGLCp.sound N (ascendingOn_forkModel fun _ ↦ subset_rfl) h i
  have hrefl (i : Fin 4) : N.IRel' i i := .inl rfl
  have h₁ : (0 : Fin 4) ⊩[N] □D := by
    rintro _ ⟨-, rfl⟩
    exact hN hD.imp_box 1 1 (hrefl 1) hD₁ 3 ⟨by simp, rfl⟩
  have hT : (𝐢𝐊𝟒𝐂𝐩 : Logic (ν ⊕ π)) ⊆ 𝐢𝐆𝐋𝐂𝐩 := fun _ ↦ iGLCp.of_iK4Cp
  have h₂ {C : Formula (ν ⊕ π)} (hC : C.OuterClosed) (h : (0 : Fin 4) ⊩[N] C) :
      (0 : Fin 4) ⊩[N] C.substVar θ := by
    have h₃ := hN (hD.box_imp_substVar_iff_substOuter hT (fun _ ↦ normalOf.nec) C) 0 0 (hrefl 0) h₁
    rw [hC.substOuter_eq] at h₃
    exact h₃.2 0 (hrefl 0) h
  have h₃ : (0 : Fin 4) ⊩[N] E := (forces_constModel_iff_of_outerClosed hD.outerClosed
    (by simp)).mp <| hN (hD.provable_imp hT fun _ ↦ normalOf.nec) 1 1 (hrefl 1) hD₁
  have h₄ : (0 : Fin 4) ⊩[N] D.substVar θ :=
    (hN hD.subst 0).2 0 (hrefl 0) <| h₂ hD.outerClosed h₃
  have h₅ (x : ν) {i : Fin 4} (hi : i ≠ 3) (hDi : i ⊩[N] D) (h : (0 : Fin 4) ⊩[N] θ x) :
      N i (.inl x) := (hN (hD.var x) i i (hrefl i) hDi).1 i (hrefl i) <| h.mono (.inr ⟨rfl, hi⟩)
  rcases hN (iGLCp.substVar h θ) 0 0 (hrefl 0) h₄ 0 (hrefl 0) (h₂ hG hG') with h₆ | h₆
  · simpa [N, Val, hpq] using h₅ p (by decide) hD₂ h₆
  · simpa [N, Val, hpq.symm] using h₅ q (by decide) hD₁ h₆

/-! ### A projective formula below the implication -/

/-- A formula below `G 🡒 #p ⋎ #q` under which `p` and `q` are equivalent to `H` and `H'`. -/
private abbrev projectiveBelow (p q : ν) (G H H' : Formula (ν ⊕ π)) : Formula (ν ⊕ π) :=
  ⊡((G 🡒 (H ⋏ □H') ⋎ (H' ⋏ □H)) ⋏ ((atom (.inl p) 🡘 H) ⋏ (atom (.inl q) 🡘 H')))

private lemma projectiveBelow_imp :
    𝐢𝐆𝐋𝐂𝐩 ⊢ projectiveBelow p q G H H' 🡒 G 🡒 atom (.inl p) ⋎ atom (.inl q) := by
  classical
  int_prover

private lemma projectiveBelow_mem [DecidableEq ν] [DecidableEq π] (hpq : p ≠ q)
    (hpb : ∀ J ∈ [G, H, H'], J ∈ parametersOrBoxes ∧ .inl p ∉ J.atoms ∧ .inl q ∉ J.atoms) :
    projectiveBelow p q G H H' ∈ 𝐢𝐆𝐋𝐂𝐩.relativelyProjective outerClosedSelfCompleteNNIL := by
  let θ : VarSubstitution ν π :=
    Function.update (Function.update (fun x ↦ atom (.inl x)) p H) q H'
  have hp : θ p = H := by simp [θ, hpq]
  have hq : θ q = H' := by simp [θ]
  have hθ {J} (hJ : J ∈ [G, H, H']) : J⟦θ.toSubstitution⟧ = J := by
    obtain ⟨-, hp, hq⟩ := hpb J hJ
    apply (subst_congr _).trans subst_id
    rintro (x | d) hx
    · have hxp : x ≠ p := by grind
      have hxq : x ≠ q := by grind
      simp [θ, hxp, hxq]
    · rfl
  have hgt {J} (hJ : J ∈ [G, H, H']) :
      J.gödelTranslation = J ∧ J.ImpModalized ∧ J.IsNNIL ∧ J.OuterClosed := by
    rcases (hpb J hJ).1 with rfl | ⟨d, rfl⟩ | ⟨B, rfl⟩ <;> simp
  let F := projectiveBelow p q G H H'
  let C : Formula (ν ⊕ π) := G 🡒 (H ⋏ □H') ⋎ (H' ⋏ □H)
  have hmono {A B : Formula (ν ⊕ π)} (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ A 🡒 B) : 𝐢𝐆𝐋𝐂𝐩 ⊢ ⊡A 🡒 ⊡B :=
    CKK_of_C_of_C h <| normalOf.box_mono h
  have hC : C.substVar θ = C := by simp [C, hθ]
  have hF : F.substVar θ = ⊡(C ⋏ ((H 🡘 H) ⋏ (H' 🡘 H'))) := by simp [F, C, hp, hq, hθ]
  have hCF : 𝐢𝐆𝐋𝐂𝐩 ⊢ ⊡C 🡒 F.substVar θ :=
    hF ▸ hmono (CK_of_C_of_C C_id <| C_of_conseq <| K_intro E_id E_id)
  have h4 {A : Formula (ν ⊕ π)} : 𝐢𝐆𝐋𝐂𝐩 ⊢ ⊡A 🡒 □⊡A := normalOf.boxdot_imp_box_boxdot axiom4
  use θ, ⊡C ⋏ □F
  have hmem : ⊡C ⋏ □F ∈ outerClosedSelfCompleteNNIL := by
    have h₁ : ⊡C ⋏ □F = (C ⋏ □F).gödelTranslation := by simp [C, hgt]
    rw [h₁]
    apply gödelTranslation_mem_outerClosedSelfCompleteNNIL.mpr
    simp [C, hgt]
  constructor
  · exact hmem
  · constructor
    · exact hmem.2
    · exact h4
    · exact and₂
    · intro x
      apply C_trans and₁
      by_cases hxp : x = p
      · subst hxp
        rw [hp]
        exact C_trans and₂ <| C_trans and₁ <| CK_of_C_of_C and₂ and₁
      by_cases hxq : x = q
      · subst hxq
        rw [hq]
        exact C_trans and₂ <| C_trans and₂ <| CK_of_C_of_C and₂ and₁
      simpa [θ, hxp, hxq] using C_of_conseq E_id
    · have h₁ : (⊡C ⋏ □F).substVar θ = ⊡C ⋏ □(F.substVar θ) := by simp [hC]
      rw [h₁]
      apply E_intro
      · exact CK_of_C_of_C (hF ▸ hmono and₁) (hF ▸ h4)
      · exact C_trans and₁ hCF

/-- If `projectiveBelow p q G H H'` holds at a world `w` such that the formulas in the atoms of `B`
that hold at `w` hold at `1` and `2` in a model `constModel p q V` with `G` at the root, then it
does not imply `B`. -/
private lemma not_preserves_of_forces [DecidableEq ν] [DecidableEq π] {κ : Type*}
    {K : Model κ (ν ⊕ π)} [K.IsGL] (hK : K.AscendingOn (Set.range Sum.inr)) {w : K.World}
    (hpq : p ≠ q)
    (hpb : ∀ J ∈ [G, H, H'], J ∈ parametersOrBoxes ∧ .inl p ∉ J.atoms ∧ .inl q ∉ J.atoms)
    (hw : w ⊩ projectiveBelow p q G H H') (hG : (0 : Fin 4) ⊩[constModel p q V] G)
    (hV : ∀ D : Formula (ν ⊕ π), D.atoms ⊆ B.atoms → w ⊩ D →
      (1 : Fin 4) ⊩[constModel p q V] D ∧ (2 : Fin 4) ⊩[constModel p q V] D)
    (hB : B ∈ disjClosure (𝐢𝐆𝐋𝐂𝐩.relativelyProjective Γ))
    (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ B 🡒 G 🡒 atom (.inl p) ⋎ atom (.inl q)) :
    ¬Preserves 𝐢𝐆𝐋𝐂𝐩 (𝐢𝐆𝐋𝐂𝐩.relativelyProjective outerClosedSelfCompleteNNIL)
      (G 🡒 atom (.inl p) ⋎ atom (.inl q)) B := by
  intro hAB
  have h₁ : w ⊩ B := iGLCp.sound K hK (hAB _ (projectiveBelow_mem hpq hpb) projectiveBelow_imp)
    w w (K.iRel_refl w) hw
  obtain ⟨D, ⟨θ, E, -, hD⟩, ⟨h₂, h₃⟩, h₄⟩ := exists_mem_of_mem_disjClosure 𝐢𝐆𝐋𝐂𝐩
    (P := fun D : Formula (ν ⊕ π) ↦ w ⊩ D ∧ D.atoms ⊆ B.atoms) (by grind) hB ⟨h₁, subset_rfl⟩
  exact not_forces_of_relativelyProjectsTo hpq
    (mem_parametersOrBoxes_iff.mp (hpb G (by simp)).1).2 hG hD (C_trans h₄ h) (hV D h₃ h₂)

/-! ### An implication from a parameter -/

/-- If there are infinitely many parameters, no disjunction `B` of formulas that are projective in
`𝐢𝐆𝐋𝐂𝐩` relative to some set of formulas both implies `#a 🡒 #p ⋎ #q` and is implied by all
formulas below the latter that are projective relative to the self-complete `NNIL` formulas. -/
theorem not_preserves_of_mem_disjClosure_relativelyProjective [Infinite π] (hpq : p ≠ q)
    (hB : B ∈ disjClosure (𝐢𝐆𝐋𝐂𝐩.relativelyProjective Γ))
    (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ B 🡒 atom (.inr a) 🡒 atom (.inl p) ⋎ atom (.inl q)) :
    ¬Preserves 𝐢𝐆𝐋𝐂𝐩 (𝐢𝐆𝐋𝐂𝐩.relativelyProjective outerClosedSelfCompleteNNIL)
      (atom (.inr a) 🡒 atom (.inl p) ⋎ atom (.inl q)) B := by
  classical
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a B.atoms.toRight)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert b (insert a B.atoms.toRight))
  simp only [Finset.mem_insert, Finset.mem_toRight, not_or] at hb hc
  let K := forkModel p q ![∅, {a, b}, {a, c}, {a, b, c}] (by simp)
  have hK : K.AscendingOn (Set.range Sum.inr) := by
    apply ascendingOn_forkModel
    simp only [Fin.forall_fin_succ]
    simp [Set.subset_def]
  have : K.IsFiniteGL := isFiniteGL_forkModel
  have h₁ (D : Formula (ν ⊕ π)) (hD : D.atoms ⊆ B.atoms) (i : Fin 4) (hi : i ≠ 0) :
      i ⊩[K] D ↔ i ⊩[constModel p q {a}] D := by
    apply forces_iff_of_bisimulation (M := K) (M' := constModel p q {a})
      (R := fun i j ↦ i = j ∧ i ≠ (0 : Fin 4)) _ _ _ _ _ ⟨rfl, hi⟩
    · rintro (i : Fin 4) _ ⟨rfl, hi⟩ (x | d) hd
      · rfl
      · have h₂ := hD hd
        have hdb : d ≠ b := by grind
        have hdc : d ≠ c := by grind
        have h₃ : ∀ i : Fin 4, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3 := by decide
        obtain rfl | rfl | rfl := h₃ i hi
        all_goals simp [K, Val, hdb, hdc]
    all_goals
      rintro i _ j ⟨rfl, hi⟩ h
      exact ⟨j, h, rfl, by grind⟩
  apply not_preserves_of_forces (G := atom (.inr a)) (H := atom (.inr b)) (H' := atom (.inr c))
    (V := {a}) (w := (0 : Fin 4)) hK hpq (by simp [parametersOrBoxes]) _
    (Set.mem_singleton a) _ hB h
  · simp [K, forces_and, forces_or, forces_imp, forces_box, forces_iff, Fin.forall_fin_succ, Val,
      IRel, MRel, hpq, hpq.symm, hb.1, hc.1, hc.2.1, Ne.symm hc.1]
  · intro D hD hw
    exact ⟨(h₁ D hD 1 (by simp)).mp <| hw.mono (.inr ⟨rfl, by simp⟩),
      (h₁ D hD 2 (by simp)).mp <| hw.mono (.inr ⟨rfl, by simp⟩)⟩

/-- If there are infinitely many parameters, no disjunction of formulas that are projective in
`𝐢𝐆𝐋𝐂𝐩` relative to some set of formulas both implies `#a 🡒 #p ⋎ #q` and is admissible from it
relative to the self-complete `NNIL` formulas. -/
theorem not_admissible_of_mem_disjClosure_relativelyProjective [Infinite π] (hpq : p ≠ q)
    (hB : B ∈ disjClosure (𝐢𝐆𝐋𝐂𝐩.relativelyProjective Γ))
    (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ B 🡒 atom (.inr a) 🡒 atom (.inl p) ⋎ atom (.inl q)) :
    ¬𝐢𝐆𝐋𝐂𝐩.Admissible outerClosedSelfCompleteNNIL
      (atom (.inr a) 🡒 atom (.inl p) ⋎ atom (.inl q)) B :=
  fun h' ↦ not_preserves_of_mem_disjClosure_relativelyProjective hpq hB h <|
    h'.preserves_relativelyProjective (fun _ ↦ of_iK4Cp) (fun _ ↦ normalOf.nec) fun _ ↦ substVar

/-- If there are infinitely many parameters, then `#a 🡒 #p ⋎ #q` has no greatest lower bound in
`𝐢𝐆𝐋𝐂𝐩` among the disjunctions of formulas that are projective relative to the self-complete `NNIL`
formulas. -/
theorem not_isGreatestLowerBound [Infinite π] (hpq : p ≠ q)
    (hΓ : outerClosedSelfCompleteNNIL ⊆ Γ) (B : Formula (ν ⊕ π)) :
    ¬IsGreatestLowerBound 𝐢𝐆𝐋𝐂𝐩 (disjClosure (𝐢𝐆𝐋𝐂𝐩.relativelyProjective Γ))
      (atom (.inr a) 🡒 atom (.inl p) ⋎ atom (.inl q)) B :=
  fun h ↦ not_preserves_of_mem_disjClosure_relativelyProjective hpq h.mem h.provable_imp <|
    h.preserves.mono <| (relativelyProjective_mono hΓ).trans subset_disjClosure

/-- If there are infinitely many parameters, then `#a 🡒 #p ⋎ #q` has no projective resolution in
`𝐢𝐆𝐋𝐂𝐩` relative to the self-complete `NNIL` formulas. -/
theorem not_isProjectiveResolution [Infinite π] (hpq : p ≠ q)
    (hΓ : outerClosedSelfCompleteNNIL ⊆ Γ)
    (X : Finset (Formula (ν ⊕ π) × VarSubstitution ν π × Formula (ν ⊕ π))) :
    ¬𝐢𝐆𝐋𝐂𝐩.IsProjectiveResolution Γ (atom (.inr a) 🡒 atom (.inl p) ⋎ atom (.inl q)) X :=
  fun h ↦ not_isGreatestLowerBound hpq hΓ _ <| h.isGreatestLowerBound (fun _ ↦ of_iK4Cp)
    (fun _ ↦ normalOf.nec) (fun _ ↦ substVar) <| hΓ <| by simp

/-! ### An implication from a boxed variable -/

/-- Worlds with `0 ≼ 1`, `0 ≼ 2`, where `0` sees `3`, `4` and `5`, `1` sees `3`, and `2` sees `4`.
The variable `p` holds at `1`, `q` at `2`, all variables at `3`, those except `s` at `4`, and those
except `r` and `s` at `5`. -/
private abbrev treeModel (p q r s : ν) : Model (Fin 6) (ν ⊕ π) where
  IRel' i j := i = j ∨ i = 0 ∧ (j = 1 ∨ j = 2)
  MRel' i j := i = 0 ∧ (j = 3 ∨ j = 4 ∨ j = 5) ∨ i = 1 ∧ j = 3 ∨ i = 2 ∧ j = 4
  Val' i := Sum.elim (fun x ↦ i = 1 ∧ x = p ∨ i = 2 ∧ x = q ∨ i = 3 ∨ i = 4 ∧ x ≠ s ∨
    i = 5 ∧ x ≠ s ∧ x ≠ r) fun _ ↦ False
  iRel_refl _ := .inl rfl
  iRel_trans _ _ := by omega
  val_persistent := by
    rintro i j (x | x) (rfl | ⟨rfl, -⟩) h
    · exact h
    · simp at h
    · exact h
    · exact h.elim
  mRel_of_iRel_mRel _ _ := by omega

/-- If there are infinitely many variables, no disjunction `B` of formulas that are projective in
`𝐢𝐆𝐋𝐂𝐩` relative to some set of formulas both implies `□#r 🡒 #p ⋎ #q` and is implied by all
formulas below the latter that are projective relative to the self-complete `NNIL` formulas.
Without parameters this is about `𝐢𝐆𝐋`, by `Logic.iGLCp.eq_iGL`. -/
theorem not_preserves_box_of_mem_disjClosure_relativelyProjective [Infinite ν] (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hB : B ∈ disjClosure (𝐢𝐆𝐋𝐂𝐩.relativelyProjective Γ))
    (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ B 🡒 □(atom (.inl r)) 🡒 atom (.inl p) ⋎ atom (.inl q)) :
    ¬Preserves 𝐢𝐆𝐋𝐂𝐩 (𝐢𝐆𝐋𝐂𝐩.relativelyProjective outerClosedSelfCompleteNNIL)
      (□(atom (.inl r)) 🡒 atom (.inl p) ⋎ atom (.inl q)) B := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (insert p (insert q (insert r B.atoms.toLeft)))
  simp only [Finset.mem_insert, Finset.mem_toLeft, not_or] at hs
  let K : Model (Fin 6) (ν ⊕ π) := treeModel p q r s
  have hK : K.AscendingOn (Set.range Sum.inr) := by
    rintro _ ⟨d, rfl⟩ i j _ hd
    exact hd.elim
  have : K.IsFiniteGL := { trans := by omega, irrefl := by omega }
  have h₁ (D : Formula (ν ⊕ π)) (hD : D.atoms ⊆ B.atoms) {i : Fin 6} {j : Fin 4}
      (hij : i = 1 ∧ j = 1 ∨ i = 2 ∧ j = 2) :
      i ⊩[K] D ↔ j ⊩[constModel p q ∅] D := by
    apply forces_iff_of_bisimulation (M := K) (M' := constModel p q ∅)
      (R := fun (i : Fin 6) (j : Fin 4) ↦
        i = 1 ∧ j = 1 ∨ i = 2 ∧ j = 2 ∨ (i = 3 ∨ i = 4) ∧ j = 3) _ _ _ _ _ (by grind)
    · rintro i j hij (x | d) hx
      · have hxs : x ≠ s := by grind
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> simp [K, Val, hxs]
      · exact iff_of_false id id
    · rintro i j k hij (rfl | ⟨rfl, -⟩)
      · exact ⟨j, .inl rfl, hij⟩
      · simp at hij
    · rintro i j k hij (rfl | ⟨rfl, -⟩)
      · exact ⟨i, .inl rfl, hij⟩
      · simp at hij
    · intro i j k hij hik
      exact ⟨(3 : Fin 4), by grind, by grind⟩
    · rintro i j _ hij ⟨hj, rfl⟩
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨(3 : Fin 6), .inr <| .inl ⟨rfl, rfl⟩, by simp⟩
      · exact ⟨(4 : Fin 6), .inr <| .inr ⟨rfl, rfl⟩, by simp⟩
      · exact (hj rfl).elim
  apply not_preserves_of_forces (G := □(atom (.inl r))) (H := □(atom (.inl s)))
    (H' := □(∼atom (.inl s))) (V := ∅) (w := (0 : Fin 6)) hK hpq _ _ _ _ hB h
  · simp [parametersOrBoxes, hpr, hqr, Ne.symm hs.1, Ne.symm hs.2.1]
  · simp [K, forces_and, forces_or, forces_imp, forces_box, forces_iff, Fin.forall_fin_succ, Val,
      IRel, MRel, forces_neg, hpq, hpq.symm, hpr, hqr, Ne.symm hs.1, Ne.symm hs.2.1,
      Ne.symm hs.2.2.1]
  · rintro _ ⟨-, rfl⟩
    simp [Val]
  · intro D hD hw
    exact ⟨(h₁ D hD (.inl ⟨rfl, rfl⟩)).mp <| hw.mono (.inr ⟨rfl, by simp⟩),
      (h₁ D hD (.inr ⟨rfl, rfl⟩)).mp <| hw.mono (.inr ⟨rfl, by simp⟩)⟩

/-- If there are infinitely many variables, no disjunction of formulas that are projective in
`𝐢𝐆𝐋𝐂𝐩` relative to some set of formulas both implies `□#r 🡒 #p ⋎ #q` and is admissible from it
relative to the self-complete `NNIL` formulas. -/
theorem not_admissible_box_of_mem_disjClosure_relativelyProjective [Infinite ν] (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (hB : B ∈ disjClosure (𝐢𝐆𝐋𝐂𝐩.relativelyProjective Γ))
    (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ B 🡒 □(atom (.inl r)) 🡒 atom (.inl p) ⋎ atom (.inl q)) :
    ¬𝐢𝐆𝐋𝐂𝐩.Admissible outerClosedSelfCompleteNNIL
      (□(atom (.inl r)) 🡒 atom (.inl p) ⋎ atom (.inl q)) B :=
  fun h' ↦ not_preserves_box_of_mem_disjClosure_relativelyProjective hpq hpr hqr hB h <|
    h'.preserves_relativelyProjective (fun _ ↦ of_iK4Cp) (fun _ ↦ normalOf.nec) fun _ ↦ substVar

/-- If there are infinitely many variables, then `□#r 🡒 #p ⋎ #q` has no greatest lower bound in
`𝐢𝐆𝐋𝐂𝐩` among the disjunctions of formulas that are projective relative to the self-complete `NNIL`
formulas. -/
theorem not_isGreatestLowerBound_box [Infinite ν] (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hΓ : outerClosedSelfCompleteNNIL ⊆ Γ) (B : Formula (ν ⊕ π)) :
    ¬IsGreatestLowerBound 𝐢𝐆𝐋𝐂𝐩 (disjClosure (𝐢𝐆𝐋𝐂𝐩.relativelyProjective Γ))
      (□(atom (.inl r)) 🡒 atom (.inl p) ⋎ atom (.inl q)) B :=
  fun h ↦ not_preserves_box_of_mem_disjClosure_relativelyProjective hpq hpr hqr h.mem
    h.provable_imp <| h.preserves.mono <| (relativelyProjective_mono hΓ).trans subset_disjClosure

/-- If there are infinitely many variables, then `□#r 🡒 #p ⋎ #q` has no projective resolution in
`𝐢𝐆𝐋𝐂𝐩` relative to the self-complete `NNIL` formulas. -/
theorem not_isProjectiveResolution_box [Infinite ν] (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hΓ : outerClosedSelfCompleteNNIL ⊆ Γ)
    (X : Finset (Formula (ν ⊕ π) × VarSubstitution ν π × Formula (ν ⊕ π))) :
    ¬𝐢𝐆𝐋𝐂𝐩.IsProjectiveResolution Γ (□(atom (.inl r)) 🡒 atom (.inl p) ⋎ atom (.inl q)) X :=
  fun h ↦ not_isGreatestLowerBound_box hpq hpr hqr hΓ _ <| h.isGreatestLowerBound (fun _ ↦ of_iK4Cp)
    (fun _ ↦ normalOf.nec) (fun _ ↦ substVar) <| hΓ <| by simp

end Logic.iGLCp

end FFL.IntuitionisticProvabilityLogic

end
