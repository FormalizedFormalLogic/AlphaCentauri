module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Projective
public import AlphaCentauri.Propositional.Entailment.Int

/-!
# Projectivity of case distinctions on exclusive parameters

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FiniteContext Formula

namespace Logic

variable {ν π ι : Type*} {T : Logic (ν ⊕ π)} {s : Finset ι} {A₀ D₀ : Formula (ν ⊕ π)}
  {A C D : ι → Formula (ν ⊕ π)}

/-- If `A₀` and the `A i`, which imply `A₀`, have outer projections and the formulas `C i` exclude
each other under `A₀`, then the formula that states `A₀`, and `A i` in the case `C i`, has an outer
projection.

- [Moj22] -/
theorem OuterProjectsTo.exists_and_conj'_imp [Entailment.Int T]
    (hT : ∀ E, T ⊢ E → ∀ θ : VarSubstitution ν π, T ⊢ E.substOuter θ)
    {θ₀ : VarSubstitution ν π} {θ : ι → VarSubstitution ν π} (h₀ : T.OuterProjectsTo θ₀ A₀ D₀)
    (h : ∀ i ∈ s, T.OuterProjectsTo (θ i) (A i) (D i)) (hC : ∀ i ∈ s, (C i).OuterClosed)
    (hA : ∀ i ∈ s, T ⊢ A i 🡒 A₀)
    (hC' : (s : Set ι).Pairwise fun i j ↦ T ⊢ A₀ 🡒 ∼(C i ⋏ C j)) :
    ∃ γ, T.OuterProjectsTo γ (A₀ ⋏ ⩕ i ∈ s, (C i 🡒 A i)) (D₀ ⋏ ⩕ i ∈ s, (C i 🡒 D i)) := by
  classical
  let B := A₀ ⋏ ⩕ i ∈ s, (C i 🡒 A i)
  let σ : VarSubstitution ν π := fun x ↦ (⩖ i ∈ s, C i ⋏ θ i x) ⋎ (B ⋏ atom (.inl x))
  have h₁ {i} (hi : i ∈ s) (x) : T ⊢ B ⋏ C i 🡒 (θ i x 🡘 atom (.inl x)) :=
    C_trans (CK_iff_CC.mpr <| C_trans and₂ <| left_Fconj'_intro (fun i ↦ C i 🡒 A i) hi) <|
      (h i hi).var x
  have h₂ (x) : T ⊢ B 🡒 (σ x 🡘 atom (.inl x)) :=
    CEAFdisj'K fun i hi ↦ C_trans (h₁ hi x) and₁
  have h₃ {i} (hi : i ∈ s) (x) : T ⊢ D₀ ⋏ C i 🡒 (σ x 🡘 θ i x) := by
    apply CKEAFdisj'K hi _ <| C_trans (h₁ hi x) and₂
    intro j hj hij
    have h₄ := hT _ (hC' hi hj hij.symm) θ₀
    simp only [substOuter_imp, substOuter_neg, substOuter_and, (hC i hi).substOuter_eq,
      (hC j hj).substOuter_eq] at h₄
    exact C_trans (K_right h₀.subst) h₄
  have h₄ : T ⊢ (A₀.substOuter θ₀).substOuter σ 🡘 D₀ := by
    simpa [h₀.outerClosed.substOuter_eq] using hT _ h₀.subst σ
  have h₅ {i} (hi : i ∈ s) : T ⊢ ((A i).substOuter θ₀).substOuter σ 🡒 D i := by
    simpa [(h i hi).outerClosed.substOuter_eq] using hT _ (hT _ (h i hi).provable_imp θ₀) σ
  have h₆ {i} (hi : i ∈ s) : T ⊢ D₀ ⋏ C i 🡒 D i 🡒 ((A i).substOuter θ₀).substOuter σ := by
    have h₇ : T ⊢ A i 🡒 (A i).substOuter θ₀ :=
      C_trans (hA i hi) (C_trans (h₀.imp_iff_substOuter (A i)) and₁) ⨀₁ C_id
    have h₈ : T ⊢ D i 🡒 ((A i).substOuter θ₀).substOuter (θ i) :=
      C_trans (K_right (h i hi).subst) <| hT _ h₇ (θ i)
    exact C_swap <| C_trans h₈ <| C_swap <|
      C_trans (imp_substOuter_iff_substOuter (h₃ hi) ((A i).substOuter θ₀)) and₂
  use fun x ↦ (θ₀ x).substOuter σ
  constructor
  · simpa [h₀.outerClosed] using fun i hi ↦ ⟨hC i hi, (h i hi).outerClosed⟩
  · intro x
    exact deduct' <| E_trans (E_symm <| deductInv' <| Logic.imp_iff_substOuter h₂ (θ₀ x)) <|
      deductInv' <| C_trans and₁ <| h₀.var x
  · rw [← substOuter_substOuter, substOuter_and, substOuter_and, substOuter_conj', substOuter_conj']
    apply E_intro
    · apply CKK_of_C_of_C (K_left h₄) <| right_Fconj'_intro _ _ _ _
      intro i hi
      apply C_trans <| left_Fconj'_intro _ hi
      simpa [(hC i hi).substOuter_eq] using CCC_of_C_right <| h₅ hi
    · apply CK_of_C_of_C (C_trans and₁ <| K_right h₄) <| right_Fconj'_intro _ _ _ _
      intro i hi
      simp only [substOuter_imp, (hC i hi).substOuter_eq]
      exact CK_iff_CC.mp <| C_trans (CKK_of_C and₁) (h₆ hi) ⨀₁ (CK_iff_CC.mpr <|
        C_trans and₂ <| left_Fconj'_intro (fun i ↦ C i 🡒 D i) hi)

/-- If `A₀` and the `A i`, which imply `A₀`, are projected relatively in `T` to self-complete `NNIL`
formulas and the parameters `a i` exclude each other under `A₀`, then so is the formula that states
`A₀`, and `A i` in the case `a i`.

- [Moj22] -/
theorem and_conj'_boxdot_imp_mem_relativelyProjective_selfCompleteNNIL (hGL : 𝐢𝐆𝐋𝐂𝐩 ⊆ T)
    (hnec : ∀ E, T ⊢ E → T ⊢ □E) (hinner : ∀ E, T ⊢ E → ∀ θ, T ⊢ E.substInner θ)
    (hT : T.OuterClosedAxiomatizable) {a : ι → π}
    (h₀ : A₀ ∈ T.relativelyProjective selfCompleteNNIL)
    (h : ∀ i ∈ s, A i ∈ T.relativelyProjective selfCompleteNNIL) (hA : ∀ i ∈ s, T ⊢ A i 🡒 A₀)
    (ha : (s : Set ι).Pairwise fun i j ↦ T ⊢ A₀ 🡒 ∼(atom (.inr (a i)) ⋏ atom (.inr (a j)))) :
    A₀ ⋏ (⩕ i ∈ s, ⊡(atom (.inr (a i)) 🡒 A i)) ∈ T.relativelyProjective selfCompleteNNIL := by
  classical
  have := hT.int
  have hK4 : 𝐢𝐊𝟒𝐂𝐩 ⊆ T := fun _ hE ↦ hGL <| iGLCp.of_iK4Cp hE
  obtain ⟨θ₀, D₀, hD₀, h₀⟩ := h₀
  choose! θ D hD h using h
  have hs {E} (hE : T ⊢ E) (θ) : T ⊢ E.substOuter θ := hT.substOuter hE θ
  let p (i : ι) : Formula (ν ⊕ π) := atom (.inr (a i))
  obtain ⟨γ, hγ⟩ := (h₀.outerProjectsTo hK4 hnec fun _ hE ↦ hs hE _).exists_and_conj'_imp
    (fun _ ↦ hs) (fun i hi ↦ (h i hi).outerProjectsTo hK4 hnec fun _ hE ↦ hs hE _)
    (C := p) (by simp [p]) hA ha
  let F (i : ι) : Formula (ν ⊕ π) := ⊡(p i 🡒 D i) ⋏ □(p i 🡒 A i)
  have hF : ⋀(D₀ :: s.toList.map F) ∈ outerClosedSelfCompleteNNIL := by
    apply conj₂_mem_outerClosedSelfCompleteNNIL <| by simp
    suffices ∀ i ∈ s, F i ∈ outerClosedSelfCompleteNNIL by
      simpa [hD₀.1, hD₀.2, h₀.outerClosed] using this
    intro i hi
    exact and_mem_outerClosedSelfCompleteNNIL
      (boxdot_imp_mem_outerClosedSelfCompleteNNIL (by simp [p]) (by simp [p])
        ⟨hD i hi, (h i hi).outerClosed⟩) (by simp)
  have h₁ {i} (hi : i ∈ s) : T ⊢ □(p i 🡒 A i) 🡒 □(p i 🡒 D i) :=
    hGL normalOf.axiomK ⨀ (hnec _ <| CCC_of_C_right <| (h i hi).provable_imp hK4 hnec)
  have h₂ : T ⊢ A₀ ⋏ (⩕ i ∈ s, ⊡(p i 🡒 A i)) 🡘
      (A₀ ⋏ ⩕ i ∈ s, (p i 🡒 A i)) ⋏ ⩕ i ∈ s, □(p i 🡒 A i) := by
    have h₃ := EFconj'KKFconj'Fconj' (𝓢 := T) (s := s) (φ := fun i ↦ p i 🡒 A i)
      (ψ := fun i ↦ □(p i 🡒 A i))
    int_prover [h₃]
  have h₃ : T ⊢ (D₀ ⋏ ⩕ i ∈ s, (p i 🡒 D i)) ⋏ (⩕ i ∈ s, □(p i 🡒 A i)) 🡘
      ⋀(D₀ :: s.toList.map F) := by
    have h₄ := EFconj'KKFconj'Fconj' (𝓢 := T) (s := s) (φ := fun i ↦ p i 🡒 D i)
      (ψ := fun i ↦ □(p i 🡒 A i))
    have h₅ : T ⊢ (⩕ i ∈ s, (p i 🡒 D i) ⋏ □(p i 🡒 A i)) 🡘 ⩕ i ∈ s, F i :=
      E_intro (CFconj'Fconj'_of_C fun i hi ↦ CK_of_C_of_C (CKK_of_C' <| h₁ hi) and₂)
        (CFconj'Fconj'_of_C fun i hi ↦ CKK_of_C and₁)
    have h₆ := EConj₂AppendKConj₂Conj₂ (𝓢 := T) (Γ := [D₀]) (Δ := s.toList.map F)
    exact E_trans (E_trans (by int_prover [h₄]) <| EKK_of_E_of_E E_id h₅) <| E_symm h₆
  have h₄ := (hγ.and_outerClosed (E := ⩕ i ∈ s, □(p i 🡒 A i)) <| by simp).of_iff
    (fun _ hE ↦ hs hE _) h₂ h₃ hF.2
  have h₅ : T ⊢ A₀ ⋏ (⩕ i ∈ s, ⊡(p i 🡒 A i)) 🡒 □(A₀ ⋏ (⩕ i ∈ s, ⊡(p i 🡒 A i))) := by
    apply C_trans (CKK_of_C_of_C h₀.imp_box _) <| hGL normalOf.box_and
    apply C_trans (right_Fconj'_intro _ _ _ _) <| hGL normalOf.box_conj'
    intro i hi
    exact C_trans (left_Fconj'_intro _ hi) <| hGL <| normalOf.boxdot_imp_box_boxdot iGLCp.axiom4
  obtain ⟨δ, -, -, hδ⟩ := h₄.exists_innerProjectsTo_and_relativelyProjectsTo hnec hinner hT h₅ hGL
  exact ⟨δ, _, hF.1, hδ⟩

/-- - [Moj22] -/
theorem iGLCp.and_conj'_boxdot_imp_mem_relativelyProjective_selfCompleteNNIL {a : ι → π}
    (h₀ : A₀ ∈ 𝐢𝐆𝐋𝐂𝐩.relativelyProjective selfCompleteNNIL)
    (h : ∀ i ∈ s, A i ∈ 𝐢𝐆𝐋𝐂𝐩.relativelyProjective selfCompleteNNIL)
    (hA : ∀ i ∈ s, 𝐢𝐆𝐋𝐂𝐩 ⊢ A i 🡒 A₀) (ha : (s : Set ι).Pairwise fun i j ↦
      𝐢𝐆𝐋𝐂𝐩 ⊢ A₀ 🡒 ∼(atom (.inr (a i)) ⋏ atom (.inr (a j)))) :
    A₀ ⋏ (⩕ i ∈ s, ⊡(atom (.inr (a i)) 🡒 A i)) ∈ 𝐢𝐆𝐋𝐂𝐩.relativelyProjective selfCompleteNNIL :=
  Logic.and_conj'_boxdot_imp_mem_relativelyProjective_selfCompleteNNIL subset_rfl
    (fun _ ↦ normalOf.nec) (fun _ ↦ substInner) outerClosedAxiomatizable h₀ h hA ha

end Logic

end FFL.IntuitionisticProvabilityLogic

end
