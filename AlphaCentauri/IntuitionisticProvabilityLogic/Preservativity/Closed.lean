module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.GreatestLowerBound

/-!
# Preservativity by projective formulas and closed substitutions

Preservativity relative to the formulas that are projected relatively to self-complete `NNIL`
formulas, in terms of the derivations of the calculus for preservativity between formulas without
variables.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

universe w

/-! ### Worlds defined by parameters -/

namespace Kripke.Model

variable {κ α : Type*} {K : Model κ α} {f : K.World → α} {x y : K.World} {a : α} {A : Formula α}

/-- The variant of `K` in which the atoms `f x` hold only at the worlds reached from `x`. -/
private def mark (K : Model κ α) (f : K.World → α) : Model κ α where
  IRel' := K.IRel'
  MRel' := K.MRel'
  Val' y a := (∃ x, f x = a ∧ x ◀ y) ∨ (∀ x, f x ≠ a) ∧ K y a
  iRel_refl := K.iRel_refl
  iRel_trans := K.iRel_trans
  val_persistent := by
    rintro y z a Ryz (⟨x, hx, w, hxw, Rwy⟩ | ⟨ha, hy⟩)
    · exact .inl ⟨x, hx, w, hxw, K.iRel_trans Rwy Ryz⟩
    · exact .inr ⟨ha, K.val_persistent Ryz hy⟩
  mRel_of_iRel_mRel := K.mRel_of_iRel_mRel

private instance [K.IsGood] : (K.mark f).IsGood where
  trans := IsTrans.trans (r := K.MRel)
  irrefl := Std.Irrefl.irrefl (r := K.MRel)
  finite := IsFiniteGL.finite (M := K)
  antisymm := Std.Antisymm.antisymm (r := K.IRel)
  exists_isRoot := IsGood.exists_isRoot (K := K)
  iRel_total := IsGood.iRel_total (K := K)
  reaches_total_of_mRel := IsGood.reaches_total_of_mRel (K := K)
  eq_of_mRel_of_iRel := IsGood.eq_of_mRel_of_iRel (K := K)

private lemma AscendingOn.mark [IsTrans _ K.MRel] {P : Set α} (hK : K.AscendingOn P) :
    (K.mark f).AscendingOn P := by
  rintro a ha y z Ryz (⟨x, hx, Rxy⟩ | ⟨h, hy⟩)
  · exact .inl ⟨x, hx, reaches_of_mRel <| mRel_of_reaches_mRel Rxy Ryz⟩
  · exact .inr ⟨h, hK ha Ryz hy⟩

private lemma forces_mark [DecidableEq α] (hf : ∀ x, f x ∉ A.atoms) :
    x ⊩[K.mark f] A ↔ x ⊩ A := by
  induction A generalizing x with
  | atom a =>
    have h : ∀ y, f y ≠ a := by simpa using hf
    exact ⟨fun h₁ ↦ h₁.elim (fun ⟨y, hy, _⟩ ↦ (h y hy).elim) And.right, fun h₁ ↦ .inr ⟨h, h₁⟩⟩
  | falsum => rfl
  | and A B ihA ihB => exact and_congr (ihA (by grind)) (ihB (by grind))
  | or A B ihA ihB => exact or_congr (ihA (by grind)) (ihB (by grind))
  | imp A B ihA ihB =>
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦
      imp_congr (ihA (by grind)) (ihB (by grind))
  | box A ih => exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ ih hf

/-- If parameters mark the worlds of a good model, every valuation of the variables is given by
formulas without variables. -/
private lemma exists_closed_forall_forces_substVar {ν π : Type*} {K : Model κ (ν ⊕ π)} [K.IsGood]
    {f : K.World → π} (hf : f.Injective) :
    ∃ θ : VarSubstitution ν π, (∀ a, (θ a).Closed) ∧ ∀ (A : Formula (ν ⊕ π)) (x : K.World),
      x ⊩[K.mark (.inr ∘ f)] A.substVar θ ↔ x ⊩[K.mark (.inr ∘ f)] A := by
  classical
  have := Fintype.ofFinite K.World
  set K' := K.mark (.inr ∘ f)
  have h₁ {x y : K.World} : y ⊩[K'] atom (.inr (f x)) ↔ x ◀ y := by
    constructor
    · rintro (⟨z, hz, Rzy⟩ | ⟨h, -⟩)
      · rwa [← hf <| Sum.inr_injective hz]
      · exact (h x rfl).elim
    · exact fun h ↦ .inl ⟨x, rfl, h⟩
  let D (x : K.World) : Formula (ν ⊕ π) := atom (.inr (f x)) ⋏
    ⋀((Finset.univ.filter fun z ↦ x ⊏ z).toList.map fun z ↦ ∼atom (.inr (f z)))
  have h₂ {x y : K.World} : y ⊩[K'] D x ↔ x ≼ y := by
    rw [IsGood.iRel_iff, forces_and, h₁, forces_conj₂]
    apply and_congr_right
    intro Rxy
    simp only [List.forall_mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h z hz Rxz Rzy
      by_contra hzx
      exact h z (IsGood.mRel_iff.mpr ⟨Rxz, Ne.symm hzx, hz⟩) y (K.iRel_refl y) <| h₁.mpr Rzy
    · intro h z Rxz w Ryw hw
      have Rxw := K.iRel_trans (IsGood.iRel_iff.mpr ⟨Rxy, h⟩) Ryw
      obtain rfl := (IsGood.iRel_iff.mp Rxw).2 z ⟨x, Rxz⟩ (reaches_of_mRel Rxz) <| h₁.mp hw
      exact Std.Irrefl.irrefl (r := K.MRel) _ Rxz
  let θ : VarSubstitution ν π := fun a ↦
    ⋁((Finset.univ.filter fun x ↦ K x (.inl a)).toList.map D)
  use θ
  constructor
  · simp [θ, D]
  · have h₃ (a : ν) (y : K.World) : y ⊩[K'] θ a ↔ y ⊩[K'] atom (.inl a) := by
      have h₄ : y ⊩[K'] atom (.inl a) ↔ K y (.inl a) := by
        constructor
        · rintro (⟨_, ⟨⟩, _⟩ | ⟨-, h⟩)
          exact h
        · exact fun h ↦ .inr ⟨by simp, h⟩
      rw [h₄, forces_disj₂]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
        exists_exists_and_eq_and, h₂]
      exact ⟨fun ⟨x, hx, Rxy⟩ ↦ K.val_persistent Rxy hx, fun h ↦ ⟨y, h, K.iRel_refl y⟩⟩
    have : IsTrans _ K'.MRel := inferInstanceAs (IsTrans _ K.MRel)
    have h₄ (a : ν ⊕ π) (y : K.World) : y ⊩[K'] θ.toSubstitution a 🡘 atom a := by
      apply forces_iff.mpr
      intro z _
      rcases a with a | a
      · exact h₃ a z
      · rfl
    intro A x
    nth_rw 2 [← subst_id (A := A)]
    exact forces_subst_congr (fun a ↦ .inr <| h₄ a x) fun a y _ ↦ h₄ a y

end Kripke.Model

namespace Logic

/-! ### Closed substitutions -/

section

variable {ν π : Type*} {A B : Formula (ν ⊕ π)}

section

variable {T : Logic (ν ⊕ π)}

section

variable [Entailment.Minimal T] {θ : VarSubstitution ν π} {X : Finset ν}

private lemma imp_substVar_and_boxdot (hnec : ∀ C, T ⊢ C → T ⊢ □C) (hA : A.Closed)
    (hθ : ∀ x ∈ X, (θ x).Closed) :
    T ⊢ A 🡒 (A ⋏ ⊡(⩕ x ∈ X, (θ x 🡘 atom (.inl x)))).substVar θ := by
  set C := ⩕ x ∈ X, (θ x 🡘 atom (.inl x))
  have h₁ : T ⊢ C.substVar θ := by
    have h₂ : C.substVar θ =
        ⋀((X.toList.map fun x ↦ θ x 🡘 atom (.inl x)).map (Formula.substVar θ)) := subst_conj₂ _
    rw [h₂]
    apply Conj₂_intro
    simp only [List.forall_mem_map, Finset.mem_toList]
    intro x hx
    have h₃ : (θ x 🡘 atom (.inl x)).substVar θ = θ x 🡘 θ x := by simp [(hθ x hx).substVar_eq]
    exact h₃ ▸ E_id
  have h₂ : (A ⋏ ⊡C).substVar θ = A ⋏ ⊡(C.substVar θ) := by simp [hA.substVar_eq]
  exact h₂ ▸ CK_of_C_of_C C_id (C_of_conseq <| K_intro h₁ <| hnec _ h₁)

private lemma relativelyProjectsTo_and_boxdot (hT : 𝐢𝐊𝟒𝐂𝐩 ⊆ T) (hnec : ∀ C, T ⊢ C → T ⊢ □C)
    (hsubst : ∀ C, T ⊢ C → T ⊢ C.substVar θ) (hA : A.Closed) (hA' : 𝐢𝐊𝟒𝐂𝐩 ⊢ A 🡒 □A)
    (hθ : ∀ x ∈ X, (θ x).Closed) (hθ' : ∀ x ∉ X, θ x = atom (.inl x)) :
    T.RelativelyProjectsTo θ (A ⋏ ⊡(⩕ x ∈ X, (θ x 🡘 atom (.inl x))))
      (A ⋏ □(⩕ x ∈ X, (θ x 🡘 atom (.inl x)))) := by
  have h₁ := imp_substVar_and_boxdot hnec hA hθ
  set C := ⩕ x ∈ X, (θ x 🡘 atom (.inl x))
  have h₂ : T ⊢ A ⋏ □C 🡒 □(A ⋏ ⊡C) := by
    have h₃ : 𝐢𝐊𝟒𝐂𝐩 ⊢ □C 🡒 □(⊡C) := C_trans (CK_of_C_of_C C_id iK4Cp.axiom4) normalOf.box_and
    exact hT <| C_trans (CKK_of_C_of_C hA' h₃) normalOf.box_and
  have h₃ : T ⊢ A ⋏ ⊡C 🡒 A ⋏ □C := CKK_of_C_of_C C_id and₂
  constructor
  · exact ⟨hA.outerClosed, trivial⟩
  · exact C_trans h₃ h₂
  · exact h₂
  · intro x
    by_cases hx : x ∈ X
    · exact C_trans and₂ <| C_trans and₁ <| left_Fconj'_intro (fun x ↦ θ x 🡘 atom (.inl x)) hx
    · simpa [hθ' x hx] using C_of_conseq E_id
  · apply E_intro (hsubst _ h₃) <| C_trans _ h₁
    simp [hA.substVar_eq]

end

/-- If `A` preserves `B` relative to the formulas that are projected relatively to self-complete
`NNIL` formulas, the calculus derives `B.substVar θ` from `A.substVar θ` for every substitution `θ`
whose values on the variables of `A` and `B` contain no variable. -/
theorem GoodCompleteCp.preservativityDerivable_substVar_of_preserves [DecidableEq ν]
    [DecidableEq π] {𝓜 : ModelClass.{w} (ν ⊕ π)} (hT : T.GoodCompleteCp 𝓜)
    {θ : VarSubstitution ν π} (hθ : ∀ x, .inl x ∈ A.atoms ∪ B.atoms → (θ x).Closed)
    (h : Preserves T (T.relativelyProjective selfCompleteNNIL) A B) :
    T.PreservativityDerivable parametersOrBoxes (visserAxioms parametersOrBoxes ∪ leAxioms)
      (A.substVar θ) (B.substVar θ) := by
  have := hT.isCharacterizedBy.int
  have hT' := hT.extensiblyComplete.iK4Cp_subset
  have hnec := fun C ↦ hT.isCharacterizedBy.nec (A := C)
  let X := (A.atoms ∪ B.atoms).toLeft
  let θ' : VarSubstitution ν π := fun x ↦ if x ∈ X then θ x else atom (.inl x)
  have hθ' : ∀ x ∈ X, (θ' x).Closed := by
    intro x hx
    simpa [θ', hx] using hθ x <| Finset.mem_toLeft.mp hx
  have hX {C : Formula (ν ⊕ π)} (hC : C.atoms ⊆ A.atoms ∪ B.atoms) :
      C.substVar θ' = C.substVar θ := by
    apply subst_congr
    rintro (x | p) hx
    · simp [θ', X, Finset.mem_union.mp (hC hx)]
    · rfl
  have hA : (A.substVar θ).Closed := by grind
  have hS := hT.isGreatestLowerBound_outerClosedSelfCompleteNNILApprox (A.substVar θ)
  have hS' : (A.substVar θ).outerClosedSelfCompleteNNILApprox.Closed := by
    rw [closed_iff_forall_notMem_atoms] at hA ⊢
    exact fun x hx ↦ hA x <| atoms_outerClosedSelfCompleteNNILApprox_subset hx
  apply (hT.preservativityDerivable_outerClosedSelfCompleteNNILApprox hA.outerClosed).cut <| .imp _
  set S := (A.substVar θ).outerClosedSelfCompleteNNILApprox
  have h₁ : T ⊢ S 🡒 (S ⋏ ⊡(⩕ x ∈ X, (θ' x 🡘 atom (.inl x)))).substVar θ' :=
    imp_substVar_and_boxdot hnec hS' hθ'
  have h₂ := relativelyProjectsTo_and_boxdot hT' hnec (fun _ h ↦ hT.substVar h θ') hS'
    (selfComplete_subset_selfProvable subset_rfl hS.mem.1.1) hθ' (by grind)
  have h₃ : T ⊢ S ⋏ ⊡(⩕ x ∈ X, (θ' x 🡘 atom (.inl x))) 🡒 B := by
    apply h _ ⟨θ', _, and_mem_selfCompleteNNIL hS.mem.1 (by simp), h₂⟩
    apply h₂.provable_imp_of_substVar hT' hnec
    rw [hX Finset.subset_union_left]
    apply C_trans _ hS.provable_imp
    simp [hS'.substVar_eq]
  exact C_trans h₁ <| hX Finset.subset_union_right ▸ hT.substVar h₃ θ'

end

/-- If there are infinitely many parameters, a formula is provable in `𝐢𝐆𝐋𝐂𝐩` iff it is under every
substitution whose values contain no variable. -/
theorem iGLCp.provable_iff_forall_closed_provable_substVar [Infinite π] : 𝐢𝐆𝐋𝐂𝐩 ⊢ A ↔
    ∀ θ : VarSubstitution ν π, (∀ x, (θ x).Closed) → 𝐢𝐆𝐋𝐂𝐩 ⊢ A.substVar θ := by
  classical
  use fun h θ _ ↦ substVar h θ
  intro h
  apply (isCharacterizedBy_good _).mpr
  rintro κ K ⟨_, hK⟩ x
  obtain ⟨e, he⟩ := exists_injective_nat K.World
  have := A.atoms.toRight.finite_toSet.infinite_compl.to_subtype
  let g := Infinite.natEmbedding ↑(A.atoms.toRight : Set π)ᶜ
  let f (y : K.World) : π := g (e y)
  have hf : f.Injective := Subtype.val_injective.comp <| g.injective.comp he
  have hf' (y : K.World) : .inr (f y) ∉ A.atoms :=
    fun h ↦ (g (e y)).prop <| by simpa using h
  obtain ⟨θ, hθ, h₁⟩ := exists_closed_forall_forces_substVar hf
  apply (forces_mark hf').mp <| (h₁ A x).mp _
  exact (isCharacterizedBy_good _).mp (h θ hθ) (K.mark (.inr ∘ f)) ⟨inferInstance, hK.mark⟩ x

/-- If there are infinitely many parameters, `A` preserves `B` relative to the formulas that are
projected relatively in `𝐢𝐆𝐋𝐂𝐩` to self-complete `NNIL` formulas iff the calculus derives
`B.substVar θ` from `A.substVar θ` for every substitution `θ` whose values contain no variable. -/
theorem iGLCp.preserves_relativelyProjective_iff_forall_closed [Infinite π] :
    Preserves 𝐢𝐆𝐋𝐂𝐩 (𝐢𝐆𝐋𝐂𝐩.relativelyProjective selfCompleteNNIL) A B ↔
      ∀ θ : VarSubstitution ν π, (∀ x, (θ x).Closed) →
        𝐢𝐆𝐋𝐂𝐩.PreservativityDerivable parametersOrBoxes
          (visserAxioms parametersOrBoxes ∪ leAxioms) (A.substVar θ) (B.substVar θ) := by
  classical
  have hT := iGLCp.goodCompleteCp (ν := ν) (π := π)
  constructor
  · exact fun h θ hθ ↦ hT.preservativityDerivable_substVar_of_preserves (fun x _ ↦ hθ x) h
  rintro h E ⟨γ, D, hD, hE⟩ hEA
  apply provable_iff_forall_closed_provable_substVar.mpr
  intro β hβ
  have hE' := hE.imp_iff_substVar hT.extensiblyComplete.iK4Cp_subset fun _ ↦ normalOf.nec
  let θ : VarSubstitution ν π := fun x ↦ (γ x).substVar β
  have hθ (x : ν) : (θ x).Closed := closed_substVar_iff.mpr fun y _ ↦ hβ y
  have hθ' (C : Formula (ν ⊕ π)) :
      (D 🡒 C.substVar θ).substVar θ = (D.substVar γ 🡒 C.substVar γ).substVar β := by
    have h₁ : (C.substVar θ).Closed := closed_substVar_iff.mpr fun x _ ↦ hθ x
    exact (congrArg (D.substVar θ 🡒 ·) h₁.substVar_eq).trans (substVar_substVar (A := D 🡒 C)).symm
  have h₁ : 𝐢𝐆𝐋𝐂𝐩 ⊢ D.substVar γ 🡒 A.substVar γ := C_trans (K_right hE.subst) <| substVar hEA γ
  have h₂ : 𝐢𝐆𝐋𝐂𝐩 ⊢ (D.substVar γ 🡒 B.substVar γ).substVar β :=
    hθ' B ▸ hT.admissible_of_preservativityDerivable (h θ hθ) θ D hD hE.outerClosed
      (hθ' A ▸ substVar h₁ β)
  have h₃ : 𝐢𝐆𝐋𝐂𝐩 ⊢ E 🡒 D.substVar γ :=
    C_trans (C_trans (hE' E) and₁ ⨀₁ C_id) <| K_left hE.subst
  exact C_trans (substVar (hE' B) β) and₂ ⨀₁ C_trans (substVar h₃ β) h₂

end

end Logic

end FFL.IntuitionisticProvabilityLogic

end
