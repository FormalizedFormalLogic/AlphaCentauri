module

public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Trace
public import AlphaCentauri.ProvabilityLogic.DRfn.Mixed

/-!
# Provability logics of realizations by sentences in a lattice class and by their negations

If `C` is a lattice class, then the provability logic of `T` relative to `U` for realizations in
`C ⊔ PolarClass C 𝚷` is `𝐆𝐋α X`, `𝐆𝐋β X`, or `L ∩ 𝐆𝐋β X` for one of `𝐃`, `𝐃𝐑±` and `𝐒` as `L`.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic Formula

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] {C : ArithmeticSentence → Prop}
  {α : Type u} {A : Formula α} [𝗜𝚺₁ ⪯ T]

lemma provable_standardInterpret_subst_negOn_iff {e : Set α} [DecidablePred (· ∈ e)]
    {f : α → ArithmeticSentence} :
    𝗜𝚺₁ ⊢ (⟨f⟩ : Realization α ℒₒᵣ) T (A⟦.negOn e⟧) 🡘
      (⟨fun a ↦ if a ∈ e then ∼f a else f a⟩ : Realization α ℒₒᵣ) T A := by
  classical
  rw [standardInterpret, interpret_subst]
  apply interpret_iff_of_atoms
  intro a _
  by_cases ha : a ∈ e <;> simp only [Substitution.negOn, ha, ↓reduceIte, interpret] <;> cl_prover

/-- A formula belongs to the provability logic for realizations by sentences in `C` and by their
negations if and only if it stays in the one for realizations in `C` when any atoms are replaced by
their negations. -/
theorem mem_provabilityLogicRelativeToOn_sup_iff [𝗜𝚺₁ ⪯ U] :
    A ∈ T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) ↔
      ∀ e : Set α, A⟦.negOn e⟧ ∈ T.provabilityLogicRelativeToOn U C := by
  classical
  constructor
  · intro h e f
    have h₁ (a) : (C ⊔ PolarClass C 𝚷) (if a ∈ e then ∼f.val a else f.val a) := by
      have := f.mem a
      split_ifs <;> simp [this]
    exact WeakerThan.pbl (K_right provable_standardInterpret_subst_negOn_iff) ⨀ h ⟨⟨_⟩, h₁⟩
  · intro h f
    let e : Set α := {a | ¬C (f.val a)}
    let g (a : α) : ArithmeticSentence := if a ∈ e then ∼f.val a else f.val a
    have h₁ (a) : C (g a) := by
      have := f.mem a
      by_cases ha : C (f.val a) <;> simp_all [g, e]
    have h₂ : (fun a ↦ if a ∈ e then ∼g a else g a) = f.val := by
      ext a
      by_cases ha : a ∈ e <;> simp [g, ha]
    have h₃ := provable_standardInterpret_subst_negOn_iff (T := T) (A := A) (e := e) (f := g)
    rw [h₂] at h₃
    exact WeakerThan.pbl (K_left h₃) ⨀ h e ⟨⟨g⟩, h₁⟩

variable [𝗜𝚺₁ ⪯ U] {L L' : Logic α} {X : Set ℕ}

lemma provabilityLogicRelativeToOn_sup_eq (h : T.provabilityLogicRelativeToOn U C = L)
    (hL : ∀ A, L' ⊢ A ↔ ∀ e : Set α, L ⊢ A⟦.negOn e⟧) :
    T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) = L' :=
  Set.ext fun A ↦ mem_provabilityLogicRelativeToOn_sup_iff.trans <| h ▸ (hL A).symm

lemma forall_subst_negOn_iff (hL : ∀ {A} {s : Substitution α α}, L ⊢ A → L ⊢ A⟦s⟧) (A) :
    L ⊢ A ↔ ∀ e : Set α, L ⊢ A⟦.negOn e⟧ :=
  ⟨fun h _ ↦ hL h, fun h ↦ by simpa using h ∅⟩

lemma provable_inter_iff_forall_subst (h : ∀ A, L' ⊢ A ↔ ∀ e : Set α, L ⊢ A⟦.negOn e⟧)
    (hX : Xᶜ.Finite) (A) : L' ∩ 𝐆𝐋β X hX ⊢ A ↔ ∀ e : Set α, L ∩ 𝐆𝐋β X hX ⊢ A⟦.negOn e⟧ :=
  (and_congr (h A) (forall_subst_negOn_iff Logic.sumQuasiNormal.subst A)).trans forall_and.symm

lemma exists_provable_iff_forall_subst
    (hL : L ∈ ({𝐃, 𝐃𝐑∨, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚫, 𝐒} : Set (Logic α))) :
    ∃ L' ∈ ({𝐃, 𝐃𝐑±, 𝐒} : Set (Logic α)), ∀ A, L' ⊢ A ↔ ∀ e : Set α, L ⊢ A⟦.negOn e⟧ := by
  classical
  have h {L : Logic α} {Γ} (h₁ : 𝐃 ⪯ L) (h₂ : L ⪯ 𝐃𝐑 Γ) :
      ∃ L' ∈ ({𝐃, 𝐃𝐑±, 𝐒} : Set (Logic α)), ∀ A, L' ⊢ A ↔ ∀ e : Set α, L ⊢ A⟦.negOn e⟧ :=
    ⟨𝐃, by simp, fun _ ↦ Logic.D.provable_iff_forall_subst h₁ h₂⟩
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h (Γ := 𝚺) (.refl _) inferInstance
  · exact h (Γ := 𝚺) inferInstance inferInstance
  · exact h inferInstance (.refl _)
  · exact h inferInstance (.refl _)
  · exact ⟨𝐃𝐑±, by simp, fun _ ↦ Logic.DRfnMixed.provable_iff_forall_subst⟩
  · exact ⟨𝐒, by simp, forall_subst_negOn_iff Logic.sumQuasiNormal.subst⟩

variable [IsLatticeClass C]

/-! ### The logics between `𝐃` and `𝐒` -/

theorem provabilityLogicRelativeToOn_sup_eq_D {Γ : Polarity}
    (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) (h₁ : ¬U ⊢* 𝗥𝗳𝗻[PolarClass C Γ] T) :
    T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α) = 𝐃 := by
  classical
  apply provabilityLogicRelativeToOn_sup_eq rfl
  intro A
  apply Logic.D.provable_iff_forall_subst (Γ := Γ.alt)
    (D_weakerThan_provabilityLogicRelativeToOn h)
  exact provabilityLogicRelativeToOn_weakerThan_DRfn
    (provable_neg_iterate_standardProvability_bot h) (by simpa using h₁)

theorem provabilityLogicRelativeToOn_sup_eq_DRfnMixed (h₁ : ∀ Γ, U ⊢* 𝗥𝗳𝗻[PolarClass C Γ] T)
    (h₂ : ¬U ⊢* 𝗥𝗳𝗻[IsDisj C (PolarClass C 𝚷)] T) :
    T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α) = 𝐃𝐑± :=
  provabilityLogicRelativeToOn_sup_eq (provabilityLogicRelativeToOn_eq_DRfnDelta h₁ h₂) fun _ ↦
    Logic.DRfnMixed.provable_iff_forall_subst

theorem provabilityLogicRelativeToOn_sup_eq_S (hU : Consistent U)
    (h : U ⊢* 𝗥𝗳𝗻[IsDisj C (PolarClass C 𝚷)] T) :
    T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α) = 𝐒 :=
  provabilityLogicRelativeToOn_sup_eq (provabilityLogicRelativeToOn_eq_S hU h) <|
    forall_subst_negOn_iff Logic.sumQuasiNormal.subst

/-! ### Classification -/

lemma trace_provabilityLogicRelativeToOn_sup :
    (T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α)).trace =
      (T.provabilityLogicRelativeToOn U C (α := α)).trace := by
  apply subset_antisymm
  · apply Logic.trace_mono
    apply Logic.weakerThan_iff.mpr
    intro A hA
    simpa using mem_provabilityLogicRelativeToOn_sup_iff.mp hA ∅
  · rw [trace_provabilityLogicRelativeToOn_eq_trace]
    exact Logic.trace_mono provabilityLogicRelativeTo_weakerThan_provabilityLogicRelativeToOn

/-- The provability logic of `T` relative to `U` for realizations by sentences in a lattice class
and by their negations is `𝐆𝐋α X`, `𝐆𝐋β X`, or `L ∩ 𝐆𝐋β X` for one of `𝐃`, `𝐃𝐑±` and `𝐒` as `L`,
where `X` is its trace. -/
theorem provabilityLogicRelativeToOn_sup_classification :
    letI L := T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α)
    L = 𝐆𝐋α L.trace ∨ ∃ hL : L.traceᶜ.Finite, L = 𝐆𝐋β _ hL ∨
      ∃ L' ∈ ({𝐃, 𝐃𝐑±, 𝐒} : Set (Logic α)), L = L' ∩ 𝐆𝐋β _ hL := by
  simp only [trace_provabilityLogicRelativeToOn_sup]
  rcases provabilityLogicRelativeToOn_classification (T := T) (U := U) (C := C) (α := α) with
    h | ⟨hL, h | ⟨L, hL', h⟩⟩
  · exact .inl <| provabilityLogicRelativeToOn_sup_eq h <|
      forall_subst_negOn_iff Logic.sumQuasiNormal.subst
  · exact .inr ⟨hL, .inl <| provabilityLogicRelativeToOn_sup_eq h <|
      forall_subst_negOn_iff Logic.sumQuasiNormal.subst⟩
  · obtain ⟨L', hL', h'⟩ := exists_provable_iff_forall_subst hL'
    exact .inr ⟨hL, .inr ⟨L', hL', provabilityLogicRelativeToOn_sup_eq h <|
      provable_inter_iff_forall_subst h' hL⟩⟩

/-- If the height of `T` is infinite, then the provability logics for realizations by `𝚺ᴬ_[n + 2]`
and `𝚷ᴬ_[n + 2]` sentences of `T` relative to its extensions are the logics `𝐆𝐋α X`, `𝐆𝐋β X` and
`L' ∩ 𝐆𝐋β X` for one of `𝐃`, `𝐃𝐑±` and `𝐒` as `L'`. -/
theorem exists_provabilityLogicRelativeToOn_sup_eq_iff_of_height_eq_top {n : ℕ} [𝗕𝚺(n + 2) ⪯ T]
    (hT : T.height = ⊤) : (∃ U : ArithmeticTheory, T ⪯ U ∧ T.provabilityLogicRelativeToOn U
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) ⊔ ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)) = L) ↔
      (∃ X, L = 𝐆𝐋α X) ∨ ∃ X, ∃ hX : Xᶜ.Finite, L = 𝐆𝐋β X hX ∨
        ∃ L' ∈ ({𝐃, 𝐃𝐑±, 𝐒} : Set (Logic α)), L = L' ∩ 𝐆𝐋β X hX := by
  rw [← polarClass_hierarchy (Γ := 𝚷)]
  constructor
  · rintro ⟨U, hTU, rfl⟩
    have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
    exact provabilityLogicRelativeToOn_sup_classification.imp (⟨_, ·⟩) (⟨_, ·⟩)
  · have key {L L' : Logic α} (hL : ∃ U : ArithmeticTheory, T ⪯ U ∧
        T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) = L)
        (h : ∀ A, L' ⊢ A ↔ ∀ e : Set α, L ⊢ A⟦.negOn e⟧) :
        ∃ U : ArithmeticTheory, T ⪯ U ∧ T.provabilityLogicRelativeToOn U
          (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) ⊔ PolarClass (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) 𝚷) = L' := by
      obtain ⟨U, hTU, hU⟩ := hL
      have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
      exact ⟨U, hTU, provabilityLogicRelativeToOn_sup_eq hU h⟩
    have h₁ {L : Logic α} :=
      (exists_provabilityLogicRelativeToOn_Sigma_eq_iff_of_height_eq_top (L := L) (n := n) hT).mpr
    rintro (⟨X, rfl⟩ | ⟨X, hX, rfl | ⟨L', hL', rfl⟩⟩)
    · exact key (h₁ <| .inl ⟨X, rfl⟩) <| forall_subst_negOn_iff Logic.sumQuasiNormal.subst
    · exact key (h₁ <| .inr ⟨X, hX, .inl rfl⟩) <| forall_subst_negOn_iff Logic.sumQuasiNormal.subst
    · rcases hL' with rfl | rfl | rfl
      · exact key (h₁ <| .inr ⟨X, hX, .inr ⟨𝐃, by simp, rfl⟩⟩) <| provable_inter_iff_forall_subst
          (forall_subst_negOn_iff Logic.D.provable_subst) hX
      · exact key (h₁ <| .inr ⟨X, hX, .inr ⟨𝐃𝐑𝚫, by simp, rfl⟩⟩) <| provable_inter_iff_forall_subst
          (fun _ ↦ Logic.DRfnMixed.provable_iff_forall_subst) hX
      · exact key (h₁ <| .inr ⟨X, hX, .inr ⟨𝐒, by simp, rfl⟩⟩) <| provable_inter_iff_forall_subst
          (forall_subst_negOn_iff Logic.sumQuasiNormal.subst) hX

end FFL.ProvabilityLogic
