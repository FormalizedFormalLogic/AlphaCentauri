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
  {α : Type u} [𝗜𝚺₁ ⪯ T]

lemma provable_standardInterpret_subst_negOn_iff {A : Formula α} {e : Set α} [DecidablePred (· ∈ e)]
    {f : α → ArithmeticSentence} :
    𝗜𝚺₁ ⊢ (⟨f⟩ : Realization α ℒₒᵣ) T (A⟦.negOn e⟧) 🡘
      (⟨fun a ↦ if a ∈ e then ∼f a else f a⟩ : Realization α ℒₒᵣ) T A := by
  classical
  rw [standardInterpret, interpret_subst]
  apply interpret_iff_of_atoms
  intro a _
  by_cases ha : a ∈ e <;> simp only [Substitution.negOn, ha, ↓reduceIte, interpret] <;> cl_prover

variable [𝗜𝚺₁ ⪯ U]

/-- The provability logic for realizations by sentences in `C` and by their negations consists of
the formulas which stay in the one for realizations in `C` when any atoms are replaced by their
negations. -/
theorem provabilityLogicRelativeToOn_sup_eq_negCore :
    T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α) =
      (T.provabilityLogicRelativeToOn U C).negCore := by
  classical
  ext A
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

variable [IsLatticeClass C]

/-! ### The logics between `𝐃` and `𝐒` -/

theorem provabilityLogicRelativeToOn_sup_eq_D {Γ : Polarity}
    (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) (h₁ : ¬U ⊢* 𝗥𝗳𝗻[PolarClass C Γ] T) :
    T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α) = 𝐃 := by
  rw [← Γ.alt_alt] at h₁
  exact provabilityLogicRelativeToOn_sup_eq_negCore.trans <|
    Logic.negCore_eq_D (D_weakerThan_provabilityLogicRelativeToOn h) <|
      provabilityLogicRelativeToOn_weakerThan_DRfn
        (provable_neg_iterate_standardProvability_bot h) h₁

theorem provabilityLogicRelativeToOn_sup_eq_DRfnMixed (h₁ : ∀ Γ, U ⊢* 𝗥𝗳𝗻[PolarClass C Γ] T)
    (h₂ : ¬U ⊢* 𝗥𝗳𝗻[IsDisj C (PolarClass C 𝚷)] T) :
    T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α) = 𝐃𝐑± := by
  simp [provabilityLogicRelativeToOn_sup_eq_negCore,
    provabilityLogicRelativeToOn_eq_DRfnSigmaPi h₁ h₂]

theorem provabilityLogicRelativeToOn_sup_eq_S (hU : Consistent U)
    (h : U ⊢* 𝗥𝗳𝗻[IsDisj C (PolarClass C 𝚷)] T) :
    T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α) = 𝐒 := by
  simp [provabilityLogicRelativeToOn_sup_eq_negCore, provabilityLogicRelativeToOn_eq_S hU h]

/-! ### Classification -/

/-- The provability logic of `T` relative to `U` for realizations by sentences in a lattice class
and by their negations is `𝐆𝐋α X`, `𝐆𝐋β X`, or `L ∩ 𝐆𝐋β X` for one of `𝐃`, `𝐃𝐑±` and `𝐒` as `L`,
where `X` is its trace. -/
theorem provabilityLogicRelativeToOn_sup_classification :
    letI L := T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α)
    L = 𝐆𝐋α L.trace ∨ ∃ hL : L.traceᶜ.Finite, L = 𝐆𝐋β _ hL ∨
      ∃ L' ∈ ({𝐃, 𝐃𝐑±, 𝐒} : Set (Logic α)), L = L' ∩ 𝐆𝐋β _ hL := by
  simp only [trace_provabilityLogicRelativeToOn_eq_of_le (T := T) (U := U) (α := α)
    (le_sup_left : C ≤ C ⊔ PolarClass C 𝚷)]
  have key {L : Logic α} (h : T.provabilityLogicRelativeToOn U C = L) :
      T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) = L.negCore :=
    h ▸ provabilityLogicRelativeToOn_sup_eq_negCore
  rcases provabilityLogicRelativeToOn_classification (T := T) (U := U) (C := C) (α := α) with
    h | ⟨hL, h | ⟨L, hL', h⟩⟩
  · exact .inl <| by simpa using key h
  · exact .inr ⟨hL, .inl <| by simpa using key h⟩
  · exact .inr ⟨hL, .inr ⟨_, Logic.negCore_mem hL', by simpa using key h⟩⟩

/-- If the height of `T` is finite, then realizations by the negations of the sentences in a lattice
class do not change the provability logic. -/
theorem provabilityLogicRelativeToOn_sup_eq_self (hT : T.height ≠ ⊤) :
    T.provabilityLogicRelativeToOn U (C ⊔ PolarClass C 𝚷) (α := α) =
      T.provabilityLogicRelativeToOn U C := by
  rw [provabilityLogicRelativeToOn_sup_eq_negCore, provabilityLogicRelativeToOn_eq_GLBeta fun hS ↦
    not_provabilityLogicRelativeToOn_weakerThan_SV_of_height_ne_top hT <| hS.trans inferInstance]
  exact Logic.negCore_sumQuasiNormal

omit [𝗜𝚺₁ ⪯ U] in
/-- If the height of `T` is infinite, then the provability logics for realizations by `𝚺ᴬ_[n + 2]`
and `𝚷ᴬ_[n + 2]` sentences of `T` relative to its extensions are the logics `𝐆𝐋α X`, `𝐆𝐋β X` and
`L' ∩ 𝐆𝐋β X` for one of `𝐃`, `𝐃𝐑±` and `𝐒` as `L'`. The classes are those of the broad
`Hierarchy`. -/
theorem exists_provabilityLogicRelativeToOn_sup_eq_iff_of_height_eq_top {L : Logic α} {n : ℕ}
    [𝗕𝚺(n + 2) ⪯ T] (hT : T.height = ⊤) :
    (∃ U : ArithmeticTheory, T ⪯ U ∧ T.provabilityLogicRelativeToOn U
      (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) ⊔ ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)) = L) ↔
      (∃ X, L = 𝐆𝐋α X) ∨ ∃ X, ∃ hX : Xᶜ.Finite, L = 𝐆𝐋β X hX ∨
        ∃ L' ∈ ({𝐃, 𝐃𝐑±, 𝐒} : Set (Logic α)), L = L' ∩ 𝐆𝐋β X hX := by
  rw [← polarClass_hierarchy (Γ := 𝚷)]
  constructor
  · rintro ⟨U, hTU, rfl⟩
    have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
    exact provabilityLogicRelativeToOn_sup_classification.imp (⟨_, ·⟩) (⟨_, ·⟩)
  · have key {L : Logic α} (hL : (∃ X, L = 𝐆𝐋α X) ∨ ∃ X, ∃ hX : Xᶜ.Finite, L = 𝐆𝐋β X hX ∨
        ∃ L' ∈ ({𝐃, 𝐃𝐑𝚫, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚺𝚷, 𝐒} : Set (Logic α)), L = L' ∩ 𝐆𝐋β X hX) :
        ∃ U : ArithmeticTheory, T ⪯ U ∧ T.provabilityLogicRelativeToOn U
          (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) ⊔ PolarClass (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)) 𝚷) =
            L.negCore := by
      obtain ⟨U, hTU, rfl⟩ :=
        (exists_provabilityLogicRelativeToOn_Sigma_eq_iff_of_height_eq_top (n := n) hT).mpr hL
      have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
      exact ⟨U, hTU, provabilityLogicRelativeToOn_sup_eq_negCore⟩
    rintro (⟨X, rfl⟩ | ⟨X, hX, rfl | ⟨L, rfl | rfl | rfl, rfl⟩⟩)
    · simpa using key <| .inl ⟨X, rfl⟩
    · simpa using key <| .inr ⟨X, hX, .inl rfl⟩
    · simpa using key <| .inr ⟨X, hX, .inr ⟨𝐃, by simp, rfl⟩⟩
    · simpa using key <| .inr ⟨X, hX, .inr ⟨𝐃𝐑𝚺𝚷, by simp, rfl⟩⟩
    · simpa using key <| .inr ⟨X, hX, .inr ⟨𝐒, by simp, rfl⟩⟩

end FFL.ProvabilityLogic
