module

public import AlphaCentauri.ProvabilityLogic.Classification.Sigma1.Truth

/-!
# Reduction of provability logics to provability logics of `𝚺ᴬ₁` realizations

A formula belongs to the provability logic of `T` if and only if all its substitution instances
over infinitely many propositional variables belong to the provability logic of `T` under `𝚺ᴬ₁`
realizations. This does not extend to the provability logic of `T` relative to another theory.

- [AM15]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula
open Kripke Kripke.Model Kripke.Model.World

universe u

variable {α β : Type u} {T U : ArithmeticTheory} [T.Presentation 𝚺 1] {A : Formula α}

/-- - [AM15, Lemma 3.1] -/
lemma Formula.trace_subset_iUnion_persistentTrace_subst [Infinite β] :
    A.trace ⊆ ⋃ s : Substitution α β, (A⟦s⟧).persistentTrace := by
  classical
  rintro n ⟨κ, _, M, _, _, rfl, hA⟩
  obtain ⟨e⟩ : Nonempty (M.World ↪ β) := by
    obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq β (Fintype.card M.World)
    exact ⟨(Fintype.equivOfCardEq (by simpa using ht.symm)).toEmbedding.trans (.subtype (· ∈ t))⟩
  let N : RootedModel κ β :=
    { M with Val' := fun x b ↦ ∃ y : M.World, e y = b ∧ (y = x ∨ y ≺ x) }
  have : N.IsGL := {
    toIsTrans := inferInstanceAs (IsTrans _ M.Rel)
    toIsConverseWellFounded := inferInstanceAs (IsConverseWellFounded _ M.Rel) }
  let s : Substitution α β := fun a ↦ Finset.disj <|
    ({x | x ⊩ #a} : Finset M.World).image fun x ↦
      #(e x) ⋏ Finset.conj (({y | x ≺ y} : Finset M.World).image fun y ↦ ∼#(e y))
  apply Set.mem_iUnion.mpr
  use s, κ, inferInstance, N, inferInstance, inferInstance
  and_intros
  · rintro b x y hxy ⟨z, rfl, hz⟩
    use z, rfl
    right
    rcases hz with rfl | hz
    · exact hxy
    · exact IsTrans.trans (r := M.Rel) _ _ _ hz hxy
  · rfl
  · intro h
    apply hA
    have hV (x y : M.World) : N.Val' x (e y) ↔ y = x ∨ y ≺ x :=
      ⟨fun ⟨_, hz, h⟩ ↦ e.injective hz ▸ h, fun h ↦ ⟨y, rfl, h⟩⟩
    have hN (x : M.World) (a : α) : (N.toModel.subst s).Val' x a ↔ M x a := by
      suffices (∃ y : M.World, M y a ∧ (y = x ∨ y ≺ x) ∧ ∀ z, y ≺ z → ¬(z = x ∨ z ≺ x)) ↔ M x a by
        rw [← this]
        change x ⊩[N.toModel] s a ↔ _
        simp only [s, forces_disj, forces_conj, forces_and, forces_neg, forces_atom,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          exists_exists_and_eq_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        simp only [hV]
      constructor
      · rintro ⟨y, hy, rfl | hyx, hz⟩
        · exact hy
        · exact absurd (.inl rfl) (hz x hyx)
      · intro hx
        use x, hx, .inl rfl
        rintro z hxz (rfl | hzx)
        · exact Std.Irrefl.irrefl (r := M.Rel) _ hxz
        · exact Std.Irrefl.irrefl (r := M.Rel) _ (IsTrans.trans (r := M.Rel) _ _ _ hxz hzx)
    exact (forces_congr (M := N.toModel.subst s) (N := M.toModel) rfl hN).mp (forces_subst.mpr h)

lemma subst_mem_provabilityLogicRelativeToOn {Γ : ArithmeticSentence → Prop}
    (h : A ∈ T.provabilityLogicRelativeTo U) (s : Substitution α β) :
    A⟦s⟧ ∈ T.provabilityLogicRelativeToOn U Γ :=
  fun f ↦ by simpa [interpret_subst] using h ⟨fun a ↦ f.toRealization T (s a)⟩

variable [𝗜𝚺₁ ⪯ T]

lemma trace_subset_of_forall_subst_mem [𝗜𝚺₁ ⪯ U] [Infinite β]
    (h : ∀ s : Substitution α β,
      A⟦s⟧ ∈ T.provabilityLogicRelativeToOn U (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)) :
    A.trace ⊆ (T.provabilityLogicRelativeTo U (α := α)).trace := by
  intro n hn
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (trace_subset_iUnion_persistentTrace_subst (β := β) hn)
  have h₁ := alpha_mem_provabilityLogicOn_Sigma1_of_mem_persistentTrace
    (Logic.persistentTrace_subset_of_mem (h s) hs)
  apply mem_trace_provabilityLogic_iff.mpr
  have h₂ := h₁ ⟨⟨fun _ ↦ ⊥⟩, by simp⟩
  rw [← LetterlessFormula.lift_alpha] at h₂ ⊢
  apply LetterlessFormula.lift_mem_provabilityLogic ⟨fun _ ↦ ⊥⟩
  simpa only [standardInterpret, LetterlessFormula.interpret_lift] using h₂

/-- For infinite `β`, a formula belongs to the provability logic of `T` if and only if all its
substitution instances in `Formula β` belong to the provability logic of `T` under `𝚺ᴬ₁`
realizations. -/
theorem mem_provabilityLogic_iff_forall_subst_mem [Infinite β] :
    A ∈ T.provabilityLogic ↔
      ∀ s : Substitution α β, A⟦s⟧ ∈ T.provabilityLogicOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) := by
  use subst_mem_provabilityLogicRelativeToOn
  intro h
  have hA := trace_subset_of_forall_subst_mem h
  by_cases hS : T.provabilityLogic (α := α) ⪯ 𝐒
  · have ht : (T.provabilityLogic (α := α)).trace = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have h₁ : T ⊢ T.standardProvability^[n] ⊥ := by
        have := mem_trace_provabilityLogic_iff.mp hn ⟨fun _ ↦ ⊥⟩
        simp only [alpha, standardInterpret, interpret, interpret_boxItr,
          Function.iterate_succ_apply'] at this
        exact Arithmetic.löb_theorem this
      have h₂ : □^[n]⊥ ∈ T.provabilityLogic (α := α) := fun f ↦ by
        simpa only [standardInterpret, interpret, interpret_boxItr] using h₁
      exact unprovable_bot (𝓢 := (𝐒 : Logic α)) <|
        WeakerThan.pbl (𝓢 := 𝐀) Logic.A.neg_boxItr_bot ⨀ hS.wk h₂
    have h₁ : (T.provabilityLogic (α := α)).traceᶜ.Infinite := by simp [ht, Set.infinite_univ]
    exact (provabilityLogic_eq_GLAlpha h₁).symm.subset <|
      Logic.GLAlpha.mem_iff.mpr ⟨Set.finite_empty.subset (ht ▸ hA), hA⟩
  · exact (provabilityLogic_eq_GLBeta hS).symm.subset (Logic.GLBeta.mem_iff.mpr hA)

/-- The equivalence `mem_provabilityLogic_iff_forall_subst_mem` fails for the provability logic of
`T` relative to `T` with local `𝚺ᴬ₁` reflection, if the latter theory is consistent. -/
theorem exists_forall_subst_mem_and_not_mem_provabilityLogicRelativeTo [Nonempty α]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)) :
    ∃ A : Formula α,
      (∀ s : Substitution α β, A⟦s⟧ ∈ T.provabilityLogicRelativeToOn
        (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)) ∧
      A ∉ T.provabilityLogicRelativeTo (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) := by
  inhabit α
  use □(.atom default) 🡒 .atom default
  rw [provabilityLogicOn_Sigma1_add_localReflectionOn_Sigma1_eq_SV hC,
    provabilityLogic_add_localReflectionOn_Sigma1_eq_D hC]
  use fun _ ↦ Logic.SV.axiomT
  intro h
  apply (inferInstance : (𝐃 : Logic α) ⪱ 𝐒).notWT
  apply Logic.weakerThan_iff.mpr
  apply Logic.sumQuasiNormal.subset_iff.mpr
  rintro _ ⟨B, rfl⟩
  exact Logic.sumQuasiNormal.subst (s := fun _ ↦ B) h

end FFL.ProvabilityLogic

end
