module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Sigma1Preservativity
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.Sigma1
public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.Axiomatization
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCa.Arithmetic
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCp.Arithmetic

/-!
# Arithmetical soundness of the preservativity calculi

The statements derivable in the preservativity calculi are interpreted as `𝚺ᴬ₁`-preservativity
statements provable in `𝗛𝗔`, and `𝐢𝐆𝐋𝐂𝐚𝐇𝛔` is contained in the `𝚺ᴬ₁`-provability logic of `𝗛𝗔`.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic

open Entailment FirstOrder FirstOrder.Arithmetic.HeytingArithmetic Formula
open FirstOrder.ProvabilityAbstraction FirstOrder.ProvabilityAbstraction.Preservativityᵢ
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section

variable {F : Type*} [LogicalConnective F] [LogicalNeutral F] {g : F →ˡᶜ Sentenceᵢ ℒₒᵣ} {Δ : Set F}
  {A B : F}

private lemma isWeakening_map_impUnlessMem (hΔ : ∀ C ∈ Δ, IsSigma1 (g C)) (A B : F) :
    IsWeakening {σ | IsSigma1 σ} (g A) (g B) (g (impUnlessMem Δ A B)) := by
  by_cases hB : B ∈ Δ
  · simpa [hB] using .of_mem <| hΔ B hB
  · simp [hB]

/-- Visser's scheme for `Δ` is sound for `𝚺ᴬ₁`-preservativity under every map to sentences that
commutes with the connectives and sends the members of `Δ` to `𝚺ᴬ₁` sentences.

- [Vis02]
- [Moj22] -/
theorem provable_sigma1Preservativity_of_mem_visserAxioms (g : F →ˡᶜ Sentenceᵢ ℒₒᵣ)
    (hΔ : ∀ C ∈ Δ, IsSigma1 (g C)) (h : (A, B) ∈ visserAxioms Δ) :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (g A) (g B) := by
  classical
  obtain ⟨X, Y, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have hw := isWeakening_map_impUnlessMem hΔ (⋀(X.map fun p ↦ p.1 🡒 p.2))
  have hχ : ∀ B ∈ X.map Prod.fst ++ Y,
      𝗛𝗔 ⊢ g (impUnlessMem Δ (⋀(X.map fun p ↦ p.1 🡒 p.2)) B) 🡒
        g (⋁((X.map Prod.fst ++ Y).map (impUnlessMem Δ (⋀(X.map fun p ↦ p.1 🡒 p.2))))) := by
    intro B hB
    rw [List.map_disj₂]
    exact right_Disj₂_intro _ <| List.mem_map_of_mem <| List.mem_map_of_mem hB
  rw [LogicalConnective.HomClass.map_imply]
  apply provable_sigma1Preservativity_of_isWeakening (s := X.toFinset) (ε := fun p ↦ g p.1)
    (φ := fun p ↦ g p.2)
  · rw [List.map_conj₂]
    apply E_intro
    · apply right_Fconj'_intro
      intro p hp
      rw [← LogicalConnective.HomClass.map_imply]
      exact left_Conj₂_intro <| List.mem_map_of_mem <|
        List.mem_map_of_mem (f := fun p ↦ p.1 🡒 p.2) <| List.mem_toFinset.mp hp
    · apply right_Conj₂_intro
      intro σ hσ
      obtain ⟨_, h, rfl⟩ := List.mem_map.mp hσ
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      rw [LogicalConnective.HomClass.map_imply]
      exact left_Fconj'_intro (fun p : F × F ↦ g p.1 🡒 g p.2) <| List.mem_toFinset.mpr hp
  · exact fun p hp ↦ ⟨_, hw p.1, hχ p.1 <| List.mem_append_left _ <| List.mem_map_of_mem <|
      List.mem_toFinset.mp hp⟩
  · rw [List.map_disj₂]
    apply Exists.intro
    apply And.intro <| .disj₂ isSigma1_bot fun B _ ↦ hw B
    apply left_Disj₂_intro
    intro σ hσ
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hσ
    exact hχ B <| by simp [hB]

end

section

variable {α : Type*} {f : Realization α ℒₒᵣ} {Δ : Set (Formula α)} {A B : Formula α}

/-- If the theorems of `T` are provable in `𝗛𝗔` under `f`, and `f` sends the formulas in `Δ` to
`𝚺ᴬ₁` sentences, then the calculus for `T` and `Δ` is sound for `𝚺ᴬ₁`-preservativity under `f`.

- [Moj22] -/
theorem PreservativityDerivable.arithmetical_soundness {T : Logic α}
    (hT : ∀ A, T ⊢ A → 𝗛𝗔 ⊢ A.interpret f 𝗛𝗔.standardProvability)
    (hΔ : ∀ C ∈ Δ, IsSigma1 (C.interpret f 𝗛𝗔.standardProvability))
    (h : T.PreservativityDerivable Δ (visserAxioms Δ ∪ leAxioms) A B) :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (A.interpret f 𝗛𝗔.standardProvability)
      (B.interpret f 𝗛𝗔.standardProvability) := by
  induction h with
  | imp h => exact of_provable_imp <| hT _ h
  | axm h =>
    rcases h with h | h
    · exact provable_sigma1Preservativity_of_mem_visserAxioms
        ⟨interpret f 𝗛𝗔.standardProvability, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
          fun _ _ ↦ rfl⟩ hΔ h
    · obtain rfl := mem_leAxioms_iff.mp h
      exact Preservativityᵢ.preserves_box
  | conj _ _ ih₁ ih₂ => exact conj' ih₁ ih₂
  | cut _ _ ih₁ ih₂ => exact cut' ih₁ ih₂
  | disj _ _ ih₁ ih₂ => exact disj' ih₁ ih₂
  | mont hC _ ih => exact (hΔ _ hC).provable_sigma1Preservativity_imp_imp ⨀ ih

/-- The calculus for `𝐢𝐆𝐋𝐂𝐚` is sound for `𝚺ᴬ₁`-preservativity under the realizations that send the
atoms to `𝚺ᴬ₁` sentences.

- [Moj22] -/
theorem iGLCa.provable_sigma1Preservativity_of_preservativityDerivable
    (hf : ∀ a, IsSigma1 (f.val a))
    (h : 𝐢𝐆𝐋𝐂𝐚.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes ∪ leAxioms) A B) :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (A.interpret f 𝗛𝗔.standardProvability)
      (B.interpret f 𝗛𝗔.standardProvability) := by
  apply h.arithmetical_soundness fun _ ↦ arithmetical_soundness hf
  rintro _ (rfl | ⟨a, rfl⟩ | ⟨C, rfl⟩)
  · exact isSigma1_bot
  · exact hf a
  · exact isSigma1_standardProvability _ _

end

section

variable {ν π : Type*} {f : Realization (ν ⊕ π) ℒₒᵣ} {A B : Formula (ν ⊕ π)}

/-- The calculus for `𝐢𝐆𝐋𝐂𝐩` is sound for `𝚺ᴬ₁`-preservativity under the realizations that send the
parameters to `𝚺ᴬ₁` sentences.

- [Moj22] -/
theorem iGLCp.provable_sigma1Preservativity_of_preservativityDerivable
    (hf : ∀ a, IsSigma1 (f.val (.inr a)))
    (h : 𝐢𝐆𝐋𝐂𝐩.PreservativityDerivable parametersOrBoxes
      (visserAxioms parametersOrBoxes ∪ leAxioms) A B) :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (A.interpret f 𝗛𝗔.standardProvability)
      (B.interpret f 𝗛𝗔.standardProvability) := by
  apply h.arithmetical_soundness fun _ ↦ arithmetical_soundness hf
  rintro _ (rfl | ⟨a, rfl⟩ | ⟨C, rfl⟩)
  · exact isSigma1_bot
  · exact hf a
  · exact isSigma1_standardProvability _ _

/-- Every theorem of `𝐢𝐆𝐋𝐂𝐚𝐇𝛔` is provable in `𝗛𝗔` under every realization that sends the atoms to
`𝚺ᴬ₁` sentences.

- [Moj22] -/
theorem iGLCaHσ.arithmetical_soundness (hf : ∀ a, IsSigma1 (f.val a)) (h : 𝐢𝐆𝐋𝐂𝐚𝐇𝛔 ⊢ A) :
    𝗛𝗔 ⊢ A.interpret f 𝗛𝗔.standardProvability := by
  apply normalOf.arithmetical_soundness _ h
  rintro _ (hB | ⟨B, C, h, rfl⟩)
  · exact iGLCa.arithmetical_soundness hf hB
  · exact box_imp ⨀ iGLCa.provable_sigma1Preservativity_of_preservativityDerivable hf
      (iGLCa.goodCompleteCa.preserves_iff_preservativityDerivable.mp h)

/-- `𝐢𝐆𝐋𝐂𝐚𝐇𝛔` is contained in the `𝚺ᴬ₁`-provability logic of `𝗛𝗔`.

- [Moj22] -/
theorem iGLCaHσ.subset_provabilityLogicOn_sigma1 :
    (𝐢𝐆𝐋𝐂𝐚𝐇𝛔 : Logic (ν ⊕ π)) ⊆
      𝗛𝗔.provabilityLogicOn 𝗛𝗔.standardProvability (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) :=
  fun _ h f ↦ arithmetical_soundness (fun _ ↦ isSigma1_interpret (T := 𝗛𝗔) f impModalized_atom) h

end

end FFL.IntuitionisticProvabilityLogic.Logic

end
