module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.ModelClass
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Good
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCp.Basic

/-!
# Completeness of `𝐢𝐆𝐋𝐂𝐩` for good Kripke models
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic

open Entailment Formula normalOf Kripke Kripke.Model Kripke.Model.World

universe u v

/-- `𝐢𝐆𝐋` with the axioms `#a 🡒 □#a` for the atoms `a` in `P` is sound and complete for the good
models in which these atoms persist along `⊏`.

- [Moj22] -/
theorem normalOf.isCharacterizedBy_good {α : Type u} (P : Set α) :
    (normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ (fun a ↦ atom a 🡒 □(atom a)) '' P)
      ).IsCharacterizedBy (ModelClass.good.{u} P) := by
  classical
  intro A
  constructor
  · rintro h κ K ⟨_, hK⟩
    apply sound _ h
    rintro _ (hB | ⟨a, ha, rfl⟩)
    · exact iGL.sound K <| axm hB
    · exact ascendingOn_iff_models.mp hK a ha
  · intro h
    have h₁ : 𝐢𝐆𝐋 ⊢ (⩕ a ∈ A.atoms.filter (· ∈ P),
        ⊡(atom a 🡒 □(atom a))) 🡒 A := by
      apply iGL.iff_valid_good.mpr
      intro κ K _ x y _ hy
      let s : Substitution α α := fun a ↦ if a ∈ A.atoms then atom a else ⊥
      have hs : A⟦s⟧ = A := (subst_congr (by grind)).trans subst_id
      have h₂ : ∀ a ∈ A.atoms, a ∈ P → ∀ z, y ◀ z → z ⊩ atom a 🡒 □(atom a) := by
        intro a haA haP z Ryz
        have h₃ := forces_conj'.mp hy a (by simp [haA, haP])
        rcases reaches_iff.mp Ryz with Ryz | ⟨w, Ryw, Rwz⟩
        · exact h₃.1.mono Ryz
        · exact (h₃.2 w Ryw).mono Rwz
      have h₃ : ((K.cone y).subst s).AscendingOn P := by
        intro a haP z w Rzw hz
        change z ⊩[K.cone y] s a at hz
        change w ⊩[K.cone y] s a
        by_cases haA : a ∈ A.atoms
        · rw [show s a = atom a by grind] at hz ⊢
          exact h₂ a haA haP z z.prop z (K.iRel_refl z) hz w Rzw
        · rw [show s a = ⊥ by grind] at hz
          exact hz.elim
      have h₄ := h ((K.cone y).subst s) ⟨inferInstance, h₃⟩ ⟨y, reaches_refl y⟩
      rw [forces_subst, hs] at h₄
      exact forces_cone.mp h₄
    apply of_subset Set.subset_union_left h₁ ⨀ FConj'_iff_forall_provable.mpr _
    intro a ha
    have h₂ := axm (𝔸 := {□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪
      (fun a ↦ atom a 🡒 □(atom a)) '' P) <| .inr ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩
    exact K_intro h₂ <| nec h₂

lemma iGLCp.sound {ν π κ : Type*} {A : Formula (ν ⊕ π)} (K : Model κ (ν ⊕ π)) [K.IsGL]
    (hK : K.AscendingOn (Set.range Sum.inr)) (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ A) : K ⊧ A := by
  apply normalOf.sound _ h
  rintro _ (hB | ⟨a, rfl⟩)
  · exact iGL.sound K <| axm hB
  · exact ascendingOn_iff_models.mp hK _ (Set.mem_range_self a)

/-- - [Moj22] -/
theorem iGLCp.isCharacterizedBy_good {ν : Type u} {π : Type v} :
    (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)).IsCharacterizedBy (ModelClass.good.{max u v} (Set.range Sum.inr)) := by
  have h := normalOf.isCharacterizedBy_good (Set.range (Sum.inr : π → ν ⊕ π))
  rwa [← Set.range_comp] at h

end FFL.IntuitionisticProvabilityLogic.Logic

end
