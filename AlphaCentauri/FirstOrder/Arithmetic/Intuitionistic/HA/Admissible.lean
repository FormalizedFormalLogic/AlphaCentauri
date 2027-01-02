module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Kripke.Gluing
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Propositional
public import AlphaCentauri.FirstOrder.Kripke.Completeness
public import AlphaCentauri.FirstOrder.Kripke.Restriction
public import AlphaCentauri.Propositional.Kripke.ExtensionProperty

/-!
# Admissible propositional rules of `𝗛𝗔`

`𝗛𝗔` and intuitionistic propositional logic have the same admissible propositional rules.

- [AB05]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Kripke.Structure
open Propositional (Realization)
open Propositional.Kripke Propositional.Kripke.Model
open scoped FFL.FirstOrder.KripkeStructure

variable {α : Type*} {A B : Propositional.Formula α}

/-- The worlds of the Kripke models of `𝗶𝗣𝗔⁻` with an induction scheme, as pointed models in which a
variable holds where its value under `f` is forced, have the extension property. -/
lemma hasExtensionProperty_ofRealization {D} (f : Realization α ℒₒᵣ) :
    HasExtensionProperty {P : PointedModel.{0} α | ∃ K : Kripke.Structure.{0, 0} ℒₒᵣ,
      K ⊧* 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∧ ∃ x : K.World, ⟨ofRealization K f, x⟩ = P} := by
  constructor
  · rintro _ ⟨K, hK, x, rfl⟩ y _
    exact ⟨K, hK, y, rfl⟩
  · intro n Q hQ
    choose K hK x hx using hQ
    obtain rfl : (fun i ↦ ⟨ofRealization (K i) f, x i⟩) = Q := funext hx
    let G := glue (fun i ↦ (K i).restrict (x i)) _ fun _ ↦ restrict_root
    use ⟨ofRealization G f, none⟩
    and_intros
    · exact ⟨G, models_glue fun i ↦ models_restrict (hK i) (x i), none, rfl⟩
    use fun i ↦ some ⟨i, x i, (K i).rel_refl _⟩
    and_intros
    · exact fun _ ↦ .root _
    · intro i A
      calc
        _ ↔ (some ⟨i, x i, (K i).rel_refl _⟩ : G.World) ⊩[G] A.interpret f :=
          forces_ofRealization_iff
        _ ↔ x i ⊩ A.interpret f := (glueOver.forces_some_iff (i := i)).trans forces_restrict_iff
        _ ↔ _ := forces_ofRealization_iff.symm
    · intro (z : G.World) _
      apply (glueOver.eq_none_or_exists_rel z).imp_left
      intro hz
      exact hz ▸ G.rel_refl z

/-- A propositional rule admissible in `𝐈𝐧𝐭` is admissible in `𝗶𝗣𝗔⁻` with an induction scheme. -/
theorem admissible_of_int_admissible {D} (h : (𝐈𝐧𝐭 : Propositional.Logic α).Admissible A B) :
    (𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D).Admissible A B := by
  intro f hA
  apply Theoryᵢ.complete
  intro K hK x
  apply forces_ofRealization_iff.mp <|
    Propositional.Logic.Int.admissible_iff_forall_hasExtensionProperty.mp h _
      (hasExtensionProperty_ofRealization f) _ _ ⟨K, hK, x, rfl⟩
  rintro _ ⟨K, hK, x, rfl⟩
  exact forces_ofRealization_iff.mpr <| K.sound_theory hA hK x

/-- A propositional rule is admissible in `𝗛𝗔` if and only if it is admissible in `𝐈𝐧𝐭`.

- [AB05] -/
theorem HeytingArithmetic.admissible_iff :
    𝗛𝗔.Admissible A B ↔ (𝐈𝐧𝐭 : Propositional.Logic α).Admissible A B :=
  ⟨int_admissible_of_admissible, admissible_of_int_admissible⟩

end FFL.FirstOrder.Arithmetic

end
