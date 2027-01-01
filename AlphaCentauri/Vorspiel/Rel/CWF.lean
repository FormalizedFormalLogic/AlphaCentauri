module

public import Foundation.Vorspiel.Rel.CWF

/-!
# Converse well-foundedness of compositions of relations
-/

@[expose] public section

variable {α : Type*} {R S : Rel α α}

lemma ConverseWellFounded.comp (hR : ConverseWellFounded R) (h : Relation.Comp R S ≤ R) :
    ConverseWellFounded (Relation.Comp S R) := by
  have h₁ : ∀ x y, R x y → Acc (flip (Relation.Comp S R)) y := by
    intro x
    induction x using hR.induction with
    | h x ih =>
      intro y Rxy
      constructor
      rintro z ⟨w, Syw, Rwz⟩
      exact ih w (h x w ⟨y, Rxy, Syw⟩) z Rwz
  constructor
  intro x
  constructor
  rintro y ⟨z, -, Rzy⟩
  exact h₁ z y Rzy

end
