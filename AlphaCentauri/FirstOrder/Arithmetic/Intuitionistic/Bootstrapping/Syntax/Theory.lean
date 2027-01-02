module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Coding

/-!
# Presentations of intuitionistic theories
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Theoryᵢ

variable {L : Language} [L.Encodable] [L.LORDefinable]

class Presentation (T : Theoryᵢ L) (Γ : outParam Polarity) (s : outParam ℕ) where
  formula (T) : Γᴬ_[s].Semisentence 1
  mem_iff : ∀ σ : Sentenceᵢ L, ℕ ⊧/![⌜σ⌝] formula.val ↔ σ ∈ T

namespace Presentation

open Arithmetic Bootstrapping

variable {T U : Theoryᵢ L}

noncomputable instance empty : (∅ : Theoryᵢ L).Presentation 𝚺 1 where
  formula := .mkSigma “x. x ≠ x”
  mem_iff σ := by simp

noncomputable instance singleton (σ : Sentenceᵢ L) : ({σ} : Theoryᵢ L).Presentation 𝚺 1 where
  formula := .mkSigma “x. x = ↑(Encodable.encode σ)”
  mem_iff π := by simp [Sentenceᵢ.quote_eq_encode]

noncomputable instance union [T.Presentation 𝚺 1] [U.Presentation 𝚺 1] :
    (T ∪ U).Presentation 𝚺 1 where
  formula := formula T ⋎ formula U
  mem_iff σ := by
    rw [Bounding.HierarchySymbol.Semiformula.val_or, LogicalConnective.HomClass.map_or]
    exact or_congr (mem_iff σ) (mem_iff σ)

noncomputable instance insert (σ : Sentenceᵢ L) [T.Presentation 𝚺 1] :
    (Insert.insert σ T).Presentation 𝚺 1 := inferInstanceAs (({σ} ∪ T).Presentation 𝚺 1)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
@[simp, grind =]
lemma models_formula_union_iff [T.Presentation 𝚺 1] [U.Presentation 𝚺 1] {a : V} :
    V ⊧/![a] (formula (T ∪ U)).val ↔ V ⊧/![a] (formula T).val ∨ V ⊧/![a] (formula U).val := by
  change V ⊧/![a] (formula T ⋎ formula U).val ↔ _
  rw [Bounding.HierarchySymbol.Semiformula.val_or, LogicalConnective.HomClass.map_or]
  rfl

@[simp, grind =]
lemma models_formula_insert_iff (σ : Sentenceᵢ L) [T.Presentation 𝚺 1] {a : V} :
    V ⊧/![a] (formula (Insert.insert σ T)).val ↔ a = ⌜σ⌝ ∨ V ⊧/![a] (formula T).val := by
  apply models_formula_union_iff.trans
  exact or_congr_left (by simp [formula, Sentenceᵢ.quote_eq_encode])

end Presentation

end FFL.FirstOrder.Theoryᵢ
