module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.KleeneApplication
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Conservativity
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.BinderNotation

/-!
# Kleene application in `𝗛𝗔`

`𝗛𝗔` proves the intuitionistic readings of the properties of application: it is functional, it
enumerates the `𝚺ᴬ₁`-definable partial functions, the s-m-n theorem, and the recursion theorem.

- [TvD88]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bootstrapping Theoryᵢ

theorem provable_kleeneApp_functional :
    𝗛𝗔 ⊢ ᵢ“∀ e x u u', !kleeneApp.valⁱ e x u → !kleeneApp.valⁱ e x u' → u = u'” := by
  have h := provable_imp_of_models (k := 4)
    (φ := “u' u x e. !kleeneApp.val e x u ∧ !kleeneApp.val e x u'”) (ψ := “u' u x e. u = u'”)
    (by simp) fun M _ _ v ↦ by simpa using KleeneApp.functional
  have h' := provable_allClosure_imp_imp_iff.mp h
  simpa [Semiformula.toIntuitionistic_rew, allClosure, Rewriting.subst, Semiformula.Operator.eq_def]
    using h'

section

variable (θ : 𝚺ᴬ₁.Semisentence 2)

theorem provable_kleeneApp_kleeneIndex_imp :
    𝗛𝗔 ⊢ ᵢ“∀ x u, !kleeneApp.valⁱ ↑(kleeneIndex θ) x u → !θ.valⁱ x u” := by
  have h := provable_imp_of_models (k := 2)
    (φ := “u x. !kleeneApp.val ↑(kleeneIndex θ) x u”) (ψ := “u x. !θ.val x u”)
    (by simp) fun M _ _ v ↦ by simpa using KleeneApp.of_kleeneIndex
  simp only [Semiformula.toIntuitionistic_rew] at h
  exact h

theorem provable_exists_kleeneApp_kleeneIndex_iff :
    𝗛𝗔 ⊢ ᵢ“∀ x, (∃ u, !kleeneApp.valⁱ ↑(kleeneIndex θ) x u) ↔ ∃ u, !θ.valⁱ x u” := by
  have h := provable_iff_of_models (k := 1)
    (φ := “x. ∃ u, !kleeneApp.val ↑(kleeneIndex θ) x u”) (ψ := “x. ∃ u, !θ.val x u”)
    (by simp) (by simp) fun M _ _ v ↦ by simp
  simp only [Semiformula.toIntuitionistic_exs, Semiformula.toIntuitionistic_rew] at h
  exact h

variable {θ}

/-- If `𝗜𝚺₁` proves that `θ` is functional, then `𝗛𝗔` proves that `θ` is the graph of the partial
function with its index. -/
theorem provable_kleeneApp_kleeneIndex_iff
    (h : 𝗜𝚺₁ ⊢ “∀ x u u', !θ.val x u → !θ.val x u' → u = u'”) :
    𝗛𝗔 ⊢ ᵢ“∀ x u, !kleeneApp.valⁱ ↑(kleeneIndex θ) x u ↔ !θ.valⁱ x u” := by
  have h := provable_iff_of_models (k := 2)
    (φ := “u x. !kleeneApp.val ↑(kleeneIndex θ) x u”) (ψ := “u x. !θ.val x u”)
    (by simp) (by simp) fun M _ _ v ↦ by
      have hM : ∀ x u u' : M, M ⊧/![x, u] θ.val → M ⊧/![x, u'] θ.val → u = u' := by
        simpa [models_iff] using models_of_provable (M := M) inferInstance h
      simpa using kleeneApp_kleeneIndex_iff (hM (v 1))
  simp only [Semiformula.toIntuitionistic_rew] at h
  exact h

end

theorem provable_exists_kleeneSmn : 𝗛𝗔 ⊢ ᵢ“∀ e y, ∃ z, !kleeneSmnDef.valⁱ z e y” := by
  have h := provable_of_models (k := 2) (ψ := “y e. ∃ z, !kleeneSmnDef.val z e y”)
    (by simp) fun M _ _ v ↦ by simp
  simp only [Semiformula.toIntuitionistic_exs, Semiformula.toIntuitionistic_rew] at h
  exact h

/-- The s-m-n theorem in `𝗛𝗔`.

- [TvD88] -/
theorem provable_kleeneApp_kleeneSmn_iff :
    𝗛𝗔 ⊢ ᵢ“∀ e y x u z p, !kleeneSmnDef.valⁱ z e y → !pairDef.valⁱ p y x →
      (!kleeneApp.valⁱ z x u ↔ !kleeneApp.valⁱ e p u)” := by
  let χ : ArithmeticSemisentence 6 := “p z u x y e. !kleeneSmnDef.val z e y ∧ !pairDef.val p y x”
  let φ : ArithmeticSemisentence 6 := “p z u x y e. !kleeneApp.val z x u”
  let ψ : ArithmeticSemisentence 6 := “p z u x y e. !kleeneApp.val e p u”
  have h₁ : 𝗛𝗔 ⊢ ∀¹* ((χ ⋏ φ)ⁱ 🡒 ψⁱ) := provable_imp_of_models (by simp [ψ]) fun M _ _ v ↦ by
    simp +contextual [χ, φ, ψ, kleeneApp_kleeneSmn_iff]
  have h₂ : 𝗛𝗔 ⊢ ∀¹* ((χ ⋏ ψ)ⁱ 🡒 φⁱ) := provable_imp_of_models (by simp [φ]) fun M _ _ v ↦ by
    simp +contextual [χ, φ, ψ, kleeneApp_kleeneSmn_iff]
  have h : 𝗛𝗔 ⊢ ∀¹* (χⁱ 🡒 (φⁱ 🡘 ψⁱ)) := provable_allClosure_imp_and_iff.mpr
    ⟨provable_allClosure_imp_imp_iff.mp h₁, provable_allClosure_imp_imp_iff.mp h₂⟩
  simp only [χ, φ, ψ, Semiformula.toIntuitionistic_and, Semiformula.toIntuitionistic_rew] at h
  exact provable_allClosure_imp_imp_iff.mp h

section

variable (θ : 𝚺ᴬ₁.Semisentence 3)

theorem provable_kleeneApp_kleeneRecursionIndex_imp :
    𝗛𝗔 ⊢ ᵢ“∀ x u, !kleeneApp.valⁱ ↑(kleeneRecursionIndex θ) x u →
      !θ.valⁱ ↑(kleeneRecursionIndex θ) x u” := by
  have h := provable_imp_of_models (k := 2)
    (φ := “u x. !kleeneApp.val ↑(kleeneRecursionIndex θ) x u”)
    (ψ := “u x. !θ.val ↑(kleeneRecursionIndex θ) x u”)
    (by simp) fun M _ _ v ↦ by simpa using KleeneApp.of_kleeneRecursionIndex
  simp only [Semiformula.toIntuitionistic_rew] at h
  exact h

/-- The recursion theorem in `𝗛𝗔`.

- [TvD88] -/
theorem provable_exists_kleeneApp_kleeneRecursionIndex_iff :
    𝗛𝗔 ⊢ ᵢ“∀ x, (∃ u, !kleeneApp.valⁱ ↑(kleeneRecursionIndex θ) x u) ↔
      ∃ u, !θ.valⁱ ↑(kleeneRecursionIndex θ) x u” := by
  have h := provable_iff_of_models (k := 1)
    (φ := “x. ∃ u, !kleeneApp.val ↑(kleeneRecursionIndex θ) x u”)
    (ψ := “x. ∃ u, !θ.val ↑(kleeneRecursionIndex θ) x u”)
    (by simp) (by simp) fun M _ _ v ↦ by simp
  simp only [Semiformula.toIntuitionistic_exs, Semiformula.toIntuitionistic_rew] at h
  exact h

end

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
