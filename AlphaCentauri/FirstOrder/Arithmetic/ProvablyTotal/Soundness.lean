module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import AlphaCentauri.FirstOrder.Arithmetic.R0.Cobham
public import AlphaCentauri.ToMathlib.Computability.RE
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.CraigTrick
public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Foundation.FirstOrder.Incompleteness.Definability

/-!
# Provably total functions and `𝚺ᴬ₁`-soundness

- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment ORingStructure

variable {T : ArithmeticTheory} {f : ℕ → ℕ}

open Bootstrapping in
private lemma rePred_provable_totality [T.RE] : REPred fun φ : ArithmeticSemisentence 2 ↦
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ ∧ T ⊢ ∀¹ ∃¹ φ := by
  have h : Computable fun φ : ArithmeticSemisentence 2 ↦ (∀¹ ∃¹ φ : ArithmeticSentence) := by
    apply computable_iff_sigma1_simulate (f := fun x ↦ ^∀ ^∃ x) (by definability)
    intro φ
    simp [← Sentence.quote_eq_encode_nat, Sentence.quote_def, Semiformula.quote_def]
  exact (Sentence.computablePred_hierarchy 𝚺 1).to_re.and (Theory.rePred_theory.comp h)

/-- Some recursive function is not provably total in a `𝚺ᴬ₁`-sound r.e. theory.
- [Lin97] -/
theorem exists_computable_not_isProvablyTotalFunction₁ [T.RE]
    [T.SoundOnHierarchy 𝚺 1] : ∃ f : ℕ → ℕ, Computable f ∧ ¬T.IsProvablyTotalFunction₁ f := by
  let Y : Set (ArithmeticSemisentence 2) := {φ | ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ ∧ T ⊢ ∀¹ ∃¹ φ}
  have hY {f : ℕ → ℕ} : T.IsProvablyTotalFunction₁ f → ∃ φ ∈ Y, ∀ m n : ℕ,
      ℕ ⊧/![m, n] φ → m = f n := by
    rintro ⟨φ, h⟩
    have h₁ : T ⊢ ∀¹ ∃¹ φ.val := by
      apply Theory.Proof.complete <| consequence_iff'.{0, 0}.mpr _
      intro M _ _ _
      have h₂ := by simpa [functionality, Semiformula.existsUnique, Matrix.constant_eq_singleton]
        using models_of_provable (M := M) inferInstance h.provable_functionality
      simpa using fun x ↦ (h₂ ![x]).imp fun _ ↦ And.left
    use φ.val, ⟨φ.sigma_prop, h₁⟩
    intro m n hm
    simpa using h.graph_iff.mp hm
  rcases Y.eq_empty_or_nonempty with hY' | hY'
  · exact ⟨id, .id, fun h ↦ by simpa [hY'] using hY h⟩
  obtain ⟨e, he, hYe⟩ := (rePred_iff_exists_computable_range hY').mp rePred_provable_totality
  have heY (n : ℕ) : e n ∈ Y := hYe ▸ Set.mem_range_self n
  let σ (n m : ℕ) : ArithmeticSentence := ((Rew.subst (↑m :> fun i ↦ #i)) ▹ e n)/[n]
  have hσ (n m : ℕ) : 𝗣𝗔 ⊢ σ n m ↔ ℕ ⊧/![m, n] (e n) := by
    have h₁ : ℕ↓[ℒₒᵣ] ⊧ σ n m ↔ ℕ ⊧/![m, n] (e n) := by
      simp [σ, Matrix.constant_eq_singleton]
    exact (sigma_one_completeness_iff (by simp [σ, (heY n).1])).symm.trans h₁
  obtain ⟨c, hc, H⟩ := REPred.exists_partrec (p := fun x : ℕ × ℕ ↦ 𝗣𝗔 ⊢ σ x.1 x.2) <|
    Theory.rePred_theory.comp <| Sentence.computable₂_subst_numeral.comp
      (Sentence.computable₂_subst_numeral_params.comp (he.comp .fst) .snd) .fst
  have hdom (n : ℕ) : (c n).Dom := by
    apply (H.2 n).mpr
    have h₁ : T ⊢ (∃¹ e n)/[n] := Theory.Proof.specialize _ _ ⨀ (heY n).2
    simpa [hσ, -Rewriting.app_exs, Matrix.constant_eq_singleton] using
      T.soundOnHierarchy 𝚺 1 h₁ (by simp [(heY n).1])
  use fun n ↦ (c n).get (hdom n) + 1
  constructor
  · exact Computable.succ.comp <| hc.of_eq_tot fun n ↦ Part.get_mem (hdom n)
  · intro h
    obtain ⟨φ, hφ, h⟩ := hY h
    obtain ⟨n, rfl⟩ : φ ∈ Set.range e := hYe ▸ hφ
    have := h _ n <| (hσ _ _).mp <| H.1 n _ <| Part.get_mem (hdom n)
    omega

/-- In an extension of `𝗕𝚺₁` which is not `𝚺ᴬ₁`-sound every recursive function is provably total.
- [Lin97] -/
theorem isProvablyTotalFunction₁_of_not_soundOnHierarchy [𝗕𝚺₁ ⪯ T] (hT : ¬T.SoundOnHierarchy 𝚺 1)
    (hf : Computable f) : T.IsProvablyTotalFunction₁ f := by
  obtain ⟨σ, h₁, h₂, h₃⟩ : ∃ σ, T ⊢ σ ∧ ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ ∧ ¬ℕ↓[ℒₒᵣ] ⊧ σ := by
    by_contra! h
    exact hT ⟨h _⟩
  apply ArithmeticTheory.isProvablyTotalFunction₁_iff.mpr
  use .mkSigma “y x. (∃ z, !(deltaZeroGraph f) x y z) ∨ !σ” (by simp [h₂])
  constructor
  · constructor
    intro v
    have h₄ : ¬σ.Evalb (M := ℕ) ![] := h₃
    simp [← deltaZeroGraph_spec hf, h₄]
  · have : 𝗘𝗤 ℒₒᵣ ⪯ T := eq_weakerThan_of_BSigma (n := 1)
    apply complete.{0}
    intro V _ _
    have : V↓[ℒₒᵣ] ⊧ σ := models_of_provable inferInstance h₁
    replace this : σ.Evalb (M := V) ![] := this
    apply (models_totality _).mpr
    simp [this]

/-- For every recursive function `f` there is a formula, not necessarily `𝚺ᴬ₁`, which represents `f`
in `𝗥₀` and which defines a total function provably in `𝗥₀`.
- [Lin97] -/
theorem exists_total_representation (hf : Computable f) :
    ∃ δ : ArithmeticSemisentence 2, (∀ n : ℕ, 𝗥₀ ⊢ “∀ y, !δ ↑n y ↔ y = ↑(f n)”) ∧
      𝗥₀ ⊢ “∀ x, ∃ y, ∀ z, !δ x z ↔ z = y” := by
  let φ := (sigma1Representation f).val
  let δ : ArithmeticSemisentence 2 :=
    “x y. (∀ z, !φ x z ↔ z = y) ∨ (¬∃ u, ∀ z, !φ x z ↔ z = u) ∧ y = 0”
  have hδ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗥₀] (x y : V) : V ⊧/![x, y] δ ↔
      (∀ z, V ⊧/![x, z] φ ↔ z = y) ∨ (¬∃ u, ∀ z, V ⊧/![x, z] φ ↔ z = u) ∧ y = 0 := by
    simp [δ]
  have hδ' {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗥₀] {x u : V}
      (hu : ∀ z, V ⊧/![x, z] φ ↔ z = u) (y : V) : V ⊧/![x, y] δ ↔ y = u := by
    rw [hδ]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact (hu y).mp <| (h y).mpr rfl
      · exact (h ⟨u, hu⟩).elim
    · rintro rfl
      exact .inl hu
  use δ
  constructor
  · intro n
    apply complete.{0}
    intro V _ _
    have h₁ : ∀ y : V, V ⊧/![numeral n, y] φ ↔ y = numeral (f n) := by
      simpa using models_of_provable (M := V) inferInstance (sigma1Representation_spec hf n)
    simpa using hδ' h₁
  · apply complete.{0}
    intro V _ _
    suffices ∀ x : V, ∃ y, ∀ z, V ⊧/![x, z] δ ↔ z = y by simpa using this
    intro x
    by_cases h : ∃ u, ∀ z, V ⊧/![x, z] φ ↔ z = u
    · obtain ⟨u, hu⟩ := h
      exact ⟨u, hδ' hu⟩
    · use 0
      intro z
      simp [hδ, not_exists.mp h]

end FFL.FirstOrder.Arithmetic
