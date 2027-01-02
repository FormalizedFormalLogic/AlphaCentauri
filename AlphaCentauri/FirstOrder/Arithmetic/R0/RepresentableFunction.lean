module

public import AlphaCentauri.FirstOrder.Arithmetic.R0.Representation
public import Foundation.Meta.ClProver

/-!
# Functions representable in theories of arithmetic

- [Kay91]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open Arithmetic FFL.Entailment ORingStructure

/-- The formula `φ(x, y)` represents the function `f` in `T`.
- [Kay91] -/
def ArithmeticTheory.Represents (T : ArithmeticTheory) (φ : ArithmeticSemisentence 2)
    (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, T ⊢ “∀ y, !φ ↑n y ↔ y = ↑(f n)”

variable {T : ArithmeticTheory} {φ : ArithmeticSemisentence 2} {f : ℕ → ℕ} {n m : ℕ}

namespace ArithmeticTheory

lemma represents_iff [𝗘𝗤 ℒₒᵣ ⪯ T] :
    T.Represents φ f ↔ ∀ n : ℕ, T ⊢ “∃! y, !φ ↑n y” ∧ T ⊢ “!φ ↑n ↑(f n)” := by
  apply forall_congr'
  intro n
  constructor
  · intro h
    have h₁ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* T] :
        ∀ y : V, V ⊧/![numeral n, y] φ ↔ y = numeral (f n) := by
      simpa using models_of_provable (M := V) inferInstance h
    constructor <;>
    · apply complete.{0}
      intro V _ _
      simp [h₁ V]
  · rintro ⟨h₁, h₂⟩
    apply complete.{0}
    intro V _ _
    have h₃ : ∃! y : V, V ⊧/![numeral n, y] φ := by
      simpa using models_of_provable (M := V) inferInstance h₁
    have h₄ : V ⊧/![numeral n, numeral (f n)] φ := by
      simpa using models_of_provable (M := V) inferInstance h₂
    suffices ∀ y : V, V ⊧/![numeral n, y] φ ↔ y = numeral (f n) by simpa using this
    exact fun y ↦ ⟨fun hy ↦ h₃.unique hy h₄, fun hy ↦ hy ▸ h₄⟩

namespace Represents

variable [𝗥₀ ⪯ T] (h : T.Represents φ f)

include h

lemma provable (n : ℕ) : T ⊢ “!φ ↑n ↑(f n)” :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗥₀) inferInstance inferInstance
  (represents_iff.mp h n).2

lemma provable_neg (hm : f n ≠ m) : T ⊢ “¬!φ ↑n ↑m” := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗥₀) inferInstance inferInstance
  apply complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗥₀ := ModelsTheory.of_provably_subtheory V 𝗥₀ T inferInstance
  have h₁ : ∀ y : V, V ⊧/![numeral n, y] φ ↔ y = numeral (f n) := by
    simpa using models_of_provable (M := V) inferInstance (h n)
  simpa [h₁] using hm.symm

variable [Consistent T]

lemma provable_iff : T ⊢ “!φ ↑n ↑m” ↔ f n = m := by
  constructor
  · intro h₁
    by_contra hm
    have h₂ := h.provable_neg hm
    exact Consistent.not_bot (𝓢 := T) <| by cl_prover [h₁, h₂]
  · rintro rfl
    exact h.provable n

/-- A function representable in a consistent r.e. extension of `𝗥₀` is computable.
- [Kay91] -/
theorem computable [T.RE] : Computable f := by
  apply ComputablePred.of_graph_rePred
  have h₁ : Computable fun p : ℕ × ℕ ↦ (“!φ ↑p.1 ↑p.2” : ArithmeticSentence) :=
    (Sentence.computable₂_subst_numeral.comp
      (Sentence.computable₂_subst_numeral_params.comp (.const φ) .fst) .snd).of_eq <| by
        intro p
        simp only [← TransitiveRewriting.comp_app]
        congr 2
        ext x
        · cases x using Fin.cases <;> simp [Rew.comp_app]
        · exact x.elim
  exact (Theory.rePred_theory.comp h₁).of_eq fun p ↦ h.provable_iff.trans eq_comm

end Represents

end ArithmeticTheory

namespace Arithmetic

instance : 𝗣𝗔⁻.RE := .ofFinite PeanoMinus.finite

variable [𝗥₀ ⪯ T]

section

variable [T.RE] [Consistent T]

/-- The functions representable in a consistent r.e. extension of `𝗥₀` are the computable ones.
- [Kay91] -/
theorem exists_represents_iff_computable : (∃ φ, T.Represents φ f) ↔ Computable f :=
  ⟨fun ⟨_, h⟩ ↦ h.computable, fun h ↦ ⟨_, fun n ↦ WeakerThan.pbl <| sigma1Representation_spec h n⟩⟩

/-- A function representable in a consistent r.e. extension of `𝗥₀` is represented in it by a `𝚺ᴬ₁`
formula.
- [Kay91] -/
theorem exists_represents_iff_sigma1 :
    (∃ φ, T.Represents φ f) ↔ ∃ φ, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 φ ∧ T.Represents φ f := by
  constructor
  · rintro ⟨φ, h⟩
    use (sigma1Representation f).val
    and_intros
    · apply Bounding.PrenexHierarchy.exs
      apply Bounding.PrenexHierarchy.zero_iff.mpr
      simp
    · intro n
      exact WeakerThan.pbl <| sigma1Representation_spec h.computable n
  · rintro ⟨φ, -, h⟩
    exact ⟨φ, h⟩

end

/-- A function is representable in an extension of `𝗥₀` if and only if its graph is.
- [Kay91] -/
theorem exists_represents_iff_graph :
    (∃ φ, T.Represents φ f) ↔ ∃ ψ : ArithmeticSemisentence 2, ∀ n m : ℕ,
      (f n = m → T ⊢ “!ψ ↑n ↑m”) ∧ (f n ≠ m → T ⊢ “¬!ψ ↑n ↑m”) := by
  constructor
  · rintro ⟨φ, h⟩
    exact ⟨φ, fun n _ ↦ ⟨fun hm ↦ hm ▸ h.provable n, h.provable_neg⟩⟩
  · rintro ⟨ψ, h⟩
    let φ : ArithmeticSemisentence 2 := “x y. !ψ x y ∧ ∀ z, !cobhamLTDef z y → ¬!ψ x z”
    use φ
    intro n
    have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗥₀) inferInstance inferInstance
    apply complete.{0}
    intro V _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗥₀ := ModelsTheory.of_provably_subtheory V 𝗥₀ T inferInstance
    have h₁ (m : ℕ) : V ⊧/![numeral n, numeral m] ψ ↔ m = f n := by
      by_cases hm : f n = m
      · simpa [hm] using models_of_provable (M := V) inferInstance ((h n m).1 hm)
      · simpa [Ne.symm hm] using models_of_provable (M := V) inferInstance ((h n m).2 hm)
    suffices ∀ y : V, V ⊧/![numeral n, y] φ ↔ y = numeral (f n) by simpa using this
    intro y
    suffices V ⊧/![numeral n, y] ψ ∧ (∀ z, z <ᶜ y → ¬V ⊧/![numeral n, z] ψ) ↔
        y = numeral (f n) by simpa [φ] using this
    constructor
    · rintro ⟨hy, h₂⟩
      rcases cobhamLE_numeral_or (x := y) (f n) with h₃ | h₃
      · obtain ⟨i, -, rfl⟩ := eq_numeral_of_cobhamLE_numeral h₃
        rw [(h₁ i).mp hy]
      · by_contra hne
        exact h₂ _ ⟨h₃, Ne.symm hne⟩ <| (h₁ _).mpr rfl
    · rintro rfl
      use (h₁ _).mpr rfl
      intro z hz
      obtain ⟨i, hi, rfl⟩ := cobhamLT_numeral_iff_exists.mp hz
      simpa [h₁] using hi.ne

end Arithmetic

end FFL.FirstOrder
