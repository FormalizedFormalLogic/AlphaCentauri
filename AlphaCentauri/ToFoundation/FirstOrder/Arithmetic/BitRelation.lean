module

public import Foundation.FirstOrder.Arithmetic.Exponential

/-!
# Binary digits through the graph of exponentiation

Binary digits in models of $\mathsf{I}\Sigma_0$, where $2^i$ need not exist.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {a c e i y z : V}

/-- The `i`-th binary digit of `a` is one. -/
def BitRelation (i a : V) : Prop := ∃ z ≤ a, Exponential i z ∧ LenBit z a

instance bitRelation_defined : 𝚺ᴬ₀-Relation (BitRelation : V → V → Prop) via bitDef :=
  .mk fun v ↦ by simp [bitDef, expDef, BitRelation]

instance bitRelation_definable : 𝚺ᴬ₀-Relation (BitRelation : V → V → Prop) :=
  bitRelation_defined.to_definable

lemma Exponential.bitRelation_iff (h : Exponential i z) : BitRelation i a ↔ LenBit z a := by
  constructor
  · rintro ⟨z', -, h', hb⟩
    rwa [h.uniq h']
  · intro hb
    use z
    exact ⟨hb.le, h, hb⟩

lemma bitRelation_add_of_lt (hz : Exponential c z) (he : e < c) :
    BitRelation e (a + z) ↔ BitRelation e a := by
  constructor
  · rintro ⟨z', -, h', hb⟩
    exact h'.bitRelation_iff.mpr <|
      (LenBit.add_pow2 h'.range_pow2 hz.range_pow2 (h'.monotone hz he)).mp hb
  · rintro ⟨z', -, h', hb⟩
    exact h'.bitRelation_iff.mpr <|
      (LenBit.add_pow2 h'.range_pow2 hz.range_pow2 (h'.monotone hz he)).mpr hb

/-- Bounded comprehension below a number that has an exponential. -/
lemma exists_code_of_exponential {P : V → Prop} (hP : 𝚺ᴬ₀.DefinablePred P)
    (h : Exponential c y) : ∃ w < y, ∀ e < c, BitRelation e w ↔ P e := by
  have key : ∀ c' ≤ c, ∃ z ≤ y, Exponential c' z ∧ ∃ w < z, ∀ e < c', BitRelation e w ↔ P e := by
    intro c'
    induction c' using ISigma0.succ_induction
    · definability
    case zero =>
      intro _
      use 1
      and_intros
      · exact pos_iff_one_le.mp h.range_pos
      · simp
      · use 0
        simp
    case succ c' ih =>
      intro hc
      obtain ⟨z, -, hz, w, hw, hwP⟩ := ih (le_trans le_self_add hc)
      have hz₂ : Exponential (c' + 1) (2 * z) := Exponential.exponential_succ_mul_two.mpr hz
      have hnot : ¬BitRelation c' w := hz.bitRelation_iff.not.mpr (not_lenbit_of_lt hw)
      use 2 * z
      and_intros
      · exact Exponential.monotone_le hz₂ h hc
      · exact hz₂
      by_cases hp : P c'
      · use w + z
        constructor
        · simpa [two_mul] using hw
        intro e he
        rcases (lt_succ_iff_le.mp he).lt_or_eq with he | rfl
        · rw [bitRelation_add_of_lt hz he, hwP e he]
        · simpa [hp] using hz.bitRelation_iff.mpr (LenBit.add_self hw)
      · use w
        constructor
        · exact hw.trans_le le_two_mul_left
        intro e he
        rcases (lt_succ_iff_le.mp he).lt_or_eq with he | rfl
        · exact hwP e he
        · simp [hp, hnot]
  obtain ⟨z, -, hz, w, hw, hwP⟩ := key c le_rfl
  use w
  exact ⟨hz.uniq h ▸ hw, hwP⟩

end FFL.FirstOrder.Arithmetic
