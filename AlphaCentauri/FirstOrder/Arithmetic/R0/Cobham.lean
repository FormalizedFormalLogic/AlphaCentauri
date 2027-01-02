module

public import Foundation.FirstOrder.Arithmetic.Definability.Definable
public import Foundation.FirstOrder.Arithmetic.R0.Cobham

/-!
# Cobham's order on models of `𝗥₀`

Definability of Cobham's order, and `𝚺ᴬ₁` representations of computable functions in `𝗥₀`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open ORingStructure
open scoped FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V]

instance isRegular_definable : 𝚺ᴬ₀-Predicate[V] IsRegular := isRegular_defined.to_definable

instance cobhamLE_definable : 𝚺ᴬ₀-Relation[V] CobhamLE := cobhamLE_defined.to_definable

instance cobhamLT_definable : 𝚺ᴬ₀-Relation[V] CobhamLT := cobhamLT_defined.to_definable

@[simp, grind =]
lemma nat_cobhamLE_iff {m n : ℕ} : m ≤ᶜ n ↔ m ≤ n := by
  simpa using numeral_cobhamLE_numeral_iff (V := ℕ) (k := m) (n := n)

section representation

variable {f : ℕ → ℕ}

/-- A `𝚺ᴬ₁` formula that represents the computable function `f` in `𝗥₀`. -/
noncomputable def sigma1Representation (f : ℕ → ℕ) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “x y. ∃ w, !isRegularDef w ∧ y < w ∧ (∃ v < w, !(deltaZeroGraph f) x y v) ∧
    ∀ z < w, ∀ u < w, !(deltaZeroGraph f) x z u → y = z”

lemma sigma1Representation_spec (hf : Computable f) (n : ℕ) :
    𝗥₀ ⊢ “∀ y, !(sigma1Representation f).val ↑n y ↔ y = ↑(f n)” := by
  apply complete.{0}
  intro V _ _
  have hφ := deltaZeroGraph_spec hf
  obtain ⟨k, hk⟩ := (hφ n (f n)).mp rfl
  have h₁ (i j : ℕ) :
      V ⊧/![numeral n, numeral i, numeral j] (deltaZeroGraph f).val ↔
        ℕ ⊧/![n, i, j] (deltaZeroGraph f).val := by
    simpa using R0.models_iff_of_Sigma0 (M := V) (by simp) (bv := ![n, i, j])
  have h₂ (i j : ℕ) (h : V ⊧/![numeral n, numeral i, numeral j] (deltaZeroGraph f).val) :
      i = f n := (hφ n i).mpr ⟨j, (h₁ i j).mp h⟩
  suffices ∀ y : V, V ⊧/![numeral n, y] (sigma1Representation f).val ↔ y = numeral (f n) by
    simpa using this
  intro y
  suffices (∃ w, IsRegular w ∧ y < w ∧ (∃ v < w, V ⊧/![numeral n, y, v] (deltaZeroGraph f).val) ∧
      ∀ z < w, ∀ u < w, V ⊧/![numeral n, z, u] (deltaZeroGraph f).val → y = z) ↔
        y = numeral (f n) by
    simpa [sigma1Representation] using this
  constructor
  · rintro ⟨w, hw, hyw, ⟨v, hvw, hv⟩, huniq⟩
    have h₃ (m : ℕ) (hm : w = numeral m) : y = numeral (f n) := by
      subst hm
      obtain ⟨i, rfl⟩ := lt_numeral_iff.mp hyw
      obtain ⟨j, rfl⟩ := lt_numeral_iff.mp hvw
      rw [h₂ i j hv]
    rcases exists_eq_numeral_or_numeral_le_of_isRegular hw (f n) with ⟨i, _, hi⟩ | hi | hi
    · exact h₃ i hi
    · exact h₃ _ hi.symm
    rcases exists_eq_numeral_or_numeral_le_of_isRegular hw k with ⟨j, _, hj⟩ | hj | hj
    · exact h₃ j hj
    · exact h₃ _ hj.symm
    exact huniq _ hi _ hj <| (h₁ _ _).mpr hk
  · rintro rfl
    use numeral (f n + k + 1)
    and_intros
    · exact isRegular_numeral _
    · exact numeral_lt_numeral_iff.mpr <| by omega
    · exact ⟨numeral k, numeral_lt_numeral_iff.mpr <| by omega, (h₁ _ _).mpr hk⟩
    · intro z hz u hu hzu
      obtain ⟨i, rfl⟩ := lt_numeral_iff.mp hz
      obtain ⟨j, rfl⟩ := lt_numeral_iff.mp hu
      rw [h₂ i j hzu]

end representation

end FFL.FirstOrder.Arithmetic
