module

public import AlphaCentauri.ProvabilityLogic.Arithmetic.UniformSolovaySentences
public import AlphaCentauri.ProvabilityLogic.Kripke.Rank
public import Foundation.ProvabilityLogic.GL.Arithmetic

/-!
# Uniform arithmetical completeness of `𝐆𝐋`
-/

@[expose] public section

universe u

namespace FFL.FirstOrder.Arithmetic.CodedKripkeModel

open ProvabilityLogic Kripke Kripke.Model Kripke.Model.World

variable {α : Type u} [Encodable α]

/-- Forcing at the world coded by `w` in the coded Kripke model. -/
def Forces (w : ℕ) : ProvabilityLogic.Formula α → Prop
  | .atom a  => IsTrue w (Encodable.encode a)
  | .falsum  => False
  | .imp A B => Forces w A → Forces w B
  | .box A   => ∀ v, IsAccessible w v → Forces v A

lemma exists_forces_iff {κ : Type u} [Nonempty κ] (M : Model κ α) [M.IsFiniteGL] (x : M.World)
    (A : ProvabilityLogic.Formula α) : ∃ w, IsWorld w ∧ (Forces w A ↔ x ⊩ A) := by
  classical
  obtain ⟨e, he, hlt⟩ := M.exists_injective_lt_of_rel
  have : Fintype M.World := Fintype.ofFinite _
  let r : ℕ := (({p | p.1 ≺ p.2} : Finset (M.World × M.World)).image
    fun p ↦ ⟪e p.1, e p.2⟫).arithmetize
  let u : ℕ := (({p | p.1 ⊩ #p.2} : Finset (M.World × A.atoms)).image
    fun p ↦ ⟪e p.1, Encodable.encode p.2.1⟫).arithmetize
  have hr {p : ℕ} : p ∈ r ↔ ∃ y z, y ≺ z ∧ ⟪e y, e z⟫ = p := by simp [r]
  have hs : IsFrame r := by
    constructor
    · intro i j h
      obtain ⟨y, z, hyz, h⟩ := hr.mp h
      obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp h
      exact hlt hyz
    · intro i j k h₁ h₂
      obtain ⟨y, z, hyz, h₁⟩ := hr.mp h₁
      obtain ⟨z', w, hzw, h₂⟩ := hr.mp h₂
      obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp h₁
      obtain ⟨h, rfl⟩ := pair_ext_iff.mp h₂
      apply hr.mpr
      use y, w
      exact ⟨IsTrans.trans _ _ _ hyz (he h ▸ hzw), rfl⟩
  have hw (y : M.World) : IsWorld (⟪r, u, e y⟫ + 1) := by simpa [IsWorld] using hs
  have hrel (y : M.World) (v : ℕ) :
      IsAccessible (⟪r, u, e y⟫ + 1) v ↔ ∃ z, y ≺ z ∧ v = ⟪r, u, e z⟫ + 1 := by
    constructor
    · intro h
      rcases v with _ | v
      · exact absurd rfl h.ne_zero
      have hy := (hw y).ne_zero
      replace h₁ : r = π₁ v := by simpa using h.frame_eq hy
      replace h₂ : u = π₁ (π₂ v) := by simpa using h.valuation_eq hy
      replace h₃ : ⟪e y, π₂ (π₂ v)⟫ ∈ r := by simpa using h.index_mem hy
      obtain ⟨y', z, hyz, h⟩ := hr.mp h₃
      obtain ⟨h', h⟩ := pair_ext_iff.mp h
      use z
      and_intros
      · exact he h' ▸ hyz
      · rw [h, h₁, h₂, pair_unpair₃]
    · rintro ⟨z, hyz, rfl⟩
      exact ⟨hw z, by simp, by simp, by simpa using hr.mpr ⟨y, z, hyz, rfl⟩⟩
  have key (B : ProvabilityLogic.Formula α) (hB : B.atoms ⊆ A.atoms) (y : M.World) :
      Forces (⟪r, u, e y⟫ + 1) B ↔ y ⊩ B := by
    induction B generalizing y with
    | atom a =>
      have ha : a ∈ A.atoms := hB (by simp)
      simp [Forces, IsTrue, u, he.eq_iff, Encodable.encode_injective.eq_iff, ha]
    | falsum => simp [Forces]
    | imp B C ihB ihC =>
      simp only [Formula.atoms_imp, Finset.union_subset_iff] at hB
      simp [Forces, forces_imp, ihB hB.1, ihC hB.2, imp_iff_not_or]
    | box B ih =>
      simp only [Forces, forces_box, hrel, ← ih hB]
      grind
  use ⟪r, u, e x⟫ + 1
  exact ⟨hw x, key A subset_rfl x⟩

end FFL.FirstOrder.Arithmetic.CodedKripkeModel

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.ProvabilityAbstraction FirstOrder.Arithmetic
  FirstOrder.Arithmetic.Bootstrapping.UniformSolovaySentences Kripke Kripke.Model.World

variable {α : Type u} [Encodable α]

variable (T : ArithmeticTheory) [T.Δ₁]

/-- The realization sending the atom `a` to `(atomDef T)/[↑(encode a)]`. -/
noncomputable def uniformRealization : Realization α ℒₒᵣ :=
  ⟨fun a ↦ (atomDef T)/[↑(Encodable.encode a)]⟩

variable {T} [𝗜𝚺₁ ⪯ T]

lemma uniform_mainlemma {A : Formula α} {w : ℕ} (hw : w ≠ 0) :
    (CodedKripkeModel.Forces w A → T ⊢ T.uniformSolovay/[↑w] 🡒 uniformRealization T T A) ∧
      (¬CodedKripkeModel.Forces w A →
        T ⊢ T.uniformSolovay/[↑w] 🡒 ∼uniformRealization T T A) := by
  induction A generalizing w with
  | atom a =>
    exact ⟨provable_uniformSolovay_imp_atomDef T, provable_uniformSolovay_imp_not_atomDef T⟩
  | falsum =>
    constructor
    · rintro ⟨⟩
    · intro
      simp only [Formula.standardInterpret, Formula.interpret]
      cl_prover
  | imp A B ihA ihB => exact Formula.interpret_imp_of (ihA hw) (ihB hw)
  | box A ihA =>
    constructor
    · intro h
      have H : T ⊢ (succDef T)/[↑w] 🡒 uniformRealization T T A := by
        apply provable_succDef_imp T hw
        intro v hv
        exact (ihA hv.ne_zero).1 (h v hv)
      exact C_trans (provable_uniformSolovay_imp_box_succDef T hw) <|
        WeakerThan.pbl (T.standardProvability.mono H)
    · intro h
      obtain ⟨v, hv, hA⟩ :
          ∃ v, CodedKripkeModel.IsAccessible w v ∧ ¬CodedKripkeModel.Forces v A := by
        simpa [CodedKripkeModel.Forces] using h
      have H : T ⊢ uniformRealization T T A 🡒 ∼T.uniformSolovay/[↑v] :=
        CN_of_CN_right <| (ihA hv.ne_zero).2 hA
      exact C_trans (provable_uniformSolovay_imp_consistent T hv) <|
        contra <| WeakerThan.pbl (T.standardProvability.mono H)

/-- For a `𝚺₁`-sound theory `T`, `uniformRealization T` interprets exactly the theorems of `𝐆𝐋`
as theorems of `T`. -/
theorem Logic.GL.uniform_arithmetical_completeness [T.SoundOnHierarchy 𝚺 1] (A : Formula α) :
    T ⊢ uniformRealization T T A ↔ 𝐆𝐋 ⊢ A := by
  constructor
  · intro hA
    by_contra hGL
    obtain ⟨κ, _, M, _, hM⟩ :
        ∃ (κ : Type u) (_ : Nonempty κ) (M : Kripke.Model κ α) (_ : M.IsFiniteGL), ¬M ⊧ A := by
      simpa using Logic.GL.iff_valid_finite.not.mp hGL
    obtain ⟨x, hx⟩ : ∃ x : M.World, x ⊮ A := by simpa [Semantics.Models] using hM
    obtain ⟨w, hw, hwA⟩ := CodedKripkeModel.exists_forces_iff M x A
    exact unprovable_neg_uniformSolovay T hw <|
      CN_of_CN_right ((uniform_mainlemma hw.ne_zero).2 (hwA.not.mpr hx)) ⨀ hA
  · intro hA
    exact WeakerThan.pbl (Logic.GL.arithmetical_soundness hA)

end FFL.ProvabilityLogic

end
