module

public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

/-! # The theory $\mathsf{Q}^+$ -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

/-- $\mathsf{Q}^+$: $\mathsf{Q}$ together with the associativity and commutativity of addition,
left distributivity, and the associativity of multiplication. -/
abbrev RobinsonQPlus : ArithmeticTheory :=
  𝗤 ∪ {PeanoMinus.Axiom.addAssoc, PeanoMinus.Axiom.addComm, PeanoMinus.Axiom.distr,
    PeanoMinus.Axiom.mulAssoc}

@[inherit_doc]
notation "𝗤⁺" => RobinsonQPlus

namespace RobinsonQPlus

instance : 𝗤 ⪯ 𝗤⁺ := Entailment.WeakerThan.ofSubset Set.subset_union_left

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗤⁺ := Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗤) inferInstance

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗤⁺]

instance : M↓[ℒₒᵣ] ⊧* 𝗤 := models_of_subtheory (T := 𝗤) (U := 𝗤⁺) inferInstance

protected lemma add_assoc : ∀ x y z : M, (x + y) + z = x + (y + z) := by
  simpa [models_iff] using
    Theory.models M 𝗤⁺ (show PeanoMinus.Axiom.addAssoc ∈ 𝗤⁺ by simp)

protected lemma add_comm : ∀ x y : M, x + y = y + x := by
  simpa [models_iff] using
    Theory.models M 𝗤⁺ (show PeanoMinus.Axiom.addComm ∈ 𝗤⁺ by simp)

protected lemma mul_add : ∀ x y z : M, x * (y + z) = x * y + x * z := by
  simpa [models_iff] using
    Theory.models M 𝗤⁺ (show PeanoMinus.Axiom.distr ∈ 𝗤⁺ by simp)

protected lemma mul_assoc : ∀ x y z : M, (x * y) * z = x * (y * z) := by
  simpa [models_iff] using
    Theory.models M 𝗤⁺ (show PeanoMinus.Axiom.mulAssoc ∈ 𝗤⁺ by simp)

instance : Std.Associative (α := M) (· + ·) := ⟨RobinsonQPlus.add_assoc⟩

instance : Std.Commutative (α := M) (· + ·) := ⟨RobinsonQPlus.add_comm⟩

variable {x y z : M}

@[simp]
protected lemma zero_add (x : M) : 0 + x = x := by
  rw [RobinsonQPlus.add_comm, Arithmetic.add_zero]

@[simp]
protected lemma mul_one (x : M) : x * 1 = x := by
  rw [← zero_add_one, Arithmetic.mul_succ, Arithmetic.mul_zero, RobinsonQPlus.zero_add]

protected lemma lt_trans (h₁ : x < y) (h₂ : y < z) : x < z := by
  obtain ⟨c, rfl⟩ := Arithmetic.lt_def.mp h₁
  obtain ⟨d, rfl⟩ := Arithmetic.lt_def.mp h₂
  apply Arithmetic.lt_def.mpr
  use (c + 1) + d
  rw [← Arithmetic.add_succ]
  ac_rfl

protected lemma lt_succ_self (x : M) : x < x + 1 := by
  apply Arithmetic.lt_def.mpr
  use 0
  simp

protected lemma zero_lt_succ (x : M) : 0 < x + 1 := by
  apply Arithmetic.lt_def.mpr
  use x
  simp

protected lemma zero_eq_or_lt (x : M) : 0 = x ∨ 0 < x := by
  rcases zero_or_succ x with rfl | ⟨x, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr <| RobinsonQPlus.zero_lt_succ x

protected lemma lt_add_of_ne_zero (h : y ≠ 0) : x < x + y := by
  obtain ⟨c, rfl⟩ := exists_succ_of_ne_zero h
  apply Arithmetic.lt_def.mpr
  use c
  ac_rfl

protected lemma eq_or_lt_of_lt_succ (h : y < x + 1) : y = x ∨ y < x := by
  obtain ⟨c, hc⟩ := Arithmetic.lt_def.mp h
  rw [Arithmetic.add_succ] at hc
  rcases zero_or_succ c with rfl | ⟨c, rfl⟩
  · exact Or.inl <| by simpa using succ_inj hc
  · apply Or.inr
    apply Arithmetic.lt_def.mpr
    use c
    rw [← succ_inj hc]
    ac_rfl

protected lemma succ_eq_or_lt_of_lt (h : x < y) : x + 1 = y ∨ x + 1 < y := by
  obtain ⟨c, rfl⟩ := Arithmetic.lt_def.mp h
  rcases zero_or_succ c with rfl | ⟨c, rfl⟩
  · exact Or.inl <| by simp
  · apply Or.inr
    apply Arithmetic.lt_def.mpr
    use c
    ac_rfl

protected lemma add_lt_add_right (h : x < y) (z : M) : x + z < y + z := by
  obtain ⟨c, rfl⟩ := Arithmetic.lt_def.mp h
  apply Arithmetic.lt_def.mpr
  use c
  ac_rfl

protected lemma add_lt_add_left (h : x < y) (z : M) : z + x < z + y := by
  obtain ⟨c, rfl⟩ := Arithmetic.lt_def.mp h
  apply Arithmetic.lt_def.mpr
  use c
  ac_rfl

end RobinsonQPlus

instance models_RobinsonQPlus_of_models_PeanoMinus {M : Type*} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : M↓[ℒₒᵣ] ⊧* 𝗤⁺ := by
  simp only [Semantics.ModelsSet.union_iff]
  and_intros
  · infer_instance
  · simp [models_iff, add_comm, add_left_comm, mul_add, mul_assoc]

end FFL.FirstOrder.Arithmetic
