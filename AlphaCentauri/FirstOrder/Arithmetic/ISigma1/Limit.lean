module

public import AlphaCentauri.FirstOrder.Arithmetic.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.Definability.PrenexDefinable
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv

/-!
# The limit lemma in `𝗜𝚺₁`

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma exists_limit_of_prenexDefinable {G : V → V}
    (hG : PrenexDefinable 𝚺 2 fun v : Fin 2 → V ↦ v 0 = G (v 1)) :
    ∃ F : V → V → V, (𝚺ᴬ₁-Function₂[V] F) ∧ ∀ x, ∃ s₀, ∀ s ≥ s₀, F x s = G x := by
  -- `R x w v`: `v` does not refute that the pair `w` consists of `G x` and a witness for it.
  obtain ⟨R, hR, hGR, hRG⟩ : ∃ R : V → V → V → Prop, 𝚫ᴬ₁.DefinableRel₃ R ∧
      (∀ x w, (∀ v, R x w v) → π₁ w = G x) ∧ ∀ x, ∃ w, ∀ v, R x w v := by
    obtain ⟨Q, hQ, hGQ⟩ := PrenexDefinable.sigma_succ_iff.mp hG
    obtain ⟨R, hR, hQR⟩ := PrenexDefinable.pi_succ_iff.mp hQ
    replace hR : 𝚫ᴬ₁.DefinableRel₄ fun v u y x ↦ R ![v, u, y, x] :=
      (PrenexDefinable.zero_iff.mp hR).of_zero.of_iff fun v ↦ by simp [← Matrix.fun_eq_vec_four]
    use fun x w v ↦ R ![v, π₂ w, π₁ w, x]
    and_intros
    · exact .comp₄ (P := fun v u y x ↦ R ![v, u, y, x]) (by definability) (by definability)
        (by definability) (by definability)
    · intro x w h
      simpa using (hGQ ![π₁ w, x]).mpr ⟨π₂ w, (hQR _).mpr h⟩
    · intro x
      obtain ⟨u, hu⟩ := (hGQ ![G x, x]).mp (by simp)
      use ⟪G x, u⟫
      intro v
      simpa using (hQR _).mp hu v
  obtain ⟨L, hL, hLR⟩ : ∃ L : V → V → V, (𝚺ᴬ₁-Function₂[V] L) ∧
      ∀ x s, IsLeastBelow (fun w ↦ ∀ v < s, R x w v) s (L x s) := by
    have hP : 𝚫ᴬ₁.DefinableRel fun a w ↦ ∀ v < π₂ a, R (π₁ a) w v := by definability
    use fun x s ↦ leastBelow (fun w ↦ ∀ v < π₂ ⟪x, s⟫, R (π₁ ⟪x, s⟫) w v) s
    constructor
    · exact (leastBelow_definable (hP := hP)).comp (by definability) (by definability)
    · intro x s
      simpa using isLeastBelow_leastBelow (P := fun w ↦ ∀ v < s, R x w v) (by definability) s
  use fun x s ↦ π₁ (L x s)
  constructor
  · definability
  · intro x
    obtain ⟨w₀, hw₀, hlt⟩ := InductionOnHierarchy.least_number 𝚷 1 (P := fun w ↦ ∀ v, R x w v)
      (by definability) (hRG x).choose_spec
    obtain ⟨b, hb⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) (n := 1)
      (R := fun w v ↦ ¬R x w v) (by definability) w₀ (by simpa using hlt)
    use max b (w₀ + 1)
    intro s hs
    have h₁ : IsLeastBelow (fun w ↦ ∀ v < s, R x w v) s w₀ := by
      left
      and_intros
      · exact lt_of_lt_of_le (lt_add_one w₀) <| (le_max_right _ _).trans hs
      · exact fun v _ ↦ hw₀ v
      · intro w hw h
        obtain ⟨v, hv, hRv⟩ := hb w hw
        exact hRv <| h v <| hv.trans_le <| (le_max_left _ _).trans hs
    rw [(hLR x s).unique h₁, hGR x w₀ hw₀]

private lemma iff_exists_forall_ge {P : V → Prop} {p : Prop} (h : ∃ s₀, ∀ s ≥ s₀, (P s ↔ p)) :
    p ↔ ∃ s₀, ∀ s ≥ s₀, P s := by
  obtain ⟨s₀, hs₀⟩ := h
  constructor
  · intro hp
    exact ⟨s₀, fun s hs ↦ (hs₀ s hs).mpr hp⟩
  · rintro ⟨s₁, hs₁⟩
    exact (hs₀ _ (le_max_left s₀ s₁)).mp <| hs₁ _ (le_max_right s₀ s₁)

/-- The limit lemma: a function has a prenex `𝚺ᴬ₂` graph iff it is the limit of a `𝚺ᴬ₁` function of
two arguments, that is, one that is eventually constant in the second argument.
- [HP98] -/
theorem prenexDefinable_iff_exists_limit {G : V → V} :
    PrenexDefinable 𝚺 2 (fun v : Fin 2 → V ↦ v 0 = G (v 1)) ↔
      ∃ F : V → V → V, (𝚺ᴬ₁-Function₂[V] F) ∧ ∀ x, ∃ s₀, ∀ s ≥ s₀, F x s = G x := by
  use exists_limit_of_prenexDefinable
  rintro ⟨F, hF, h⟩
  apply PrenexDefinable.sigma_succ_iff.mpr
  use fun v ↦ ∀ s ≥ v 0, F (v 2) s = v 1
  constructor
  · exact .of_definable (Γ := 𝚷) (Γ' := 𝚺) (by definability)
  · intro v
    obtain ⟨s₀, hs₀⟩ := h (v 1)
    exact iff_exists_forall_ge (P := fun s ↦ F (v 1) s = v 0)
      ⟨s₀, fun s hs ↦ by rw [hs₀ s hs, eq_comm]⟩

/-- The limit lemma for sets: a set is both prenex `𝚺ᴬ₂` and prenex `𝚷ᴬ₂` iff its characteristic
function is the limit of a `𝚺ᴬ₁` function with values `0` and `1`.
- [HP98] -/
theorem prenexDefinablePred_iff_exists_limit {P : V → Prop} :
    PrenexDefinablePred 𝚺 2 P ∧ PrenexDefinablePred 𝚷 2 P ↔
      ∃ F : V → V → V, (𝚺ᴬ₁-Function₂[V] F) ∧ (∀ x s, F x s = 0 ∨ F x s = 1) ∧
        ∀ x, ∃ s₀, ∀ s ≥ s₀, (F x s = 1 ↔ P x) := by
  classical
  constructor
  · rintro ⟨hσ, hπ⟩
    obtain ⟨Q, hQ, hPQ⟩ := PrenexDefinable.sigma_succ_iff.mp hσ
    obtain ⟨Q', hQ', hPQ'⟩ := PrenexDefinable.sigma_succ_iff.mp hπ.neg
    obtain ⟨F, hF, h⟩ := exists_limit_of_prenexDefinable (G := fun x ↦ if P x then 1 else 0) <| by
      apply PrenexDefinable.sigma_succ_iff.mpr
      use fun v ↦ (v 1 = 1 ∧ Q (v ∘ ![0, 2])) ∨ (v 1 = 0 ∧ Q' (v ∘ ![0, 2]))
      constructor
      · exact .of_definable (Γ := 𝚷) (Γ' := 𝚺) <|
          .or (.and (by definability) <| hQ.definable.retraction ![0, 2])
            (.and (by definability) <| hQ'.definable.retraction ![0, 2])
      · intro v
        have h₁ (u : V) : (u :> v) ∘ ![0, 2] = ![u, v 1] := by
          simp [Matrix.fun_eq_vec_two (_ ∘ _)]
        have h₂ : P (v 1) ↔ ∃ u, Q ![u, v 1] := hPQ ![v 1]
        have h₃ : ¬P (v 1) ↔ ∃ u, Q' ![u, v 1] := hPQ' ![v 1]
        by_cases hP : P (v 1) <;> simp [exists_or, h₁, ← h₂, ← h₃, hP]
    use fun x s ↦ min (F x s) 1
    and_intros
    · definability
    · intro x s
      rcases eq_zero_or_pos (F x s) with h | h
      · simp [h]
      · right
        exact min_eq_right <| pos_iff_one_le.mp h
    · intro x
      obtain ⟨s₀, hs₀⟩ := h x
      use s₀
      intro s hs
      by_cases hP : P x <;> simp [hs₀ s hs, hP]
  · rintro ⟨F, hF, -, h⟩
    constructor
    · exact PrenexDefinable.sigma_succ_iff.mpr ⟨fun v ↦ ∀ s ≥ v 0, F (v 1) s = 1,
        .of_definable (Γ := 𝚷) (Γ' := 𝚺) (by definability), fun v ↦ iff_exists_forall_ge (h (v 0))⟩
    · have : PrenexDefinablePred 𝚺 2 fun x ↦ ¬P x :=
        PrenexDefinable.sigma_succ_iff.mpr ⟨fun v ↦ ∀ s ≥ v 0, F (v 1) s ≠ 1,
          .of_definable (Γ := 𝚷) (Γ' := 𝚺) (by definability),
          fun v ↦ iff_exists_forall_ge <| (h (v 0)).imp fun _ hs₀ s hs ↦ (hs₀ s hs).not⟩
      exact this.neg.of_iff fun _ ↦ not_not.symm

end FFL.FirstOrder.Arithmetic
