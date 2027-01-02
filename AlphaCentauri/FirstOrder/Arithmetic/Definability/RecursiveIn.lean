module

public import Foundation.FirstOrder.Arithmetic.HFS.Basic
public import Mathlib.Computability.RecursiveIn

/-!
# Definability of the functions recursive in a definable set
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private instance : ℒₒᵣ-function₁[M] pi₁ := Defined.to_definable ⟨pi₁_defined.df⟩

private instance : ℒₒᵣ-function₁[M] pi₂ := Defined.to_definable ⟨pi₂_defined.df⟩

private instance : ℒₒᵣ-function₂[M] pair := Defined.to_definable ⟨pair_defined.df⟩

private instance : ℒₒᵣ-relation[M] Membership.mem :=
  (Defined.to_definable ⟨bit_defined.df⟩ : ℒₒᵣ-relation[M] (· ∈ ·)).retraction ![1, 0]

private lemma exists_definable_prec {R S : M → M → Prop} (hR : ℒₒᵣ-relation R)
    (hS : ℒₒᵣ-relation S) {f g : ℕ →. ℕ} (hRf : ∀ n, ∀ m ∈ f n, ∀ y : M, R n y ↔ y = m)
    (hSg : ∀ n, ∀ m ∈ g n, ∀ y : M, S n y ↔ y = m) :
    ∃ Q : M → M → Prop, (ℒₒᵣ-relation Q) ∧
      ∀ a n, ∀ m ∈ (n.rec (f a) fun y IH ↦ IH >>= fun i ↦ g (Nat.pair a (Nat.pair y i)) : Part ℕ),
        ∀ y : M, Q (Nat.pair a n) y ↔ y = m := by
  -- `C x c` says that `c` is a set of pairs `⟪i, z⟫` each of which is justified by the recursion.
  obtain ⟨C, hC⟩ : ∃ C : M → M → Prop, ∀ x c, C x c ↔ (∀ z, ⟪0, z⟫ ∈ c → R x z) ∧
      ∀ i z, ⟪i + 1, z⟫ ∈ c → ∃ w, ⟪i, w⟫ ∈ c ∧ S ⟪x, ⟪i, w⟫⟫ z := ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hC' : ℒₒᵣ-relation C := by
    apply Language.Definable.of_iff _ fun _ ↦ hC _ _
    clear * - hR hS
    definability
  refine ⟨fun x y ↦ ∃ c, C (π₁ x) c ∧ ⟪π₂ x, y⟫ ∈ c, by definability, ?_⟩
  intro a n
  simp only [coe_pair_eq_pair_coe, pi₁_pair, pi₂_pair]
  suffices ∀ m ∈ (n.rec (f a) fun y IH ↦ IH >>= fun i ↦ g (Nat.pair a (Nat.pair y i)) : Part ℕ),
      (∃ c, C a c ∧ ⟪(n : M), (m : M)⟫ ∈ c) ∧ ∀ c y, C a c → ⟪(n : M), y⟫ ∈ c → y = m by
    intro m hm y
    obtain ⟨h, h'⟩ := this m hm
    exact ⟨fun ⟨c, hc, hy⟩ ↦ h' c y hc hy, fun hy ↦ hy ▸ h⟩
  induction n with
  | zero =>
    intro m hm
    and_intros
    · use {⟪0, (m : M)⟫}
      simp [hC, hRf a m hm]
    · intro c y hc hy
      exact (hRf a m hm y).mp <| ((hC _ _).mp hc).1 y (by simpa using hy)
  | succ n ih =>
    intro m hm
    obtain ⟨i, hi, hm⟩ := Part.mem_bind_iff.mp hm
    obtain ⟨⟨c, hc, hci⟩, h⟩ := ih i hi
    replace hSg := hSg _ m hm
    simp only [coe_pair_eq_pair_coe] at hSg
    and_intros
    · use insert ⟪(n : M) + 1, (m : M)⟫ c
      rw [hC] at hc ⊢
      obtain ⟨hc₀, hc₁⟩ := hc
      and_intros
      · intro z hz
        exact hc₀ z (by simpa using hz)
      · intro j z hz
        rcases mem_bitInsert_iff.mp hz with hz | hz
        · obtain ⟨rfl, rfl⟩ : j = n ∧ z = m := by simpa using hz
          exact ⟨i, by simp [hci], (hSg _).mpr rfl⟩
        · obtain ⟨w, hw, hwz⟩ := hc₁ j z hz
          exact ⟨w, by simp [hw], hwz⟩
      · simp
    · intro c y hc hy
      obtain ⟨w, hw, hwy⟩ := ((hC _ _).mp hc).2 n y (by simpa using hy)
      obtain rfl := h c w hc hw
      exact (hSg y).mp hwy

private lemma rfind_iff {R : M → M → Prop} {f : ℕ →. ℕ}
    (hRf : ∀ n, ∀ m ∈ f n, ∀ y : M, R n y ↔ y = m) {n m : ℕ}
    (hm : m ∈ Nat.rfind fun k ↦ (fun v ↦ v = 0) <$> f (Nat.pair n k)) (y : M) :
    (R ⟪(n : M), y⟫ 0 ∧ ∀ z < y, ¬R ⟪(n : M), z⟫ 0) ↔ y = m := by
  obtain ⟨h₀, h₁⟩ := Nat.mem_rfind.mp hm
  replace h₀ : R ⟪(n : M), (m : M)⟫ 0 := by
    obtain ⟨v, hv, hv0⟩ := (Part.mem_map_iff _).mp h₀
    rw [← coe_pair_eq_pair_coe, hRf _ v hv]
    simpa [eq_comm] using hv0
  replace h₁ : ∀ z < (m : M), ¬R ⟪(n : M), z⟫ 0 := by
    intro z hz
    obtain ⟨k, rfl⟩ := eq_nat_of_lt_nat hz
    obtain ⟨v, hv, hv0⟩ := (Part.mem_map_iff _).mp (h₁ (by simpa using hz))
    rw [← coe_pair_eq_pair_coe, hRf _ v hv]
    simpa [eq_comm] using hv0
  constructor
  · rintro ⟨hy, hlt⟩
    rcases lt_trichotomy y m with h | h | h
    · exact (h₁ y h hy).elim
    · exact h
    · exact (hlt m h h₀).elim
  · rintro rfl
    exact ⟨h₀, h₁⟩

/-- A partial function recursive in the set of the standard numbers satisfying a predicate definable
with parameters is given, where it is defined, by a relation definable with parameters. -/
theorem exists_definable_of_recursiveIn {P : M → Prop} (hP : ℒₒᵣ-predicate P) {f : ℕ →. ℕ}
    (hf : Nat.RecursiveIn {(({n : ℕ | P n}.indicator 1 : ℕ → ℕ) : ℕ →. ℕ)} f) :
    ∃ R : M → M → Prop, (ℒₒᵣ-relation R) ∧ ∀ n, ∀ m ∈ f n, ∀ y : M, R n y ↔ y = m := by
  have h (n : ℕ) : π₁ (n : M) = n.unpair.1 ∧ π₂ (n : M) = n.unpair.2 := by
    rw [← n.pair_unpair, coe_pair_eq_pair_coe]
    simp
  induction hf with
  | zero =>
    refine ⟨fun _ y ↦ y = 0, by definability, ?_⟩
    intro n m hm
    simp [Part.mem_some_iff.mp hm]
  | succ =>
    refine ⟨fun x y ↦ y = x + 1, by definability, ?_⟩
    simp
  | left =>
    refine ⟨fun x y ↦ y = π₁ x, by definability, ?_⟩
    simp [h]
  | right =>
    refine ⟨fun x y ↦ y = π₂ x, by definability, ?_⟩
    simp [h]
  | oracle g hg =>
    obtain rfl := hg
    refine ⟨fun x y ↦ (P x ∧ y = 1) ∨ (¬P x ∧ y = 0), by definability, ?_⟩
    intro n
    by_cases h : P n <;> simp [h]
  | @pair f g _ _ ihf ihg =>
    obtain ⟨R, hR, hRf⟩ := ihf
    obtain ⟨S, hS, hSg⟩ := ihg
    refine ⟨fun x y ↦ R x (π₁ y) ∧ S x (π₂ y), by definability, ?_⟩
    intro n m hm y
    obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ∈ f n, ∃ b ∈ g n, Nat.pair a b = m := by
      simpa [Seq.seq] using hm
    obtain ⟨u, v, rfl⟩ : ∃ u v, y = ⟪u, v⟫ := ⟨π₁ y, π₂ y, by simp⟩
    simp [hRf n a ha, hSg n b hb, coe_pair_eq_pair_coe]
  | @comp f g _ _ ihf ihg =>
    obtain ⟨R, hR, hRf⟩ := ihf
    obtain ⟨S, hS, hSg⟩ := ihg
    refine ⟨fun x y ↦ ∃ z, S x z ∧ R z y, by definability, ?_⟩
    intro n m hm y
    obtain ⟨a, ha, hm⟩ := Part.mem_bind_iff.mp hm
    simp [hSg n a ha, hRf a m hm]
  | prec _ _ ihf ihg =>
    obtain ⟨R, hR, hRf⟩ := ihf
    obtain ⟨S, hS, hSg⟩ := ihg
    obtain ⟨Q, hQ, h⟩ := exists_definable_prec hR hS hRf hSg
    refine ⟨Q, hQ, ?_⟩
    intro n m hm
    simpa using h n.unpair.1 n.unpair.2 m hm
  | rfind _ ih =>
    obtain ⟨R, hR, hRf⟩ := ih
    exact ⟨fun x y ↦ R ⟪x, y⟫ 0 ∧ ∀ z < y, ¬R ⟪x, z⟫ 0, by definability,
      fun _ _ ↦ rfind_iff hRf⟩

end FFL.FirstOrder.Arithmetic
