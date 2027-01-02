module

public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Card

/-!
# The finite Ramsey theorem in models of `𝗜𝚺₁`

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## The bound -/

namespace RamseyBound

def blueprint : PR.Blueprint 2 where
  zero := .mkSigma “y z q. y = q”
  succ := .mkSigma “y ih n z q. ∃ e, !expDef e ih ∧ !expDef y ((z * e + 1) * (ih + 1))”

noncomputable def construction : PR.Construction V blueprint where
  zero v := v 1
  succ v _ ih := Exp.exp ((v 0 * Exp.exp ih + 1) * (ih + 1))
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

end RamseyBound

/-- A number of elements that is enough for a set to have, for every colouring of its `u`-element
subsets with `z` colours, a homogeneous subset with `q` elements. -/
noncomputable def ramseyBound (z q u : V) : V := RamseyBound.construction.result ![z, q] u

@[simp]
lemma ramseyBound_zero (z q : V) : ramseyBound z q 0 = q := by
  simp [ramseyBound, RamseyBound.construction]

@[simp]
lemma ramseyBound_succ (z q u : V) :
    ramseyBound z q (u + 1) =
      Exp.exp ((z * Exp.exp (ramseyBound z q u) + 1) * (ramseyBound z q u + 1)) := by
  simp [ramseyBound, RamseyBound.construction]

def ramseyBoundDef : 𝚺ᴬ₁.Semisentence 4 :=
  RamseyBound.blueprint.resultDef |>.rew (Rew.subst ![#0, #3, #1, #2])

instance ramseyBound_defined : 𝚺ᴬ₁-Function₃ (ramseyBound : V → V → V → V) via ramseyBoundDef :=
  .mk fun v ↦ by
    simp [RamseyBound.construction.result_defined_iff, ramseyBoundDef]
    rfl

instance ramseyBound_definable : 𝚺ᴬ₁-Function₃ (ramseyBound : V → V → V → V) :=
  ramseyBound_defined.to_definable

instance ramseyBound_definable' (Γ m) : Γᴬ_[m + 1]-Function₃ (ramseyBound : V → V → V → V) :=
  ramseyBound_definable.of_sigmaOne

variable {f m n q t u z A X Y : V}

lemma le_ramseyBound (z q u : V) : u ≤ ramseyBound z q u := by
  induction u using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ u ih =>
    rw [ramseyBound_succ]
    calc
      u + 1 ≤ ramseyBound z q u + 1 := by simpa using ih
      _ ≤ (z * Exp.exp (ramseyBound z q u) + 1) * (ramseyBound z q u + 1) :=
        le_mul_of_one_le_left (by simp) (by simp)
      _ ≤ _ := (lt_exp _).le

/-! ## Homogeneous sets -/

/-- `Y` has a large subset on which the colour of `s ∪ t ∪ {b}` depends only on `s ⊆ A`. -/
private lemma exists_subset_colour_eq (hf : ∀ s ⊆ X, ∃ c < z, ⟪s, c⟫ ∈ f) (hA : A ⊆ X)
    (ht : t ⊆ X) (hY : Y ⊆ X) (hm : Exp.exp (z * Exp.exp (card A)) * m < card Y) :
    ∃ Y' ⊆ Y, m < card Y' ∧ ∀ s ⊆ A, ∃ c < z, ∀ b ∈ Y', ⟪insert b (s ∪ t), c⟫ ∈ f := by
  suffices ∀ t Y m, t ⊆ X → Y ⊆ X → Exp.exp (z * Exp.exp (card A)) * m < card Y →
      ∃ Y' ≤ Y, Y' ⊆ Y ∧ m < card Y' ∧
        ∀ s ≤ A, s ⊆ A → ∃ c < z, ∀ b ∈ Y', ⟪insert b (s ∪ t), c⟫ ∈ f by
    obtain ⟨Y', -, h₁, h₂, h₃⟩ := this t Y m ht hY hm
    exact ⟨Y', h₁, h₂, fun s hs ↦ h₃ s (le_of_subset hs) hs⟩
  clear ht hY hm
  induction A using insert_induction_piOne
  · definability
  case hempty =>
    intro t Y m ht hY hm
    obtain ⟨g, hg⟩ := (finite_comprehension₁! (Γ := 𝚺)
      (P := fun p ↦ p ∈ Y ×ʰᶠ under z ∧ ⟪insert (π₁ p) t, π₂ p⟫ ∈ f) (by definability)
      ⟨Y ×ʰᶠ under z, fun _ hp ↦ lt_of_mem hp.1⟩).exists
    have h₁ : ∀ b ∈ Y, ∃ c < z, ⟪b, c⟫ ∈ g := by
      intro b hb
      obtain ⟨c, hc, h⟩ := hf (insert b t) <| by grind [subset_iff, mem_bitInsert_iff]
      exact ⟨c, hc, by simp [hg, hb, hc, h]⟩
    have h₂ : z * m < card Y := lt_of_le_of_lt (by gcongr; simpa using (lt_exp z).le) hm
    obtain ⟨c, hc, Y', hY', hm', h⟩ := exists_lt_card_of_mul_lt_card h₁ h₂
    refine ⟨Y', le_of_subset hY', hY', hm', ?_⟩
    rintro s - hs
    rw [isempty_iff.mpr fun x hx ↦ not_mem_empty x (hs hx)]
    exact ⟨c, hc, fun b hb ↦ by simpa using ((hg _).mp (h b hb)).2⟩
  case hinsert a A ha ih =>
    intro t Y m ht hY hm
    have hAX : A ⊆ X := subset_trans (susbset_insert a A) hA
    have haX : insert a t ⊆ X := by grind [subset_iff, mem_bitInsert_iff]
    rw [card_insert ha, exp_succ, mul_left_comm, exp_even, sq, mul_assoc] at hm
    obtain ⟨Y₁, -, hY₁, hm₁, h₁⟩ := ih hAX t Y _ ht hY hm
    obtain ⟨Y₂, -, hY₂, hm₂, h₂⟩ := ih hAX (insert a t) Y₁ m haX (subset_trans hY₁ hY) hm₁
    have hY₂' : Y₂ ⊆ Y := subset_trans hY₂ hY₁
    refine ⟨Y₂, le_of_subset hY₂', hY₂', hm₂, ?_⟩
    rintro s - hs
    by_cases has : a ∈ s
    · have hs' : bitRemove a s ⊆ A := by
        grind [subset_iff, mem_bitInsert_iff, mem_bitRemove_iff]
      obtain ⟨c, hc, h⟩ := h₂ _ (le_of_subset hs') hs'
      have h₃ : bitRemove a s ∪ insert a t = s ∪ t := mem_ext <| by
        grind [mem_cup_iff, mem_bitInsert_iff, mem_bitRemove_iff]
      exact ⟨c, hc, h₃ ▸ h⟩
    · have hs' : s ⊆ A := fun i hi ↦ mem_of_mem_insert_of_ne (hs hi) fun h ↦ has (h ▸ hi)
      obtain ⟨c, hc, h⟩ := h₁ s (le_of_subset hs') hs'
      exact ⟨c, hc, fun b hb ↦ h b (hY₂ hb)⟩

private lemma exp_mul_exp_add_one_le (h : m ≤ n) (z k : V) :
    Exp.exp (z * Exp.exp m) * Exp.exp ((z * Exp.exp n + 1) * k) + 1 ≤
      Exp.exp ((z * Exp.exp n + 1) * (k + 1)) := calc
  _ ≤ Exp.exp (z * Exp.exp n) * Exp.exp ((z * Exp.exp n + 1) * k) +
      Exp.exp (z * Exp.exp n) * Exp.exp ((z * Exp.exp n + 1) * k) := by
    gcongr
    · apply exp_monotone_le.mpr
      gcongr
      exact exp_monotone_le.mpr h
    · exact pos_iff_one_le.mp (by simp)
  _ = Exp.exp ((z * Exp.exp n + 1) * (k + 1)) := by
    rw [mul_add_one, exp_add _ (z * Exp.exp n + 1), exp_succ]
    grind

/-- A large set has a subset `A` with `n` elements such that the colour of `insert b s`, for `b ∈ A`
above all elements of `s ⊆ A`, depends only on `s`. -/
private lemma exists_preHomogeneous (hf : ∀ s ⊆ X, ∃ c < z, ⟪s, c⟫ ∈ f)
    (hn : Exp.exp ((z * Exp.exp n + 1) * (n + 1)) ≤ card X) :
    ∃ A ⊆ X, card A = n ∧
      ∀ s ⊆ A, ∃ c < z, ∀ b ∈ A, (∀ i ∈ s, i < b) → ⟪insert b s, c⟫ ∈ f := by
  suffices ∀ k, ∀ j ≤ n, k + j = n → ∃ A ≤ X, ∃ Y ≤ X, A ⊆ X ∧ Y ⊆ X ∧ card A = k ∧
      Exp.exp ((z * Exp.exp n + 1) * j) < card Y ∧ (∀ a ∈ A, ∀ b ∈ Y, a < b) ∧
      ∀ s ≤ A, s ⊆ A → ∃ c < z,
        (∀ b ∈ A, (∀ i ∈ s, i < b) → ⟪insert b s, c⟫ ∈ f) ∧ ∀ b ∈ Y, ⟪insert b s, c⟫ ∈ f by
    obtain ⟨A, -, Y, -, hA, -, hAn, -, -, h⟩ := this n 0 (by simp) (by simp)
    refine ⟨A, hA, hAn, ?_⟩
    intro s hs
    obtain ⟨c, hc, h⟩ := h s (le_of_subset hs) hs
    exact ⟨c, hc, h.1⟩
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    rintro j - hj
    obtain rfl : j = n := by simpa using hj
    obtain ⟨Y, hY, hjY, h⟩ := exists_subset_colour_eq hf (empty_subset X) (empty_subset X)
      (subset_refl X) (lt_iff_succ_le.mpr <| le_trans (exp_mul_exp_add_one_le (by simp) z j) hn)
    exact ⟨∅, le_of_subset (empty_subset X), Y, le_of_subset hY, by simp, hY, by simp, hjY,
      by simp, fun s _ hs ↦ by simpa using h s hs⟩
  case succ k ih =>
    rintro j hj hk
    replace hk : k + (j + 1) = n := by rw [← hk, add_right_comm, add_assoc]
    obtain ⟨A, -, Y, -, hA, hY, hkA, hjY, hAY, h⟩ := ih (j + 1) (hk ▸ le_add_self) hk
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ Y, ∀ b < a, b ∉ Y := by
      obtain ⟨b, hb⟩ : ∃ b, b ∈ Y := nonempty_iff.mp <| by
        rintro rfl
        simp at hjY
      exact InductionOnHierarchy.least_number_sigma 𝚺 1 (P := (· ∈ Y)) (by definability) hb
    have haA : a ∉ A := fun h ↦ (hAY a h a ha).false
    have hA' : insert a A ⊆ X := by grind [subset_iff, mem_bitInsert_iff]
    have hY₁ : bitRemove a Y ⊆ X := subset_trans (by simp) hY
    have hm : Exp.exp (z * Exp.exp (card (insert a A))) * Exp.exp ((z * Exp.exp n + 1) * j) <
        card (bitRemove a Y) := by
      apply lt_of_add_lt_add_right (a := 1)
      rw [card_insert haA, hkA, card_bitRemove_add_one ha]
      exact lt_of_le_of_lt (exp_mul_exp_add_one_le (hk ▸ by gcongr; simp) z j) hjY
    obtain ⟨Y', hY', hm', h'⟩ := exists_subset_colour_eq hf hA' (empty_subset X) hY₁ hm
    have hY'' : Y' ⊆ Y := subset_trans hY' (by simp)
    refine ⟨insert a A, le_of_subset hA', Y', le_of_subset (subset_trans hY'' hY), hA',
      subset_trans hY'' hY, by rw [card_insert haA, hkA], hm', ?_, ?_⟩
    · intro i hi b hb
      have hb' := mem_bitRemove_iff.mp (hY' hb)
      grind [mem_bitInsert_iff]
    · rintro s - hs
      by_cases has : a ∈ s
      · obtain ⟨c, hc, h'⟩ := h' s hs
        refine ⟨c, hc, ?_, by simpa using h'⟩
        grind [mem_bitInsert_iff]
      · have hs' : s ⊆ A := fun i hi ↦ mem_of_mem_insert_of_ne (hs hi) fun h ↦ has (h ▸ hi)
        obtain ⟨c, hc, h₁, h₂⟩ := h s (le_of_subset hs') hs'
        refine ⟨c, hc, ?_, fun b hb ↦ h₂ b (hY'' hb)⟩
        grind [mem_bitInsert_iff]

private lemma exists_homogeneous_aux (hX : ramseyBound z q u ≤ card X)
    (hf : ∀ s ⊆ X, ∃ c < z, ⟪s, c⟫ ∈ f) :
    ∃ H ⊆ X, q ≤ card H ∧ ∃ c < z, ∀ s ⊆ H, card s = u → ⟪s, c⟫ ∈ f := by
  suffices ∀ X f, ramseyBound z q u ≤ card X → (∀ s ≤ X, s ⊆ X → ∃ c < z, ⟪s, c⟫ ∈ f) →
      ∃ H ≤ X, H ⊆ X ∧ q ≤ card H ∧ ∃ c < z, ∀ s ≤ H, s ⊆ H → card s = u → ⟪s, c⟫ ∈ f by
    obtain ⟨H, -, h₁, h₂, c, hc, h₃⟩ := this X f hX fun s _ ↦ hf s
    exact ⟨H, h₁, h₂, c, hc, fun s hs ↦ h₃ s (le_of_subset hs) hs⟩
  clear hX hf
  induction u using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    intro X f hX hf
    obtain ⟨c, hc, h⟩ := hf ∅ (le_of_subset (empty_subset X)) (by simp)
    refine ⟨X, le_rfl, subset_refl X, by simpa using hX, c, hc, ?_⟩
    rintro s - - hs
    rwa [card_eq_zero_iff.mp hs]
  case succ u ih =>
    intro X f hX hf
    obtain ⟨A, hAX, hA, h⟩ := exists_preHomogeneous (n := ramseyBound z q u)
      (fun s hs ↦ hf s (le_of_subset hs) hs) (by simpa using hX)
    obtain ⟨g, hg⟩ := (finite_comprehension₁! (Γ := 𝚺)
      (P := fun p ↦ p ∈ under (A + 1) ×ʰᶠ under z ∧
        ∀ b ∈ A, (∀ i ∈ π₁ p, i < b) → ⟪insert b (π₁ p), π₂ p⟫ ∈ f)
      (by definability) ⟨_, fun _ hp ↦ lt_of_mem hp.1⟩).exists
    have hgA : ∀ s ≤ A, s ⊆ A → ∃ c < z, ⟪s, c⟫ ∈ g := by
      intro s hsA hs
      obtain ⟨c, hc, h⟩ := h s hs
      exact ⟨c, hc, (hg _).mpr ⟨by simp [hc, hsA.eq_or_lt], by simpa using h⟩⟩
    obtain ⟨H, -, hHA, hqH, c, hc, hH⟩ := ih A g hA.ge hgA
    have hHX : H ⊆ X := subset_trans hHA hAX
    refine ⟨H, le_of_subset hHX, hHX, hqH, c, hc, ?_⟩
    rintro t - htH ht
    have hb : log t ∈ t := log_mem_of_pos <| pos_iff_nonempty.mpr <| by
      rintro rfl
      simp at ht
    have hs : bitRemove (log t) t ⊆ H := subset_trans (by simp) htH
    have hs' : card (bitRemove (log t) t) = u := by
      simpa [ht] using card_bitRemove_add_one hb
    have h₁ := ((hg _).mp (hH _ (le_of_subset hs) hs hs')).2 (log t) (hHA (htH hb)) <| by
      intro i hi
      obtain ⟨hib, hit⟩ := mem_bitRemove_iff.mp (by simpa only [pi₁_pair] using hi)
      exact (le_log_of_mem hit).lt_of_ne hib
    simpa [insert_remove hb] using h₁

/-- The finite Ramsey theorem in models of `𝗜𝚺₁`: if `X` has at least `ramseyBound z q u` elements
and `f` relates each `u`-element subset of `X` to a colour below `z`, then `X` has a `q`-element
subset `H` such that `f` relates all `u`-element subsets of `H` to a common colour.
- [HP98] -/
theorem exists_homogeneous (hX : ramseyBound z q u ≤ card X)
    (hf : ∀ s ⊆ X, card s = u → ∃ c < z, ⟪s, c⟫ ∈ f) :
    ∃ H ⊆ X, card H = q ∧ ∃ c < z, ∀ s ⊆ H, card s = u → ⟪s, c⟫ ∈ f := by
  obtain ⟨t, htX, ht⟩ := exists_subset_card_eq (le_trans (le_ramseyBound z q u) hX)
  obtain ⟨c₀, hc₀, -⟩ := hf t htX ht
  obtain ⟨g, hg⟩ := (finite_comprehension₁! (Γ := 𝚺)
    (P := fun p ↦ p ∈ under (X + 1) ×ʰᶠ under z ∧ (card (π₁ p) = u → p ∈ f))
    (by definability) ⟨_, fun _ hp ↦ lt_of_mem hp.1⟩).exists
  have hgX : ∀ s ⊆ X, ∃ c < z, ⟪s, c⟫ ∈ g := by
    intro s hs
    have hs' : s = X ∨ s < X := (le_of_subset hs).eq_or_lt
    by_cases hsu : card s = u
    · obtain ⟨c, hc, h⟩ := hf s hs hsu
      exact ⟨c, hc, by simp [hg, hs', hc, h]⟩
    · exact ⟨c₀, hc₀, by simp [hg, hs', hc₀, hsu]⟩
  obtain ⟨H', hH'X, hqH', c, hc, h⟩ := exists_homogeneous_aux hX hgX
  obtain ⟨H, hH, hqH⟩ := exists_subset_card_eq hqH'
  exact ⟨H, subset_trans hH hH'X, hqH, c, hc, fun s hs hsu ↦
    ((hg _).mp (h s (subset_trans hs hH) hsu)).2 (by simpa using hsu)⟩

/-- The finite Ramsey theorem in models of `𝗜𝚺₁`, for intervals: for some `y`, every `f` that
relates each `u`-element subset of the interval from `x` to `y` to a colour below `z` has a
homogeneous set with `q` elements in this interval.
- [HP98] -/
theorem exists_forall_exists_homogeneous (x z q u : V) :
    ∃ y, ∀ f : V, (∀ s : V, (∀ i ∈ s, x ≤ i ∧ i ≤ y) → card s = u → ∃ c < z, ⟪s, c⟫ ∈ f) →
      ∃ H : V, (∀ i ∈ H, x ≤ i ∧ i ≤ y) ∧ card H = q ∧
        ∃ c < z, ∀ s ⊆ H, card s = u → ⟪s, c⟫ ∈ f := by
  use x + ramseyBound z q u
  intro f hf
  obtain ⟨X, hX⟩ := (finite_comprehension₁! (Γ := 𝚺)
    (P := fun i ↦ x ≤ i ∧ i ≤ x + ramseyBound z q u) (by definability)
    ⟨x + ramseyBound z q u + 1, fun _ hi ↦ lt_succ_iff_le.mpr hi.2⟩).exists
  have hcard : ramseyBound z q u ≤ card X := by
    apply le_of_add_le_add_left (a := x)
    calc
      x + ramseyBound z q u = card (under (x + ramseyBound z q u)) := (card_under _).symm
      _ ≤ card (under x ∪ X) := card_le_card <| by
        intro i hi
        rcases lt_or_ge i x with h | h
        · simp [h]
        · simp [hX, h, (mem_under_iff.mp hi).le]
      _ ≤ x + card X := by simpa using card_union_le (under x) X
  obtain ⟨H, hHX, hH⟩ := exists_homogeneous hcard fun s hs ↦ hf s fun i hi ↦ (hX i).mp (hs hi)
  exact ⟨H, fun i hi ↦ (hX i).mp (hHX hi), hH⟩

/-- The finite Ramsey theorem in models of `𝗜𝚺₁`. -/
alias finite_ramsey := exists_forall_exists_homogeneous

end FFL.FirstOrder.Arithmetic
