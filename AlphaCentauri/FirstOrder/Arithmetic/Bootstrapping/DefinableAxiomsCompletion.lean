module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Henkin
public import AlphaCentauri.FirstOrder.Arithmetic.PA.Recursion

/-!
# Completions containing a definable set of sentences

- [Lin97]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {L : Language} [L.Encodable] [L.LORDefinable] (T : Theory L) [T.Presentation 𝚺 1]

/-! ## Derivability from additional axioms -/

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `s` is derivable from `T` and finitely many sentences in `A`. -/
def DerivableFrom (A : V → Prop) (s : V) : Prop :=
  ∃ t : V, Derivable T t ∧ ∀ x ∈ t, x ∈ s ∨ ∃ a, L.IsSentence a ∧ A a ∧ x = neg L a

/-- The formula defining derivability from `T` and the sentences satisfying `α`. -/
noncomputable def derivableFrom (α : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “s. ∃ t, !(derivable T) t ∧
    ∀ x ∈' t, x ∈ s ∨ ∃ a, !(isSentence L).sigma a ∧ !α a ∧ !(negGraph L) x a”

instance derivableFrom_defined {A : V → Prop} {α : ArithmeticSemisentence 1}
    [ℒₒᵣ-predicate[V] A via α] : ℒₒᵣ-predicate[V] (DerivableFrom T A) via derivableFrom T α :=
  .mk fun v ↦ by simp [derivableFrom, DerivableFrom]

variable {T} {A : V → Prop} {s s' p : V}

namespace DerivableFrom

lemma of_derivable (h : Derivable T s) : DerivableFrom T A s := ⟨s, h, fun _ ↦ .inl⟩

lemma mono (h : s ⊆ s') : DerivableFrom T A s → DerivableFrom T A s' :=
  fun ⟨t, ht, hts⟩ ↦ ⟨t, ht, fun x hx ↦ (hts x hx).imp_left (@h x)⟩

lemma of_mem (hp : L.IsSentence p) (hA : A p) (hps : p ∈ s) : DerivableFrom T A s := by
  use {p, neg L p}, .em (by simp [hp.isSemiformula]) p (by simp) (by simp)
  intro x hx
  obtain rfl | rfl : x = p ∨ x = neg L p := by simpa using hx
  · exact .inl hps
  · exact .inr ⟨p, hp, hA, rfl⟩

lemma cut (p : V) (h₁ : DerivableFrom T A (insert p s))
    (h₂ : DerivableFrom T A (insert (neg L p) s)) : DerivableFrom T A s := by
  obtain ⟨t₁, ht₁, h₁⟩ := h₁
  obtain ⟨t₂, ht₂, h₂⟩ := h₂
  by_cases hp : p ∈ t₁
  · have hF := ht₁.isFormulaSet p hp
    have ht : IsFormulaSet L (bitRemove p t₁ ∪ bitRemove (neg L p) t₂) := by
      intro x hx
      rcases mem_cup_iff.mp hx with hx | hx
      · exact ht₁.isFormulaSet x (mem_bitRemove_iff.mp hx).2
      · exact ht₂.isFormulaSet x (mem_bitRemove_iff.mp hx).2
    use bitRemove p t₁ ∪ bitRemove (neg L p) t₂
    constructor
    · apply Derivable.cut p
      · apply ht₁.wk (by simp [hF, ht])
        intro x hx
        by_cases h : x = p <;> simp [h, hx]
      · apply ht₂.wk (by simp [hF, ht])
        intro x hx
        by_cases h : x = neg L p <;> simp [h, hx]
    · intro x hx
      rcases mem_cup_iff.mp hx with hx | hx
      · obtain ⟨hne, hx⟩ := mem_bitRemove_iff.mp hx
        simpa [hne] using h₁ x hx
      · obtain ⟨hne, hx⟩ := mem_bitRemove_iff.mp hx
        simpa [hne] using h₂ x hx
  · use t₁, ht₁
    intro x hx
    have hne : x ≠ p := ne_of_mem_of_not_mem hx hp
    simpa [hne] using h₁ x hx

end DerivableFrom

end

/-! ## The completion -/

/-- The formula defining a completion of `T` that contains the sentences satisfying `α`. -/
noncomputable def completionDef (α : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. !(isSemiformula L).sigma 0 x ∧ ∃ nx, !(negGraph L) nx x ∧
    ∃ c, !(Peano.recursionDef (henkinStepDef L (derivableFrom T α))) c 0 (x + 1) ∧ nx ∈ c”

variable {T} {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {A : V → Prop}
  {α : ArithmeticSemisentence 1} [hA : ℒₒᵣ-predicate[V] A via α]

lemma not_derivableFrom_henkinStep {n s : V} (h : ¬DerivableFrom T A s) :
    ¬DerivableFrom T A (henkinStep L (DerivableFrom T A) n s) := by
  let w := neg L (henkinFormula L n (n + s))
  have hw : ¬DerivableFrom T A (insert w s) := by
    rintro ⟨t, ht, hts⟩
    by_cases hwt : w ∈ t
    · have h₁ (x : V) (hx : x ∈ bitRemove w t) :
          x ∈ s ∨ ∃ a, L.IsSentence a ∧ A a ∧ x = neg L a := by
        obtain ⟨hne, hx⟩ := mem_bitRemove_iff.mp hx
        simpa [hne] using hts x hx
      apply not_derivable_insert_neg_henkinFormula (S := T) (n := n) (u := n + s) le_self_add
        (Γ := bitRemove w t)
      · intro x hx
        rcases h₁ x hx with hx | ⟨a, ha, -, rfl⟩
        · exact .inl <| (lt_of_mem hx).le.trans le_add_self
        · exact .inr <| Language.IsSemisentence.neg_iff.mpr ha
      · exact fun hd ↦ h ⟨_, hd, h₁⟩
      · rwa [insert_remove hwt]
    · apply h
      use t, ht
      intro x hx
      have hne : x ≠ w := ne_of_mem_of_not_mem hx hwt
      simpa [hne] using hts x hx
  intro hd
  unfold henkinStep at hd
  split_ifs at hd with hD
  · exact hw <| .cut (formulaOfCode L n) (hD.mono fun x hx ↦ by simp at hx ⊢; tauto)
      (hd.mono fun x hx ↦ by simp at hx ⊢; tauto)
  · exact hD hd

/-- If no contradiction is derivable from `T` and the sentences in `A`, then `completionDef T α`
defines a completion of `T` that contains them.
- [Lin97, Theorem 6.4] -/
theorem exists_completion_of_not_derivableFrom (h : ¬DerivableFrom T A (∅ : V)) :
    ∃ C : Completion T V, (∀ x, V ⊧/![x] (completionDef T α) ↔ x ∈ C) ∧
      ∀ a, L.IsSentence a → A a → a ∈ C := by
  let D := DerivableFrom T A
  obtain ⟨f, hf, hf₀, hf₁⟩ :=
    Peano.exists_recursion (F := henkinStep L D) (φ := henkinStepDef L (derivableFrom T α))
  let c := f 0
  have hc₀ : c 0 = ∅ := hf₀ 0
  have hc₁ (n : V) : c (n + 1) = henkinStep L D n (c n) := hf₁ 0 n
  let γ := Peano.recursionDef (henkinStepDef L (derivableFrom T α))
  have h₁ (n : V) : ¬D (c n) := by
    induction n using Peano.succ_induction
    · exact Defined.to_definable (φ := “n. ∃ c, !γ c 0 n ∧ ¬!(derivableFrom T α) c”) <|
        .mk fun v ↦ by simp [γ, D, c]
    case zero => rwa [hc₀]
    case succ n ih =>
      rw [hc₁]
      exact not_derivableFrom_henkinStep ih
  have h₂ (n : V) : IsFormulaSet L (c n) := by
    induction n using Peano.succ_induction
    · exact Defined.to_definable (φ := “n. ∃ c, !γ c 0 n ∧ !(isFormulaSet L).sigma c”) <|
        .mk fun v ↦ by simp [γ, c]
    case zero => simp [hc₀]
    case succ n ih =>
      rw [hc₁, henkinStep]
      split_ifs <;> simp [ih]
  have h₃ {n m x : V} (hnm : n ≤ m) : x ∈ c n → x ∈ c m := by
    obtain ⟨k, rfl⟩ := exists_add_of_le hnm
    clear hnm
    revert n x
    induction k using Peano.succ_induction
    · exact Defined.to_definable (φ := “k. ∀ n x, (∃ c, !γ c 0 n ∧ x ∈ c) →
        ∃ c, !γ c 0 (n + k) ∧ x ∈ c”) <| .mk fun v ↦ by simp [γ, c]
    case zero => simp
    case succ k ih =>
      intro n x hx
      rw [← add_assoc, hc₁, henkinStep]
      simp [ih hx]
  have h₄ {x : V} (hx : IsFormula L x) (h : neg L x ∉ c (x + 1)) : x ∈ c (x + 1) := by
    rw [hc₁, henkinStep, formulaOfCode_of_isFormula hx] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  have hem {n x : V} (h : x ∈ c n) (h' : neg L x ∈ c n) : False :=
    h₁ n <| .of_derivable <| .em (h₂ n) x h h'
  let C : Completion T V := {
    Mem x := IsFormula L x ∧ neg L x ∈ c (x + 1)
    coded := by
      apply Peano.exists_mem_iff
      exact Defined.to_definable (φ := completionDef T α) <| .mk fun v ↦ by
        simp [completionDef, c]
    isFormula _ h := h.1
    complete x hx := by
      by_contra! hn
      have h₅ := h₄ hx (hn.1 hx)
      have h₆ := h₄ hx.neg (hn.2 hx.neg)
      exact hem (h₃ (le_max_left _ _) h₅) (h₃ (le_max_right _ _) h₆)
    consistent s hs hd := by
      obtain ⟨t, ht, -⟩ := sigma₁_replacement (f := neg L) (by definability) s
      apply h₁ (t + 1) <| .mono _ (.of_derivable hd)
      intro x hx
      obtain ⟨hx', hx₁⟩ := hs x hx
      rw [IsUFormula.neg_neg (IsSemiformula.neg_iff.mp hx').isUFormula] at hx₁
      exact h₃ (by simpa using (lt_of_mem ((ht _).mpr ⟨x, hx, rfl⟩)).le) hx₁
    exists_witness α hα h := by
      let u := (^∃ α) + c (^∃ α)
      let β := substs1 L ^&u α
      have hβ : IsFormula L β := IsSemiformula.substs1 (by simp) hα
      use u, hβ
      by_contra hn
      have h₅ : neg L (henkinFormula L (^∃ α) u) ∈ c ((^∃ α) + 1) := by simp [hc₁, henkinStep, u]
      rw [henkinFormula_exs hα, imp, neg_or h.1.isUFormula.neg hβ.isUFormula,
        IsUFormula.neg_neg h.1.isUFormula] at h₅
      have h₆ {x : V} : x ∈ c ((^∃ α) + 1) → x ∈ c (max ((^∃ α) + 1) (β + 1)) :=
        h₃ (le_max_left _ _)
      have hd : Derivable T (insert ((^∃ α) ^⋏ neg L β) (c (max ((^∃ α) + 1) (β + 1)))) := .and
        (.em (by simp [h.1, h₂]) (^∃ α) (by simp) (by simp [h₆ h.2]))
        (.em (by simp [hβ, h₂]) β (by simp [h₃ (le_max_right _ _) (h₄ hβ hn)]) (by simp))
      rw [insert_eq_self_of_mem (h₆ h₅)] at hd
      exact h₁ _ <| .of_derivable hd }
  use C
  constructor
  · intro x
    simp [completionDef, C, c]
  · intro a ha haA
    use ha.isSemiformula
    by_contra hn
    exact h₁ _ <| .of_mem ha haA <| h₄ ha.isSemiformula hn

end FFL.FirstOrder.Arithmetic.Bootstrapping
