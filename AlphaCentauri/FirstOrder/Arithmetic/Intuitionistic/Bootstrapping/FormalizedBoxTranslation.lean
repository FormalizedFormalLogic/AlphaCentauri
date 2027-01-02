module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.CodedBoxTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.InductionAxiom

/-!
# Formalized soundness of the box translation

Inside every model of `𝗜𝚺₁`, the box translation of a coded formula implies its own provability, and
the box translation maps the codes of the theorems of `𝗛𝗔` to codes of theorems of `𝗛𝗔`.

- [Vis82]
- [VZ19]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open HeytingArithmetic Theoryᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] {τ : 𝚺ᴬ₁.Semisentence 1}
  {p q s t : V}

/-! ### Translated formulas imply their provability -/

section

variable [𝗛𝗔 ⪯ T] (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))

include H

private lemma fefermanDerivableᵢ_and_qqStandardProvabilityAtᵢ (hp : IsFormulaᵢ ℒₒᵣ p) :
    FefermanDerivableᵢ τ.val {p ^⋏ qqStandardProvabilityAtᵢ T 0 p}
      (qqStandardProvabilityAtᵢ T 0 (p ^⋏ qqStandardProvabilityAtᵢ T 0 p)) := by
  have hs : IsFormulaSetᵢ ℒₒᵣ ({p ^⋏ qqStandardProvabilityAtᵢ T 0 p} : V) := by simp [hp]
  have h : FefermanDerivableᵢ τ.val {p ^⋏ qqStandardProvabilityAtᵢ T 0 p}
      (qqStandardProvabilityAtᵢ T 0 p) :=
    (FefermanDerivableᵢ.initial (p := p ^⋏ _) hs (by simp)).and_right
  apply qqStandardProvabilityAtᵢ_of_derivable H hs
    (t := {p, qqStandardProvabilityAtᵢ T 0 p})
  · exact .andRight (.initial (by simp [hp]) (by simp)) (.initial (by simp [hp]) (by simp))
  · intro q hq
    rcases (by simpa using hq : q = p ∨ q = qqStandardProvabilityAtᵢ T 0 p) with rfl | rfl
    · exact h
    · exact qqStandardProvabilityAtᵢ_qqStandardProvabilityAtᵢ H hs hp h

/-- The box translation of a coded formula implies its own provability.

- [Vis82]
- [VZ19] -/
theorem fefermanDerivableᵢ_boxTranslationᵢ_qqStandardProvabilityAtᵢ (hp : IsFormulaᵢ ℒₒᵣ p) :
    FefermanDerivableᵢ τ.val {boxTranslationᵢ T 0 p}
      (qqStandardProvabilityAtᵢ T 0 (boxTranslationᵢ T 0 p)) := by
  induction hp using IsFormulaᵢ.sigma1_free_induction with
  | definable => definability
  | rel k R v hR hv =>
    have hp : IsFormulaᵢ ℒₒᵣ (^rel k R v) := by simp [hR, hv]
    have hs : IsFormulaSetᵢ ℒₒᵣ ({^rel k R v} : V) := by simpa using hp
    rw [boxTranslationᵢ_rel hR hv.isUTerm, qqStandardProvabilityAtᵢ, bvarVec_zero]
    apply qqProvableAtᵢ_of_rel H hs (by simp) (by simpa using isSemitermVec_fvarVec _ 0)
      (by simpa using hp) (by simpa using fun x ↦ lt_length_of_mem)
    rw [fvSubstᵢ_fvarVec hp.isUFormulaᵢ, substᵢ_eq_self hp (by simp) (by simp)]
    exact .initial hs (by simp)
  | falsum => exact .falsum (by simp) (.initial (by simp) (by simp))
  | and p q hp hq ihp ihq =>
    have hp' := hp.boxTranslationᵢ (T := T)
    have hq' := hq.boxTranslationᵢ (T := T)
    rw [boxTranslationᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ]
    have hs : IsFormulaSetᵢ ℒₒᵣ
      ({boxTranslationᵢ T 0 p ^⋏ boxTranslationᵢ T 0 q} : V) := by simp [hp', hq']
    have h := FefermanDerivableᵢ.initial (τ := τ.val)
      (p := boxTranslationᵢ T 0 p ^⋏ boxTranslationᵢ T 0 q) hs (by simp)
    apply qqStandardProvabilityAtᵢ_of_derivable H hs
      (t := {boxTranslationᵢ T 0 p, boxTranslationᵢ T 0 q})
    · exact .andRight (.initial (by simp [hp', hq']) (by simp))
        (.initial (by simp [hp', hq']) (by simp))
    · intro r hr
      rcases (by simpa using hr : r = _ ∨ r = _) with rfl | rfl
      · exact ihp.cut_singleton h.and_left
      · exact ihq.cut_singleton h.and_right
  | or p q hp hq ihp ihq =>
    have hp' := hp.boxTranslationᵢ (T := T)
    have hq' := hq.boxTranslationᵢ (T := T)
    rw [boxTranslationᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ, singleton_eq_insert]
    have key {r : V} (hr : IsFormulaᵢ ℒₒᵣ r)
        (ih : FefermanDerivableᵢ τ.val {r} (qqStandardProvabilityAtᵢ T 0 r))
        (h : FefermanDerivableᵢ (Presentation.formula T).val {r}
          (boxTranslationᵢ T 0 p ^⋎ boxTranslationᵢ T 0 q)) :
        FefermanDerivableᵢ τ.val (insert r ∅) (qqStandardProvabilityAtᵢ T 0
          (boxTranslationᵢ T 0 p ^⋎ boxTranslationᵢ T 0 q)) := by
      rw [← singleton_eq_insert]
      exact qqStandardProvabilityAtᵢ_of_derivable H (by simpa using hr) h (by simpa using ih)
    apply FefermanDerivableᵢ.orLeft
    · exact key hp' ihp <| .orRight₁ hq' <| .initial (by simpa using hp') (by simp)
    · exact key hq' ihq <| .orRight₂ hp' <| .initial (by simpa using hq') (by simp)
  | imp p q hp hq _ _ =>
    rw [boxTranslationᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ]
    exact fefermanDerivableᵢ_and_qqStandardProvabilityAtᵢ H
      (by simp [hp.boxTranslationᵢ, hq.boxTranslationᵢ])
  | all p hp _ =>
    rw [boxTranslationᵢ_all hp.isUFormulaᵢ]
    exact fefermanDerivableᵢ_and_qqStandardProvabilityAtᵢ H
      (by simpa using hp.boxTranslationᵢ)
  | exs p hp ih =>
    have hp' := hp.boxTranslationᵢ (T := T)
    have hf := hp.free.boxTranslationᵢ (T := T)
    rw [boxTranslationᵢ_exs hp.isUFormulaᵢ, singleton_eq_insert, zero_add]
    apply FefermanDerivableᵢ.exsLeft hp'
    have hs : IsFormulaSetᵢ ℒₒᵣ
        (insert (freeᵢ ℒₒᵣ (boxTranslationᵢ T 1 p)) (setShiftᵢ ℒₒᵣ ∅) : V) := by
      simp [hp'.free]
    have e := fefermanEquivᵢ_qqStandardProvabilityAtᵢ_shiftᵢ (T := T) H
      (show IsFormulaᵢ ℒₒᵣ (^∃ (boxTranslationᵢ T 1 p)) by simpa using hp')
    apply e.derivable_iff_zero.mp
    apply qqStandardProvabilityAtᵢ_of_derivable H hs (t := {boxTranslationᵢ T 0 (freeᵢ ℒₒᵣ p)})
    · rw [shiftᵢ_exs hp'.isUFormulaᵢ]
      apply FefermanDerivableᵢ.exsRight hp'.shift (u := ^&0) (by simp)
      exact (fefermanEquivᵢ_boxTranslationᵢ_freeᵢ fefermanProvableᵢ_of_provable_heyting
        hp).derivable_iff_zero.mp <| .initial (by simpa using hf) (by simp)
    · intro q hq
      obtain rfl := mem_singleton_iff.mp hq
      exact ih.cut_singleton <| (fefermanEquivᵢ_boxTranslationᵢ_freeᵢ H hp).derivable_iff_zero.mpr
        <| .initial hs (by simp)

end

/-! ### Sets of formulas -/

section setBoxTranslationᵢ

instance boxTranslationᵢ.definable₁ (n : V) : 𝚺ᴬ₁-Function₁ (boxTranslationᵢ T n) := by
  definability

variable (T) in
/-- The image of a coded set of formulas under `boxTranslationᵢ T 0`. -/
noncomputable def setBoxTranslationᵢ (s : V) : V := hfsImage (boxTranslationᵢ T 0) s

@[simp, grind =]
lemma mem_setBoxTranslationᵢ_iff :
    p ∈ setBoxTranslationᵢ T s ↔ ∃ q ∈ s, p = boxTranslationᵢ T 0 q :=
  mem_hfsImage_iff

instance setBoxTranslationᵢ.definable : 𝚺ᴬ₁-Function₁[V] setBoxTranslationᵢ T := by
  have h : 𝚺ᴬ₁-Relation[V] fun t s ↦ (∀ y ∈ t, ∃ x ∈ s, y = boxTranslationᵢ T 0 x) ∧
      ∀ x ∈ s, boxTranslationᵢ T 0 x ∈ t := by
    definability
  exact h.of_iff fun _ ↦ eq_hfsImage_iff

@[grind ←]
lemma boxTranslationᵢ_mem_setBoxTranslationᵢ (h : p ∈ s) :
    boxTranslationᵢ T 0 p ∈ setBoxTranslationᵢ T s :=
  app_mem_hfsImage h

@[grind ←]
lemma setBoxTranslationᵢ_subset_of_subset (h : s ⊆ t) :
    setBoxTranslationᵢ T s ⊆ setBoxTranslationᵢ T t :=
  hfsImage_subset_of_subset h

@[simp, grind =]
lemma setBoxTranslationᵢ_insert :
    setBoxTranslationᵢ T (insert p s) = insert (boxTranslationᵢ T 0 p) (setBoxTranslationᵢ T s) :=
  mem_hfsImage_insert

@[simp]
lemma setBoxTranslationᵢ_empty : setBoxTranslationᵢ T (∅ : V) = ∅ := mem_ext <| by simp

@[simp, grind .]
lemma IsFormulaSetᵢ.boxTranslationᵢ (hs : IsFormulaSetᵢ ℒₒᵣ s) :
    IsFormulaSetᵢ ℒₒᵣ (setBoxTranslationᵢ T s) := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_setBoxTranslationᵢ_iff.mp hx
  exact (hs q hq).boxTranslationᵢ

end setBoxTranslationᵢ

/-! ### Derivations -/

section

variable [𝗛𝗔 ⪯ T]

private lemma and_qqStandardProvabilityAtᵢ_of_setBoxTranslationᵢ (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (h : FefermanDerivableᵢ (Presentation.formula T).val (setBoxTranslationᵢ T s) p) :
    FefermanDerivableᵢ (Presentation.formula T).val (setBoxTranslationᵢ T s)
      (p ^⋏ qqStandardProvabilityAtᵢ T 0 p) := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := T) (V := V)
  apply h.andRight
  apply qqStandardProvabilityAtᵢ_of_derivable H hs.boxTranslationᵢ h
  intro q hq
  obtain ⟨r, hr, rfl⟩ := mem_setBoxTranslationᵢ_iff.mp hq
  exact (fefermanDerivableᵢ_boxTranslationᵢ_qqStandardProvabilityAtᵢ H (hs r hr)).cut_singleton <|
    .initial hs.boxTranslationᵢ hq

private lemma fefermanDerivableᵢ_setShiftᵢ_setBoxTranslationᵢ (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (hq : q ∈ setBoxTranslationᵢ T (setShiftᵢ ℒₒᵣ s)) :
    FefermanDerivableᵢ (Presentation.formula T).val (setShiftᵢ ℒₒᵣ (setBoxTranslationᵢ T s)) q := by
  obtain ⟨_, hq', rfl⟩ := mem_setBoxTranslationᵢ_iff.mp hq
  obtain ⟨r, hr, rfl⟩ := mem_setShiftᵢ_iff.mp hq'
  apply (fefermanEquivᵢ_boxTranslationᵢ_shiftᵢ fefermanProvableᵢ_of_provable_heyting
    (hs r hr)).derivable_iff_zero.mpr
  exact .initial (by simp [hs.boxTranslationᵢ]) <|
    mem_setShiftᵢ_iff.mpr ⟨_, boxTranslationᵢ_mem_setBoxTranslationᵢ hr, rfl⟩

/-- The box translation of a derivable coded sequent is derivable from the axioms of `T`.

- [Vis82]
- [VZ19] -/
theorem Derivableᵢ.boxTranslation (h : Derivableᵢ ℒₒᵣ s p) :
    FefermanDerivableᵢ (Presentation.formula T).val (setBoxTranslationᵢ T s)
      (boxTranslationᵢ T 0 p) := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := T) (V := V)
  apply h.induction (Γ := 𝚺) (P := fun s p ↦ FefermanDerivableᵢ (Presentation.formula T).val
    (setBoxTranslationᵢ T s) (boxTranslationᵢ T 0 p))
  · exact (FefermanDerivableᵢ.definable _).comp₂ (by definability) (by definability)
  · intro s r p q d₁ d₂ hs hr h
    have hS := hs.boxTranslationᵢ (T := T)
    have mem {x : V} (hx : x ∈ s) : FefermanDerivableᵢ (Presentation.formula T).val
        (setBoxTranslationᵢ T s) (boxTranslationᵢ T 0 x) :=
      .initial hS (boxTranslationᵢ_mem_setBoxTranslationᵢ hx)
    cases h with
    | initial h => exact mem h
    | falsum h => exact .falsum hr.boxTranslationᵢ (by simpa using mem h)
    | weakening h d => exact .weakening hS (setBoxTranslationᵢ_subset_of_subset h) d.2
    | shift e e' d =>
      have hp := d.1.isFormulaSetᵢ
      rw [e, e']
      apply (fefermanEquivᵢ_boxTranslationᵢ_shiftᵢ H d.1.isFormulaᵢ).derivable_iff_zero.mpr
      apply FefermanDerivableᵢ.cut_set (by simp [hp]) _ d.2.shift
      intro x hx
      obtain ⟨_, hy', rfl⟩ := mem_setShiftᵢ_iff.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_setBoxTranslationᵢ_iff.mp hy'
      apply (fefermanEquivᵢ_boxTranslationᵢ_shiftᵢ H (hp y hy)).derivable_iff_zero.mp
      exact .initial (by simp [hp]) <| boxTranslationᵢ_mem_setBoxTranslationᵢ <|
        mem_setShiftᵢ_iff.mpr ⟨y, hy, rfl⟩
    | cut d d' => exact d.2.cut (by simpa using d'.2)
    | andRight e d d' =>
      rw [e, boxTranslationᵢ_and d.1.isFormulaᵢ.isUFormulaᵢ d'.1.isFormulaᵢ.isUFormulaᵢ]
      exact d.2.andRight d'.2
    | andLeft h d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.and.mp (hs _ h)
      replace h := mem h
      rw [boxTranslationᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact h.and_right.cut <| (h.and_left.weakening_insert hq.boxTranslationᵢ).cut <| by
        simpa using d.2
    | orRight₁ e d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (e ▸ hr)
      rw [e, boxTranslationᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact d.2.orRight₁ hq.boxTranslationᵢ
    | orRight₂ e d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (e ▸ hr)
      rw [e, boxTranslationᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact d.2.orRight₂ hp.boxTranslationᵢ
    | orLeft h d d' =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (hs _ h)
      replace h := mem h
      rw [boxTranslationᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact h.cut <| .orLeft (by simpa using d.2) (by simpa using d'.2)
    | impRight e d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.imp.mp (e ▸ hr)
      rw [e, boxTranslationᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact and_qqStandardProvabilityAtᵢ_of_setBoxTranslationᵢ hs <| .impRight <| by
        simpa using d.2
    | impLeft h d d' =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.imp.mp (hs _ h)
      replace h := mem h
      rw [boxTranslationᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact (h.and_left.mp d.2).cut (by simpa using d'.2)
    | allRight e d =>
      have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa [e] using hr
      have hp' : IsSemiformulaᵢ ℒₒᵣ 1 (boxTranslationᵢ T 1 p) := hp.boxTranslationᵢ
      rw [e, boxTranslationᵢ_all hp.isUFormulaᵢ, zero_add]
      apply and_qqStandardProvabilityAtᵢ_of_setBoxTranslationᵢ hs
      apply FefermanDerivableᵢ.allRight hp'
      apply (fefermanEquivᵢ_boxTranslationᵢ_freeᵢ H hp).derivable_iff_zero.mp
      exact .cut_set (by simp [hS])
        (fun _ ↦ fefermanDerivableᵢ_setShiftᵢ_setBoxTranslationᵢ hs) d.2
    | allLeft h ht d =>
      have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa using hs _ h
      replace h := mem h
      rw [boxTranslationᵢ_all hp.isUFormulaᵢ, zero_add] at h
      apply ((fefermanEquivᵢ_boxTranslationᵢ_substs1ᵢ H hp ht).derivable_iff_zero.mpr
        (h.and_left.specialize ht)).cut
      simpa using d.2
    | exsRight e ht d =>
      have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa [e] using hr
      have hp' : IsSemiformulaᵢ ℒₒᵣ 1 (boxTranslationᵢ T 1 p) := hp.boxTranslationᵢ
      rw [e, boxTranslationᵢ_exs hp.isUFormulaᵢ, zero_add]
      exact .exsRight hp' ht <|
        (fefermanEquivᵢ_boxTranslationᵢ_substs1ᵢ H hp ht).derivable_iff_zero.mp d.2
    | exsLeft h d =>
      have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa using hs _ h
      have hp' : IsSemiformulaᵢ ℒₒᵣ 1 (boxTranslationᵢ T 1 p) := hp.boxTranslationᵢ
      replace h := mem h
      rw [boxTranslationᵢ_exs hp.isUFormulaᵢ, zero_add] at h
      apply h.cut
      apply FefermanDerivableᵢ.exsLeft hp'
      apply (fefermanEquivᵢ_boxTranslationᵢ_shiftᵢ H hr).derivable_iff_zero.mp
      apply FefermanDerivableᵢ.cut_set (by simp [hS, hp'.free]) _ d.2
      intro x hx
      rw [setBoxTranslationᵢ_insert, mem_bitInsert_iff] at hx
      rcases hx with rfl | hx
      · apply (fefermanEquivᵢ_boxTranslationᵢ_freeᵢ H hp).derivable_iff_zero.mpr
        exact .initial (by simp [hS, hp'.free]) (by simp)
      · exact (fefermanDerivableᵢ_setShiftᵢ_setBoxTranslationᵢ hs hx).weakening_insert hp'.free

/-- If `T` proves the box translations of the axioms given by `σ`, then it proves those of their
consequences. -/
theorem FefermanProvableᵢ.boxTranslation_of_axioms {σ : ArithmeticSemisentence 1}
    (hσ : ∀ x : V, IsSentenceᵢ ℒₒᵣ x → V ⊧/![x] σ →
      FefermanProvableᵢ (Presentation.formula T).val (boxTranslationᵢ T 0 x))
    (h : FefermanProvableᵢ σ p) :
    FefermanProvableᵢ (Presentation.formula T).val (boxTranslationᵢ T 0 p) := by
  obtain ⟨s, hs, d⟩ := h
  apply fefermanDerivableᵢ_empty_iff.mp
  apply FefermanDerivableᵢ.cut_set (by simp) _ (d.boxTranslation (T := T))
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_setBoxTranslationᵢ_iff.mp hx
  exact fefermanDerivableᵢ_empty_iff.mpr <| hσ y (hs y hy).1 (hs y hy).2

private lemma boxTranslationᵢ_all_of_freeᵢ (hp : IsSemiformulaᵢ ℒₒᵣ 1 p)
    (h : FefermanProvableᵢ (Presentation.formula T).val (boxTranslationᵢ T 0 (freeᵢ ℒₒᵣ p))) :
    FefermanProvableᵢ (Presentation.formula T).val (boxTranslationᵢ T 0 (^∀ p)) := by
  have hp' : IsSemiformulaᵢ ℒₒᵣ 1 (boxTranslationᵢ T 1 p) := hp.boxTranslationᵢ
  apply fefermanDerivableᵢ_empty_iff.mp
  rw [boxTranslationᵢ_all hp.isUFormulaᵢ, zero_add, ← setBoxTranslationᵢ_empty (T := T)]
  apply and_qqStandardProvabilityAtᵢ_of_setBoxTranslationᵢ (by simp)
  apply FefermanDerivableᵢ.allRight hp'
  apply (fefermanEquivᵢ_boxTranslationᵢ_freeᵢ fefermanProvableᵢ_of_provable_heyting
    hp).derivable_iff_zero.mp
  rw [setBoxTranslationᵢ_empty, setShiftᵢ_eq_self (by simp)]
  exact fefermanDerivableᵢ_empty_iff.mpr h

omit [T.Presentation 𝚺 1] [𝗛𝗔 ⪯ T] in
private lemma fefermanDerivableᵢ_all_of_all_and {τ : ArithmeticSemisentence 1}
    (h : FefermanDerivableᵢ τ s (^∀ (p ^⋏ q))) : FefermanDerivableᵢ τ s (^∀ p) := by
  have ⟨hp, hq⟩ : IsSemiformulaᵢ ℒₒᵣ 1 p ∧ IsSemiformulaᵢ ℒₒᵣ 1 q := by simpa using h.isFormulaᵢ
  apply FefermanDerivableᵢ.allRight hp
  have h := h.shift
  rw [shiftᵢ_all (by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ])] at h
  have h : FefermanDerivableᵢ τ (setShiftᵢ ℒₒᵣ s) (freeᵢ ℒₒᵣ (p ^⋏ q)) :=
    h.specialize (u := ^&0) (by simp)
  rw [freeᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
  exact h.and_left

private lemma boxTranslationᵢ_qqSuccIndᵢ (hq : IsSemiformulaᵢ ℒₒᵣ 1 q)
    (h : FefermanProvableᵢ (Presentation.formula T).val (qqSuccIndᵢ (boxTranslationᵢ T 1 q))) :
    FefermanProvableᵢ (Presentation.formula T).val (boxTranslationᵢ T 0 (qqSuccIndᵢ q)) := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := T) (V := V)
  have hz := Semiterm.quote_isSemiterm₀ (V := V) (‘0’ : ArithmeticSemiterm ℕ 0)
  have ht := Semiterm.quote_isSemiterm₁ (V := V) (‘#0 + 1’ : ArithmeticSemiterm ℕ 1)
  rw [qqSuccIndᵢ] at h ⊢
  generalize (⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ : V) = z at h hz ⊢
  generalize (⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ : V) = t at h ht ⊢
  have hq' : IsSemiformulaᵢ ℒₒᵣ 1 (boxTranslationᵢ T 1 q) := hq.boxTranslationᵢ
  have hq₀ : IsFormulaᵢ ℒₒᵣ (substs1ᵢ ℒₒᵣ z q) := hq.substs1 hz
  have hq₁ : IsSemiformulaᵢ ℒₒᵣ 1 (substs1ᵢ ℒₒᵣ t q) := hq.substs1 ht
  have e : FefermanEquivᵢ (Presentation.formula T).val 1 (boxTranslationᵢ T 1 (substs1ᵢ ℒₒᵣ t q))
      (substs1ᵢ ℒₒᵣ t (boxTranslationᵢ T 1 q)) :=
    fefermanEquivᵢ_boxTranslationᵢ_substᵢ H hq (by simpa using ht)
  set c := substs1ᵢ ℒₒᵣ z q ^⋏ ^∀ (q ^🡒 substs1ᵢ ℒₒᵣ t q) with hc'
  have hc : IsFormulaᵢ ℒₒᵣ c := by simp [hc', hq₀, hq, hq₁]
  have hs : IsFormulaSetᵢ ℒₒᵣ (setBoxTranslationᵢ T {c}) :=
    (IsFormulaSetᵢ.singleton.mpr hc).boxTranslationᵢ
  have h₁ : FefermanDerivableᵢ (Presentation.formula T).val (setBoxTranslationᵢ T {c})
      (boxTranslationᵢ T 0 c) :=
    .initial hs (boxTranslationᵢ_mem_setBoxTranslationᵢ (by simp))
  rw [hc', boxTranslationᵢ_and hq₀.isUFormulaᵢ (by simp [hq.isUFormulaᵢ, hq₁.isUFormulaᵢ]),
    boxTranslationᵢ_all (by simp [hq.isUFormulaᵢ, hq₁.isUFormulaᵢ]), zero_add,
    boxTranslationᵢ_imp hq.isUFormulaᵢ hq₁.isUFormulaᵢ, ← hc'] at h₁
  apply fefermanDerivableᵢ_empty_iff.mp
  rw [boxTranslationᵢ_imp hc.isUFormulaᵢ (by simp [hq.isUFormulaᵢ]),
    ← setBoxTranslationᵢ_empty (T := T)]
  apply and_qqStandardProvabilityAtᵢ_of_setBoxTranslationᵢ (by simp)
  apply FefermanDerivableᵢ.impRight
  rw [← setBoxTranslationᵢ_insert, ← singleton_eq_insert, boxTranslationᵢ_all hq.isUFormulaᵢ,
    zero_add]
  apply and_qqStandardProvabilityAtᵢ_of_setBoxTranslationᵢ (IsFormulaSetᵢ.singleton.mpr hc)
  apply (FefermanDerivableᵢ.of_provable hs h).mp
  apply FefermanDerivableᵢ.andRight
  · exact (fefermanEquivᵢ_boxTranslationᵢ_substs1ᵢ H hq hz).derivable_iff_zero.mp h₁.and_left
  · have h₂ : FefermanEquivᵢ (Presentation.formula T).val (0 + 1)
        (boxTranslationᵢ T 1 q ^🡒 boxTranslationᵢ T 1 (substs1ᵢ ℒₒᵣ t q))
        (boxTranslationᵢ T 1 q ^🡒 substs1ᵢ ℒₒᵣ t (boxTranslationᵢ T 1 q)) := by
      simpa using (FefermanEquivᵢ.refl hq').imp e
    exact h₂.all.derivable_iff_zero.mp <| fefermanDerivableᵢ_all_of_all_and h₁.and_right.and_left

end

/-! ### Theorems of `𝗛𝗔` -/

private lemma fefermanProvableᵢ_boxTranslationᵢ_of_isAxiom (hp : IsSentenceᵢ ℒₒᵣ p)
    (h : HeytingArithmetic.IsAxiom p) :
    FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val (boxTranslationᵢ 𝗛𝗔 0 p) := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔) (V := V)
  rcases h with ⟨σ, hσ, rfl⟩ | h
  · have h := fefermanEquivᵢ_boxTranslationᵢ_quote (T := 𝗛𝗔) H σ
    rw [Nat.cast_zero] at h
    apply fefermanDerivableᵢ_empty_iff.mp
    exact h.derivable_iff_zero.mpr <| fefermanDerivableᵢ_empty_iff.mpr <|
      H _ <| provable_boxTranslation_of_mem_iPeanoMinus hσ
  · obtain ⟨m, r, q, rfl, hr, hsr, hq, hsq, e⟩ := h.exists_eq_qqAlls hp
    have hw : IsSemitermVec ℒₒᵣ (m + 1) 1 (qVec ℒₒᵣ (fvarVec m)) := by
      simpa using (isSemitermVec_fvarVec (L := ℒₒᵣ) m 0).qVec
    have hb := hq.boxTranslationᵢ (T := 𝗛𝗔)
    have hsb : shiftᵢ ℒₒᵣ (boxTranslationᵢ 𝗛𝗔 (m + 1) q) = boxTranslationᵢ 𝗛𝗔 (m + 1) q := by
      rw [shiftᵢ_eq_self_iff hq.isUFormulaᵢ] at hsq
      apply (shiftᵢ_eq_self_iff hb.isUFormulaᵢ).mpr
      apply mem_ext
      simpa [hsq] using exists_le_of_mem_freeVariablesᵢ_boxTranslationᵢ (T := 𝗛𝗔) hq
    have h₁ : FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val
        (qqSuccIndᵢ (substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) (boxTranslationᵢ 𝗛𝗔 (m + 1) q))) :=
      fefermanProvableᵢ_qqSuccIndᵢ hb hsb
    have h₂ := (fefermanEquivᵢ_boxTranslationᵢ_substᵢ (T := 𝗛𝗔) H hq hw).qqSuccIndᵢ
    apply qqAlls_of_substᵢ_fvarVec (P := fun x ↦ FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val
      (boxTranslationᵢ 𝗛𝗔 0 x)) _ (fun _ ↦ boxTranslationᵢ_all_of_freeᵢ) hr hsr
    · rw [e]
      apply boxTranslationᵢ_qqSuccIndᵢ (hq.subst hw)
      rw [← fefermanDerivableᵢ_empty_iff] at h₁ ⊢
      exact h₂.derivable_iff_zero.mpr h₁
    · simp only [← fefermanDerivableᵢ_empty_iff]
      exact (FefermanDerivableᵢ.definable _).comp₂ (by definability) (by definability)

/-- Inside a model of `𝗜𝚺₁`, the theorems of `𝗛𝗔` are closed under the box translation.

- [Vis82]
- [VZ19] -/
theorem FefermanProvableᵢ.boxTranslation_heytingArithmetic
    (h : FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val p) :
    FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val (boxTranslationᵢ 𝗛𝗔 0 p) :=
  h.boxTranslation_of_axioms fun _ hx h ↦
    fefermanProvableᵢ_boxTranslationᵢ_of_isAxiom hx (HeytingArithmetic.IsAxiom.defined.iff.mp h)

end FFL.FirstOrder.Arithmetic.Bootstrapping
