module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.FefermanProvability
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Friedman
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.NumeralInstance
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.iPeanoMinus.NegativeTranslation

/-!
# Friedman's translation of coded derivations

Inside every model of `𝗜𝚺₁`, Friedman's translation by the code of a sentence maps the codes of the
theorems of `𝗛𝗔` to codes of theorems of `𝗛𝗔`. Hence `𝗛𝗔` proves that provability of `σ` in `𝗛𝗔`
implies provability of `σ^[A]` in `𝗛𝗔`.

- [Vis82]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Semiformulaᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable] {a s p : V}

namespace Derivableᵢ

/-! ### Derivations -/

/-- The translating sentence derives the Friedman translation of every formula. -/
lemma friedmanTranslation_of_mem (ha : IsSentenceᵢ L a) (hs : IsFormulaSetᵢ L s) (h : a ∈ s)
    (hp : IsFormulaᵢ L p) : Derivableᵢ L s (friedmanTranslationᵢ L a p) := by
  have hs₀ : IsFormulaSetᵢ L {a} := IsFormulaSetᵢ.singleton.mpr ha.isFormulaᵢ
  have h₀ : Derivableᵢ L {a} a := .initial hs₀ (by simp)
  have free {q : V} (hq : IsSemiformulaᵢ L 1 q)
      (d : Derivableᵢ L {a} (friedmanTranslationᵢ L a (freeᵢ L q))) :
      Derivableᵢ L {a} (^∀ (friedmanTranslationᵢ L a q)) := by
    apply allRight (hq.friedmanTranslation ha.isFormulaᵢ)
    rwa [setShiftᵢ_eq_self (by simp [ha.shift_eq]), freeᵢ_friedmanTranslationᵢ ha.isFormulaᵢ hq,
      ha.shift_eq]
  suffices Derivableᵢ L {a} (friedmanTranslationᵢ L a p) from
    .weakening hs (fun x hx ↦ by simp_all) this
  induction hp using IsFormulaᵢ.sigma1_free_induction with
  | definable => definability
  | rel k R v hR hv =>
    rw [friedmanTranslationᵢ_rel hR hv.isUTerm]
    exact h₀.orRight₂ (by simp [hR, hv])
  | falsum => simpa
  | and p q hp hq dp dq =>
    rw [friedmanTranslationᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ]
    exact dp.andRight dq
  | or p q hp hq dp dq =>
    rw [friedmanTranslationᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ]
    exact dp.orRight₁ (hq.friedmanTranslation ha.isFormulaᵢ)
  | imp p q hp hq dp dq =>
    rw [friedmanTranslationᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ]
    exact impRight <| .weakening (by simp [dp.isFormulaᵢ, ha.isFormulaᵢ]) (by simp) dq
  | all p hp d =>
    rw [friedmanTranslationᵢ_all hp.isUFormulaᵢ]
    exact free hp d
  | exs p hp d =>
    rw [friedmanTranslationᵢ_exs hp.isUFormulaᵢ]
    exact ((free hp d).specialize (u := ^&0) (by simp)).exsRight
      (hp.friedmanTranslation ha.isFormulaᵢ) (by simp)

/-- The Friedman translation by a sentence of a derivable coded sequent is derivable.

- [Vis82] -/
theorem friedmanTranslation (ha : IsSentenceᵢ L a) (h : Derivableᵢ L s p) :
    Derivableᵢ L (setFriedmanTranslationᵢ L a s) (friedmanTranslationᵢ L a p) := by
  have ha' := ha.isFormulaᵢ
  apply h.induction (Γ := 𝚺) (P := fun s p ↦
    Derivableᵢ L (setFriedmanTranslationᵢ L a s) (friedmanTranslationᵢ L a p))
  · definability
  · intro s r p q d₁ d₂ hs hr h
    have hS := hs.friedmanTranslation ha'
    have mem {x : V} (hx : x ∈ s) : friedmanTranslationᵢ L a x ∈ setFriedmanTranslationᵢ L a s :=
      friedmanTranslationᵢ_mem_setFriedmanTranslationᵢ hx
    have free {x : V} (hx : IsSemiformulaᵢ L 1 x) :
        friedmanTranslationᵢ L a (freeᵢ L x) = freeᵢ L (friedmanTranslationᵢ L a x) := by
      rw [freeᵢ_friedmanTranslationᵢ ha' hx, ha.shift_eq]
    have shifts {x : V} (hx : IsFormulaSetᵢ L x) :
        setFriedmanTranslationᵢ L a (setShiftᵢ L x) =
          setShiftᵢ L (setFriedmanTranslationᵢ L a x) := by
      rw [setShiftᵢ_setFriedmanTranslationᵢ ha' hx, ha.shift_eq]
    have shift {x : V} (hx : IsFormulaᵢ L x) :
        friedmanTranslationᵢ L a (shiftᵢ L x) = shiftᵢ L (friedmanTranslationᵢ L a x) := by
      rw [shiftᵢ_friedmanTranslationᵢ ha'.isUFormulaᵢ hx.isUFormulaᵢ, ha.shift_eq]
    cases h with
    | initial h => exact .initial hS (mem h)
    | falsum h => exact .friedmanTranslation_of_mem ha hS (by simpa using mem h) hr
    | weakening h d => exact .weakening hS (setFriedmanTranslationᵢ_subset_of_subset h) d.2
    | shift e e' d =>
      rw [e, e', shifts d.1.isFormulaSetᵢ, shift d.1.isFormulaᵢ]
      exact d.2.shift
    | cut d d' => exact d.2.cut (by simpa using d'.2)
    | andRight e d d' =>
      rw [e, friedmanTranslationᵢ_and d.1.isFormulaᵢ.isUFormulaᵢ d'.1.isFormulaᵢ.isUFormulaᵢ]
      exact d.2.andRight d'.2
    | andLeft h d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.and.mp (hs _ h)
      replace h := mem h
      rw [friedmanTranslationᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact .andLeft h (by simpa using d.2)
    | orRight₁ e d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (e ▸ hr)
      rw [e, friedmanTranslationᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact d.2.orRight₁ (hq.friedmanTranslation ha')
    | orRight₂ e d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (e ▸ hr)
      rw [e, friedmanTranslationᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact d.2.orRight₂ (hp.friedmanTranslation ha')
    | orLeft h d d' =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (hs _ h)
      replace h := mem h
      rw [friedmanTranslationᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact .orLeft h (by simpa using d.2) (by simpa using d'.2)
    | impRight e d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.imp.mp (e ▸ hr)
      rw [e, friedmanTranslationᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact .impRight (by simpa using d.2)
    | impLeft h d d' =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.imp.mp (hs _ h)
      replace h := mem h
      rw [friedmanTranslationᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact .impLeft h d.2 (by simpa using d'.2)
    | allRight e d =>
      have hp : IsSemiformulaᵢ L 1 p := by simpa [e] using hr
      rw [e, friedmanTranslationᵢ_all hp.isUFormulaᵢ]
      apply allRight (hp.friedmanTranslation ha')
      rw [← free hp, ← shifts hs]
      exact d.2
    | allLeft h ht d =>
      have hp : IsSemiformulaᵢ L 1 p := by simpa using hs _ h
      replace h := mem h
      rw [friedmanTranslationᵢ_all hp.isUFormulaᵢ] at h
      apply allLeft h ht
      rw [substs1ᵢ_friedmanTranslationᵢ ha' ht hp]
      simpa using d.2
    | exsRight e ht d =>
      have hp : IsSemiformulaᵢ L 1 p := by simpa [e] using hr
      rw [e, friedmanTranslationᵢ_exs hp.isUFormulaᵢ]
      apply exsRight (hp.friedmanTranslation ha') ht
      rw [substs1ᵢ_friedmanTranslationᵢ ha' ht hp]
      exact d.2
    | exsLeft h d =>
      have hp : IsSemiformulaᵢ L 1 p := by simpa using hs _ h
      replace h := mem h
      rw [friedmanTranslationᵢ_exs hp.isUFormulaᵢ] at h
      apply exsLeft h
      rw [← free hp, ← shifts hs, ← shift hr, ← setFriedmanTranslationᵢ_insert]
      exact d.2

/-! ### Formulas with coherent antecedents -/

section coherent

variable (ha : IsSentenceᵢ L a)

include ha

private lemma friedmanTranslation_free (φ : Semipropositionᵢ L 1) :
    friedmanTranslationᵢ L a ⌜Rewriting.free φ⌝ = freeᵢ L (friedmanTranslationᵢ L a ⌜φ⌝) := by
  rw [quote_free, freeᵢ_friedmanTranslationᵢ ha.isFormulaᵢ (by simp), ha.shift_eq]

private lemma or_of_isCoherent {s : V} (hs : IsFormulaSetᵢ L s) :
    (φ : Propositionᵢ L) → φ.IsCoherent → friedmanTranslationᵢ L a ⌜φ⌝ ∈ s →
      Derivableᵢ L s (⌜φ⌝ ^⋎ a)
  | ⊥, _, h => orRight₂ (by simp) (.initial hs (by simpa using h))
  | .rel R v, _, h => .initial hs (by simpa [quote_rel] using h)
  | φ 🡒 ψ, hφ, _ => by
    obtain ⟨rfl, rfl⟩ := IsCoherent.eq_verum_of_imp hφ
    rw [quote_imp]
    exact orRight₁ ha.isFormulaᵢ <| impRight <| .initial (by simp [hs]) (by simp)
  | φ ⋏ ψ, hφ, h => by
    have ha' := ha.isFormulaᵢ
    obtain ⟨hφ, hψ⟩ := IsCoherent.and_iff.mp hφ
    apply andLeft (p := friedmanTranslationᵢ L a ⌜φ⌝) (q := friedmanTranslationᵢ L a ⌜ψ⌝)
      (by simpa using h)
    apply (or_of_isCoherent (by simp [ha', hs]) φ hφ (by simp)).orElim
    · apply (or_of_isCoherent (by simp [ha', hs]) ψ hψ (by simp)).orElim
      · rw [quote_and]
        apply orRight₁ ha'
        exact .andRight (.initial (by simp [ha', hs]) (by simp))
          (.initial (by simp [ha', hs]) (by simp))
      · exact orRight₂ (by simp) (.initial (by simp [ha', hs]) (by simp))
    · exact orRight₂ (by simp) (.initial (by simp [ha', hs]) (by simp))
  | φ ⋎ ψ, hφ, h => by
    have ha' := ha.isFormulaᵢ
    obtain ⟨hφ, hψ⟩ := IsCoherent.or_iff.mp hφ
    rw [quote_or]
    apply orLeft (p := friedmanTranslationᵢ L a ⌜φ⌝) (q := friedmanTranslationᵢ L a ⌜ψ⌝)
      (by simpa using h)
    · apply (or_of_isCoherent (by simp [ha', hs]) φ hφ (by simp)).orElim
      · exact orRight₁ ha' <| orRight₁ (by simp) <| .initial (by simp [ha', hs]) (by simp)
      · exact orRight₂ (by simp) (.initial (by simp [ha', hs]) (by simp))
    · apply (or_of_isCoherent (by simp [ha', hs]) ψ hψ (by simp)).orElim
      · exact orRight₁ ha' <| orRight₂ (by simp) <| .initial (by simp [ha', hs]) (by simp)
      · exact orRight₂ (by simp) (.initial (by simp [ha', hs]) (by simp))
  | ∃¹ φ, hφ, h => by
    have ha' := ha.isFormulaᵢ
    apply exsLeft (p := friedmanTranslationᵢ L a ⌜φ⌝) (by simpa using h)
    rw [quote_exs, shiftᵢ_or (by simp) ha'.isUFormulaᵢ, ha.shift_eq, shiftᵢ_exs (by simp)]
    apply (or_of_isCoherent (by simp [ha', hs]) (Rewriting.free φ) (by simp_all)
      (by simp [friedmanTranslation_free ha])).orElim
    · apply orRight₁ ha'
      apply exsRight (u := ^&0) (by simp) (by simp)
      exact .initial (by simp [ha', hs]) (by simp [quote_free, freeᵢ])
    · exact orRight₂ (by simp) (.initial (by simp [ha', hs]) (by simp))
  | ∀¹ _, hφ, _ => (IsCoherent.not_all hφ).elim
  termination_by φ => φ.complexity
  -- The default tactic fails on the order of `ℕ` as a model of arithmetic.
  decreasing_by all_goals simp [← Nat.succ_eq_add_one, Nat.lt_succ_of_le]

/-- A standard formula whose implications have coherent antecedents derives its Friedman
translation by the code of an arbitrary sentence. -/
lemma friedmanTranslation_of_hasCoherentAntecedents {s : V} (hs : IsFormulaSetᵢ L s) :
    (φ : Propositionᵢ L) → φ.HasCoherentAntecedents → ⌜φ⌝ ∈ s →
      Derivableᵢ L s (friedmanTranslationᵢ L a ⌜φ⌝)
  | ⊥, _, h => .falsum hs (by simpa using ha.isFormulaᵢ) (by simpa using h)
  | .rel R v, _, h => by
    rw [quote_rel, friedmanTranslationᵢ_rel (by simp) (by simp), ← quote_rel]
    exact orRight₁ ha.isFormulaᵢ (.initial hs h)
  | φ ⋏ ψ, hφ, h => by
    obtain ⟨hφ, hψ⟩ := HasCoherentAntecedents.and_iff.mp hφ
    rw [quote_and, friedmanTranslationᵢ_and (by simp) (by simp)]
    apply andLeft (p := ⌜φ⌝) (q := ⌜ψ⌝) (by simpa using h)
    apply andRight
    · exact friedmanTranslation_of_hasCoherentAntecedents (by simp [hs]) φ hφ (by simp)
    · exact friedmanTranslation_of_hasCoherentAntecedents (by simp [hs]) ψ hψ (by simp)
  | φ ⋎ ψ, hφ, h => by
    have ha' := ha.isFormulaᵢ
    obtain ⟨hφ, hψ⟩ := HasCoherentAntecedents.or_iff.mp hφ
    rw [quote_or, friedmanTranslationᵢ_or (by simp) (by simp)]
    apply orLeft (p := ⌜φ⌝) (q := ⌜ψ⌝) (by simpa using h)
    · apply orRight₁ (by simp [ha'])
      exact friedmanTranslation_of_hasCoherentAntecedents (by simp [hs]) φ hφ (by simp)
    · apply orRight₂ (by simp [ha'])
      exact friedmanTranslation_of_hasCoherentAntecedents (by simp [hs]) ψ hψ (by simp)
  | φ 🡒 ψ, hφ, h => by
    have ha' := ha.isFormulaᵢ
    obtain ⟨hφ, hψ⟩ := HasCoherentAntecedents.imp_iff.mp hφ
    rw [quote_imp] at h ⊢
    rw [friedmanTranslationᵢ_imp (by simp) (by simp)]
    apply impRight
    apply (or_of_isCoherent ha (by simp [ha', hs]) φ hφ (by simp)).orElim
    · apply impLeft (p := ⌜φ⌝) (q := ⌜ψ⌝) (by simp [h]) (.initial (by simp [ha', hs]) (by simp))
      exact friedmanTranslation_of_hasCoherentAntecedents (by simp [ha', hs]) ψ hψ (by simp)
    · exact friedmanTranslation_of_mem ha (by simp [ha', hs]) (by simp) (by simp)
  | ∀¹ φ, hφ, h => by
    rw [quote_all] at h ⊢
    rw [friedmanTranslationᵢ_all (by simp)]
    apply allRight (by simp [ha.isFormulaᵢ])
    rw [← friedmanTranslation_free ha]
    have d : Derivableᵢ L (setShiftᵢ L s) ⌜Rewriting.free φ⌝ := by
      rw [quote_free]
      exact free_of_mem (by simp [hs]) <| mem_setShiftᵢ_iff.mpr ⟨_, h, by simp⟩
    apply d.cut
    exact friedmanTranslation_of_hasCoherentAntecedents (by simp [hs]) (Rewriting.free φ)
      (by simp_all) (by simp)
  | ∃¹ φ, hφ, h => by
    have ha' := ha.isFormulaᵢ
    rw [quote_exs, friedmanTranslationᵢ_exs (by simp)]
    apply exsLeft (p := ⌜φ⌝) (by simpa using h)
    rw [shiftᵢ_exs (by simp [ha'.isUFormulaᵢ])]
    apply exsRight (u := ^&0) (by simp [ha']) (by simp)
    change Derivableᵢ L _ (freeᵢ L _)
    rw [← friedmanTranslation_free ha]
    exact friedmanTranslation_of_hasCoherentAntecedents (by simp [hs]) (Rewriting.free φ)
      (by simp_all) (by simp [quote_free])
  termination_by φ => φ.complexity
  -- The default tactic fails on the order of `ℕ` as a model of arithmetic.
  decreasing_by all_goals simp [← Nat.succ_eq_add_one, Nat.lt_succ_of_le]

end coherent

end Derivableᵢ

/-! ### Theorems of `𝗛𝗔` -/

private lemma friedmanTranslationᵢ_qqSuccIndᵢ {q : V} (ha : IsFormulaᵢ ℒₒᵣ a)
    (hq : IsSemiformulaᵢ ℒₒᵣ 1 q) :
    friedmanTranslationᵢ ℒₒᵣ a (qqSuccIndᵢ q) = qqSuccIndᵢ (friedmanTranslationᵢ ℒₒᵣ a q) := by
  have h := hq.isUFormulaᵢ
  have hz := Semiterm.quote_isSemiterm₀ (V := V) (‘0’ : ArithmeticSemiterm ℕ 0)
  have ht := Semiterm.quote_isSemiterm₁ (V := V) (‘#0 + 1’ : ArithmeticSemiterm ℕ 1)
  have h₀ := (IsSemiformulaᵢ.substs1 hz hq).isUFormulaᵢ
  have h₁ := (IsSemiformulaᵢ.substs1 ht hq).isUFormulaᵢ
  simp [qqSuccIndᵢ, h, h₀, h₁, substs1ᵢ_friedmanTranslationᵢ ha hz hq,
    substs1ᵢ_friedmanTranslationᵢ ha ht hq]

@[grind .]
lemma isInductionAxiomᵢ_friedmanTranslationᵢ (ha : IsFormulaᵢ ℒₒᵣ a) (h : IsInductionAxiomᵢ p) :
    IsInductionAxiomᵢ (friedmanTranslationᵢ ℒₒᵣ a p) := by
  obtain ⟨b, q, rfl, hb, hq, e⟩ := h
  use friedmanTranslationᵢ ℒₒᵣ a b, friedmanTranslationᵢ ℒₒᵣ a q
  rw [bvᵢ_friedmanTranslationᵢ ha hb]
  and_intros
  · exact friedmanTranslationᵢ_qqAlls hb _
  · exact hb.friedmanTranslation ha.isUFormulaᵢ
  · exact hq.friedmanTranslation ha
  · rw [substᵢ_friedmanTranslationᵢ ha ⟨hb, le_self_add⟩ (isSemitermVec_fvarVec _ 0), e,
      friedmanTranslationᵢ_qqSuccIndᵢ ha hq]

private lemma fefermanProvableᵢ_friedmanTranslationᵢ_of_isAxiom (ha : IsSentenceᵢ ℒₒᵣ a)
    (hp : IsSentenceᵢ ℒₒᵣ p) (h : HeytingArithmetic.IsAxiom p) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (friedmanTranslationᵢ ℒₒᵣ a p) := by
  have h' : V ⊧/![p] HeytingArithmetic.isAxiom.val := by simpa using h
  rcases h with ⟨σ, hσ, rfl⟩ | h
  · use {⌜σ⌝}
    and_intros
    · intro x hx
      obtain rfl : x = ⌜σ⌝ := by simpa using hx
      exact ⟨hp, h'⟩
    · rw [Sentenceᵢ.quote_def]
      exact .friedmanTranslation_of_hasCoherentAntecedents ha (by simp) _
        (by simpa using IntuitionisticPeanoMinus.hasCoherentAntecedents σ hσ) (by simp)
  · exact .of_axiom (hp.friedmanTranslation ha) <| by
      simp [HeytingArithmetic.IsAxiom, isInductionAxiomᵢ_friedmanTranslationᵢ ha.isFormulaᵢ h]

/-- Inside a model of `𝗜𝚺₁`, the theorems of `𝗛𝗔` are closed under the Friedman translation by the
code of a sentence.

- [Vis82] -/
theorem FefermanProvableᵢ.friedmanTranslation_heytingArithmetic (ha : IsSentenceᵢ ℒₒᵣ a)
    (h : FefermanProvableᵢ HeytingArithmetic.isAxiom.val p) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (friedmanTranslationᵢ ℒₒᵣ a p) := by
  obtain ⟨s, hs, d⟩ := h
  apply FefermanProvableᵢ.of_derivableᵢ _ (d.friedmanTranslation ha)
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_setFriedmanTranslationᵢ_iff.mp hx
  exact fefermanProvableᵢ_friedmanTranslationᵢ_of_isAxiom ha (hs q hq).1 <|
    (by simpa using (hs q hq).2)

/-- Inside a model of `𝗜𝚺₁`, and at the numerals of any of its elements, provability in `𝗛𝗔` is
closed under Friedman's translation. The translating formula may share free variables with the
translated one.

- [Vis82] -/
theorem FefermanProvableAtᵢ.friedmanTranslation {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k} {v : Fin k → V}
    (h : FefermanProvableAtᵢ HeytingArithmetic.isAxiom.val φ v) (A : Semisentenceᵢ ℒₒᵣ k) :
    FefermanProvableAtᵢ HeytingArithmetic.isAxiom.val (φ^[A]) v := by
  rw [FefermanProvableAtᵢ, ProvableAtᵢ, Sentenceᵢ.substNumeralsᵢ_quote_friedmanTranslation]
  exact FefermanProvableᵢ.friedmanTranslation_heytingArithmetic (isSentenceᵢ_substNumeralsᵢ A v) h

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open Bootstrapping ProvabilityAbstraction

/-- `𝗛𝗔` proves that the Friedman translation by `A` of a sentence provable in `𝗛𝗔` is provable in
`𝗛𝗔`.

- [Vis82] -/
theorem provable_standardProvability_friedmanTranslation (A σ : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ 𝔅[𝗛𝗔] σ 🡒 𝔅[𝗛𝗔] (σ^[A]) := by
  have h : 𝗜𝚺₁ ⊢ fefermanProvabilityPredᵢ isAxiom.val σ 🡒
      fefermanProvabilityPredᵢ isAxiom.val (σ^[A]) :=
    complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
      simpa [Sentenceᵢ.quote_friedmanTranslation] using
        fun h ↦ FefermanProvableᵢ.friedmanTranslation_heytingArithmetic (V := V) (.quote A) h
  rw [Theoryᵢ.standardProvability, fefermanProvability_apply, fefermanProvability_apply]
  exact provable_imp_of_peano (k := 0) (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 (σ^[A]))
    (Entailment.weakening inferInstance h)

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
