module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.FormalizedSlash.InductionAxiom

/-!
# Slash translations of coherent implications

Inside a model of `𝗜𝚺₁`, a coherent implication and the conjunct for it imply its slash translation
on codes.

- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {E : SlashConjunctᵢ V ℒₒᵣ} {τ : 𝚺ᴬ₁.Semisentence 1} {N : V} {k p s t u : V}

private lemma lt_of_mem_termFreeVariables_nth (hu : IsSemitermVec ℒₒᵣ k 0 u) :
    ∀ i < k, ∀ x ∈ termFreeVariables ℒₒᵣ u.[i], x < u := fun i hi x hx ↦
  (lt_of_mem_termFreeVariables (hu.nth hi).isUTerm x hx).trans_le (nth_le u i)

namespace SlashConjunctᵢ.IsSound

variable (hE : E.IsSound τ N)

include hE

/-! ### Formulas without free variables at closed terms -/

/-- `of_slashᵢ` for a formula with bound variables at closed terms. -/
lemma of_slashᵢ_nil (hu : IsSemitermVec ℒₒᵣ k 0 u) (hp : IsSemiformulaᵢ ℒₒᵣ k p)
    (hs : shiftᵢ ℒₒᵣ p = p) (hN : depthᵢ ℒₒᵣ p ≤ N)
    (h : FefermanDerivableᵢ τ.val s (slashᵢ E u 0 p)) : FefermanDerivableᵢ τ.val s (E u 0 p) := by
  have hl := lt_of_mem_termFreeVariables_nth hu
  have hq := hp.subst hu
  apply (hE.conjunct_fvarVec_substᵢ hu hl hp hs hN).derivable_iff_zero.mp
  apply hE.of_slashᵢ (by simpa using isSemitermVec_fvarVec u 0) hq _ (by rwa [depthᵢ_substᵢ hp hu])
    ((hE.slashᵢ_fvarVec_substᵢ hu hl hp hs hN).derivable_iff_zero.mpr h)
  intro x hx
  have hf : freeVariablesᵢ ℒₒᵣ p = ∅ := (shiftᵢ_eq_self_iff hp.isUFormulaᵢ).mp hs
  rcases mem_freeVariablesᵢ_substᵢ hp hu x hx with hx | ⟨i, hi, hx⟩
  · simp [hf] at hx
  · simpa using hl i hi x hx

private lemma conjunct_quote {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k} (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u) (d : BoundedDerivableᵢ ℒₒᵣ N t (substᵢ ℒₒᵣ u ⌜φ⌝))
    (ht : ∀ q ∈ t, ∃ ψ : Semisentenceᵢ ℒₒᵣ k,
      q = substᵢ ℒₒᵣ u ⌜ψ⌝ ∧ FefermanDerivableᵢ τ.val s (E u 0 ⌜ψ⌝)) :
    FefermanDerivableᵢ τ.val s (E u 0 ⌜φ⌝) := by
  have hl := lt_of_mem_termFreeVariables_nth hu
  have hN := d.depthᵢ_succedent_le
  rw [depthᵢ_substᵢ (Sentenceᵢ.quote_isSemiformulaᵢ φ) hu] at hN
  apply (hE.conjunct_fvarVec_substᵢ hu hl (Sentenceᵢ.quote_isSemiformulaᵢ φ) (shiftᵢ_quote φ)
    hN).derivable_iff_zero.mp
  apply hE.of_boundedDerivableᵢ hs (by simpa using isSemitermVec_fvarVec u 0) d
  intro q hq
  have hN := d.depthᵢ_antecedent_le q hq
  obtain ⟨ψ, rfl, h⟩ := ht q hq
  rw [depthᵢ_substᵢ (Sentenceᵢ.quote_isSemiformulaᵢ ψ) hu] at hN
  exact (hE.conjunct_fvarVec_substᵢ hu hl (Sentenceᵢ.quote_isSemiformulaᵢ ψ) (shiftᵢ_quote ψ)
    hN).derivable_iff_zero.mpr h

private lemma conjunct_and {k : ℕ} {φ ψ : Semisentenceᵢ ℒₒᵣ k}
    (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u) (hN : depthᵢ ℒₒᵣ (⌜φ ⋏ ψ⌝ : V) ≤ N)
    (h : FefermanDerivableᵢ τ.val s (E u 0 ⌜φ ⋏ ψ⌝)) :
    FefermanDerivableᵢ τ.val s (E u 0 ⌜φ⌝) ∧ FefermanDerivableᵢ τ.val s (E u 0 ⌜ψ⌝) := by
  have hp := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) (φ ⋏ ψ)
  have d : BoundedDerivableᵢ ℒₒᵣ N (insert (substᵢ ℒₒᵣ u ⌜φ ⋏ ψ⌝) ∅)
      (substᵢ ℒₒᵣ u ⌜φ ⋏ ψ⌝) :=
    .initial (by simp [hp.subst hu, -Sentenceᵢ.quote_and])
      (by simpa [depthᵢ_substᵢ hp hu, -Sentenceᵢ.quote_and] using hN) (by simp)
  have ht : ∀ q ∈ insert (substᵢ ℒₒᵣ u ⌜φ ⋏ ψ⌝) (∅ : V), ∃ χ : Semisentenceᵢ ℒₒᵣ k,
      q = substᵢ ℒₒᵣ u ⌜χ⌝ ∧ FefermanDerivableᵢ τ.val s (E u 0 ⌜χ⌝) := fun q hq ↦
    ⟨φ ⋏ ψ, by simpa [-Sentenceᵢ.quote_and] using hq, h⟩
  rw (occs := .pos [2]) [Sentenceᵢ.quote_and] at d
  rw [substᵢ_and (by simp) (by simp)] at d
  exact ⟨hE.conjunct_quote h.isFormulaSetᵢ hu d.and_left ht,
    hE.conjunct_quote h.isFormulaSetᵢ hu d.and_right ht⟩

private lemma conjunct_mp {k : ℕ} {φ ψ : Semisentenceᵢ ℒₒᵣ k}
    (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u) (hN : depthᵢ ℒₒᵣ (⌜φ 🡒 ψ⌝ : V) ≤ N)
    (h : FefermanDerivableᵢ τ.val s (E u 0 ⌜φ 🡒 ψ⌝))
    (h' : FefermanDerivableᵢ τ.val s (E u 0 ⌜φ⌝)) : FefermanDerivableᵢ τ.val s (E u 0 ⌜ψ⌝) := by
  have hp := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) (φ 🡒 ψ)
  have hφ := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) φ
  have hφN : depthᵢ ℒₒᵣ (⌜φ⌝ : V) ≤ N := by
    rw [Sentenceᵢ.quote_imp, depthᵢ_imp (by simp) (by simp)] at hN
    exact (le_max_left _ _).trans <| le_self_add.trans hN
  have ht : IsFormulaSetᵢ ℒₒᵣ
      (insert (substᵢ ℒₒᵣ u ⌜φ 🡒 ψ⌝) (insert (substᵢ ℒₒᵣ u ⌜φ⌝) (∅ : V))) := by
    simp [hp.subst hu, hφ.subst hu, -Sentenceᵢ.quote_imp]
  have htN : ∀ x ∈ insert (substᵢ ℒₒᵣ u ⌜φ 🡒 ψ⌝) (insert (substᵢ ℒₒᵣ u ⌜φ⌝) (∅ : V)),
      depthᵢ ℒₒᵣ x ≤ N := by
    simp [depthᵢ_substᵢ hp hu, depthᵢ_substᵢ hφ hu, hN, hφN, -Sentenceᵢ.quote_imp,
      -Sentenceᵢ.depthᵢ_quote]
  have d := BoundedDerivableᵢ.initial (r := substᵢ ℒₒᵣ u ⌜φ 🡒 ψ⌝) ht htN (by simp)
  rw (occs := .pos [2]) [Sentenceᵢ.quote_imp] at d
  rw [substᵢ_imp (by simp) (by simp)] at d
  apply hE.conjunct_quote h.isFormulaSetᵢ hu (d.mp <| .initial ht htN (by simp))
  intro q hq
  rcases (by simpa [-Sentenceᵢ.quote_imp] using hq : q = _ ∨ q = _) with rfl | rfl
  · exact ⟨_, rfl, h⟩
  · exact ⟨_, rfl, h'⟩

private lemma conjunct_specialize (hu : IsSemitermVec ℒₒᵣ k 0 u) (hp : IsSemiformulaᵢ ℒₒᵣ (k + 1) p)
    (hsp : shiftᵢ ℒₒᵣ p = p) (hN : depthᵢ ℒₒᵣ (^∀ p) ≤ N) (ht : IsTerm ℒₒᵣ t)
    (h : FefermanDerivableᵢ τ.val s (E u 0 (^∀ p))) :
    FefermanDerivableᵢ τ.val s (E (t ∷ u) 0 p) := by
  have htu : IsSemitermVec ℒₒᵣ (k + 1) 0 (t ∷ u) := hu.adjoin ht
  have hl := lt_of_mem_termFreeVariables_nth htu
  have hl' : ∀ i < k, ∀ x ∈ termFreeVariables ℒₒᵣ u.[i], x < t ∷ u := fun i hi x hx ↦
    hl (i + 1) (by simpa using hi) x (by simpa using hx)
  have hap : IsSemiformulaᵢ ℒₒᵣ k (^∀ p) := by simpa using hp
  have hsap : shiftᵢ ℒₒᵣ (^∀ p) = ^∀ p := by rw [shiftᵢ_all hp.isUFormulaᵢ, hsp]
  have hpN : depthᵢ ℒₒᵣ p ≤ N := by
    rw [depthᵢ_all hp.isUFormulaᵢ] at hN
    exact le_self_add.trans hN
  have hq := hap.subst hu
  have hqN : depthᵢ ℒₒᵣ (substᵢ ℒₒᵣ u (^∀ p)) ≤ N := by rwa [depthᵢ_substᵢ hap hu]
  have d : BoundedDerivableᵢ ℒₒᵣ N (insert (substᵢ ℒₒᵣ u (^∀ p)) ∅) (substᵢ ℒₒᵣ (t ∷ u) p) := by
    rw [← substs1ᵢ_substᵢ_qVec (m := 0) hp hu ht]
    apply BoundedDerivableᵢ.specialize _ ht
    rw [← substᵢ_all hp.isUFormulaᵢ]
    exact .initial (by simpa using hq) (by simpa using hqN) (by simp)
  apply (hE.conjunct_fvarVec_substᵢ htu hl hp hsp hpN).derivable_iff_zero.mp
  apply hE.of_boundedDerivableᵢ h.isFormulaSetᵢ (by simpa using isSemitermVec_fvarVec (t ∷ u) 0) d
  intro q hq
  obtain rfl : q = substᵢ ℒₒᵣ u (^∀ p) := by simpa using hq
  exact (hE.conjunct_fvarVec_substᵢ hu hl' hap hsap hN).derivable_iff_zero.mpr h

/-! ### Coherent formulas -/

private lemma slashᵢ_quote_verum {k : ℕ} (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u)
    (hN : depthᵢ ℒₒᵣ (⌜(⊤ : Semisentenceᵢ ℒₒᵣ k)⌝ : V) ≤ N) :
    FefermanEquivᵢ τ.val 0 (slashᵢ E u 0 ⌜(⊤ : Semisentenceᵢ ℒₒᵣ k)⌝)
      (substᵢ ℒₒᵣ u ⌜(⊤ : Semisentenceᵢ ℒₒᵣ k)⌝) := by
  have hp := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) (⊤ : Semisentenceᵢ ℒₒᵣ k)
  apply FefermanEquivᵢ.intro_zero (hp.slash (by simp) hu) (hp.subst hu)
  intro s hs
  have d : FefermanDerivableᵢ τ.val s (^⊥ ^🡒 ^⊥) :=
    .impRight <| .initial (by simp [hs]) (by simp)
  apply iff_of_true _ (by simpa using d)
  have h : FefermanDerivableᵢ τ.val s (E u 0 ⌜(⊤ : Semisentenceᵢ ℒₒᵣ k)⌝) := by
    apply hE.conjunct_quote hs hu (t := ∅) _ (by simp)
    simp only [Sentenceᵢ.quote_verum, substᵢ_imp, substᵢ_falsum, IsUFormulaᵢ.falsum] at hN ⊢
    exact .of_step (d₁ := 0) (d₂ := 0) (by simp) (by simp) (by simp) hN <| .impRight rfl <|
      .initial (by simp) (by simp) (by simp)
  rw [Sentenceᵢ.quote_verum] at h ⊢
  rw [slashᵢ_imp (by simp) (by simp), slashᵢ_falsum]
  exact d.andRight h

/-- The slash translation of a coherent formula is equivalent to the formula. -/
lemma slashᵢ_quote_of_isCoherent {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k} (hφ : φ.IsCoherent)
    (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u) (hN : depthᵢ ℒₒᵣ (⌜φ⌝ : V) ≤ N) :
    FefermanEquivᵢ τ.val 0 (slashᵢ E u 0 ⌜φ⌝) (substᵢ ℒₒᵣ u ⌜φ⌝) := by
  induction hφ generalizing u with
  | falsum => simp [FefermanEquivᵢ.refl]
  | verum => exact hE.slashᵢ_quote_verum hu hN
  | @rel n k r v =>
    rw [slashᵢ_quote_rel (by simp)]
    exact .refl ((Sentenceᵢ.quote_isSemiformulaᵢ (.rel r v)).subst hu)
  | and _ _ ihφ ihψ =>
    have hN := by simpa [-Sentenceᵢ.depthᵢ_quote] using hN
    simpa using (ihφ hu hN.1).and (ihψ hu hN.2)
  | or _ _ ihφ ihψ =>
    have hN := by simpa [-Sentenceᵢ.depthᵢ_quote] using hN
    simpa using (ihφ hu hN.1).or (ihψ hu hN.2)
  | @exs k φ _ ih =>
    have hφ : IsSemiformulaᵢ ℒₒᵣ ((k : V) + 1) ⌜φ⌝ := by
      exact_mod_cast Sentenceᵢ.quote_isSemiformulaᵢ (V := V) φ
    have hqu : IsSemitermVec ℒₒᵣ ((k : V) + 1) 1 (qVec ℒₒᵣ u) := by simpa using hu.qVec
    have hN : depthᵢ ℒₒᵣ (⌜φ⌝ : V) ≤ N := by
      rw [Sentenceᵢ.quote_exs, depthᵢ_exs (by simp)] at hN
      exact le_self_add.trans hN
    have h : FefermanEquivᵢ τ.val (0 + 1) (slashᵢ E (qVec ℒₒᵣ u) 0 ⌜φ⌝)
        (substᵢ ℒₒᵣ (qVec ℒₒᵣ u) ⌜φ⌝) := by
      rw [zero_add]
      apply FefermanEquivᵢ.of_freeᵢ (hφ.slash (by simp) hqu) (hφ.subst hqu)
      rw [freeᵢ_slashᵢ_qVec (by simp) hφ (by simp) hu, freeᵢ_substᵢ_qVec hφ hu, shiftᵢ_quote,
        len_nil, termShiftVec_nil]
      exact ih (by simp [hu.termShiftVec]) hN
    simpa using h.exs

/-! ### Coherent implications -/

/-- A coherent implication and the conjunct for it imply its slash translation.

- [Vis02] -/
theorem slash_of_isCoherentImplication {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k}
    (hφ : φ.IsCoherentImplication) (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u)
    (hN : depthᵢ ℒₒᵣ (⌜φ⌝ : V) ≤ N) (h : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u ⌜φ⌝))
    (h' : FefermanDerivableᵢ τ.val s (E u 0 ⌜φ⌝)) :
    FefermanDerivableᵢ τ.val s (slashᵢ E u 0 ⌜φ⌝) := by
  induction hφ generalizing s u with
  | of_isCoherent hφ => exact (hE.slashᵢ_quote_of_isCoherent hφ hu hN).derivable_iff_zero.mpr h
  | @and k φ ψ _ _ ihφ ihψ =>
    have h₁ := hE.conjunct_and hu hN h'
    have hN : depthᵢ ℒₒᵣ (⌜φ⌝ : V) ≤ N ∧ depthᵢ ℒₒᵣ (⌜ψ⌝ : V) ≤ N := by simpa using hN
    rw [Sentenceᵢ.quote_and, substᵢ_and (by simp) (by simp)] at h
    rw [Sentenceᵢ.quote_and, slashᵢ_and (by simp) (by simp)]
    exact (ihφ hu hN.1 h.and_left h₁.1).andRight (ihψ hu hN.2 h.and_right h₁.2)
  | @imply k φ ψ hφ _ ih =>
    have hp := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) φ
    have hN' : depthᵢ ℒₒᵣ (⌜φ⌝ : V) ≤ N ∧ depthᵢ ℒₒᵣ (⌜ψ⌝ : V) ≤ N := by
      rw [Sentenceᵢ.quote_imp, depthᵢ_imp (by simp) (by simp)] at hN
      exact max_le_iff.mp <| le_self_add.trans hN
    have hsφ : IsFormulaᵢ ℒₒᵣ (slashᵢ E u 0 ⌜φ⌝) := hp.slash (by simp) hu
    have d : FefermanDerivableᵢ τ.val (insert (slashᵢ E u 0 ⌜φ⌝) s) (slashᵢ E u 0 ⌜φ⌝) :=
      .initial (by simp [hsφ, h.isFormulaSetᵢ]) (by simp)
    rw [Sentenceᵢ.quote_imp, substᵢ_imp (by simp) (by simp)] at h
    have h₁ : FefermanDerivableᵢ τ.val (insert (slashᵢ E u 0 ⌜φ⌝) s) (slashᵢ E u 0 ⌜ψ⌝) := by
      apply ih hu hN'.2
      · exact (h.weakening_insert hsφ).mp <|
          (hE.slashᵢ_quote_of_isCoherent hφ hu hN'.1).derivable_iff_zero.mp d
      · exact hE.conjunct_mp hu hN (h'.weakening_insert hsφ) <|
          hE.of_slashᵢ_nil hu hp (shiftᵢ_quote φ) hN'.1 d
    rw [Sentenceᵢ.quote_imp] at h' ⊢
    rw [slashᵢ_imp (by simp) (by simp)]
    exact h₁.impRight.andRight h'
  | @all k φ _ ih =>
    have hφ : IsSemiformulaᵢ ℒₒᵣ ((k : V) + 1) ⌜φ⌝ := by
      exact_mod_cast Sentenceᵢ.quote_isSemiformulaᵢ (V := V) φ
    have hqu : IsSemitermVec ℒₒᵣ ((k : V) + 1) 1 (qVec ℒₒᵣ u) := by simpa using hu.qVec
    have hN' : depthᵢ ℒₒᵣ (⌜φ⌝ : V) ≤ N := by
      rw [Sentenceᵢ.quote_all, depthᵢ_all (by simp)] at hN
      exact le_self_add.trans hN
    rw [Sentenceᵢ.quote_all, slashᵢ_all (by simp), ← Sentenceᵢ.quote_all]
    apply FefermanDerivableᵢ.andRight _ h'
    apply FefermanDerivableᵢ.allRight (hφ.slash (by simp) hqu)
    rw [freeᵢ_slashᵢ_qVec (by simp) hφ (by simp) hu, len_nil, termShiftVec_nil]
    apply ih (by simp [hu.termShiftVec]) hN'
    · have h := h.shift
      rw [Sentenceᵢ.quote_all, substᵢ_all (by simp), shiftᵢ_all (hφ.subst hqu).isUFormulaᵢ] at h
      have h : FefermanDerivableᵢ τ.val (setShiftᵢ ℒₒᵣ s)
        (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ u) ⌜φ⌝)) := h.specialize (u := ^&0) (by simp)
      rwa [freeᵢ_substᵢ_qVec hφ hu, shiftᵢ_quote] at h
    · have h := h'.shift
      rw [E.shiftᵢ_eq hu (by simp) (Sentenceᵢ.quote_isSemiformulaᵢ _) (by simp), len_nil,
        termShiftVec_nil, Sentenceᵢ.quote_all] at h
      exact hE.conjunct_specialize hu.termShiftVec hφ (shiftᵢ_quote φ) (by simpa using hN)
        (by simp) h

end SlashConjunctᵢ.IsSound

end FFL.FirstOrder.Arithmetic.Bootstrapping
