module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.FefermanEquivalence
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.SlashTranslation

/-!
# Formalized soundness of slash translations

Inside a model of `𝗜𝚺₁`, a slash translation on codes maps a derivation in which every formula has
depth at most `N` to a derivation, if its conjunct is closed under such derivations and commutes
with substitution and with the shift of the free variables.

- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The properties of the conjunct of a slash translation from which the translation is sound for
derivations with formulas of depth at most `N`. -/
structure SlashConjunctᵢ.IsSound (E : SlashConjunctᵢ V ℒₒᵣ) (τ : 𝚺ᴬ₁.Semisentence 1) (N : V) :
    Prop where
  of_boundedDerivableᵢ {g p s t : V} : IsFormulaSetᵢ ℒₒᵣ s → IsSemitermVec ℒₒᵣ (len g) 0 g →
    BoundedDerivableᵢ ℒₒᵣ N t p → (∀ q ∈ t, FefermanDerivableᵢ τ.val s (E 0 g q)) →
    FefermanDerivableᵢ τ.val s (E 0 g p)
  of_rel {g k R v s : V} : IsSemitermVec ℒₒᵣ (len g) 0 g → (ℒₒᵣ).IsRel k R →
    IsSemitermVec ℒₒᵣ k 0 v → (∀ x ∈ freeVariablesᵢ ℒₒᵣ (^rel k R v), x < len g) →
    FefermanDerivableᵢ τ.val s (slashᵢ E 0 g (^rel k R v)) →
    FefermanDerivableᵢ τ.val s (E 0 g (^rel k R v))
  equiv_substᵢ {g n p u w : V} : IsSemitermVec ℒₒᵣ (len u) 0 u → IsSemitermVec ℒₒᵣ (len g) 0 g →
    IsSemitermVec ℒₒᵣ n (len u) w → (∀ i < n, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < len g) →
    IsSemiformulaᵢ ℒₒᵣ n p → (∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) → depthᵢ ℒₒᵣ p ≤ N →
    FefermanEquivᵢ τ.val 0 (E u g (substᵢ ℒₒᵣ w p))
      (E (termSubstVec ℒₒᵣ n u (termFvSubstVec ℒₒᵣ n g w)) g p)
  equiv_shiftᵢ {g p u x : V} : IsSemitermVec ℒₒᵣ (len u) 0 u → IsSemitermVec ℒₒᵣ (len g) 0 g →
    IsTerm ℒₒᵣ x → IsSemiformulaᵢ ℒₒᵣ (len u) p → (∀ y ∈ freeVariablesᵢ ℒₒᵣ p, y < len g) →
    depthᵢ ℒₒᵣ p ≤ N →
    FefermanEquivᵢ τ.val 0 (E u (x ∷ g) (shiftᵢ ℒₒᵣ p)) (E u g p)

variable {E : SlashConjunctᵢ V ℒₒᵣ} {τ : 𝚺ᴬ₁.Semisentence 1} {N : V}

variable {g k m n p q r s t u w x : V}

private lemma isSemitermVec_cons_shift (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) :
    IsSemitermVec ℒₒᵣ (len (^&0 ∷ termShiftVec ℒₒᵣ (len g) g)) 0
      (^&0 ∷ termShiftVec ℒₒᵣ (len g) g) := hg.fvar_cons_termShiftVec

private lemma isSemitermVec_shift (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) :
    IsSemitermVec ℒₒᵣ (len (termShiftVec ℒₒᵣ (len g) g)) 0 (termShiftVec ℒₒᵣ (len g) g) := by
  simp [hg.isUTerm]

private lemma freeVariablesᵢ_freeᵢ_lt (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) :
    ∀ x ∈ freeVariablesᵢ ℒₒᵣ (freeᵢ ℒₒᵣ p), x < len (^&0 ∷ termShiftVec ℒₒᵣ (len g) g) := by
  intro x hx
  rcases mem_freeVariablesᵢ_substᵢ hp.shift (m := 0) (by simp) x hx with hx | ⟨i, hi, hx⟩
  · obtain ⟨y, hy, rfl⟩ := (mem_freeVariablesᵢ_shiftᵢ_iff hp.isUFormulaᵢ).mp hx
    simpa [hg.isUTerm] using hf y hy
  · obtain rfl : i = 0 := by simpa using hi
    obtain rfl : x = 0 := by simpa using hx
    simp

lemma isSemiformulaᵢ_slashᵢ_qVec (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) : IsSemiformulaᵢ ℒₒᵣ 1 (slashᵢ E (qVec ℒₒᵣ 0) g p) :=
  hp.slash hg <| by simpa using (IsSemitermVec.nil (L := ℒₒᵣ) (0 : V)).qVec

/-! ### Quantifiers -/

lemma FefermanEquivᵢ.intro_zero (hp : IsFormulaᵢ ℒₒᵣ p) (hq : IsFormulaᵢ ℒₒᵣ q)
    (h : ∀ s : V, IsFormulaSetᵢ ℒₒᵣ s →
      (FefermanDerivableᵢ τ.val s p ↔ FefermanDerivableᵢ τ.val s q)) :
    FefermanEquivᵢ τ.val 0 p q := by
  apply FefermanEquivᵢ.intro hp hq
  intro v s hv hs
  rw [substᵢ_eq_self₀ hp hv, substᵢ_eq_self₀ hq hv]
  exact h s hs

lemma FefermanEquivᵢ.of_freeᵢ (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) (hq : IsSemiformulaᵢ ℒₒᵣ 1 q)
    (h : FefermanEquivᵢ τ.val 0 (freeᵢ ℒₒᵣ p) (freeᵢ ℒₒᵣ q)) : FefermanEquivᵢ τ.val 1 p q := by
  have key {p q v s : V} (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) (hq : IsSemiformulaᵢ ℒₒᵣ 1 q)
      (h : FefermanEquivᵢ τ.val 0 (freeᵢ ℒₒᵣ p) (freeᵢ ℒₒᵣ q)) (hv : IsSemitermVec ℒₒᵣ 1 0 v)
      (hs : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ v p)) :
      FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ v q) := by
    obtain ⟨t, rfl⟩ : ∃ t, v = ?[t] := eq_singleton_iff_len_eq_one.mp hv.lh
    have d : FefermanDerivableᵢ τ.val (∅ : V) (^∀ (p ^🡒 q)) := by
      apply FefermanDerivableᵢ.allRight (by simp [hp, hq])
      rw [freeᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ]
      apply FefermanDerivableᵢ.impRight
      exact h.derivable_iff_zero.mp <| .initial (by simp [hp]) (by simp)
    have d := (d.weakening hs.isFormulaSetᵢ (by simp)).specialize (u := t) (by simpa using hv)
    rw [substs1ᵢ, substᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ] at d
    exact d.mp hs
  exact .intro hp hq fun _ _ hv _ ↦ ⟨key hp hq h hv, key hq hp h.symm hv⟩

private lemma equiv_free {k' u' g' q : V} (hu : IsSemitermVec ℒₒᵣ k 0 u)
    (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) (hp : IsSemiformulaᵢ ℒₒᵣ (k + 1) p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) (hu' : IsSemitermVec ℒₒᵣ k' 0 u')
    (hg' : IsSemitermVec ℒₒᵣ (len g') 0 g') (hq : IsSemiformulaᵢ ℒₒᵣ (k' + 1) q)
    (hf' : ∀ x ∈ freeVariablesᵢ ℒₒᵣ q, x < len g')
    (h : FefermanEquivᵢ τ.val 0
      (slashᵢ E (^&0 ∷ termShiftVec ℒₒᵣ k u) (termShiftVec ℒₒᵣ (len g) g) p)
      (slashᵢ E (^&0 ∷ termShiftVec ℒₒᵣ k' u') (termShiftVec ℒₒᵣ (len g') g') q)) :
    FefermanEquivᵢ τ.val 0 (^∀ (slashᵢ E (qVec ℒₒᵣ u) g p))
        (^∀ (slashᵢ E (qVec ℒₒᵣ u') g' q)) ∧
      FefermanEquivᵢ τ.val 0 (^∃ (slashᵢ E (qVec ℒₒᵣ u) g p))
        (^∃ (slashᵢ E (qVec ℒₒᵣ u') g' q)) := by
  have h₁ : IsSemiformulaᵢ ℒₒᵣ 1 (slashᵢ E (qVec ℒₒᵣ u) g p) := by
    simpa using hp.slash hg hu.qVec
  have h₂ : IsSemiformulaᵢ ℒₒᵣ 1 (slashᵢ E (qVec ℒₒᵣ u') g' q) := by
    simpa using hq.slash hg' hu'.qVec
  rw [← freeᵢ_slashᵢ_qVec hg hp hf hu, ← freeᵢ_slashᵢ_qVec hg' hq hf' hu'] at h
  have h := FefermanEquivᵢ.of_freeᵢ h₁ h₂ h
  exact ⟨.all (by simpa using h), .exs (by simpa using h)⟩

private lemma termSubstVec_termFvSubstVec_qVec (hu : IsSemitermVec ℒₒᵣ (len u) 0 u)
    (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) (hw : IsSemitermVec ℒₒᵣ n (len u) w)
    (hf : ∀ i < n, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < len g) :
    termSubstVec ℒₒᵣ (n + 1) (^&0 ∷ termShiftVec ℒₒᵣ (len u) u)
        (termFvSubstVec ℒₒᵣ (n + 1) (termShiftVec ℒₒᵣ (len g) g) (qVec ℒₒᵣ w)) =
      ^&0 ∷ termShiftVec ℒₒᵣ n (termSubstVec ℒₒᵣ n u (termFvSubstVec ℒₒᵣ n g w)) := by
  have hg' := isSemitermVec_shift hg
  have hgw := (hg'.weaken zero_le).termFvSubstVec hw
  have hgw' := (hg.weaken zero_le).termFvSubstVec hw
  rw [termFvSubstVec_qVec_closed hg' hw, termSubstVec_cons_qVec hgw]
  congr 1
  apply nth_ext' n (by simp [hgw.isUTerm]) (by simp [(hu.termSubstVec hgw').isUTerm])
  intro i hi
  rw [nth_termSubstVec hgw.isUTerm hi, nth_termShiftVec (hu.termSubstVec hgw').isUTerm hi,
    nth_termSubstVec hgw'.isUTerm hi, termShift_termSubsts (hgw'.nth hi) hu,
    nth_termFvSubstVec hw.isUTerm hi, nth_termFvSubstVec hw.isUTerm hi,
    termShift_termFvSubst_of_lt hg (hw.nth hi) (hf i hi)]

namespace SlashConjunctᵢ.IsSound

variable (hE : E.IsSound τ N)

include hE

/-! ### Substitution and shift -/

/-- The slash translation commutes with substitution, up to equivalence. -/
theorem slashᵢ_substᵢ (hu : IsSemitermVec ℒₒᵣ (len u) 0 u) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (hw : IsSemitermVec ℒₒᵣ n (len u) w)
    (hfw : ∀ i < n, ∀ x ∈ termFreeVariables ℒₒᵣ w.[i], x < len g) (hp : IsSemiformulaᵢ ℒₒᵣ n p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) (hN : depthᵢ ℒₒᵣ p ≤ N) :
    FefermanEquivᵢ τ.val 0 (slashᵢ E u g (substᵢ ℒₒᵣ w p))
      (slashᵢ E (termSubstVec ℒₒᵣ n u (termFvSubstVec ℒₒᵣ n g w)) g p) := by
  obtain rfl : len w = n := hw.lh
  let fu : V → V → V → V → V := fun _ u _ _ ↦ Max.max u (^&0 ∷ termShiftVec ℒₒᵣ (len u) u)
  have hfu : 𝚺ᴬ₁-Function₄ fu := by definability
  let fg : V → V → V → V → V := fun _ _ g _ ↦ Max.max g (termShiftVec ℒₒᵣ (len g) g)
  have hfg : 𝚺ᴬ₁-Function₄ fg := by definability
  let fq : V → V → V → V → V := fun _ _ _ w ↦ Max.max w (qVec ℒₒᵣ w)
  have hfq : 𝚺ᴬ₁-Function₄ fq := by definability
  induction p, u, g, w using bounded_all_sigma1_order_induction₃' hfu hfg hfq with
  | definable => definability
  | ind p u g w ih =>
    have hwg := (hg.weaken zero_le).termFvSubstVec hw
    have hu' := hu.termSubstVec hwg
    have ih' {q : V} (hlt : q < p) (hq : IsSemiformulaᵢ ℒₒᵣ (len w) q)
        (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ q, x < len g) (hN : depthᵢ ℒₒᵣ q ≤ N) :=
      ih q hlt u (by simp [fu]) g (by simp [fg]) w (by simp [fq]) hu hg hf hN hw hfw hq
    have hqw : ∀ i < len w + 1, ∀ x ∈ termFreeVariables ℒₒᵣ (qVec ℒₒᵣ w).[i], x < len g := by
      intro i hi
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · simp [qVec]
      · have hi : i < len w := by simpa using hi
        simpa [qVec, nth_termBShiftVec hw.isUTerm hi, (hw.nth hi).isUTerm] using hfw i hi
    have instances {q : V} (hlt : q < p) (hq : IsSemiformulaᵢ ℒₒᵣ (len w + 1) q)
        (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ q, x < len g) (hN : depthᵢ ℒₒᵣ q ≤ N) := by
      have hq' : len (qVec ℒₒᵣ w) = len w + 1 := len_qVec hw.isUTerm
      have hs : len (^&0 ∷ termShiftVec ℒₒᵣ (len u) u) = len u + 1 := by simp [hu.isUTerm]
      have hsg : len (termShiftVec ℒₒᵣ (len g) g) = len g := by simp [hg.isUTerm]
      have hq₁ : IsSemiformulaᵢ ℒₒᵣ (len u + 1) (substᵢ ℒₒᵣ (qVec ℒₒᵣ w) q) := hq.subst hw.qVec
      have h := ih q hlt (^&0 ∷ termShiftVec ℒₒᵣ (len u) u) (by simp [fu])
        (termShiftVec ℒₒᵣ (len g) g) (by simp [fg]) (qVec ℒₒᵣ w) (by simp [fq])
        (isSemitermVec_cons_shift hu) (isSemitermVec_shift hg) (by rwa [hsg]) hN
        (by rw [hq', hs]; exact hw.qVec) (by rwa [hq', hsg]) (by rwa [hq'])
      rw [hq', termSubstVec_termFvSubstVec_qVec hu hg hw hfw] at h
      apply equiv_free hu hg hq₁ _ hu' hg hq hf h
      intro x hx
      rcases mem_freeVariablesᵢ_substᵢ hq hw.qVec x hx with hx | ⟨i, hi, hx⟩
      · exact hf x hx
      · exact hqw i hi x hx
    rcases IsSemiformulaᵢ.case_iff.mp hp with
      (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
        ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
    · have hv' := (hg.weaken zero_le).termFvSubstVec hv
      have hwv := hw.termSubstVec hv
      have hwv' := (hg.weaken zero_le).termFvSubstVec hwv
      have e : slashᵢ E u g (substᵢ ℒₒᵣ w (^rel k R v)) =
          slashᵢ E (termSubstVec ℒₒᵣ (len w) u (termFvSubstVec ℒₒᵣ (len w) g w)) g
            (^rel k R v) := by
        rw [substᵢ_rel hR hv.isUTerm, slashᵢ_rel hR hwv.isUTerm, slashᵢ_rel hR hv.isUTerm]
        congr 1
        apply nth_ext' k (by simp [hwv'.isUTerm]) (by simp [hv'.isUTerm])
        intro i hi
        rw [nth_termSubstVec hwv'.isUTerm hi, nth_termSubstVec hv'.isUTerm hi,
          nth_termFvSubstVec hwv.isUTerm hi, nth_termFvSubstVec hv.isUTerm hi,
          nth_termSubstVec hv.isUTerm hi, termFvSubst_termSubst hg hw (hv.nth hi),
          termSubst_termSubst hwg ((hv.nth hi).termFvSubst (hg.weaken zero_le))]
      rw [e]
      exact .refl (hp.slash hg hu')
    · simpa using .refl (by simp)
    · have hf : (∀ x ∈ freeVariablesᵢ ℒₒᵣ p₁, x < len g) ∧
          ∀ x ∈ freeVariablesᵢ ℒₒᵣ p₂, x < len g := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, or_imp, forall_and] using hf
      have hN : depthᵢ ℒₒᵣ p₁ ≤ N ∧ depthᵢ ℒₒᵣ p₂ ≤ N := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using hN
      simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, (h₁.subst hw).isUFormulaᵢ, (h₂.subst hw).isUFormulaᵢ]
        using (ih' (by simp) h₁ hf.1 hN.1).and (ih' (by simp) h₂ hf.2 hN.2)
    · have hf : (∀ x ∈ freeVariablesᵢ ℒₒᵣ p₁, x < len g) ∧
          ∀ x ∈ freeVariablesᵢ ℒₒᵣ p₂, x < len g := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, or_imp, forall_and] using hf
      have hN : depthᵢ ℒₒᵣ p₁ ≤ N ∧ depthᵢ ℒₒᵣ p₂ ≤ N := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using hN
      simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, (h₁.subst hw).isUFormulaᵢ, (h₂.subst hw).isUFormulaᵢ]
        using (ih' (by simp) h₁ hf.1 hN.1).or (ih' (by simp) h₂ hf.2 hN.2)
    · have hf' : (∀ x ∈ freeVariablesᵢ ℒₒᵣ p₁, x < len g) ∧
          ∀ x ∈ freeVariablesᵢ ℒₒᵣ p₂, x < len g := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, or_imp, forall_and] using hf
      have hN' : depthᵢ ℒₒᵣ p₁ < N ∧ depthᵢ ℒₒᵣ p₂ < N := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using hN
      have h := hE.equiv_substᵢ hu hg hw hfw hp hf hN
      rw [substᵢ_imp h₁.isUFormulaᵢ h₂.isUFormulaᵢ] at h ⊢
      rw [slashᵢ_imp (h₁.subst hw).isUFormulaᵢ (h₂.subst hw).isUFormulaᵢ,
        slashᵢ_imp h₁.isUFormulaᵢ h₂.isUFormulaᵢ]
      exact ((ih' (by simp) h₁ hf'.1 hN'.1.le).imp (ih' (by simp) h₂ hf'.2 hN'.2.le)).and h
    · have hf' : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p₁, x < len g := by simpa [h₁.isUFormulaᵢ] using hf
      have hN' : depthᵢ ℒₒᵣ p₁ < N := by simpa [h₁.isUFormulaᵢ] using hN
      have h := hE.equiv_substᵢ hu hg hw hfw hp hf hN
      rw [substᵢ_all h₁.isUFormulaᵢ] at h ⊢
      rw [slashᵢ_all (h₁.subst hw.qVec).isUFormulaᵢ, slashᵢ_all h₁.isUFormulaᵢ]
      exact (instances (by simp) h₁ hf' hN'.le).1.and h
    · have hf' : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p₁, x < len g := by simpa [h₁.isUFormulaᵢ] using hf
      have hN' : depthᵢ ℒₒᵣ p₁ < N := by simpa [h₁.isUFormulaᵢ] using hN
      rw [substᵢ_exs h₁.isUFormulaᵢ, slashᵢ_exs (h₁.subst hw.qVec).isUFormulaᵢ,
        slashᵢ_exs h₁.isUFormulaᵢ]
      exact (instances (by simp) h₁ hf' hN'.le).2

/-- Translating a shifted formula is dropping the term for the first free variable, up to
equivalence. -/
theorem slashᵢ_shiftᵢ (hu : IsSemitermVec ℒₒᵣ (len u) 0 u) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (hx : IsTerm ℒₒᵣ x) (hp : IsSemiformulaᵢ ℒₒᵣ (len u) p)
    (hf : ∀ y ∈ freeVariablesᵢ ℒₒᵣ p, y < len g) (hN : depthᵢ ℒₒᵣ p ≤ N) :
    FefermanEquivᵢ τ.val 0 (slashᵢ E u (x ∷ g) (shiftᵢ ℒₒᵣ p)) (slashᵢ E u g p) := by
  let fu : V → V → V → V → V := fun _ u _ _ ↦ Max.max u (^&0 ∷ termShiftVec ℒₒᵣ (len u) u)
  have hfu : 𝚺ᴬ₁-Function₄ fu := by definability
  let fg : V → V → V → V → V := fun _ _ g _ ↦ Max.max g (termShiftVec ℒₒᵣ (len g) g)
  have hfg : 𝚺ᴬ₁-Function₄ fg := by definability
  let fx : V → V → V → V → V := fun _ _ _ x ↦ Max.max x (termShift ℒₒᵣ x)
  have hfx : 𝚺ᴬ₁-Function₄ fx := by definability
  induction p, u, g, x using bounded_all_sigma1_order_induction₃' hfu hfg hfx with
  | definable => definability
  | ind p u g x ih =>
    have hxg : IsSemitermVec ℒₒᵣ (len (x ∷ g)) 0 (x ∷ g) := by simp [hx, hg]
    have ih' {q : V} (hlt : q < p) (hq : IsSemiformulaᵢ ℒₒᵣ (len u) q)
        (hf : ∀ y ∈ freeVariablesᵢ ℒₒᵣ q, y < len g) (hN : depthᵢ ℒₒᵣ q ≤ N) :=
      ih q hlt u (by simp [fu]) g (by simp [fg]) x (by simp [fx]) hu hg hx hq hf hN
    have instances {q : V} (hlt : q < p) (hq : IsSemiformulaᵢ ℒₒᵣ (len u + 1) q)
        (hf : ∀ y ∈ freeVariablesᵢ ℒₒᵣ q, y < len g) (hN : depthᵢ ℒₒᵣ q ≤ N) := by
      have hs : len (^&0 ∷ termShiftVec ℒₒᵣ (len u) u) = len u + 1 := by simp [hu.isUTerm]
      have hsg : len (termShiftVec ℒₒᵣ (len g) g) = len g := by simp [hg.isUTerm]
      have h := ih q hlt (^&0 ∷ termShiftVec ℒₒᵣ (len u) u) (by simp [fu])
        (termShiftVec ℒₒᵣ (len g) g) (by simp [fg]) (termShift ℒₒᵣ x) (by simp [fx])
        (isSemitermVec_cons_shift hu) (isSemitermVec_shift hg) hx.termShift (by rwa [hs])
        (by rwa [hsg]) hN
      rw [← termShiftVec_cons hx.isUTerm hg.isUTerm, ← len_adjoin x g] at h
      apply equiv_free hu hxg hq.shift _ hu hg hq hf h
      intro y hy
      obtain ⟨z, hz, rfl⟩ := (mem_freeVariablesᵢ_shiftᵢ_iff hq.isUFormulaᵢ).mp hy
      simpa using hf z hz
    rcases IsSemiformulaᵢ.case_iff.mp hp with
      (⟨k, R, v, hR, hv, rfl⟩ | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
        ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
    · have e : slashᵢ E u (x ∷ g) (shiftᵢ ℒₒᵣ (^rel k R v)) = slashᵢ E u g (^rel k R v) := by
        rw [shiftᵢ_rel hR hv.isUTerm, slashᵢ_rel hR hv.termShiftVec.isUTerm,
          slashᵢ_rel hR hv.isUTerm]
        congr 2
        apply nth_ext' k (by simp [hv.isUTerm]) (by simp [hv.isUTerm])
        intro i hi
        rw [nth_termFvSubstVec hv.termShiftVec.isUTerm hi, nth_termFvSubstVec hv.isUTerm hi,
          nth_termShiftVec hv.isUTerm hi]
        apply termFvSubst_termShift_eq (hv.nth hi).isUTerm
        intro y hy
        have hy := hf y ((mem_freeVariablesᵢ_rel_iff hR hv.isUTerm).mpr ⟨i, hi, hy⟩)
        simp [hy]
      rw [e]
      exact .refl (hp.slash hg hu)
    · simpa using .refl (by simp)
    · have hf : (∀ x ∈ freeVariablesᵢ ℒₒᵣ p₁, x < len g) ∧
          ∀ x ∈ freeVariablesᵢ ℒₒᵣ p₂, x < len g := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, or_imp, forall_and] using hf
      have hN : depthᵢ ℒₒᵣ p₁ ≤ N ∧ depthᵢ ℒₒᵣ p₂ ≤ N := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using hN
      simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using
        (ih' (by simp) h₁ hf.1 hN.1).and (ih' (by simp) h₂ hf.2 hN.2)
    · have hf : (∀ x ∈ freeVariablesᵢ ℒₒᵣ p₁, x < len g) ∧
          ∀ x ∈ freeVariablesᵢ ℒₒᵣ p₂, x < len g := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, or_imp, forall_and] using hf
      have hN : depthᵢ ℒₒᵣ p₁ ≤ N ∧ depthᵢ ℒₒᵣ p₂ ≤ N := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using hN
      simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using
        (ih' (by simp) h₁ hf.1 hN.1).or (ih' (by simp) h₂ hf.2 hN.2)
    · have hf' : (∀ x ∈ freeVariablesᵢ ℒₒᵣ p₁, x < len g) ∧
          ∀ x ∈ freeVariablesᵢ ℒₒᵣ p₂, x < len g := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ, or_imp, forall_and] using hf
      have hN' : depthᵢ ℒₒᵣ p₁ < N ∧ depthᵢ ℒₒᵣ p₂ < N := by
        simpa [h₁.isUFormulaᵢ, h₂.isUFormulaᵢ] using hN
      have h := hE.equiv_shiftᵢ hu hg hx hp hf hN
      rw [shiftᵢ_imp h₁.isUFormulaᵢ h₂.isUFormulaᵢ] at h ⊢
      rw [slashᵢ_imp h₁.isUFormulaᵢ.shift h₂.isUFormulaᵢ.shift,
        slashᵢ_imp h₁.isUFormulaᵢ h₂.isUFormulaᵢ]
      exact ((ih' (by simp) h₁ hf'.1 hN'.1.le).imp (ih' (by simp) h₂ hf'.2 hN'.2.le)).and h
    · have hf' : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p₁, x < len g := by simpa [h₁.isUFormulaᵢ] using hf
      have hN' : depthᵢ ℒₒᵣ p₁ < N := by simpa [h₁.isUFormulaᵢ] using hN
      have h := hE.equiv_shiftᵢ hu hg hx hp hf hN
      rw [shiftᵢ_all h₁.isUFormulaᵢ] at h ⊢
      rw [slashᵢ_all h₁.isUFormulaᵢ.shift, slashᵢ_all h₁.isUFormulaᵢ]
      exact (instances (by simp) h₁ hf' hN'.le).1.and h
    · have hf' : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p₁, x < len g := by simpa [h₁.isUFormulaᵢ] using hf
      have hN' : depthᵢ ℒₒᵣ p₁ < N := by simpa [h₁.isUFormulaᵢ] using hN
      rw [shiftᵢ_exs h₁.isUFormulaᵢ, slashᵢ_exs h₁.isUFormulaᵢ.shift, slashᵢ_exs h₁.isUFormulaᵢ]
      exact (instances (by simp) h₁ hf' hN'.le).2

lemma slashᵢ_freeᵢ (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) (hp : IsSemiformulaᵢ ℒₒᵣ 1 p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) (hN : depthᵢ ℒₒᵣ p ≤ N) :
    FefermanEquivᵢ τ.val 0
      (slashᵢ E 0 (^&0 ∷ termShiftVec ℒₒᵣ (len g) g) (freeᵢ ℒₒᵣ p))
      (freeᵢ ℒₒᵣ (slashᵢ E (qVec ℒₒᵣ 0) g p)) := by
  have hg' := isSemitermVec_cons_shift hg
  have hl : len (termShiftVec ℒₒᵣ (len g) g) = len g := by simp [hg.isUTerm]
  have h₁ := hE.slashᵢ_substᵢ (u := 0) (w := ?[^&0]) (n := 1) (by simp) hg' (by simp)
    (by
      intro i hi x hx
      obtain rfl : i = 0 := by simpa using hi
      obtain rfl : x = 0 := by simpa using hx
      simp) hp.shift
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (mem_freeVariablesᵢ_shiftᵢ_iff hp.isUFormulaᵢ).mp hx
      simpa [hl] using hf y hy) (by simpa using hN)
  have e : termSubstVec ℒₒᵣ 1 0
      (termFvSubstVec ℒₒᵣ 1 (^&0 ∷ termShiftVec ℒₒᵣ (len g) g) ?[^&0]) = (?[^&0] : V) := by
    have h := termFvSubstVec_cons (L := ℒₒᵣ) (k := 0) (w := ^&0 ∷ termShiftVec ℒₒᵣ (len g) g)
      (t := ^&0) (v := 0) (by simp) (by simp)
    rw [zero_add] at h
    rw [h]
    simp
  rw [e] at h₁
  have h₂ := hE.slashᵢ_shiftᵢ (u := ?[^&0]) (x := ^&0) (p := p) (by simp) (isSemitermVec_shift hg)
    (by simp) (by simpa using hp) (by rwa [hl]) hN
  have h₃ := freeᵢ_slashᵢ_qVec (E := E) (k := 0) (u := 0) hg (by simpa using hp) hf (.nil 0)
  rw [termShiftVec_nil] at h₃
  rw [h₃]
  exact h₁.trans h₂

lemma slashᵢ_substs1ᵢ (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) (ht : IsTerm ℒₒᵣ t)
    (hft : ∀ x ∈ termFreeVariables ℒₒᵣ t, x < len g) (hp : IsSemiformulaᵢ ℒₒᵣ 1 p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) (hN : depthᵢ ℒₒᵣ p ≤ N) :
    FefermanEquivᵢ τ.val 0 (slashᵢ E 0 g (substs1ᵢ ℒₒᵣ t p))
      (substs1ᵢ ℒₒᵣ (termFvSubst ℒₒᵣ g t) (slashᵢ E (qVec ℒₒᵣ 0) g p)) := by
  have hgt : IsTerm ℒₒᵣ (termFvSubst ℒₒᵣ g t) := ht.termFvSubst hg
  have h := hE.slashᵢ_substᵢ (u := 0) (w := ?[t]) (n := 1) (by simp) hg (by simpa using ht)
    (by
      intro i hi
      obtain rfl : i = 0 := by simpa using hi
      simpa using hft) hp hf hN
  have e : termSubstVec ℒₒᵣ 1 0 (termFvSubstVec ℒₒᵣ 1 g ?[t]) = ?[termFvSubst ℒₒᵣ g t] := by
    have h := termFvSubstVec_cons (L := ℒₒᵣ) (k := 0) (w := g) (v := 0) ht.isUTerm (by simp)
    rw [zero_add] at h
    rw [h, termFvSubstVec_nil, termSubstVec_cons₁ hgt.isUTerm, substs_nil hgt]
  have h₀ : IsSemitermVec ℒₒᵣ 0 0 (0 : V) := .nil 0
  rw [e] at h
  rw [substs1ᵢ, substs1ᵢ, substᵢ_slashᵢ (k := 1) (n := 1) (m := 0) hg hp
    (by simpa using h₀.qVec) (by simp [hgt])]
  have e' := termSubstVec_singleton_qVec h₀ (termFvSubst ℒₒᵣ g t)
  rw [zero_add] at e'
  rwa [e']

/-! ### The conjunct -/

/-- The slash translation of a formula implies the conjunct for it. -/
theorem of_slashᵢ (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) (hp : IsFormulaᵢ ℒₒᵣ p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) (hN : depthᵢ ℒₒᵣ p ≤ N)
    (h : FefermanDerivableᵢ τ.val s (slashᵢ E 0 g p)) : FefermanDerivableᵢ τ.val s (E 0 g p) := by
  suffices FefermanDerivableᵢ τ.val (insert (slashᵢ E 0 g p) ∅) (E 0 g p) from
    this.cut_of_subset (by simp) h
  clear h
  have hS {g p : V} (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) (hp : IsFormulaᵢ ℒₒᵣ p) :
      IsFormulaSetᵢ ℒₒᵣ (insert (slashᵢ E 0 g p) (∅ : V)) := by
    simp [hp.slash hg (.nil (L := ℒₒᵣ) 0)]
  revert hg hf hN
  have hshift : 𝚺ᴬ₁-Function₁[V] fun g ↦ ^&0 ∷ termShiftVec ℒₒᵣ (len g) g := by definability
  induction g, hp using IsFormulaᵢ.sigma1_free_induction₂ hshift with
  | definable => definability
  | rel g k R v hR hv =>
    intro hg hf _
    exact hE.of_rel hg hR hv hf <| .initial (hS hg (by simp [hR, hv])) (by simp)
  | falsum g =>
    intro hg _ _
    rw [slashᵢ_falsum]
    exact .falsum (E.isSemiformulaᵢ (k := 0) (by simp) hg (by simp)) <|
      .initial (by simp) (by simp)
  | and g p q hp hq ihp ihq =>
    intro hg hf hN
    have hf : (∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) ∧ ∀ x ∈ freeVariablesᵢ ℒₒᵣ q, x < len g := by
      simpa [hp.isUFormulaᵢ, hq.isUFormulaᵢ, or_imp, forall_and] using hf
    have hN : depthᵢ ℒₒᵣ p ≤ N ∧ depthᵢ ℒₒᵣ q ≤ N := by
      simpa [hp.isUFormulaᵢ, hq.isUFormulaᵢ] using hN
    have h := hS hg (p := p ^⋏ q) (by simp [hp, hq])
    rw [slashᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ] at h ⊢
    have d := FefermanDerivableᵢ.initial (τ := τ.val) h
      (p := slashᵢ E 0 g p ^⋏ slashᵢ E 0 g q) (by simp)
    have ht : IsFormulaSetᵢ ℒₒᵣ (insert p (insert q (∅ : V))) := by simp [hp, hq]
    have htN : ∀ x ∈ insert p (insert q (∅ : V)), depthᵢ ℒₒᵣ x ≤ N := by simp [hN]
    apply hE.of_boundedDerivableᵢ h hg (t := insert p (insert q ∅))
      (.andRight (.initial ht htN (by simp)) (.initial ht htN (by simp)))
    intro x hx
    obtain rfl | rfl : x = p ∨ x = q := by simpa using hx
    · exact (ihp hg hf.1 hN.1).cut_of_subset (by simp) d.and_left
    · exact (ihq hg hf.2 hN.2).cut_of_subset (by simp) d.and_right
  | or g p q hp hq ihp ihq =>
    intro hg hf hN
    have hf : (∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) ∧ ∀ x ∈ freeVariablesᵢ ℒₒᵣ q, x < len g := by
      simpa [hp.isUFormulaᵢ, hq.isUFormulaᵢ, or_imp, forall_and] using hf
    have hN : depthᵢ ℒₒᵣ p ≤ N ∧ depthᵢ ℒₒᵣ q ≤ N := by
      simpa [hp.isUFormulaᵢ, hq.isUFormulaᵢ] using hN
    rw [slashᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ]
    have dp : BoundedDerivableᵢ ℒₒᵣ N (insert p (∅ : V)) p :=
      .initial (by simp [hp]) (by simp [hN]) (by simp)
    have dq : BoundedDerivableᵢ ℒₒᵣ N (insert q (∅ : V)) q :=
      .initial (by simp [hq]) (by simp [hN]) (by simp)
    apply FefermanDerivableᵢ.orLeft
    · exact hE.of_boundedDerivableᵢ (hS hg hp) hg (dp.orRight₁ hq hN.2)
        (by simpa using ihp hg hf.1 hN.1)
    · exact hE.of_boundedDerivableᵢ (hS hg hq) hg (dq.orRight₂ hp hN.1)
        (by simpa using ihq hg hf.2 hN.2)
  | imp g p q hp hq _ _ =>
    intro hg _ _
    have h := hS hg (p := p ^🡒 q) (by simp [hp, hq])
    rw [slashᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ] at h ⊢
    exact FefermanDerivableᵢ.and_right (.initial h (mem_bitInsert_iff.mpr (.inl rfl)))
  | all g p hp _ =>
    intro hg _ _
    have h := hS hg (p := ^∀ p) (by simp [hp])
    rw [slashᵢ_all hp.isUFormulaᵢ] at h ⊢
    exact FefermanDerivableᵢ.and_right (.initial h (mem_bitInsert_iff.mpr (.inl rfl)))
  | exs g p hp ih =>
    intro hg hf hN
    have hp' : IsFormulaᵢ ℒₒᵣ (^∃ p) := by simp [hp]
    have hf' : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g := by simpa [hp.isUFormulaᵢ] using hf
    have hN' : depthᵢ ℒₒᵣ p < N := by simpa [hp.isUFormulaᵢ] using hN
    have hg' := isSemitermVec_cons_shift hg
    have hl : len (termShiftVec ℒₒᵣ (len g) g) = len g := by simp [hg.isUTerm]
    have hq := isSemiformulaᵢ_slashᵢ_qVec (E := E) hg hp
    have hq' : IsFormulaSetᵢ ℒₒᵣ (insert (freeᵢ ℒₒᵣ (slashᵢ E (qVec ℒₒᵣ 0) g p))
      (setShiftᵢ ℒₒᵣ (∅ : V))) := by simp [hq]
    have e := E.shiftᵢ_eq (.nil (L := ℒₒᵣ) 0) hg hp' hf
    rw [termShiftVec_nil] at e
    rw [slashᵢ_exs hp.isUFormulaᵢ]
    apply FefermanDerivableᵢ.exsLeft hq
    rw [e]
    apply (hE.equiv_shiftᵢ (x := ^&0) (by simp) (isSemitermVec_shift hg) (by simp)
      (by simp [hp]) (by rwa [hl]) hN).derivable_iff_zero.mp
    rw [shiftᵢ_exs hp.isUFormulaᵢ]
    have hfN : depthᵢ ℒₒᵣ (freeᵢ ℒₒᵣ p) ≤ N := by rw [depthᵢ_freeᵢ hp]; exact hN'.le
    apply hE.of_boundedDerivableᵢ hq' hg' (t := insert (freeᵢ ℒₒᵣ p) ∅)
      (.exsRight hp.shift (by simpa [hp.isUFormulaᵢ] using hN) (u := ^&0) (by simp)
        (.initial (by simp [hp]) (by simpa using hfN) (by simp [freeᵢ])))
    intro x hx
    obtain rfl : x = freeᵢ ℒₒᵣ p := by simpa using hx
    apply (ih hg' (freeVariablesᵢ_freeᵢ_lt hg hp hf') hfN).cut_of_subset (by simp)
    exact (hE.slashᵢ_freeᵢ hg hp hf' hN'.le).derivable_iff_zero.mpr (.initial hq' (by simp))

/-! ### Derivations -/

private lemma of_setShiftᵢ {b : V} (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) (hx : IsTerm ℒₒᵣ x)
    (hs : IsFormulaSetᵢ ℒₒᵣ s) (hf : ∀ q ∈ s, ∀ y ∈ freeVariablesᵢ ℒₒᵣ q, y < len g)
    (hN : ∀ q ∈ s, depthᵢ ℒₒᵣ q ≤ N) (hb : IsFormulaSetᵢ ℒₒᵣ b) (hsb : ∀ y ∈ setSlashᵢ E g s, y ∈ b)
    (ht : ∀ y ∈ t, FefermanDerivableᵢ τ.val b y ∨ y ∈ setSlashᵢ E (x ∷ g) (setShiftᵢ ℒₒᵣ s))
    (h : FefermanDerivableᵢ τ.val t p) : FefermanDerivableᵢ τ.val b p := by
  apply h.cut_set hb
  intro y hy
  rcases ht y hy with h' | h'
  · exact h'
  · obtain ⟨z, hz, rfl⟩ := mem_setSlashᵢ_iff.mp h'
    obtain ⟨q, hq, rfl⟩ := mem_setShiftᵢ_iff.mp hz
    have h := hE.slashᵢ_shiftᵢ (u := 0) (x := x) (by simp) hg hx (by simpa using hs q hq)
      (hf q hq) (hN q hq)
    exact h.derivable_iff_zero.mpr <| .initial hb <| hsb _ <| slashᵢ_mem_setSlashᵢ hq

private lemma conjunct_of_boundedDerivableᵢ (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (hf : ∀ q ∈ s, ∀ y ∈ freeVariablesᵢ ℒₒᵣ q, y < len g) (h : BoundedDerivableᵢ ℒₒᵣ N s r) :
    FefermanDerivableᵢ τ.val (setSlashᵢ E g s) (E 0 g r) := by
  have hs := h.derivableᵢ.isFormulaSetᵢ
  apply hE.of_boundedDerivableᵢ (hs.slash hg) hg h
  intro q hq
  exact hE.of_slashᵢ hg (hs q hq) (hf q hq) (h.depthᵢ_antecedent_le q hq) <|
    .initial (hs.slash hg) (slashᵢ_mem_setSlashᵢ hq)

/-- The slash translation of a derivation with formulas of depth at most `N` is derivable, at all
closed terms for sufficiently many free variables. -/
theorem slash_of_boundedDerivableᵢ (h : BoundedDerivableᵢ ℒₒᵣ N s r) :
    ∃ m, ∀ g, IsSemitermVec ℒₒᵣ (len g) 0 g → m ≤ len g →
      FefermanDerivableᵢ τ.val (setSlashᵢ E g s) (slashᵢ E 0 g r) := by
  obtain ⟨C, hC, d, hd, e⟩ := h
  suffices ∀ d g, d ∈ C → IsSemitermVec ℒₒᵣ (len g) 0 g → d ≤ len g →
      FefermanDerivableᵢ τ.val (setSlashᵢ E g (π₁ (fstIdx d))) (slashᵢ E 0 g (π₂ (fstIdx d))) from
    ⟨d, fun g hg hl ↦ by simpa [e] using this d g hd hg hl⟩
  clear! d s r
  let f (_ g : V) : V := Max.max g (^&0 ∷ termShiftVec ℒₒᵣ (len g) g)
  have hf : 𝚺ᴬ₁-Function₂ f := by definability
  intro d g
  induction d, g using bounded_all_sigma1_order_induction'' hf with
  | definable => definability
  | ind d g ih =>
    intro hd hg hl
    have hb : BoundedDerivableᵢ ℒₒᵣ N (π₁ (fstIdx d)) (π₂ (fstIdx d)) := ⟨C, hC, d, hd, by simp⟩
    obtain ⟨s, r, p, q, d₁, d₂, rfl, hs, hr, h⟩ :=
      Fixpoint.Construction.StrongFinite.strong_finite
        (c := Derivationᵢ.construction (V := V) ℒₒᵣ) (v := ![]) (hC d hd).1
    set d := derivationNodeᵢ ⟪s, r⟫ p q d₁ d₂ with hde
    simp only [hde, fstIdx_derivationNodeᵢ, pi₁_pair, pi₂_pair] at hb ⊢
    -- The free variables of all the formulas in the derivation are below the length of `g`.
    have prem {e s' r' : V} (h : fstIdx e = ⟪s', r'⟫ ∧ e ∈ C ∧ e < d) :
        BoundedDerivableᵢ ℒₒᵣ N s' r' ∧ s' < d ∧ r' < d := by
      have he : ⟪s', r'⟫ ≤ e := h.1 ▸ fstIdx_le_self e
      exact ⟨⟨C, hC, e, h.2.1, h.1⟩, ((le_pair_left _ _).trans he).trans_lt h.2.2,
        ((le_pair_right _ _).trans he).trans_lt h.2.2⟩
    have hsd : s < d := (le_pair_left _ _).trans_lt (conclusion_lt_derivationNodeᵢ _ _ _ _ _)
    have hrd : r < d := (le_pair_right _ _).trans_lt (conclusion_lt_derivationNodeᵢ _ _ _ _ _)
    have hpd : p < d := p_lt_derivationNodeᵢ _ _ _ _ _
    have hqd : q < d := q_lt_derivationNodeᵢ _ _ _ _ _
    have fv {p : V} (hpd : p < d) (hp : IsUFormulaᵢ ℒₒᵣ p) :
        ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g := fun x hx ↦
      ((lt_of_mem_freeVariablesᵢ hp x hx).trans hpd).trans_le hl
    have fvs {s : V} (hsd : s < d) (hs : IsFormulaSetᵢ ℒₒᵣ s) :
        ∀ p ∈ s, ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g := fun p hp ↦
      fv ((lt_of_mem hp).trans hsd) (hs p hp).isUFormulaᵢ
    have ih₀ {e s' r' : V} (h : fstIdx e = ⟪s', r'⟫ ∧ e ∈ C ∧ e < d) :
        FefermanDerivableᵢ τ.val (setSlashᵢ E g s') (slashᵢ E 0 g r') := by
      simpa [h.1] using ih e h.2.2 g (by simp [f]) h.2.1 hg (h.2.2.le.trans hl)
    have hg' := isSemitermVec_cons_shift hg
    have hlg : len (^&0 ∷ termShiftVec ℒₒᵣ (len g) g) = len g + 1 := by simp [hg.isUTerm]
    have ih₁ {e s' r' : V} (h : fstIdx e = ⟪s', r'⟫ ∧ e ∈ C ∧ e < d) :
        FefermanDerivableᵢ τ.val (setSlashᵢ E (^&0 ∷ termShiftVec ℒₒᵣ (len g) g) s')
          (slashᵢ E 0 (^&0 ∷ termShiftVec ℒₒᵣ (len g) g) r') := by
      simpa [h.1] using ih e h.2.2 (^&0 ∷ termShiftVec ℒₒᵣ (len g) g) (by simp [f]) h.2.1 hg'
        ((h.2.2.le.trans hl).trans (by simp [hlg]))
    have hsg := isSemitermVec_shift hg
    have hlsg : len (termShiftVec ℒₒᵣ (len g) g) = len g := by simp [hg.isUTerm]
    have fvt (ht : IsTerm ℒₒᵣ q) : ∀ x ∈ termFreeVariables ℒₒᵣ q, x < len g := fun x hx ↦
      ((lt_of_mem_termFreeVariables ht.isUTerm x hx).trans hqd).trans_le hl
    have hS := hs.slash (E := E) hg
    have mem {x : V} (hx : x ∈ s) : FefermanDerivableᵢ τ.val (setSlashᵢ E g s) (slashᵢ E 0 g x) :=
      .initial hS (slashᵢ_mem_setSlashᵢ hx)
    have hEr := hE.conjunct_of_boundedDerivableᵢ hg (fvs hsd hs) hb
    cases h with
    | initial h => exact mem h
    | falsum h => exact .falsum (hr.slash hg (.nil 0)) (by simpa using mem h)
    | weakening h h₁ => exact .weakening hS (setSlashᵢ_subset_of_subset h) (ih₀ h₁)
    | shift e e' h₁ =>
      have hps := (prem h₁).1.derivableᵢ.isFormulaSetᵢ
      have hqf := (prem h₁).1.derivableᵢ.isFormulaᵢ
      have hpN := (prem h₁).1.depthᵢ_antecedent_le
      have hqN := (prem h₁).1.depthᵢ_succedent_le
      rcases nil_or_adjoin g with rfl | ⟨x, g₁, rfl⟩
      · exact absurd (hl.trans_eq len_nil) (not_le.mpr <| zero_le.trans_lt hpd)
      obtain ⟨hx, hg₁⟩ : IsTerm ℒₒᵣ x ∧ IsSemitermVec ℒₒᵣ (len g₁) 0 g₁ := by simpa using hg
      have hl₁ {y : V} (hy : y < d) : y ≤ len g₁ :=
        lt_succ_iff_le.mp <| (hy.trans_le hl).trans_eq (len_adjoin x g₁)
      have h : FefermanDerivableᵢ τ.val (setSlashᵢ E g₁ p) (slashᵢ E 0 g₁ q) := by
        simpa [h₁.1] using ih d₁ h₁.2.2 g₁ ((lt_adjoin' x g₁).le.trans (le_max_left _ _)) h₁.2.1 hg₁
          (hl₁ h₁.2.2)
      have iff {y : V} (hy : IsFormulaᵢ ℒₒᵣ y) (hyd : y < d) (hyN : depthᵢ ℒₒᵣ y ≤ N) :=
        hE.slashᵢ_shiftᵢ (u := 0) (by simp) hg₁ hx (by simpa using hy)
          (fun z hz ↦ (lt_of_mem_freeVariablesᵢ hy.isUFormulaᵢ z hz).trans_le (hl₁ hyd)) hyN
      rw [e']
      apply (iff hqf hqd hqN).derivable_iff_zero.mpr
      apply h.cut_set hS
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_setSlashᵢ_iff.mp hy
      apply (iff (hps z hz) ((lt_of_mem hz).trans hpd) (hpN z hz)).derivable_iff_zero.mp
      exact mem (by rw [e]; exact mem_setShiftᵢ_iff.mpr ⟨z, hz, rfl⟩)
    | cut h₁ h₂ => exact (ih₀ h₁).cut (by simpa using ih₀ h₂)
    | andRight e h₁ h₂ =>
      rw [e, slashᵢ_and (prem h₁).1.derivableᵢ.isFormulaᵢ.isUFormulaᵢ
        (prem h₂).1.derivableᵢ.isFormulaᵢ.isUFormulaᵢ]
      exact (ih₀ h₁).andRight (ih₀ h₂)
    | andLeft h h₁ =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.and.mp (hs _ h)
      have h := mem h
      rw [slashᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact h.and_right.cut <| (h.and_left.weakening_insert (hq.slash hg (.nil 0))).cut <| by
        simpa using ih₀ h₁
    | orRight₁ e h₁ =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (e ▸ hr)
      rw [e, slashᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact (ih₀ h₁).orRight₁ (hq.slash hg (.nil 0))
    | orRight₂ e h₁ =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (e ▸ hr)
      rw [e, slashᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact (ih₀ h₁).orRight₂ (hp.slash hg (.nil 0))
    | orLeft h h₁ h₂ =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (hs _ h)
      have h := mem h
      rw [slashᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact h.cut <| .orLeft (by simpa using ih₀ h₁) (by simpa using ih₀ h₂)
    | impRight e h₁ =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.imp.mp (e ▸ hr)
      rw [e] at hEr
      rw [e, slashᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact .andRight (.impRight (by simpa using ih₀ h₁)) hEr
    | impLeft h h₁ h₂ =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.imp.mp (hs _ h)
      have h := mem h
      rw [slashᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact (h.and_left.mp (ih₀ h₁)).cut (by simpa using ih₀ h₂)
    | allRight e h₁ =>
      have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa [e] using hr
      have hpN : depthᵢ ℒₒᵣ p < N := by simpa [e, hp.isUFormulaᵢ] using hb.depthᵢ_succedent_le
      rw [e] at hEr
      rw [e, slashᵢ_all hp.isUFormulaᵢ]
      apply FefermanDerivableᵢ.andRight _ hEr
      apply FefermanDerivableᵢ.allRight (isSemiformulaᵢ_slashᵢ_qVec hg hp)
      rw [setShiftᵢ_setSlashᵢ hg hs (fvs hsd hs)]
      apply (hE.slashᵢ_freeᵢ hg hp (fv hpd hp.isUFormulaᵢ) hpN.le).derivable_iff_zero.mp
      exact hE.of_setShiftᵢ (x := ^&0) hsg (by simp) hs (by simpa [hlsg] using fvs hsd hs)
        hb.depthᵢ_antecedent_le (hs.slash hsg) (by simp) (fun _ ↦ .inr) (ih₁ h₁)
    | allLeft h ht h₁ =>
      have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa using hs _ h
      have hpN : depthᵢ ℒₒᵣ p < N := by
        simpa [hp.isUFormulaᵢ] using hb.depthᵢ_antecedent_le _ h
      have h := mem h
      rw [slashᵢ_all hp.isUFormulaᵢ] at h
      have h := h.and_left.specialize (ht.termFvSubst hg)
      have h := (hE.slashᵢ_substs1ᵢ hg ht (fvt ht) hp (fv hpd hp.isUFormulaᵢ)
        hpN.le).derivable_iff_zero.mpr h
      exact h.cut (by simpa using ih₀ h₁)
    | exsRight e ht h₁ =>
      have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa [e] using hr
      have hpN : depthᵢ ℒₒᵣ p < N := by simpa [e, hp.isUFormulaᵢ] using hb.depthᵢ_succedent_le
      rw [e, slashᵢ_exs hp.isUFormulaᵢ]
      apply FefermanDerivableᵢ.exsRight (isSemiformulaᵢ_slashᵢ_qVec hg hp) (ht.termFvSubst hg)
      exact (hE.slashᵢ_substs1ᵢ hg ht (fvt ht) hp (fv hpd hp.isUFormulaᵢ)
        hpN.le).derivable_iff_zero.mp (ih₀ h₁)
    | exsLeft h h₁ =>
      have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa using hs _ h
      have hpN : depthᵢ ℒₒᵣ p < N := by
        simpa [hp.isUFormulaᵢ] using hb.depthᵢ_antecedent_le _ h
      have hq := isSemiformulaᵢ_slashᵢ_qVec (E := E) hg hp
      have h := mem h
      rw [slashᵢ_exs hp.isUFormulaᵢ] at h
      apply h.cut
      apply FefermanDerivableᵢ.exsLeft hq
      have e := shiftᵢ_slashᵢ (E := E) hg hr (fv hrd hr.isUFormulaᵢ) (.nil (L := ℒₒᵣ) 0)
      rw [termShiftVec_nil] at e
      rw [setShiftᵢ_setSlashᵢ hg hs (fvs hsd hs), e]
      apply (hE.slashᵢ_shiftᵢ (x := ^&0) (by simp) hsg (by simp) (by simpa using hr)
        (by simpa [hlsg] using fv hrd hr.isUFormulaᵢ) hb.depthᵢ_succedent_le).derivable_iff_zero.mp
      have hset : IsFormulaSetᵢ ℒₒᵣ (insert (freeᵢ ℒₒᵣ (slashᵢ E (qVec ℒₒᵣ 0) g p))
        (setSlashᵢ E (termShiftVec ℒₒᵣ (len g) g) s)) := by simp [hq, hs.slash hsg]
      apply hE.of_setShiftᵢ (x := ^&0) hsg (by simp) hs (by simpa [hlsg] using fvs hsd hs)
        hb.depthᵢ_antecedent_le hset (fun y hy ↦ by simp [hy]) _ (ih₁ h₁)
      intro y hy
      rw [setSlashᵢ_insert] at hy
      rcases mem_bitInsert_iff.mp hy with rfl | hy
      · apply Or.inl
        apply (hE.slashᵢ_freeᵢ hg hp (fv hpd hp.isUFormulaᵢ) hpN.le).derivable_iff_zero.mpr
        exact .initial hset (by simp)
      · exact .inr hy

end SlashConjunctᵢ.IsSound

end FFL.FirstOrder.Arithmetic.Bootstrapping
