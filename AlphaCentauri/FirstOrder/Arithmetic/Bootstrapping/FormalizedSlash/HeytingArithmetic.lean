module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.CodedProvabilityAt
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.FormalizedSlash.InductionAxiom
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.SlashTranslation

/-!
# Formalized soundness of the slash translation for `𝗛𝗔`

`𝗛𝗔` proves that the slash translation preserves provability in `𝗛𝗔`.

- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment HeytingArithmetic Theoryᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### The conjunct -/

variable {g k m n p q s t u w x : V} {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1]

variable (V T) in
/-- The conjunct of the slash translation with provability in `T`: a formula and its
provability. -/
noncomputable def provabilitySlashConjunctᵢ : SlashConjunctᵢ V ℒₒᵣ where
  param := 0
  toFun _ u g p := substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g p) ^⋏ qqProvableAtᵢ T u g p
  graph := .mkSigma “y c u g p. ∃ a, !(fvSubstᵢGraph ℒₒᵣ) a g p ∧ ∃ b, !(substᵢGraph ℒₒᵣ) b u a ∧
    ∃ d, !(qqProvableAtᵢGraph T) d u g p ∧ !qqAndDef y b d”
  defined := .mk fun v ↦ by simp [qqProvableAtᵢ.defined.iff]
  isSemiformulaᵢ hu hg hp := by
    simp [(hp.fvSubst hg).subst hu, isSemiformulaᵢ_qqProvableAtᵢ hu (hg.weaken zero_le)]
  substᵢ_eq {k n m u w g p} hu hw hg hp := by
    have hg' := hg.weaken (zero_le (a := n))
    rw [substᵢ_and ((hp.fvSubst hg).subst hu).isUFormulaᵢ
      (isSemiformulaᵢ_qqProvableAtᵢ hu hg').isUFormulaᵢ, substᵢ_substᵢ (hp.fvSubst hg) hw hu,
      substᵢ_qqProvableAtᵢ hw hu hg', termSubstVec_eq_self hg]
  shiftᵢ_eq {k n u g p} hu hg hp hf := by
    have hg' := hg.weaken (zero_le (a := n))
    rw [shiftᵢ_and ((hp.fvSubst hg).subst hu).isUFormulaᵢ
      (isSemiformulaᵢ_qqProvableAtᵢ hu hg').isUFormulaᵢ, shiftᵢ_substᵢ (hp.fvSubst hg) hu,
      shiftᵢ_fvSubstᵢ_of_lt hg hp hf, shiftᵢ_qqProvableAtᵢ hu hg']

@[grind =]
lemma provabilitySlashConjunctᵢ_apply (u g p : V) : provabilitySlashConjunctᵢ V T u g p =
    substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g p) ^⋏ qqProvableAtᵢ T u g p := rfl

private lemma slashᵢ_rel_eq {E : SlashConjunctᵢ V ℒₒᵣ} {R v : V}
    (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) (hR : (ℒₒᵣ).IsRel k R) (hv : IsSemitermVec ℒₒᵣ k n v) :
    slashᵢ E u g (^rel k R v) = substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (^rel k R v)) := by
  rw [slashᵢ_rel hR hv.isUTerm, fvSubstᵢ_rel hR hv.isUTerm,
    substᵢ_rel hR ((hg.weaken zero_le).termFvSubstVec hv).isUTerm]

variable {τ : 𝚺ᴬ₁.Semisentence 1}

section

variable [𝗛𝗔 ⪯ T] (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))

include H

lemma isSound_provabilitySlashConjunctᵢ (N : V) :
    (provabilitySlashConjunctᵢ V T).IsSound τ N where
  of_boundedDerivableᵢ {g p s t} hs hg h ht := by
    simp only [provabilitySlashConjunctᵢ_apply] at ht ⊢
    have d := h.derivableᵢ
    have e {q : V} (hq : IsFormulaᵢ ℒₒᵣ q) :
        substᵢ ℒₒᵣ 0 (fvSubstᵢ ℒₒᵣ g q) = fvSubstᵢ ℒₒᵣ g q :=
      substᵢ_eq_self₀ (hq.fvSubst hg) (.nil (L := ℒₒᵣ) 0)
    rw [e d.isFormulaᵢ]
    apply FefermanDerivableᵢ.andRight
    · apply (FefermanDerivableᵢ.of_derivableᵢ (d.fvSubst hg)).cut_set hs
      intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_fvSubstImageᵢ_iff.mp hx
      have h := (ht q hq).and_left
      rwa [e (d.isFormulaSetᵢ q hq)] at h
    · exact qqProvableAtᵢ_of_derivable H hs (by simp) hg (.of_derivableᵢ d) fun q hq ↦
        (ht q hq).and_right
  of_rel {g k R v s} hg hR hv hf h := by
    have hp : IsFormulaᵢ ℒₒᵣ (^rel k R v) := by simp [hR, hv]
    rw [slashᵢ_rel_eq hg hR hv] at h
    exact h.andRight <| qqProvableAtᵢ_of_rel H h.isFormulaSetᵢ (by simp) hg
      (by simpa using hp) hf h
  equiv_substᵢ {g n p u w} hu hg hw hfw hp hf _ := by
    have hwg := (hg.weaken (zero_le (a := len u))).termFvSubstVec hw
    have hpw := hp.subst hw
    have hg₀ := hg.weaken (zero_le (a := (0 : V)))
    have hu' := hu.termSubstVec hwg
    simp only [provabilitySlashConjunctᵢ_apply]
    have e : substᵢ ℒₒᵣ u (fvSubstᵢ ℒₒᵣ g (substᵢ ℒₒᵣ w p)) =
        substᵢ ℒₒᵣ (termSubstVec ℒₒᵣ n u (termFvSubstVec ℒₒᵣ n g w)) (fvSubstᵢ ℒₒᵣ g p) := by
      rw [fvSubstᵢ_substᵢ hg hp hw, substᵢ_substᵢ (hp.fvSubst hg) hu hwg]
    rw [e]
    apply (FefermanEquivᵢ.refl ((hp.fvSubst hg).subst hu')).and
    apply FefermanEquivᵢ.intro_zero (isSemiformulaᵢ_qqProvableAtᵢ hu hg)
      (isSemiformulaᵢ_qqProvableAtᵢ hu' hg)
    exact fun s hs ↦ qqProvableAtᵢ_substᵢ_iff H hs hu hg hp hw hfw
  equiv_shiftᵢ {g p u x} hu hg hx hp hf _ := by
    have hxg : IsSemitermVec ℒₒᵣ (len (x ∷ g)) 0 (x ∷ g) := by simp [hx, hg]
    simp only [provabilitySlashConjunctᵢ_apply]
    have e : fvSubstᵢ ℒₒᵣ (x ∷ g) (shiftᵢ ℒₒᵣ p) = fvSubstᵢ ℒₒᵣ g p := by
      apply fvSubstᵢ_shiftᵢ hp.isUFormulaᵢ
      intro y hy
      simp [termFvSubst_fvar, hf y hy]
    rw [e]
    apply (FefermanEquivᵢ.refl ((hp.fvSubst hg).subst hu)).and
    apply FefermanEquivᵢ.intro_zero (isSemiformulaᵢ_qqProvableAtᵢ hu hxg)
      (isSemiformulaᵢ_qqProvableAtᵢ hu hg)
    exact fun s hs ↦ qqProvableAtᵢ_shiftᵢ_iff H hs hu hg hx hp

/-! ### Standard formulas -/

private lemma derivable_quote_of_quote_slashTranslation {n : ℕ} (φ : Semisentenceᵢ ℒₒᵣ n)
    (hu : IsSemitermVec ℒₒᵣ (n : V) 0 u)
    (h : FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u ⌜T.slashTranslation φ⌝)) :
    FefermanDerivableᵢ τ.val s (substᵢ ℒₒᵣ u ⌜φ⌝) := by
  let t (i : Fin n) : V := u.[(i : V)]
  have ht (i : Fin n) : IsTerm ℒₒᵣ (t i) := hu.nth (by simp)
  have e : matrixToVec t = u := by
    apply nth_ext' (n : V) (by simp) hu.lh
    intro i hi
    obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
    rw [matrixToVec_nth]
  have d : FefermanDerivableAtᵢ τ.val s
      (T.slashTranslation φ 🡒 φ ⋏ T.standardProvabilityAt φ) t :=
    .of_allClosure .specialize (.matrixToVec ht) <| .of_provable h.isFormulaSetᵢ <| H _ <|
      T.provable_slashTranslation_imp φ
  rw [FefermanDerivableAtᵢ, ProvableAtTermsᵢ, e, Sentenceᵢ.quote_imp, Sentenceᵢ.quote_and,
    substᵢ_imp (by simp) (by simp), substᵢ_and (by simp) (by simp)] at d
  exact (d.mp h).and_left

lemma slashᵢ_quote {n : ℕ} (φ : Semisentenceᵢ ℒₒᵣ n) (hu : IsSemitermVec ℒₒᵣ (n : V) 0 u)
    (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) :
    FefermanEquivᵢ τ.val 0 (slashᵢ (provabilitySlashConjunctᵢ V T) u g ⌜φ⌝)
      (substᵢ ℒₒᵣ u ⌜T.slashTranslation φ⌝) := by
  have eg {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k) (g : V) : fvSubstᵢ ℒₒᵣ g ⌜φ⌝ = ⌜φ⌝ :=
    fvSubstᵢ_eq_self (Sentenceᵢ.quote_isUFormulaᵢ _) (by simp)
  have hP {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k) {u g : V} (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u)
      (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) : FefermanEquivᵢ τ.val 0 (qqProvableAtᵢ T u g ⌜φ⌝)
        (substᵢ ℒₒᵣ u ⌜T.standardProvabilityAt φ⌝) := by
    have hu' : IsSemitermVec ℒₒᵣ (len u) 0 u := by rwa [hu.lh]
    apply FefermanEquivᵢ.intro_zero (isSemiformulaᵢ_qqProvableAtᵢ hu' hg)
      ((Sentenceᵢ.quote_isSemiformulaᵢ _).subst hu)
    exact fun s hs ↦ qqProvableAtᵢ_quote_iff H hs hu' hg φ hu.lh
  have body {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ (k + 1)} {u g : V}
      (ih : ∀ {u g : V}, IsSemitermVec ℒₒᵣ ((k + 1 : ℕ) : V) 0 u →
        IsSemitermVec ℒₒᵣ (len g) 0 g →
        FefermanEquivᵢ τ.val 0 (slashᵢ (provabilitySlashConjunctᵢ V T) u g ⌜φ⌝)
          (substᵢ ℒₒᵣ u ⌜T.slashTranslation φ⌝))
      (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) :
      FefermanEquivᵢ τ.val 1 (slashᵢ (provabilitySlashConjunctᵢ V T) (qVec ℒₒᵣ u) g ⌜φ⌝)
        (substᵢ ℒₒᵣ (qVec ℒₒᵣ u) ⌜T.slashTranslation φ⌝) := by
    have hφ : IsSemiformulaᵢ ℒₒᵣ ((k : V) + 1) ⌜φ⌝ := by
      exact_mod_cast Sentenceᵢ.quote_isSemiformulaᵢ (V := V) φ
    have hφ' : IsSemiformulaᵢ ℒₒᵣ ((k : V) + 1) ⌜T.slashTranslation φ⌝ := by
      exact_mod_cast Sentenceᵢ.quote_isSemiformulaᵢ (V := V) (T.slashTranslation φ)
    have hqu : IsSemitermVec ℒₒᵣ ((k : V) + 1) 1 (qVec ℒₒᵣ u) := by simpa using hu.qVec
    apply FefermanEquivᵢ.of_freeᵢ (hφ.slash hg hqu) (hφ'.subst hqu)
    rw [freeᵢ_slashᵢ_qVec hg hφ (by simp) hu, freeᵢ_substᵢ_qVec hφ' hu, shiftᵢ_quote]
    exact ih (by simp) (by simp [hg.isUTerm])
  induction φ using Semiformulaᵢ.rec' generalizing u g with
  | @hRel n k r v =>
    have h := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) (.rel r v : Semisentenceᵢ ℒₒᵣ n)
    have e : slashᵢ (provabilitySlashConjunctᵢ V T) u g ⌜(.rel r v : Semisentenceᵢ ℒₒᵣ n)⌝ =
        substᵢ ℒₒᵣ u ⌜(.rel r v : Semisentenceᵢ ℒₒᵣ n)⌝ := by
      rw [Sentenceᵢ.quote_rel] at h
      obtain ⟨hR, hv⟩ := IsSemiformulaᵢ.rel.mp h
      conv_rhs => rw [← eg _ g]
      rw [Sentenceᵢ.quote_rel]
      exact slashᵢ_rel_eq hg hR hv
    rw [e, T.slashTranslation_rel]
    exact .refl (h.subst hu)
  | hFalsum => simpa using FefermanEquivᵢ.refl (by simp)
  | hAnd φ ψ ihφ ihψ => simpa using (ihφ hu hg).and (ihψ hu hg)
  | hOr φ ψ ihφ ihψ => simpa using (ihφ hu hg).or (ihψ hu hg)
  | hImp φ ψ ihφ ihψ =>
    have h : FefermanEquivᵢ τ.val 0 (substᵢ ℒₒᵣ u ⌜φ 🡒 ψ⌝) (substᵢ ℒₒᵣ u ⌜φ 🡒 ψ⌝) :=
      .refl ((Sentenceᵢ.quote_isSemiformulaᵢ _).subst hu)
    have e : slashᵢ (provabilitySlashConjunctᵢ V T) u g ⌜φ 🡒 ψ⌝ =
        (slashᵢ (provabilitySlashConjunctᵢ V T) u g ⌜φ⌝ ^🡒
          slashᵢ (provabilitySlashConjunctᵢ V T) u g ⌜ψ⌝) ^⋏
        (substᵢ ℒₒᵣ u ⌜φ 🡒 ψ⌝ ^⋏ qqProvableAtᵢ T u g ⌜φ 🡒 ψ⌝) := by
      rw [Sentenceᵢ.quote_imp, slashᵢ_imp (by simp) (by simp), provabilitySlashConjunctᵢ_apply,
        ← Sentenceᵢ.quote_imp, eg]
    rw [e, T.slashTranslation_imp, Sentenceᵢ.quote_and, substᵢ_and (by simp) (by simp),
      Sentenceᵢ.quote_and, substᵢ_and (by simp) (by simp),
      Sentenceᵢ.quote_imp (T.slashTranslation φ), substᵢ_imp (by simp) (by simp)]
    exact ((ihφ hu hg).imp (ihψ hu hg)).and (h.and (hP _ hu hg))
  | hAll φ ih =>
    have h : IsFormulaᵢ ℒₒᵣ (substᵢ ℒₒᵣ u ⌜∀¹ φ⌝) := (Sentenceᵢ.quote_isSemiformulaᵢ _).subst hu
    have h' := (Sentenceᵢ.quote_isSemiformulaᵢ (T.slashTranslation (∀¹ φ))).subst hu
    have e : slashᵢ (provabilitySlashConjunctᵢ V T) u g ⌜∀¹ φ⌝ =
        (^∀ (slashᵢ (provabilitySlashConjunctᵢ V T) (qVec ℒₒᵣ u) g ⌜φ⌝)) ^⋏
        (substᵢ ℒₒᵣ u ⌜∀¹ φ⌝ ^⋏ qqProvableAtᵢ T u g ⌜∀¹ φ⌝) := by
      rw [Sentenceᵢ.quote_all, slashᵢ_all (by simp), provabilitySlashConjunctᵢ_apply,
        ← Sentenceᵢ.quote_all, eg]
    have e' : substᵢ ℒₒᵣ u ⌜T.slashTranslation (∀¹ φ)⌝ =
        (^∀ (substᵢ ℒₒᵣ (qVec ℒₒᵣ u) ⌜T.slashTranslation φ⌝)) ^⋏
        substᵢ ℒₒᵣ u ⌜T.standardProvabilityAt (∀¹ φ)⌝ := by
      rw [T.slashTranslation_all, Sentenceᵢ.quote_and, substᵢ_and (by simp) (by simp),
        Sentenceᵢ.quote_all, substᵢ_all (by simp)]
    have hE := (FefermanEquivᵢ.all (by simpa using body ih hu hg)).and
      ((FefermanEquivᵢ.refl h).and (hP (∀¹ φ) hu hg))
    rw [e]
    apply hE.trans
    apply FefermanEquivᵢ.intro_zero hE.isSemiformulaᵢ_right h'
    intro s _
    constructor
    · intro d
      rw [e']
      exact d.and_left.andRight d.and_right.and_right
    · intro d
      have d' := derivable_quote_of_quote_slashTranslation H _ hu d
      rw [e'] at d
      exact d.and_left.andRight (d'.andRight d.and_right)
  | hExs φ ih =>
    have h := body ih hu hg
    rw [← zero_add (1 : V)] at h
    simpa using h.exs

end

/-! ### Soundness -/

private lemma derivable_slashᵢ_of_isAxiom {N : V} (hp : IsSentenceᵢ ℒₒᵣ p) (h : IsAxiom p)
    (hN : depthᵢ ℒₒᵣ p ≤ N) :
    FefermanDerivableᵢ isAxiom.val ∅ (slashᵢ (provabilitySlashConjunctᵢ V 𝗛𝗔) 0 0 p) := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔) (V := V)
  have hpr : FefermanProvableᵢ isAxiom.val p := .of_axiom hp (by simpa using h)
  rcases h with ⟨σ, hσ, rfl⟩ | h
  · have e := slashᵢ_quote (T := 𝗛𝗔) (n := 0) (u := (0 : V)) (g := 0) H σ (by simp) (by simp)
    rw [substᵢ_eq_self₀ (by simp) (.nil (L := ℒₒᵣ) 0)] at e
    exact e.derivable_iff_zero.mpr <| fefermanDerivableᵢ_empty_iff.mpr <|
      H _ <| provable_slashTranslation_of_mem_iPeanoMinus hσ
  · apply SlashConjunctᵢ.IsSound.slash_of_isInductionAxiomᵢ
      (isSound_provabilitySlashConjunctᵢ H N) hp h hN
    have d := fefermanDerivableᵢ_empty_iff.mpr hpr
    rw [provabilitySlashConjunctᵢ_apply, hp.fvSubstᵢ_eq_self,
      substᵢ_eq_self₀ hp.isFormulaᵢ (.nil (L := ℒₒᵣ) 0)]
    exact d.andRight <| qqProvableAtᵢ_of_derivable H (by simp) (by simp) (by simp) d (by simp)

/-- Inside a model of `𝗜𝚺₁`, the theorems of `𝗛𝗔` are closed under the slash translation, for all
coded sentences.

- [Vis02] -/
theorem FefermanProvableᵢ.slashᵢ (hp : IsSentenceᵢ ℒₒᵣ p)
    (h : FefermanProvableᵢ isAxiom.val p) :
    FefermanProvableᵢ isAxiom.val (slashᵢ (provabilitySlashConjunctᵢ V 𝗛𝗔) 0 0 p) := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔) (V := V)
  obtain ⟨a, ha, d⟩ := h
  obtain ⟨N, d⟩ := derivableᵢ_iff_exists_boundedDerivableᵢ.mp d
  have hE := isSound_provabilitySlashConjunctᵢ (T := 𝗛𝗔) H N
  obtain ⟨m, hm⟩ := hE.slash_of_boundedDerivableᵢ d
  have hg : IsSemitermVec ℒₒᵣ (len (fvarVec m : V)) 0 (fvarVec m) := by
    simpa using isSemitermVec_fvarVec m 0
  have nil {q : V} (hq : IsSentenceᵢ ℒₒᵣ q) (hN : depthᵢ ℒₒᵣ q ≤ N) :=
    hE.slashᵢ_nil (u := 0) (by simp) hg (by simpa using hq.isFormulaᵢ) hq.shift_eq hN
  rw [← fefermanDerivableᵢ_empty_iff]
  apply (nil hp d.depthᵢ_succedent_le).derivable_iff_zero.mp
  apply (hm _ hg (by simp)).cut_set (by simp)
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_setSlashᵢ_iff.mp hx
  have hqN := d.depthᵢ_antecedent_le q hq
  apply (nil (ha q hq).1 hqN).derivable_iff_zero.mpr
  exact derivable_slashᵢ_of_isAxiom (ha q hq).1 (by simpa using (ha q hq).2) hqN

/-- Inside a model of `𝗜𝚺₁`, the theorems of `𝗛𝗔` are closed under the slash translation.

- [Vis02] -/
theorem FefermanProvableᵢ.slashTranslation {σ : Sentenceᵢ ℒₒᵣ}
    (h : FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val (⌜σ⌝ : V)) :
    FefermanProvableᵢ (Presentation.formula 𝗛𝗔).val (⌜𝗛𝗔.slashTranslation σ⌝ : V) := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔) (V := V)
  have e := slashᵢ_quote (T := 𝗛𝗔) (n := 0) (u := (0 : V)) (g := 0) H σ (by simp) (by simp)
  rw [substᵢ_eq_self₀ (by simp) (.nil (L := ℒₒᵣ) 0)] at e
  exact fefermanDerivableᵢ_empty_iff.mp <| e.derivable_iff_zero.mp <|
    fefermanDerivableᵢ_empty_iff.mpr <| FefermanProvableᵢ.slashᵢ (.quote σ) h

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open Bootstrapping ProvabilityAbstraction

/-- `𝗛𝗔` proves that the slash translation of a sentence provable in `𝗛𝗔` is provable in `𝗛𝗔`.

- [Vis02] -/
theorem provable_standardProvability_slashTranslation (σ : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability σ 🡒 𝗛𝗔.standardProvability (𝗛𝗔.slashTranslation σ) := by
  have h : 𝗜𝚺₁ ⊢ fefermanProvabilityPredᵢ (Theoryᵢ.Presentation.formula 𝗛𝗔).val σ 🡒
      fefermanProvabilityPredᵢ (Theoryᵢ.Presentation.formula 𝗛𝗔).val (𝗛𝗔.slashTranslation σ) :=
    complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
      simpa using fun h ↦ FefermanProvableᵢ.slashTranslation (V := V) (σ := σ) h
  rw [Theoryᵢ.standardProvability, fefermanProvability_apply, fefermanProvability_apply]
  exact provable_imp_of_peano (k := 0)
    (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 (𝗛𝗔.slashTranslation σ))
    (Entailment.weakening inferInstance h)

/-- `𝗛𝗔` proves the slash translations of its theorems. -/
@[grind .]
theorem provable_slashTranslation {σ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ⊢ σ) :
    𝗛𝗔 ⊢ 𝗛𝗔.slashTranslation σ :=
  fefermanProvableᵢ_formula_iff.mp <| FefermanProvableᵢ.slashTranslation (V := ℕ) <|
    fefermanProvableᵢ_formula_iff.mpr h

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
