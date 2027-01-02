module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.CodedDepthDerivabilityAt
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.DepthSlashTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.FormalizedSlash.CoherentImplication

/-!
# Formalized soundness of the slash translation with derivability of bounded depth

`𝗛𝗔` proves, uniformly in the bound `n`, that de Jongh's translation with the bound `n` maps
derivations of depth at most `n` from the axioms of `𝗛𝗔` to proofs in `𝗛𝗔`.

- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open HeytingArithmetic Bootstrapping.Arithmetic Theoryᵢ

universe u

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {c g n p u : V}

/-! ### The conjunct -/

/-- The conjunct of de Jongh's translation: derivability from `c` and axioms of `𝗛𝗔` by derivations
of depth at most `n`. -/
noncomputable def depthSlashConjunctᵢ (n c : V) : SlashConjunctᵢ V ℒₒᵣ where
  param := ⟪n, c⟫
  toFun x u g p := qqDepthDerivableAtᵢ (π₁ x) (π₂ x) u g p
  graph := .mkSigma “y x u g p. ∃ n, !pi₁Def n x ∧ ∃ c, !pi₂Def c x ∧
    !qqDepthDerivableAtᵢGraph y n c u g p”
  defined := .mk fun v ↦ by simp [qqDepthDerivableAtᵢ.defined.iff]
  isSemiformulaᵢ hu hg _ := isSemiformulaᵢ_qqDepthDerivableAtᵢ hu (hg.weaken zero_le)
  substᵢ_eq {k n m u w g p} hu hw hg _ := by
    rw [substᵢ_qqDepthDerivableAtᵢ hw hu (hg.weaken zero_le), termSubstVec_eq_self hg]
  shiftᵢ_eq hu hg _ _ := shiftᵢ_qqDepthDerivableAtᵢ hu (hg.weaken zero_le)

@[simp, grind =]
lemma depthSlashConjunctᵢ_apply (n c u g p : V) :
    depthSlashConjunctᵢ n c u g p = qqDepthDerivableAtᵢ n c u g p := by
  change qqDepthDerivableAtᵢ (π₁ ⟪n, c⟫) (π₂ ⟪n, c⟫) u g p = _
  simp

/-- There is a standard number such that de Jongh's translation is sound for derivations of depth at
most `n`, for all `n` from this number on that bound the depth of `c`. -/
theorem exists_forall_isSound_depthSlashConjunctᵢ :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n c : V}
      {τ : 𝚺ᴬ₁.Semisentence 1}, ↑m ≤ n → IsSentenceᵢ ℒₒᵣ c → depthᵢ ℒₒᵣ c ≤ n →
      (∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V)) →
        (depthSlashConjunctᵢ n c).IsSound τ n := by
  obtain ⟨m₁, h₁⟩ := exists_forall_qqDepthDerivableAtᵢ_of_rel.{u}
  obtain ⟨m₂, h₂⟩ := exists_forall_qqDepthDerivableAtᵢ_substᵢ_iff.{u}
  use max m₁ m₂
  intro V _ _ n c τ hmn hc hcn H
  simp only [Nat.cast_max, max_le_iff] at hmn
  constructor
  · intro g p s t hs hg h ht
    simp only [depthSlashConjunctᵢ_apply] at ht ⊢
    exact qqDepthDerivableAtᵢ_of_derivable H hs (by simp) hg hc hcn
      ⟨∅, by simp, by simpa using h⟩ ht
  · intro g k R v s hg hR hv hf h
    rw [slashᵢ_rel_eq hg hR hv] at h
    rw [depthSlashConjunctᵢ_apply]
    exact h₁ V hmn.1 hc hcn H h.isFormulaSetᵢ (by simp) hg (by simp [hR, hv]) hf h
  · intro g k p u w hu hg hw hfw hp _ _
    have hu' := hu.termSubstVec <| (hg.weaken zero_le).termFvSubstVec hw
    simp only [depthSlashConjunctᵢ_apply]
    apply FefermanEquivᵢ.intro_zero (isSemiformulaᵢ_qqDepthDerivableAtᵢ hu hg)
      (isSemiformulaᵢ_qqDepthDerivableAtᵢ hu' hg)
    exact fun s hs ↦ h₂ V hmn.2 hc hcn H hs hu hg hp hw hfw
  · intro g p u x hu hg hx hp _ _
    have hxg : IsSemitermVec ℒₒᵣ (len (x ∷ g)) 0 (x ∷ g) := by simp [hx, hg]
    simp only [depthSlashConjunctᵢ_apply]
    apply FefermanEquivᵢ.intro_zero (isSemiformulaᵢ_qqDepthDerivableAtᵢ hu hxg)
      (isSemiformulaᵢ_qqDepthDerivableAtᵢ hu hg)
    exact fun s hs ↦ qqDepthDerivableAtᵢ_shiftᵢ_iff H hs hu hg hx hp

/-! ### Standard formulas -/

private lemma substᵢ_concat_quote {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k)
    (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u) :
    substᵢ ℒₒᵣ (concat u (numeral n)) ⌜φ ⇜ fun i ↦ #i.castSucc⌝ = substᵢ ℒₒᵣ u ⌜φ⌝ := by
  let t (i : Fin (k + 1)) : V := (concat u (numeral n)).[((i : ℕ) : V)]
  have hv : IsSemitermVec ℒₒᵣ ((k : V) + 1) 0 (concat u (numeral n)) := hu.concat (by simp)
  have e₁ : concat u (numeral n) = matrixToVec t := by
    apply nth_ext' ((k + 1 : ℕ) : V) (by simp [hu.lh]) (by simp)
    intro i hi
    obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
    rw [matrixToVec_nth]
  have e₂ : u = matrixToVec fun i : Fin k ↦ t i.castSucc := by
    apply nth_ext' (k : V) hu.lh (by simp)
    intro i hi
    obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
    simp [t, concat_nth_lt u (numeral n) (i := ((i : ℕ) : V)) (by simp [hu.lh])]
  conv_rhs => rw [e₂]
  rw [e₁]
  exact substᵢ_matrixToVec_quote_rename φ _ fun i ↦ hv.nth (by exact_mod_cast i.isLt)

/-- For the codes of a standard sentence `σ` and a standard formula `φ` the translation on codes is
equivalent to the code of `depthSlashTranslation σ φ` with the numeral of `n` for the bound. -/
theorem slashᵢ_depthSlashConjunctᵢ_quote {τ : 𝚺ᴬ₁.Semisentence 1}
    (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V)) (σ : Sentenceᵢ ℒₒᵣ)
    {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k) (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u)
    (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) :
    FefermanEquivᵢ τ.val 0 (slashᵢ (depthSlashConjunctᵢ n ⌜σ⌝) u g ⌜φ⌝)
      (substᵢ ℒₒᵣ (concat u (numeral n)) ⌜depthSlashTranslation σ φ⌝) := by
  have hun {k : ℕ} {u : V} (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u) :
      IsSemitermVec ℒₒᵣ ((k : V) + 1) 0 (concat u (numeral n)) := hu.concat (by simp)
  have hD {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k) {u g : V} (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u)
      (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) :
      FefermanEquivᵢ τ.val 0 (depthSlashConjunctᵢ n ⌜σ⌝ u g ⌜φ⌝)
        (substᵢ ℒₒᵣ (concat u (numeral n)) ⌜depthDerivabilityAt σ φ⌝) := by
    have hu' : IsSemitermVec ℒₒᵣ (len u) 0 u := by rwa [hu.lh]
    rw [depthSlashConjunctᵢ_apply]
    apply FefermanEquivᵢ.intro_zero (isSemiformulaᵢ_qqDepthDerivableAtᵢ hu' hg)
      (IsSemiformulaᵢ.subst (by exact_mod_cast Sentenceᵢ.quote_isSemiformulaᵢ _) (hun hu))
    exact fun s hs ↦ qqDepthDerivableAtᵢ_quote_iff H hs hu' hg σ φ hu.lh
  have body {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ (k + 1)} {u g : V}
      (ih : ∀ {u g : V}, IsSemitermVec ℒₒᵣ ((k + 1 : ℕ) : V) 0 u →
        IsSemitermVec ℒₒᵣ (len g) 0 g →
        FefermanEquivᵢ τ.val 0 (slashᵢ (depthSlashConjunctᵢ n ⌜σ⌝) u g ⌜φ⌝)
          (substᵢ ℒₒᵣ (concat u (numeral n)) ⌜depthSlashTranslation σ φ⌝))
      (hu : IsSemitermVec ℒₒᵣ (k : V) 0 u) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) :
      FefermanEquivᵢ τ.val (0 + 1) (slashᵢ (depthSlashConjunctᵢ n ⌜σ⌝) (qVec ℒₒᵣ u) g ⌜φ⌝)
        (substᵢ ℒₒᵣ (qVec ℒₒᵣ (concat u (numeral n))) ⌜depthSlashTranslation σ φ⌝) := by
    have hφ : IsSemiformulaᵢ ℒₒᵣ ((k : V) + 1) ⌜φ⌝ := by
      exact_mod_cast Sentenceᵢ.quote_isSemiformulaᵢ (V := V) φ
    have hφ' : IsSemiformulaᵢ ℒₒᵣ ((k : V) + 1 + 1) ⌜depthSlashTranslation σ φ⌝ := by
      exact_mod_cast Sentenceᵢ.quote_isSemiformulaᵢ (V := V) (depthSlashTranslation σ φ)
    rw [zero_add]
    apply FefermanEquivᵢ.of_freeᵢ (hφ.slash hg (by simpa using hu.qVec))
      (hφ'.subst (by simpa using (hun hu).qVec))
    rw [freeᵢ_slashᵢ_qVec hg hφ (by simp) hu, freeᵢ_substᵢ_qVec hφ' (hun hu), shiftᵢ_quote,
      termShiftVec_concat hu (by simp), numeral_shift, ← concat_adjoin]
    exact ih (by simp [hu.termShiftVec]) (by simp [hg.isUTerm])
  induction φ using Semiformulaᵢ.rec' generalizing u g with
  | @hRel k l r v =>
    rw [slashᵢ_quote_rel hg, depthSlashTranslation_rel, substᵢ_concat_quote _ hu]
    exact .refl ((Sentenceᵢ.quote_isSemiformulaᵢ (.rel r v)).subst hu)
  | hFalsum => simp [FefermanEquivᵢ.refl]
  | hAnd φ ψ ihφ ihψ => simpa using (ihφ hu hg).and (ihψ hu hg)
  | hOr φ ψ ihφ ihψ => simpa using (ihφ hu hg).or (ihψ hu hg)
  | hImp φ ψ ihφ ihψ =>
    have h := hD (φ 🡒 ψ) hu hg
    rw [Sentenceᵢ.quote_imp] at h
    simpa using ((ihφ hu hg).imp (ihψ hu hg)).and h
  | hAll φ ih =>
    have h := hD (∀¹ φ) hu hg
    rw [Sentenceᵢ.quote_all] at h
    simpa using (body ih hu hg).all.and h
  | hExs φ ih => simpa using (body ih hu hg).exs

/-! ### Soundness -/

private lemma derivable_slashᵢ_of_isAxiom (hE : (depthSlashConjunctᵢ n c).IsSound isAxiom n)
    (hc : IsSentenceᵢ ℒₒᵣ c) (hcn : depthᵢ ℒₒᵣ c ≤ n) (hp : IsSentenceᵢ ℒₒᵣ p) (h : IsAxiom p)
    (hn : depthᵢ ℒₒᵣ p ≤ n) :
    FefermanDerivableᵢ isAxiom.val ∅ (slashᵢ (depthSlashConjunctᵢ n c) 0 0 p) := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔) (V := V)
  have hpr : FefermanDerivableᵢ isAxiom.val ∅ p :=
    fefermanDerivableᵢ_empty_iff.mpr <| .of_axiom hp (by simpa using h)
  have d : DepthDerivableᵢ n ∅ p :=
    ⟨{p}, by simpa using ⟨hp, h⟩,
      .initial (by simpa using hp.isFormulaᵢ) (by simpa using hn) (by simp)⟩
  have hD : FefermanDerivableᵢ isAxiom.val ∅ (depthSlashConjunctᵢ n c 0 0 p) := by
    rw [depthSlashConjunctᵢ_apply]
    exact qqDepthDerivableAtᵢ_of_derivable H (by simp) (by simp) (by simp) hc hcn d (by simp)
  rcases h with ⟨π, hπ, rfl⟩ | h
  · apply hE.slash_of_isCoherentImplication
      (IntuitionisticPeanoMinus.isCoherentImplication π hπ) (by simp) hn _ hD
    rwa [substᵢ_eq_self₀ hp.isFormulaᵢ (.nil (L := ℒₒᵣ) 0)]
  · exact hE.slash_of_isInductionAxiomᵢ hp h hn hD

/-- There is a standard number such that, inside every model of `𝗜𝚺₁`, de Jongh's translation for
`c` with the bound `n` maps a derivation of depth at most `n` from sentences and axioms of `𝗛𝗔` to
a proof in `𝗛𝗔`, for all `n` from this number on that bound the depth of `c`.

- [Vis02] -/
theorem exists_forall_slashᵢ_of_depthDerivableᵢ :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n c s r : V}, ↑m ≤ n →
      IsSentenceᵢ ℒₒᵣ c → depthᵢ ℒₒᵣ c ≤ n → (∀ q ∈ s, IsSentenceᵢ ℒₒᵣ q) → IsSentenceᵢ ℒₒᵣ r →
      DepthDerivableᵢ n s r →
        FefermanDerivableᵢ isAxiom.val (setSlashᵢ (depthSlashConjunctᵢ n c) 0 s)
          (slashᵢ (depthSlashConjunctᵢ n c) 0 0 r) := by
  obtain ⟨m, hm⟩ := exists_forall_isSound_depthSlashConjunctᵢ.{u}
  use m
  intro V _ _ n c s r hmn hc hcn hs hr ⟨a, ha, d⟩
  have hE := hm V hmn hc hcn (fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔))
  obtain ⟨l, hl⟩ := hE.slash_of_boundedDerivableᵢ d
  have hg : IsSemitermVec ℒₒᵣ (len (fvarVec l : V)) 0 (fvarVec l) := by
    simpa using isSemitermVec_fvarVec l 0
  have hS : IsFormulaSetᵢ ℒₒᵣ (setSlashᵢ (depthSlashConjunctᵢ n c) 0 s) :=
    IsFormulaSetᵢ.slash (by simp) fun q hq ↦ (hs q hq).isFormulaᵢ
  have nil {q : V} (hq : IsSentenceᵢ ℒₒᵣ q) (hqn : depthᵢ ℒₒᵣ q ≤ n) :=
    hE.slashᵢ_nil (u := 0) (by simp) hg (by simpa using hq.isFormulaᵢ) hq.shift_eq hqn
  apply (nil hr d.depthᵢ_succedent_le).derivable_iff_zero.mp
  apply (hl _ hg (by simp)).cut_set hS
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_setSlashᵢ_iff.mp hx
  have hqn := d.depthᵢ_antecedent_le q hq
  rcases mem_cup_iff.mp hq with hq | hq
  · exact (nil (hs q hq) hqn).derivable_iff_zero.mpr <| .initial hS <| slashᵢ_mem_setSlashᵢ hq
  · apply (nil (ha q hq).1 hqn).derivable_iff_zero.mpr
    exact (derivable_slashᵢ_of_isAxiom hE hc hcn (ha q hq).1 (ha q hq).2 hqn).weakening hS (by simp)

private lemma fefermanProvableAtᵢ_depthSlashTranslation_imp {σ π ρ : Sentenceᵢ ℒₒᵣ}
    (h : FefermanDerivableᵢ isAxiom.val (setSlashᵢ (depthSlashConjunctᵢ n ⌜σ⌝) 0 {⌜π⌝})
      (slashᵢ (depthSlashConjunctᵢ n ⌜σ⌝) 0 0 ⌜ρ⌝)) :
    FefermanProvableAtᵢ isAxiom.val (depthSlashTranslation σ π 🡒 depthSlashTranslation σ ρ)
      ![n] := by
  have e (φ : Sentenceᵢ ℒₒᵣ) : FefermanEquivᵢ isAxiom.val 0
      (slashᵢ (depthSlashConjunctᵢ n ⌜σ⌝) 0 0 ⌜φ⌝)
      (substᵢ ℒₒᵣ ?[numeral n] ⌜depthSlashTranslation σ φ⌝) := by
    have h := slashᵢ_depthSlashConjunctᵢ_quote (τ := isAxiom) (n := n) (u := (0 : V)) (g := 0)
      (fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔)) σ φ (by simp) (by simp)
    simpa using h
  have ev : matrixToVec (fun i ↦ numeral (![n] i)) = ?[numeral n] := by simp
  rw [FefermanProvableAtᵢ, ProvableAtᵢ, substNumeralsᵢ, Sentenceᵢ.quote_imp,
    substᵢ_imp (by simp) (by simp), ← fefermanDerivableᵢ_empty_iff, ev]
  apply FefermanDerivableᵢ.impRight
  have hs : IsFormulaSetᵢ ℒₒᵣ
      (insert (substᵢ ℒₒᵣ ?[numeral n] ⌜depthSlashTranslation σ π⌝) (∅ : V)) := by
    simpa using (e π).isSemiformulaᵢ_right
  apply ((e ρ).derivable_iff_zero.mp h).cut_set hs
  intro x hx
  obtain rfl : x = slashᵢ (depthSlashConjunctᵢ n ⌜σ⌝) 0 0 ⌜π⌝ := by simpa using hx
  exact (e π).derivable_iff_zero.mpr <| .initial hs (by simp)

/-! ### Instances at numerals -/

private lemma matrixToVec_numeral_vecConsLast {k : ℕ} (v : Fin k → V) :
    matrixToVec (fun i ↦ numeral ((v <: n) i)) =
      concat (matrixToVec fun i ↦ numeral (v i)) (numeral n) := by
  have hv : IsSemitermVec ℒₒᵣ (k : V) 0 (matrixToVec fun i ↦ numeral (v i)) :=
    .matrixToVec fun i ↦ by simp
  apply nth_ext' ((k + 1 : ℕ) : V) (by simp) (by simp [hv.lh])
  intro i hi
  obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
  rw [matrixToVec_nth]
  cases i using Fin.lastCases with
  | last =>
    simpa [hv.lh] using (concat_nth_len (matrixToVec fun i ↦ numeral (v i)) (numeral n)).symm
  | cast i =>
    simp [concat_nth_lt (matrixToVec fun i ↦ numeral (v i)) (numeral n) (i := ((i : ℕ) : V))
      (by simp [hv.lh])]

private lemma slashᵢ_depthSlashConjunctᵢ_substNumeralsᵢ {σ : Sentenceᵢ ℒₒᵣ}
    (hE : (depthSlashConjunctᵢ n ⌜σ⌝).IsSound isAxiom n) {k : ℕ} (φ : Semisentenceᵢ ℒₒᵣ k)
    (hφ : depthᵢ ℒₒᵣ (⌜φ⌝ : V) ≤ n) (v : Fin k → V) :
    FefermanEquivᵢ isAxiom.val 0 (slashᵢ (depthSlashConjunctᵢ n ⌜σ⌝) 0 0 (substNumeralsᵢ ⌜φ⌝ v))
      (substNumeralsᵢ ⌜depthSlashTranslation σ φ⌝ (v <: n)) := by
  have hv : IsSemitermVec ℒₒᵣ (k : V) 0 (matrixToVec fun i ↦ numeral (v i)) :=
    .matrixToVec fun i ↦ by simp
  have h₁ := hE.slashᵢ_substᵢ (u := 0) (g := 0) (by simp) (by simp) (by simpa using hv)
    (fun i hi x hx ↦ by
      obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
      simp [(Language.IsClosedSemiterm.numeral 0 (v i)).termFreeVariables_eq] at hx)
    (Sentenceᵢ.quote_isSemiformulaᵢ φ) (by simp) hφ
  have h₂ := slashᵢ_depthSlashConjunctᵢ_quote (n := n) (g := 0)
    (fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔)) σ φ hv (by simp)
  rw [substNumeralsᵢ, substNumeralsᵢ, matrixToVec_numeral_vecConsLast]
  have e : (termSubstVec ℒₒᵣ k 0 (termFvSubstVec ℒₒᵣ k 0 (matrixToVec fun i ↦ numeral (v i))) : V) =
      matrixToVec fun i ↦ numeral (v i) := by
    rw [termFvSubstVec_matrixToVec (by simp), termSubstVec_matrixToVec _ (by simp)]
    simp
  rw [e] at h₁
  exact h₁.trans h₂

/-- There is a standard number such that, inside every model of `𝗜𝚺₁`, de Jongh's translation of `φ`
with the bound `n` is provable in `𝗛𝗔` wherever `φ` is derivable by derivations of depth at most
`n`, for all `n` from this number on.

- [Vis02] -/
theorem exists_forall_fefermanProvableAtᵢ_depthSlashTranslation (σ : Sentenceᵢ ℒₒᵣ) {k : ℕ}
    (φ : Semisentenceᵢ ℒₒᵣ k) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : V} {v : Fin k → V}, ↑m ≤ n →
      DepthDerivableᵢ n ∅ (substNumeralsᵢ ⌜φ⌝ v) →
        FefermanProvableAtᵢ isAxiom.val (depthSlashTranslation σ φ) (v <: n) := by
  obtain ⟨m₁, h₁⟩ := exists_forall_isSound_depthSlashConjunctᵢ.{u}
  obtain ⟨m₂, h₂⟩ := exists_forall_slashᵢ_of_depthDerivableᵢ.{u}
  use max (max m₁ m₂) (max σ.depth φ.depth)
  intro V _ _ n v hn h
  simp only [Nat.cast_max, max_le_iff] at hn
  have hσ : depthᵢ ℒₒᵣ (⌜σ⌝ : V) ≤ n := by simpa using hn.2.1
  have hE := h₁ V hn.1.1 (.quote σ) hσ (fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔))
  have h := h₂ V hn.1.2 (.quote σ) hσ (by simp) (isSentenceᵢ_substNumeralsᵢ φ v) h
  have e : setSlashᵢ (depthSlashConjunctᵢ n ⌜σ⌝) 0 (∅ : V) = ∅ := hfsImage_empty
  rw [e] at h
  rw [FefermanProvableAtᵢ, ProvableAtᵢ, ← fefermanDerivableᵢ_empty_iff]
  apply (slashᵢ_depthSlashConjunctᵢ_substNumeralsᵢ hE φ _ v).derivable_iff_zero.mp
  · simpa using h
  · simpa using hn.2.2

open scoped FFL.FirstOrder.KripkeStructure in
/-- If `𝗛𝗔` proves that a `𝚺ᴬ₁` formula at `x` implies `π`, then for arbitrarily large `n` it proves
that the formula at `x` implies de Jongh's translation of `π` with the bound `n`.

- [Vis02] -/
theorem exists_fefermanProvableAtᵢ_imp_depthSlashTranslation (σ π : Sentenceᵢ ℒₒᵣ)
    {φ : ArithmeticSemisentence 1} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (m : ℕ) {x : V}
    (h : FefermanProvableAtᵢ isAxiom.val (φⁱ 🡒 Rew.bShift ▹ π) ![x]) :
    ∃ n, ↑m ≤ n ∧
      FefermanProvableAtᵢ isAxiom.val (φⁱ/[#0] 🡒 (depthSlashTranslation σ π)/[#1]) ![x, n] := by
  obtain ⟨m₁, h₁⟩ :=
    exists_forall_fefermanProvableAtᵢ_depthSlashTranslation σ (φⁱ 🡒 Rew.bShift ▹ π)
  obtain ⟨m₂, h₂⟩ := exists_provable_iff_depthSlashTranslation σ hφ
  obtain ⟨m₃, h₃⟩ := exists_provable_depthSlashTranslation_subst σ π
  have h₄ : 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑(max m₂ m₃) ≤ #(Fin.last 1)” ⋏
      depthSlashTranslation σ (φⁱ 🡒 Rew.bShift ▹ π) 🡒
        φⁱ/[#0] 🡒 (depthSlashTranslation σ π)/[#1]) := by
    have e₁ : Rew.bShift ▹ π = π ⇜ (![] : Fin 0 → ClosedSemiterm ℒₒᵣ 1) :=
      congrArg (· ▹ π) <| Rew.ext _ _ (fun x ↦ x.elim0) fun x ↦ x.elim
    have e₂ : (fun i : Fin 1 ↦ (#i.castSucc : ClosedSemiterm ℒₒᵣ 2)) = ![#0] :=
      Matrix.fun_eq_vec_one _
    replace h₃ := h₃ (![] : Fin 0 → ClosedSemiterm ℒₒᵣ 1)
    rw [Matrix.fun_eq_vec_one (_ <: _), ← e₁] at h₃
    rw [e₂] at h₂
    rw [provable_allClosure_imp_iff_iff_kripke] at h₂ h₃
    apply provable_allClosure_imp_iff_kripke.mpr
    intro K hK z bv hbv ⟨hm, h, _⟩ y hy hy'
    have hbv' i := K.domain_monotone hy (hbv i)
    have hm := forces_natCast_le_of_max hK hbv' (hm.monotone hbv (by simp) hy)
    exact (h₃ K hK y bv hbv' hm.2).mp <| h y hy <| (h₂ K hK y bv hbv' hm.1).mp hy'
  obtain ⟨n, hn⟩ := fefermanProvableᵢ_iff_exists_depthDerivableᵢ.mp h
  use max n (max m (max m₁ (max m₂ m₃)) : ℕ)
  constructor
  · simp
  apply FefermanProvableAtᵢ.mp_of_natCast_le h₄ (by simp)
  have e (n : V) : ![x, n] = ![x] <: n := funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [e]
  exact h₁ V (by simp) (hn.mono (by simp))

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open Bootstrapping Theoryᵢ

/-- `𝗛𝗔` proves, for all sufficiently large `n`, that if `ρ` is derivable from `π` and axioms of
`𝗛𝗔` by a derivation of depth at most `n`, then it is provable in `𝗛𝗔` that de Jongh's translation
of `π` with the bound `n` implies that of `ρ`.

- [Vis02] -/
theorem exists_provable_depthDerivabilityAt_imp_standardProvabilityAt (σ π ρ : Sentenceᵢ ℒₒᵣ) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹ (ᵢ“↑m ≤ #0” ⋏ depthDerivabilityAt π ρ 🡒
      𝔅[𝗛𝗔] (depthSlashTranslation σ π 🡒 depthSlashTranslation σ ρ)) := by
  obtain ⟨m, hm⟩ := exists_forall_slashᵢ_of_depthDerivableᵢ.{0}
  use max m (Rewriting.emb σ : Propositionᵢ ℒₒᵣ).depth
  apply provable_natCast_le_and_imp_of_models (n := 0) (φ := depthDerivableAtᵢ π ρ)
    (hierarchy_fefermanProvableAtᵢ (Presentation.formula 𝗛𝗔).sigma_prop _)
  intro M _ _ v hv h
  simp only [Nat.cast_max, max_le_iff] at hv
  obtain ⟨n, rfl⟩ : ∃ n, v = ![n] := ⟨v 0, Matrix.fun_eq_vec_one v⟩
  have h : DepthDerivableᵢ n {⌜π⌝} (⌜ρ⌝ : M) := by simpa [DepthDerivableAtᵢ] using h
  apply models_fefermanProvableAtᵢ_iff.mpr
  apply fefermanProvableAtᵢ_depthSlashTranslation_imp
  exact hm M hv.1 (.quote σ) (by simpa [Sentenceᵢ.quote_def] using hv.2) (by simp) (.quote ρ) h

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
