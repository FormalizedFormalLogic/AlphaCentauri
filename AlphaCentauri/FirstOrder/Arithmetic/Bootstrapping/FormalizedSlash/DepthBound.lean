module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.FormalizedSlash.DepthSlashTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.HA.DepthReflection

/-!
# Formalized soundness of the slash translation with a bound for the depth

`𝗛𝗔` proves that it derives de Jongh's translation of a sentence that is derivable with depth at
most `n`, by a derivation whose depth a `𝚺ᴬ₁` function of `n` bounds. The bound in the translation
is a `𝚺ᴬ₁` function of `n` as well, and both functions depend on a finite set that contains the
sentence.

- [Vis02]
- [AM18]
-/

@[expose] public section

universe u

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open HeytingArithmetic Bootstrapping.Arithmetic Theoryᵢ

/-- There is a standard number such that, inside every model of `𝗜𝚺₁`, if the instance of `φ` at
the numeral of `a` is derivable from the axioms of `𝗛𝗔` with depth at most `n`, then the instance of
de Jongh's translation of `φ` with the bound `n` is provable in `𝗛𝗔`, for all `n` from this number
on.

- [Vis02] -/
theorem exists_forall_fefermanProvableAtᵢ_depthSlashTranslation (σ : Sentenceᵢ ℒₒᵣ)
    (φ : Semisentenceᵢ ℒₒᵣ 1) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n a : V), ↑m ≤ n →
      DepthDerivableAtᵢ ⊤ n φ ![a] →
        FefermanProvableAtᵢ isAxiom.val (depthSlashTranslation σ φ) ![a, n] := by
  obtain ⟨m₁, h₁⟩ := exists_forall_isSound_depthSlashConjunctᵢ.{u}
  obtain ⟨m₂, h₂⟩ := exists_forall_slashᵢ_of_depthDerivableᵢ.{u}
  use max (max m₁ m₂) (max 1 (Rewriting.emb σ : Propositionᵢ ℒₒᵣ).depth)
  intro V _ _ n a hn h
  simp only [Nat.cast_max, max_le_iff, Nat.cast_one] at hn
  have H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ isAxiom.val (⌜σ⌝ : V) :=
    fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔)
  have hσ : depthᵢ ℒₒᵣ (⌜σ⌝ : V) ≤ n := by simpa [Sentenceᵢ.quote_def] using hn.2.2
  have hφ : IsSemiformulaᵢ ℒₒᵣ 1 (⌜φ⌝ : V) := by simp
  have hw : IsSemitermVec ℒₒᵣ 1 0 (?[numeral a] : V) := by simp
  have h₀ (x : V) : x ∉ termFreeVariables ℒₒᵣ (numeral a) := by
    simp [(Language.IsClosedSemiterm.numeral 0 a).termFreeVariables_eq]
  have e : matrixToVec (fun i ↦ numeral (![a] i)) = (?[numeral a] : V) := by simp
  have d : DepthDerivableᵢ n ∅ (substᵢ ℒₒᵣ ?[numeral a] ⌜φ⌝) := by
    rw [DepthDerivableAtᵢ, ProvableAtᵢ, substNumeralsᵢ, e] at h
    exact (DepthDerivableᵢ.singleton_quote_verum_iff hn.2.1).mp h
  have hs : IsSentenceᵢ ℒₒᵣ (substᵢ ℒₒᵣ ?[numeral a] (⌜φ⌝ : V)) := by
    use hφ.subst hw
    apply isempty_iff.mpr
    intro x hx
    simpa [h₀] using mem_freeVariablesᵢ_substᵢ hφ hw x hx
  have h₃ := h₂ V hn.1.2 (.quote σ) hσ (by simp) hs d
  rw [show setSlashᵢ (depthSlashConjunctᵢ n ⌜σ⌝) 0 (∅ : V) = ∅ from
    mem_ext fun x ↦ by simp [mem_setSlashᵢ_iff]] at h₃
  have h₄ := (h₁ V hn.1.1 (.quote σ) hσ H).slashᵢ_substᵢ (u := 0) (g := 0) (n := 1)
    (w := ?[numeral a]) (p := ⌜φ⌝) (by simp) (by simp) (by simp) (by simp [h₀]) hφ (by simp)
    (depthᵢ_substᵢ hφ hw ▸ d.depthᵢ_succedent_le)
  have h₅ := slashᵢ_depthSlashConjunctᵢ_quote (n := n) H σ φ (u := ?[numeral a]) (g := 0)
    (by simp) (by simp)
  have h₆ := h₄.derivable_iff_zero.mp h₃
  have e' : termFvSubstVec ℒₒᵣ 1 0 ?[numeral a] = (?[numeral a] : V) := by
    simpa using termFvSubstVec_matrixToVec (L := ℒₒᵣ) (w := 0) (t := ![numeral a]) (by simp)
  rw [e', termSubstVec_eq_self hw] at h₆
  have h₇ := fefermanDerivableᵢ_empty_iff.mp <| h₅.derivable_iff_zero.mp h₆
  have e₂ : matrixToVec (fun i ↦ numeral (![a, n] i)) = (?[numeral a, numeral n] : V) := by
    simp [Matrix.vecHead, Matrix.vecTail]
  rw [FefermanProvableAtᵢ, ProvableAtᵢ, substNumeralsᵢ, e₂]
  simpa using h₇

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

open FFL.Entailment Bootstrapping Theoryᵢ Kripke.Structure

/-! ### Bounds for the depth of derivations -/

section

variable {ι : Type*}

/-- The graph of a function that selects for `n` a bound `m ≥ n, k` such that every `φ i` with
`i ∈ s` is derivable from the axioms of `𝗛𝗔` at the numeral of `n` with depth at most `m`. -/
noncomputable def depthBoundGraph (k : ℕ) (s : Finset ι) (φ : ι → Semisentenceᵢ ℒₒᵣ 1) :
    𝚺ᴬ₁.Semisentence 2 := minimalGraph <| .mkSigma
  ((“#1 ≤ #0” ⋏ “↑k ≤ #0”) ⋏ ⩕ i ∈ s, depthDerivableAtᵢ ⊤ (φ i) ⇜ ![#1, #0])
  (by simp [hierarchy_depthDerivableAtᵢ.rew])

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k : ℕ} {s : Finset ι}
  {φ : ι → Semisentenceᵢ ℒₒᵣ 1}

private lemma evalb_of_depthBoundGraph {m n : V}
    (h : (depthBoundGraph k s φ).val.Evalb ![m, n]) :
    (n ≤ m ∧ ↑k ≤ m) ∧ ∀ i ∈ s, DepthDerivableAtᵢ ⊤ m (φ i) ![n] := by
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗕𝚺₁ 𝗜𝚺₁ inferInstance
  simpa [Semiformula.eval_substs, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    using evalb_of_evalb_minimalGraph h

variable (h : ∀ i ∈ s, ∀ n : V, FefermanProvableAtᵢ isAxiom.val (φ i) ![n])

include h in
variable (k) in
lemma existsUnique_depthBoundGraph (n : V) :
    ∃! m, (depthBoundGraph k s φ).val.Evalb ![m, n] := by
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗕𝚺₁ 𝗜𝚺₁ inferInstance
  apply existsUnique_evalb_minimalGraph
  choose! d hd using fun i hi ↦ fefermanProvableAtᵢ_iff_exists_depthDerivableAtᵢ.mp (h i hi n)
  obtain ⟨b, hb⟩ := (s.finite_toSet.image d).bddAbove
  use max b (max n k)
  simpa [Semiformula.eval_substs, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    using fun i hi ↦ (hd i hi).mono <| (hb ⟨i, hi, rfl⟩).trans <| le_max_left b (max n k)

variable (k) in
/-- The function with the graph `depthBoundGraph k s φ`. -/
noncomputable def depthBound (n : V) : V :=
  Classical.choose! (existsUnique_depthBoundGraph k h n)

lemma depthBound.defined :
    𝚺ᴬ₁-Function₁ (depthBound k h : V → V) via depthBoundGraph k s φ := .mk fun v ↦ by
  have h := Classical.choose!_eq_iff_right (existsUnique_depthBoundGraph k h (v 1)) (x := v 0)
  rw [← Matrix.fun_eq_vec_two] at h
  exact h.symm

lemma evalb_depthBoundGraph (n : V) :
    (depthBoundGraph k s φ).val.Evalb ![depthBound k h n, n] :=
  Classical.choose!_spec (existsUnique_depthBoundGraph k h n)

lemma depthBound_spec (n : V) : (n ≤ depthBound k h n ∧ ↑k ≤ depthBound k h n) ∧
    ∀ i ∈ s, DepthDerivableAtᵢ ⊤ (depthBound k h n) (φ i) ![n] :=
  evalb_of_depthBoundGraph <| evalb_depthBoundGraph h n

end

/-! ### The bounds for the translation -/

/-- The reflection principle for the derivations of `σ` of depth at most the value of the
variable. -/
noncomputable def depthReflection (σ : Sentenceᵢ ℒₒᵣ) : Semisentenceᵢ ℒₒᵣ 1 :=
  depthDerivabilityAt ⊤ σ 🡒 Rew.bShift ▹ σ

/-- For the value `n` of the variable, if `σ` is derivable with depth at most `n`, then its
translation with the bound given by `γ` at `n` holds. -/
noncomputable def depthSlashReflection (γ : 𝚺ᴬ₁.Semisentence 2) (σ : Sentenceᵢ ℒₒᵣ) :
    Semisentenceᵢ ℒₒᵣ 1 :=
  ∃¹ (γ.valⁱ ⋏ (depthDerivabilityAt ⊤ σ ⇜ ![#1] 🡒 depthSlashTranslation ⊤ σ ⇜ ![#0]))

private lemma toIntuitionistic_natCast_le {n m : ℕ} (i : Fin n) :
    (“↑m ≤ #i” : ArithmeticSemisentence n)ⁱ = ᵢ“↑m ≤ #i” := by
  simp [Semiformula.Operator.le_def]

private lemma natCast_le_eq_subst {n m : ℕ} (i : Fin n) :
    (ᵢ“↑m ≤ #i” : Semisentenceᵢ ℒₒᵣ n) = ᵢ“↑m ≤ #0” ⇜ ![#i] := by
  simp [Semiformulaᵢ.rew_rel, Rewriting.subst, Matrix.fun_eq_vec_two]

private lemma forces_subst_bvar {K : Kripke.Structure ℒₒᵣ} {x : K.World} {n : ℕ}
    {v : Fin n → K.Carrier} {φ : Semisentenceᵢ ℒₒᵣ 1} {i : Fin n} :
    x ⊩[v|Empty.elim] (φ ⇜ ![#i]) ↔ x ⊩[![v i]|Empty.elim] φ := by
  simpa using Forces.subst₁ (φ := φ) (x := x) (bv := v) (fv := Empty.elim) (t := #i) (by simp)

private lemma exists_provable_depthSlashTranslation_imp_bShift {δ : ArithmeticSemisentence 1}
    (hδ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 δ) (σ : Sentenceᵢ ℒₒᵣ) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 1)” ⋏
      depthSlashTranslation ⊤ (δⁱ 🡒 Rew.bShift ▹ σ) 🡒
        (δⁱ ⇜ ![#1] 🡒 depthSlashTranslation ⊤ σ ⇜ ![#0]) ⇜ fun i ↦ #(![1, 0] i)) := by
  obtain ⟨m₁, h₁⟩ := exists_provable_iff_depthSlashTranslation ⊤ hδ
  obtain ⟨m₂, h₂⟩ := exists_provable_depthSlashTranslation_subst ⊤ σ
  replace h₂ := h₂ (k := 1) ![]
  have e₁ : σ ⇜ ![] = Rew.bShift ▹ σ :=
    congrArg (· ▹ σ) <| Rew.ext _ _ (fun x ↦ x.elim0) fun x ↦ x.elim
  have e₂ : ((fun i : Fin 0 ↦ Rew.subst (fun j : Fin 1 ↦ #j.castSucc) (![] i)) <: #(Fin.last 1) :
      Fin 1 → ClosedSemiterm ℒₒᵣ 2) = ![#1] := Matrix.fun_eq_vec_one _
  rw [e₁, e₂, provable_allClosure_imp_iff_iff_kripke] at h₂
  rw [provable_allClosure_imp_iff_iff_kripke] at h₁
  use max m₁ m₂
  apply provable_allClosure_imp_iff_kripke.mpr
  intro K hK x v hv ⟨hm, h⟩
  rw [Forces.rename]
  intro y hy hd
  have hv' (i : Fin 2) : v i ∈ K.Domain y := K.domain_monotone hy (hv i)
  obtain ⟨hm₁, hm₂⟩ := forces_natCast_le_of_max hK hv' (hm.monotone hv (by simp) hy)
  rw [forces_subst_bvar] at hd ⊢
  apply forces_subst_bvar.mp <| (h₂ K hK y v hv' hm₂).mp _
  apply h.1 y hy
  apply (h₁ K hK y v hv' hm₁).mp
  apply Forces.rename.mpr
  have e : (fun i : Fin 1 ↦ v i.castSucc) = ![v 0] := Matrix.fun_eq_vec_one _
  rw [e]
  exact hd

lemma exists_forall_fefermanProvableAtᵢ_depthSlashReflection (s : Finset (Sentenceᵢ ℒₒᵣ)) :
    ∃ k : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], ∀ σ ∈ s, ∀ n : V,
      FefermanProvableAtᵢ isAxiom.val
        (depthSlashReflection (depthBoundGraph k s depthReflection) σ) ![n] := by
  choose m₁ h₁ using exists_forall_fefermanProvableAtᵢ_depthSlashTranslation.{u} ⊤
  choose m₂ h₂ using fun σ : Sentenceᵢ ℒₒᵣ ↦
    exists_provable_depthSlashTranslation_imp_bShift
      (hierarchy_depthDerivableAtᵢ (σ := ⊤) (φ := σ)) σ
  use s.sup fun σ ↦ max (m₁ (depthReflection σ)) (m₂ σ)
  intro V _ _ σ hσ n
  generalize hk : (s.sup fun σ ↦ max (m₁ (depthReflection σ)) (m₂ σ)) = k
  have hk : m₁ (depthReflection σ) ≤ k ∧ m₂ σ ≤ k := by
    rw [← max_le_iff, ← hk]
    exact s.le_sup (f := fun σ ↦ max (m₁ (depthReflection σ)) (m₂ σ)) hσ
  have h (σ) (_ : σ ∈ s) (n : V) : FefermanProvableAtᵢ isAxiom.val (depthReflection σ) ![n] :=
    fefermanProvableAtᵢ_depthDerivabilityAt_top_imply σ ![n]
  have H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ isAxiom.val (⌜σ⌝ : V) :=
    fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔)
  obtain ⟨⟨-, hkn⟩, hn⟩ := depthBound_spec (k := k) h n
  have hg := evalb_depthBoundGraph (k := k) h n
  generalize depthBound k h n = b at hkn hn hg
  apply FefermanProvableAtᵢ.exs b
  apply FefermanProvableAtᵢ.and
  · exact .of_models_sigma1 H (by simp) _ hg
  · have h₃ : FefermanProvableAtᵢ isAxiom.val (depthSlashTranslation ⊤ (depthReflection σ))
        ![n, b] := h₁ _ V b n (le_trans (by exact_mod_cast hk.1) hkn) (hn σ hσ)
    have h₄ : FefermanProvableAtᵢ isAxiom.val ᵢ“↑(m₂ σ) ≤ #(Fin.last 1)” ![n, b] := by
      rw [← toIntuitionistic_natCast_le]
      exact .of_models_sigma1 H (by simp) _ <| by
        simpa using le_trans (by exact_mod_cast hk.2) hkn
    have h₅ := (FefermanProvableAtᵢ.of_allClosure (H _ (h₂ σ)) ![n, b]).mp <| h₄.and h₃
    exact (provableAtᵢ_rename_iff _ ![1, 0] (by simp [Fin.forall_fin_two])).mp h₅

private lemma fefermanProvableAtᵢ_of_forall {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : M),
      FefermanProvableAtᵢ isAxiom.val φ ![n])
    {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : V) :
    FefermanProvableAtᵢ isAxiom.val φ ![n] := by
  have h₁ : 𝗜𝚺₁ ⊢ ∀¹ fefermanProvableAtᵢ isAxiom.val φ := complete.{0} 𝗜𝚺₁ _ fun M _ _ ↦ by
    simpa using h M
  have h₂ : ∀ n : V, FefermanProvableAtᵢ isAxiom.val φ ![n] := by
    simpa using models_of_provable (M := V) inferInstance h₁
  exact h₂ n

section

variable (s : Finset (Sentenceᵢ ℒₒᵣ))

/-- A number for which `exists_forall_fefermanProvableAtᵢ_depthSlashReflection` holds. -/
noncomputable def slashThreshold : ℕ :=
  Classical.choose (exists_forall_fefermanProvableAtᵢ_depthSlashReflection.{0} s)

/-- The graph of `slashLevel s`. -/
noncomputable def slashLevelGraph : 𝚺ᴬ₁.Semisentence 2 :=
  depthBoundGraph (slashThreshold s) s depthReflection

/-- The graph of `slashBound s`. -/
noncomputable def slashBoundGraph : 𝚺ᴬ₁.Semisentence 2 :=
  depthBoundGraph 0 s (depthSlashReflection (slashLevelGraph s))

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma fefermanProvableAtᵢ_depthSlashReflection {s : Finset (Sentenceᵢ ℒₒᵣ)} {σ : Sentenceᵢ ℒₒᵣ}
    (hσ : σ ∈ s) (n : V) : FefermanProvableAtᵢ isAxiom.val
      (depthSlashReflection (slashLevelGraph s) σ) ![n] :=
  fefermanProvableAtᵢ_of_forall (fun M _ _ ↦ Classical.choose_spec
    (exists_forall_fefermanProvableAtᵢ_depthSlashReflection.{0} s) M σ hσ) n

/-- The bound in de Jongh's translation of a sentence in `s` that is derivable with depth at most
`n`. -/
noncomputable def slashLevel : V → V :=
  depthBound (slashThreshold s) (s := s) (φ := depthReflection) fun σ _ n ↦
    fefermanProvableAtᵢ_depthDerivabilityAt_top_imply σ ![n]

/-- A bound for the depth of the derivation of de Jongh's translation of a sentence in `s` that is
derivable with depth at most `n`. -/
noncomputable def slashBound : V → V :=
  depthBound 0 (s := s) (φ := depthSlashReflection (slashLevelGraph s)) fun _ ↦
    fefermanProvableAtᵢ_depthSlashReflection

instance slashLevel.defined : 𝚺ᴬ₁-Function₁ (slashLevel s : V → V) via slashLevelGraph s :=
  depthBound.defined _

instance slashLevel.definable : 𝚺ᴬ₁-Function₁ (slashLevel s : V → V) := (defined s).to_definable

instance slashBound.defined : 𝚺ᴬ₁-Function₁ (slashBound s : V → V) via slashBoundGraph s :=
  depthBound.defined _

instance slashBound.definable : 𝚺ᴬ₁-Function₁ (slashBound s : V → V) := (defined s).to_definable

@[simp, grind .]
lemma le_slashLevel (n : V) : n ≤ slashLevel s n := (depthBound_spec _ n).1.1

@[simp, grind .]
lemma le_slashBound (n : V) : n ≤ slashBound s n := (depthBound_spec _ n).1.1

/-- The formula saying that `χ` holds of the value of `slashLevel s` at the variable. -/
noncomputable def atSlashLevel (χ : Semisentenceᵢ ℒₒᵣ 1) : Semisentenceᵢ ℒₒᵣ 1 :=
  ∃¹ ((slashLevelGraph s).valⁱ ⋏ χ ⇜ ![#0])

lemma forces_atSlashLevel_iff {K : Kripke.Structure ℒₒᵣ} {x : K.World} {n : K.Carrier}
    {χ : Semisentenceᵢ ℒₒᵣ 1} : x ⊩[![n]|Empty.elim] atSlashLevel s χ ↔
      ∃ a ∈ K.Domain x, x ⊩[![a, n]|Empty.elim] (slashLevelGraph s).valⁱ ∧
        x ⊩[![a]|Empty.elim] χ :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ forces_subst_bvar

end

private lemma provable_exs_and_imp {γ : Semisentenceᵢ ℒₒᵣ 2} {δ τ χ : Semisentenceᵢ ℒₒᵣ 1} {m : ℕ}
    (hγ : 𝗛𝗔 ⊢ ∀¹* (γ ⋏ ᵢ“↑m ≤ #1” 🡒 ᵢ“↑m ≤ #0”))
    (h : 𝗛𝗔 ⊢ ∀¹ (ᵢ“↑m ≤ #0” ⋏ τ 🡒 χ)) :
    𝗛𝗔 ⊢ ∀¹* (∃¹ (γ ⋏ (δ ⇜ ![#1] 🡒 τ ⇜ ![#0])) 🡒 δ ⋏ ᵢ“↑m ≤ #0” 🡒 ∃¹ (γ ⋏ χ ⇜ ![#0])) := by
  replace h := (provable_allClosure_imp_iff_kripke (n := 1)).mp h
  rw [provable_allClosure_imp_iff_kripke] at hγ
  apply provable_allClosure_imp_iff_kripke.mpr
  intro K hK x v hv ⟨a, ha, hg, h'⟩ y hy ⟨hd, hm⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = ![b] := ⟨v 0, Matrix.fun_eq_vec_one v⟩
  have hv' i := K.domain_monotone hy (hv i)
  have ha' := K.domain_monotone hy ha
  have hab : ∀ i, (a :> ![b]) i ∈ K.Domain y := Fin.cases ha' hv'
  replace hg := hg.monotone (Fin.cases ha hv) (by simp) hy
  have h₁ := forces_subst_bvar.mp <| h' y hy <| forces_subst_bvar.mpr hd
  have h₂ : y ⊩[a :> ![b]|Empty.elim] ᵢ“↑m ≤ #1” := by
    rw [natCast_le_eq_subst]
    exact forces_subst_bvar.mpr hm
  have h₃ := hγ K hK y _ hab ⟨hg, h₂⟩
  rw [natCast_le_eq_subst] at h₃
  use a, ha', hg
  exact forces_subst_bvar.mpr <| h K hK y _ (by simpa using ha') ⟨forces_subst_bvar.mp h₃, h₁⟩

/-! ### Soundness with a bound for the depth -/

section

variable {s : Finset (Sentenceᵢ ℒₒᵣ)} {σ π : Sentenceᵢ ℒₒᵣ} {χ : Semisentenceᵢ ℒₒᵣ 1}

/-- If `χ` follows in `𝗛𝗔` from de Jongh's translation of a sentence `σ` in `s`, for all
sufficiently large bounds in the translation, then, inside every model of `𝗜𝚺₁`, a derivation of `σ`
of depth at most `n` gives one of depth at most `slashBound s n` that `χ` holds of `slashLevel s n`,
for all sufficiently large `n`.

- [Vis02]
- [AM18] -/
theorem exists_forall_depthDerivableAtᵢ_slashBound (hσ : σ ∈ s) {m : ℕ}
    (h : 𝗛𝗔 ⊢ ∀¹ (ᵢ“↑m ≤ #0” ⋏ depthSlashTranslation ⊤ σ 🡒 χ)) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : V), ↑m ≤ n →
      DepthDerivableAtᵢ ⊤ n σ ![] →
        DepthDerivableAtᵢ ⊤ (slashBound s n) (atSlashLevel s χ) ![n] := by
  have hγ : 𝗛𝗔 ⊢ ∀¹* ((slashLevelGraph s).valⁱ ⋏ ᵢ“↑m ≤ #1” 🡒 ᵢ“↑m ≤ #0”) := by
    rw [← toIntuitionistic_natCast_le, ← toIntuitionistic_natCast_le,
      ← Semiformula.toIntuitionistic_and]
    apply provable_imp_of_models.{0} (by simp)
    intro M _ _ v hv
    have hv : v 0 = slashLevel s (v 1) ∧ ↑m ≤ v 1 := by
      simpa [(slashLevel.defined s).df] using hv
    simpa [hv.1] using hv.2.trans (le_slashLevel s (v 1))
  obtain ⟨m₁, h₁⟩ := DepthDerivableAtᵢ.exists_forall_of_provable.{u} ⊤ <|
    provable_exs_and_imp (δ := depthDerivabilityAt ⊤ σ) hγ h
  obtain ⟨m₂, h₂⟩ := DepthDerivableAtᵢ.exists_forall_of_models_sigma1.{u} ⊤
    (hierarchy_depthDerivableAtᵢ (σ := ⊤) (φ := σ))
  obtain ⟨m₃, h₃⟩ := DepthDerivableAtᵢ.exists_forall_of_models_sigma1.{u} ⊤
    (φ := (“↑m ≤ #0” : ArithmeticSemisentence 1)) (by simp)
  use max m (max m₁ (max m₂ m₃))
  intro V _ _ n hn hd
  simp only [Nat.cast_max, max_le_iff] at hn
  have hb := le_slashBound s n
  have h₄ : DepthDerivableAtᵢ ⊤ (slashBound s n)
      (depthSlashReflection (slashLevelGraph s) σ) ![n] := (depthBound_spec _ n).2 σ hσ
  have h₅ := h₂ V _ (hn.2.2.1.trans hb) ![n] <| models_depthDerivableAtᵢ_iff.mpr <| by
    rwa [Matrix.empty_eq fun i : Fin 0 ↦ (![n] : Fin 1 → V) i.castSucc]
  have h₆ := h₃ V _ (hn.2.2.2.trans hb) ![n] (by simpa using hn.1)
  rw [toIntuitionistic_natCast_le] at h₆
  exact ((h₁ V _ (hn.2.1.trans hb) ![n]).mp h₄).mp (DepthDerivableAtᵢ.and_iff.mpr ⟨h₅, h₆⟩)

lemma exists_provable_depthDerivabilityAt_atSlashLevel (hσ : σ ∈ s) {m : ℕ}
    (h : 𝗛𝗔 ⊢ ∀¹ (ᵢ“↑m ≤ #0” ⋏ depthSlashTranslation ⊤ σ 🡒 χ)) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #1” ⋏ (slashBoundGraph s).valⁱ ⋏ depthDerivabilityAt ⊤ σ ⇜ ![#1] 🡒
      depthDerivabilityAt ⊤ (atSlashLevel s χ) ⇜ ![#1, #0]) := by
  obtain ⟨m, hm⟩ := exists_forall_depthDerivableAtᵢ_slashBound.{0} hσ h
  use m
  have h := provable_imp_of_models.{0} (k := 2)
    (φ := “↑m ≤ #1” ⋏ (slashBoundGraph s).val ⋏ depthDerivableAtᵢ ⊤ σ ⇜ ![#1])
    (ψ := depthDerivableAtᵢ ⊤ (atSlashLevel s χ) ⇜ ![#1, #0])
    (hierarchy_depthDerivableAtᵢ.rew _) fun M _ _ v hv ↦ by
      obtain ⟨b, n, rfl⟩ : ∃ b n, v = ![b, n] := ⟨v 0, v 1, Matrix.fun_eq_vec_two v⟩
      obtain ⟨hn, rfl, h⟩ : ↑m ≤ n ∧ b = slashBound s n ∧ DepthDerivableAtᵢ ⊤ n σ ![] := by
        simpa [(slashBound.defined s).df, Semiformula.eval_substs, Matrix.comp_vecCons',
          Matrix.empty_eq] using hv
      simpa [Semiformula.eval_substs, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
        using hm M n hn h
  simpa only [Semiformula.toIntuitionistic_and, toIntuitionistic_natCast_le, Rewriting.subst,
    Semiformula.toIntuitionistic_rew, depthDerivabilityAt] using h

/-- `𝗛𝗔` proves for all sufficiently large `n`, with `b` the value of `slashBound s` at `n`, that if
a sentence `σ` in `s` is derivable with depth at most `n`, then it is derivable with depth at most
`b` that de Jongh's translation of `σ` holds with the bound `slashLevel s n`.

- [Vis02]
- [AM18] -/
theorem exists_provable_depthDerivabilityAt_atSlashLevel_depthSlashTranslation (hσ : σ ∈ s) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #1” ⋏ (slashBoundGraph s).valⁱ ⋏ depthDerivabilityAt ⊤ σ ⇜ ![#1] 🡒
      depthDerivabilityAt ⊤ (atSlashLevel s (depthSlashTranslation ⊤ σ)) ⇜ ![#1, #0]) :=
  exists_provable_depthDerivabilityAt_atSlashLevel hσ (m := 0) <|
    (provable_allClosure_imp_iff_kripke (n := 1)).mpr fun _ _ _ _ _ h ↦ h.2

lemma exists_provable_depthSlashTranslation_or_imp (σ π : Sentenceᵢ ℒₒᵣ) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹ (ᵢ“↑m ≤ #0” ⋏ depthSlashTranslation ⊤ (σ ⋎ π) 🡒
      depthDerivabilityAt ⊤ σ ⋎ depthDerivabilityAt ⊤ π) := by
  obtain ⟨m₁, h₁⟩ := exists_provable_depthSlashTranslation_imp ⊤ σ
  obtain ⟨m₂, h₂⟩ := exists_provable_depthSlashTranslation_imp ⊤ π
  use max m₁ m₂
  rw [provable_allClosure_imp_iff_kripke] at h₁ h₂
  apply (provable_allClosure_imp_iff_kripke (n := 1)).mpr
  intro K hK x v hv ⟨hm, h⟩
  have hm := forces_natCast_le_of_max hK hv hm
  exact h.imp (fun h ↦ h₁ K hK x v hv ⟨hm.1, h⟩) fun h ↦ h₂ K hK x v hv ⟨hm.2, h⟩

lemma exists_provable_depthSlashTranslation_imp_or_imp {ρ : ArithmeticSentence}
    (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ) (σ π : Sentenceᵢ ℒₒᵣ) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹ (ᵢ“↑m ≤ #0” ⋏ depthSlashTranslation ⊤ (ρⁱ 🡒 σ ⋎ π) 🡒
      Rew.bShift ▹ ρⁱ 🡒 depthDerivabilityAt ⊤ σ ⋎ depthDerivabilityAt ⊤ π) := by
  obtain ⟨m₁, h₁⟩ := exists_provable_depthSlashTranslation_or_imp σ π
  obtain ⟨m₂, h₂⟩ := exists_provable_iff_depthSlashTranslation ⊤ hρ
  use max m₁ m₂
  rw [provable_allClosure_imp_iff_iff_kripke] at h₂
  apply (provable_allClosure_imp_iff_kripke (n := 1)).mpr
  replace h₁ := (provable_allClosure_imp_iff_kripke (n := 1)).mp h₁
  intro K hK x v hv ⟨hm, h⟩ y hy hρ
  have hv' i := K.domain_monotone hy (hv i)
  have hm := forces_natCast_le_of_max hK hv' (hm.monotone hv (by simp) hy)
  rw [depthSlashTranslation_imp] at h
  apply h₁ K hK y v hv' ⟨hm.1, h.1 y hy <| (h₂ K hK y v hv' hm.2).mp _⟩
  apply Forces.rename.mpr
  rw [Matrix.empty_eq fun i : Fin 0 ↦ v i.castSucc]
  exact Forces.bShift.mp <| (Matrix.fun_eq_vec_one v) ▸ hρ

/-- `𝗛𝗔` proves for all sufficiently large `n`, with `b` the value of `slashBound s` at `n`, that if
a disjunction in `s` is derivable with depth at most `n`, then it is derivable with depth at most
`b` that one of the disjuncts is derivable with depth at most `slashLevel s n`.

- [AM18] -/
theorem exists_provable_depthDerivabilityAt_atSlashLevel_or (h : σ ⋎ π ∈ s) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #1” ⋏ (slashBoundGraph s).valⁱ ⋏
      depthDerivabilityAt ⊤ (σ ⋎ π) ⇜ ![#1] 🡒 depthDerivabilityAt ⊤ (atSlashLevel s
        (depthDerivabilityAt ⊤ σ ⋎ depthDerivabilityAt ⊤ π)) ⇜ ![#1, #0]) :=
  have ⟨_, h'⟩ := exists_provable_depthSlashTranslation_or_imp σ π
  exists_provable_depthDerivabilityAt_atSlashLevel h h'

/-- `𝗛𝗔` proves for all sufficiently large `n`, with `b` the value of `slashBound s` at `n`, that if
a disjunction is derivable from a `𝚺ᴬ₁` sentence `ρ` with depth at most `n`, the implication being
in `s`, then it is derivable with depth at most `b` that `ρ` implies that one of the disjuncts is
derivable with depth at most `slashLevel s n`.

- [AM18] -/
theorem exists_provable_depthDerivabilityAt_atSlashLevel_imp_or {ρ : ArithmeticSentence}
    (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ) (h : ρⁱ 🡒 σ ⋎ π ∈ s) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #1” ⋏ (slashBoundGraph s).valⁱ ⋏
      depthDerivabilityAt ⊤ (ρⁱ 🡒 σ ⋎ π) ⇜ ![#1] 🡒 depthDerivabilityAt ⊤ (atSlashLevel s
        (Rew.bShift ▹ ρⁱ 🡒 depthDerivabilityAt ⊤ σ ⋎ depthDerivabilityAt ⊤ π)) ⇜ ![#1, #0]) :=
  have ⟨_, h'⟩ := exists_provable_depthSlashTranslation_imp_or_imp hρ σ π
  exists_provable_depthDerivabilityAt_atSlashLevel h h'

end

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
