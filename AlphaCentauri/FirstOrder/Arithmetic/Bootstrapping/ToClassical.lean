module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Conservativity
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.ToClassical

/-!
# The classical reading of coded derivations

Inside every model of `𝗜𝚺₁`, the classical reading maps the codes of the theorems of `𝗛𝗔` to codes
of theorems of `𝗣𝗔`. Hence the consistency of `𝗣𝗔` and that of `𝗛𝗔` are equivalent over `𝗜𝚺₁`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ### Negated classical readings of a set of formulas -/

section setNegToClassicalᵢ

instance toClassicalᵢ.definable_neg : 𝚺ᴬ₁-Function₁[V] fun q ↦ neg L (toClassicalᵢ L q) := by
  definability

variable (L) in
/-- The set of the negations of the classical readings of the formulas in `s`. -/
noncomputable def setNegToClassicalᵢ (s : V) : V := hfsImage (fun q ↦ neg L (toClassicalᵢ L q)) s

variable {q s t x : V}

@[simp, grind =]
lemma mem_setNegToClassicalᵢ_iff :
    x ∈ setNegToClassicalᵢ L s ↔ ∃ q ∈ s, x = neg L (toClassicalᵢ L q) := mem_hfsImage_iff

instance setNegToClassicalᵢ.definable : 𝚺ᴬ₁-Function₁[V] setNegToClassicalᵢ L := by
  have h : 𝚺ᴬ₁-Relation[V] fun t s ↦ (∀ y ∈ t, ∃ x ∈ s, y = neg L (toClassicalᵢ L x)) ∧
      ∀ x ∈ s, neg L (toClassicalᵢ L x) ∈ t := by
    definability
  exact h.of_iff fun _ ↦ eq_hfsImage_iff

@[grind ←]
lemma neg_toClassicalᵢ_mem (h : q ∈ s) : neg L (toClassicalᵢ L q) ∈ setNegToClassicalᵢ L s :=
  app_mem_hfsImage h

@[grind ←]
lemma setNegToClassicalᵢ_subset_of_subset (h : s ⊆ t) :
    setNegToClassicalᵢ L s ⊆ setNegToClassicalᵢ L t :=
  hfsImage_subset_of_subset h

@[simp, grind =]
lemma setNegToClassicalᵢ_insert :
    setNegToClassicalᵢ L (insert q s) =
      insert (neg L (toClassicalᵢ L q)) (setNegToClassicalᵢ L s) :=
  mem_hfsImage_insert

@[simp, grind .]
lemma IsFormulaSetᵢ.setNegToClassical (hs : IsFormulaSetᵢ L s) :
    IsFormulaSet L (setNegToClassicalᵢ L s) := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_setNegToClassicalᵢ_iff.mp hx
  simpa using (hs q hq).toClassical

@[grind =]
lemma setShift_setNegToClassicalᵢ (hs : IsFormulaSetᵢ L s) :
    setShift L (setNegToClassicalᵢ L s) = setNegToClassicalᵢ L (setShiftᵢ L s) := mem_ext fun x ↦ by
  have e (q : V) (hq : q ∈ s) :
      shift L (neg L (toClassicalᵢ L q)) = neg L (toClassicalᵢ L (shiftᵢ L q)) := by
    rw [shift_neg (hs q hq).toClassical, shift_toClassicalᵢ (hs q hq).isUFormulaᵢ]
  simp only [mem_setNegToClassicalᵢ_iff, mem_setShiftᵢ_iff, mem_setShift_iff]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, e q hq⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (e q hq).symm⟩

end setNegToClassicalᵢ

/-! ### Derivations -/

section derivations

variable {T : Theory L} [T.Presentation 𝚺 1] {s p : V}

/-- The classical reading of a sequent derivable in `LJ` is derivable in the Tait calculus. -/
lemma Derivableᵢ.toClassical (h : Derivableᵢ L s p) :
    Derivable T (insert (toClassicalᵢ L p) (setNegToClassicalᵢ L s)) := by
  apply Derivableᵢ.induction (Γ := 𝚺) (P := fun s p ↦
    Derivable T (insert (toClassicalᵢ L p) (setNegToClassicalᵢ L s))) (by definability) _ h
  intro s r p q d₁ d₂ hs hr h
  have hΓ : IsFormulaSet L (insert (toClassicalᵢ L r) (setNegToClassicalᵢ L s)) := by
    simp [hr, hs]
  have hmem {a : V} (ha : a ∈ s) : neg L (toClassicalᵢ L a) ∈
      insert (toClassicalᵢ L r) (setNegToClassicalᵢ L s) := by
    simp [neg_toClassicalᵢ_mem ha]
  have hleft {a b t : V}
      (h : Derivable T (insert b (setNegToClassicalᵢ L (insert a t)))) :
      Derivable T (insert (neg L (toClassicalᵢ L a)) (insert b (setNegToClassicalᵢ L t))) := by
    rw [setNegToClassicalᵢ_insert] at h
    exact h.exchange
  cases h with
  | initial h => exact .em hΓ _ (by simp) (hmem h)
  | falsum h => exact .verum hΓ <| by simpa using hmem h
  | weakening h hd =>
    exact .wk hΓ (insert_subset_insert_of_subset _ <| setNegToClassicalᵢ_subset_of_subset h) hd.2
  | shift e e' hd =>
    subst e e'
    simpa [shift_toClassicalᵢ hd.1.isFormulaᵢ.isUFormulaᵢ,
      setShift_setNegToClassicalᵢ hd.1.isFormulaSetᵢ] using hd.2.shift
  | cut hd hd' =>
    apply Derivable.cut (toClassicalᵢ L p)
    · apply Derivable.wk (by simp [hd.1.isFormulaᵢ, hr, hs]) _ hd.2
      intro x
      simp only [mem_bitInsert_iff]
      tauto
    · exact hleft hd'.2
  | andRight e hd hd' =>
    subst e
    simpa [hd.1.isFormulaᵢ.isUFormulaᵢ, hd'.1.isFormulaᵢ.isUFormulaᵢ] using hd.2.and hd'.2
  | andLeft h hd =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hs _ h
    apply Derivable.or_m (p := neg L (toClassicalᵢ L p)) (q := neg L (toClassicalᵢ L q))
    · simpa [hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ] using hmem h
    · apply hd.2.ofSetEq
      intro x
      simp only [setNegToClassicalᵢ_insert, mem_bitInsert_iff]
      tauto
  | orRight₁ e hd =>
    subst e
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hr
    rw [toClassicalᵢ_or hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ]
    apply Derivable.or
    apply Derivable.wk (by simp [hpq, hs]) _ hd.2
    intro x
    simp only [mem_bitInsert_iff]
    tauto
  | orRight₂ e hd =>
    subst e
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hr
    rw [toClassicalᵢ_or hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ]
    apply Derivable.or
    exact .wk (by simp [hpq, hs]) (fun x hx ↦ mem_bitInsert_iff.mpr <| .inr hx) hd.2
  | orLeft h hd hd' =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hs _ h
    apply Derivable.and_m (p := neg L (toClassicalᵢ L p)) (q := neg L (toClassicalᵢ L q))
    · simpa [hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ] using hmem h
    · exact hleft hd.2
    · exact hleft hd'.2
  | impRight e hd =>
    subst e
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hr
    rw [toClassicalᵢ_imp hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ]
    exact .or (hleft hd.2)
  | impLeft h hd hd' =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hs _ h
    apply Derivable.and_m (p := toClassicalᵢ L p) (q := neg L (toClassicalᵢ L q))
    · simpa [hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ, imp] using hmem h
    · apply Derivable.wk (by simp [hpq, hr, hs]) _ hd.2
      intro x
      simp only [mem_bitInsert_iff]
      tauto
    · exact hleft hd'.2
  | allRight e hd =>
    subst e
    have hp : IsSemiformulaᵢ L 1 p := by simpa using hr
    rw [toClassicalᵢ_all hp.isUFormulaᵢ]
    apply Derivable.all hp.toClassical
    simpa [free_toClassicalᵢ hp, setShift_setNegToClassicalᵢ hs] using hd.2
  | allLeft h ht hd =>
    have hp : IsSemiformulaᵢ L 1 p := by simpa using hs _ h
    apply Derivable.ex_m (p := neg L (toClassicalᵢ L p)) _ ht
    · rw [substs1, substs_neg hp.toClassical (m := 0) (by simp [ht]), ← substs1,
        substs1_toClassicalᵢ ht hp]
      exact hleft hd.2
    · simpa [hp.isUFormulaᵢ] using hmem h
  | exsRight e ht hd =>
    subst e
    have hp : IsSemiformulaᵢ L 1 p := by simpa using hr
    rw [toClassicalᵢ_exs hp.isUFormulaᵢ]
    apply Derivable.exs hp.toClassical ht
    simpa [substs1_toClassicalᵢ ht hp] using hd.2
  | exsLeft h hd =>
    have hp : IsSemiformulaᵢ L 1 p := by simpa using hs _ h
    apply Derivable.all_m (p := neg L (toClassicalᵢ L p))
    · simpa [hp.isUFormulaᵢ] using hmem h
    · rw [free_neg hp.toClassical, free_toClassicalᵢ hp, mem_setShift_insert,
        shift_toClassicalᵢ hr.isUFormulaᵢ, setShift_setNegToClassicalᵢ hs]
      exact hleft hd.2

/-- If `T` proves the classical readings of the formulas in `s`, then it proves the classical
reading of every formula derivable from `s` in `LJ`. -/
lemma Provable.toClassical_of_derivableᵢ (hs : ∀ x ∈ s, Provable T (toClassicalᵢ L x))
    (h : Derivableᵢ L s p) : Provable T (toClassicalᵢ L p) := by
  apply h.toClassical.toProvable_of_forall_neg h.isFormulaᵢ.toClassical
  intro x hx
  rcases mem_bitInsert_iff.mp hx with rfl | hx
  · exact .inl rfl
  · obtain ⟨q, hq, rfl⟩ := mem_setNegToClassicalᵢ_iff.mp hx
    exact .inr ⟨_, rfl, hs q hq⟩

end derivations

/-! ### Axioms of `𝗛𝗔` -/

private lemma derivable_neg_or_or {T : Theory L} [T.Presentation 𝚺 1] {a b c : V}
    (ha : IsFormula L a) (hb : IsFormula L b) (hc : IsFormula L c) :
    Derivable T (insert (neg L (a ^⋎ (b ^⋎ c))) ({(a ^⋎ b) ^⋎ c} : V)) := by
  set φ : Formula V L := ⟨a, ha⟩ with hφ
  set ψ : Formula V L := ⟨b, hb⟩ with hψ
  set χ : Formula V L := ⟨c, hc⟩ with hχ
  have h : T.internalize V ⊢ φ ⋎ ψ ⋎ χ 🡒 (φ ⋎ ψ) ⋎ χ := by cl_prover
  simpa [hφ, hψ, hχ, ha.isUFormula, hb.isUFormula, hc.isUFormula] using!
    (Derivable.of_tprovable (s := ∅) (by simp) h).insert_neg_of_imp

/-- A sentence that is an induction axiom up to the association of the disjunctions is provable. -/
private lemma provable_qqAlls_of_subst_eq {m B K : V} (hB : (ℒₒᵣ).IsSemisentence m B)
    (hbv : bv ℒₒᵣ B = m) (hK : IsSemiformula ℒₒᵣ 1 K)
    (e : subst ℒₒᵣ (fvarVec m) B =
      (neg ℒₒᵣ (substs1 ℒₒᵣ ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ K) ^⋎
        neg ℒₒᵣ (^∀ (imp ℒₒᵣ K (substs1 ℒₒᵣ ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ K)))) ^⋎
          ^∀ K) :
    Provable 𝗣𝗔 (qqAlls B m) := by
  have hs : (ℒₒᵣ).IsSentence (qqAlls B m) := .qqAlls (by simpa using hB)
  obtain ⟨B₀, B₃, rfl, e₀, e₃⟩ := exists_eq_or_of_subst_eq hB.isSemiformula.isUFormula e
  obtain ⟨h₀, h₃⟩ := Language.IsSemisentence.or_iff.mp hB
  obtain ⟨B₁, B₂, rfl, e₁, e₂⟩ := exists_eq_or_of_subst_eq h₀.isSemiformula.isUFormula e₀
  obtain ⟨h₁, h₂⟩ := Language.IsSemisentence.or_iff.mp h₀
  have hA : (ℒₒᵣ).IsSemisentence m (B₁ ^⋎ (B₂ ^⋎ B₃)) := by simp [h₁, h₂, h₃]
  have u₁ := h₁.isSemiformula.isUFormula
  have u₂ := h₂.isSemiformula.isUFormula
  have u₃ := h₃.isSemiformula.isUFormula
  have hbv' : bv ℒₒᵣ (B₁ ^⋎ (B₂ ^⋎ B₃)) = m := by
    rw [← hbv]
    simp [u₁, u₂, u₃, max_assoc]
  have hax : Provable 𝗣𝗔 (qqAlls (B₁ ^⋎ (B₂ ^⋎ B₃)) m) := by
    have hs : (ℒₒᵣ).IsSentence (qqAlls (B₁ ^⋎ (B₂ ^⋎ B₃)) m) := .qqAlls (by simpa using hA)
    apply Derivable.toProvable
    apply Derivable.by_axm (by simpa using hs.isSemiformula) _ (by simp) hs
    apply Peano.mem_axiomClass_iff.mpr
    right
    use B₁ ^⋎ (B₂ ^⋎ B₃), K
    and_intros
    · rw [hbv']
    · simp [u₁, u₂, u₃]
    · exact hK
    · trivial
    · rw [hbv', substs_or u₁ (by simp [u₂, u₃]), substs_or u₂ u₃, e₁, e₂, e₃, indBodyVal,
        coe_substCode, coe_substCode]
      rfl
  apply Derivable.toProvable_of_forall_neg hs.isSemiformula (Derivable.neg_qqAlls_qqAlls hB hA _)
  · intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact .inr ⟨_, rfl, hax⟩
    · exact .inl <| by simpa using hx
  · have hf : IsSemitermVec ℒₒᵣ m 0 (fvarVec m) := isSemitermVec_fvarVec m 0
    simpa [u₁, u₂, u₃] using derivable_neg_or_or
      (h₁.isSemiformula.subst hf) (h₂.isSemiformula.subst hf) (h₃.isSemiformula.subst hf)

private lemma provable_toClassical_of_isInductionAxiomᵢ {p : V} (hp : IsInductionAxiomᵢ p)
    (hσ : IsSentenceᵢ ℒₒᵣ p) : Provable 𝗣𝗔 (toClassicalᵢ ℒₒᵣ p) := by
  obtain ⟨b, q, rfl, hb, hq, e⟩ := hp
  set m := bvᵢ ℒₒᵣ b with hm
  have hs := hσ.toClassical
  rw [toClassicalᵢ_qqAlls hb] at hs ⊢
  have hB : (ℒₒᵣ).IsSemisentence m (toClassicalᵢ ℒₒᵣ b) :=
    ⟨hb.isSemiformulaᵢ.toClassical, by
      rw [← freeVariables_qqAlls hb.toClassical (m + 1)]
      exact hs.freeVariables_eq⟩
  have h : Provable 𝗣𝗔 (qqAlls (toClassicalᵢ ℒₒᵣ b) m) := by
    apply provable_qqAlls_of_subst_eq hB (bv_toClassicalᵢ hb) hq.toClassical
    have hf (k : V) : IsSemitermVec ℒₒᵣ k 0 (fvarVec k) := isSemitermVec_fvarVec k 0
    set z : V := ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ with hz'
    set t : V := ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ with ht'
    have hz : IsSemiterm ℒₒᵣ 0 z := by simp [hz']
    have ht : IsSemiterm ℒₒᵣ 1 t := by simp [ht']
    have hq₀ : IsFormulaᵢ ℒₒᵣ (substs1ᵢ ℒₒᵣ z q) := hq.substs1 hz
    have hq₁ : IsSemiformulaᵢ ℒₒᵣ 1 (substs1ᵢ ℒₒᵣ t q) := hq.substs1 ht
    rw [subst_congr hB.isSemiformula (hf m).isUTerm (hf (m + 1)).isUTerm le_rfl le_self_add
        fun i hi ↦ by rw [nth_fvarVec _ _ hi, nth_fvarVec _ _ (lt_of_lt_of_le hi le_self_add)],
      subst_toClassicalᵢ ⟨hb, le_self_add⟩ (hf (m + 1)), e, qqSuccIndᵢ, ← hz', ← ht']
    simp [hq.isUFormulaᵢ, hq₀.isUFormulaᵢ, hq₁.isUFormulaᵢ, substs1_toClassicalᵢ hz hq,
      substs1_toClassicalᵢ ht hq, imp]
  rw [qqAlls_add]
  exact h.qqAlls_of_isSentence (.qqAlls (by simpa using hB)) 1

private lemma provable_toClassical_of_isAxiom {p : V} (hp : HeytingArithmetic.IsAxiom p)
    (hσ : IsSentenceᵢ ℒₒᵣ p) : Provable 𝗣𝗔 (toClassicalᵢ ℒₒᵣ p) := by
  rcases hp with ⟨σ, h, rfl⟩ | h
  · rw [← Sentenceᵢ.quote_toClassical]
    apply internalize_provability
    apply Theory.Proof.small_complete
    apply consequence_iff.mpr
    intro M _ _ hM
    exact HeytingArithmetic.models_toClassical_of_provable (Entailment.by_axm <| Or.inl h) hM
  · exact provable_toClassical_of_isInductionAxiomᵢ h hσ

/-- The classical reading of a theorem of `𝗛𝗔`, inside a model of `𝗜𝚺₁`, is a theorem of `𝗣𝗔`. -/
@[grind →]
theorem provable_peano_toClassicalᵢ_of_fefermanProvableᵢ {p : V}
    (h : FefermanProvableᵢ HeytingArithmetic.isAxiom.val p) :
    Provable 𝗣𝗔 (toClassicalᵢ ℒₒᵣ p) := by
  obtain ⟨s, hs, d⟩ := h
  apply Provable.toClassical_of_derivableᵢ _ d
  intro x hx
  exact provable_toClassical_of_isAxiom (by simpa using (hs x hx).2)
    (hs x hx).1

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open FFL.Entailment Bootstrapping ProvabilityAbstraction

private lemma provable_fefermanProvabilityPredᵢ_imp (σ : Sentenceᵢ ℒₒᵣ) :
    𝗜𝚺₁ ⊢ fefermanProvabilityPredᵢ isAxiom.val σ 🡒 𝗣𝗔.standardProvability σᶜ :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simpa [standardProvability_def, Sentenceᵢ.quote_toClassical] using
      fun h ↦ provable_peano_toClassicalᵢ_of_fefermanProvableᵢ (V := V) (p := ⌜σ⌝) h

/-- `𝗛𝗔` proves that a sentence provable in `𝗛𝗔` has its classical reading provable in `𝗣𝗔`. -/
@[grind .]
theorem provable_standardProvability_toClassical (σ : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability σ 🡒 (𝗣𝗔.standardProvability σᶜ)ⁱ := by
  have h : 𝗣𝗔 ⊢ fefermanProvabilityPredᵢ isAxiom.val σ 🡒 𝗣𝗔.standardProvability σᶜ :=
    weakening inferInstance (provable_fefermanProvabilityPredᵢ_imp σ)
  rw [Theoryᵢ.standardProvability, fefermanProvability_apply]
  exact provable_imp_of_peano (k := 0) (by simp [standardProvability_def]) h

/-- `𝗜𝚺₁` proves the consistency of `𝗣𝗔` and that of `𝗛𝗔` equivalent. -/
theorem provable_consistent_peano_iff_consistent :
    𝗜𝚺₁ ⊢ 𝗣𝗔.standardProvability.con 🡘 ∼fefermanProvabilityPredᵢ isAxiom.val ⊥ :=
  E_intro (contra (provable_fefermanProvabilityPredᵢ_imp ⊥))
    provable_consistent_imp_consistent_peano

/-- `𝗛𝗔` proves that a `Σ₁` sentence is provable in `𝗣𝗔` if and only if it is provable in `𝗛𝗔`. -/
@[grind .]
theorem provable_standardProvability_peano_iff_sigma1 {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗛𝗔 ⊢ (𝗣𝗔.standardProvability σ)ⁱ 🡘 𝗛𝗔.standardProvability σⁱ := by
  have h₁ : 𝗣𝗔 ⊢ σⁱᶜ 🡒 σ := by
    apply Theory.Proof.small_complete
    apply consequence_iff.mpr
    intro M _ _ _
    simp [models_iff, Semiformula.eval_toClassical_toIntuitionistic]
  have h₂ : 𝗣𝗔 ⊢ fefermanProvabilityPredᵢ isAxiom.val σⁱ 🡒 𝗣𝗔.standardProvability σ :=
    weakening inferInstance <|
      C_trans (provable_fefermanProvabilityPredᵢ_imp σⁱ) (𝗣𝗔.standardProvability.mono h₁)
  apply E_intro (provable_standardProvability_of_peano_sigma1 hσ)
  rw [Theoryᵢ.standardProvability, fefermanProvability_apply]
  exact provable_imp_of_peano (k := 0) (by simp [standardProvability_def]) h₂

/-- `𝗛𝗔` proves that a sentence is refutable in `𝗣𝗔` if and only if its intuitionistic reading is
refutable in `𝗛𝗔`. -/
@[grind .]
theorem provable_standardProvability_peano_neg_iff (σ : ArithmeticSentence) :
    𝗛𝗔 ⊢ (𝗣𝗔.standardProvability (∼σ))ⁱ 🡘 𝗛𝗔.standardProvability (∼σⁱ) := by
  apply E_intro
  · apply C_trans (provable_standardProvability_doubleNegation (∼σ))
    apply 𝗛𝗔.standardProvability.mono
    apply Theoryᵢ.provable_allClosure_imp_iff_kripke (n := 0).mpr
    intro K _ x bv hbv h y hy hσ
    exact hσ.not_doubleNegation_neg (fun i ↦ i.elim0) (fun i ↦ i.elim)
      (h.monotone hbv (fun i ↦ i.elim) hy)
  · have h₁ : 𝗣𝗔 ⊢ (∼σⁱ)ᶜ 🡒 ∼σ := by
      apply Theory.Proof.small_complete
      apply consequence_iff.mpr
      intro M _ _ _
      simp [models_iff, Semiformula.eval_toClassical_toIntuitionistic]
    apply C_trans (provable_standardProvability_toClassical (∼σⁱ))
    exact provable_imp_of_peano (k := 0) (by simp [standardProvability_def]) <|
      weakening inferInstance <| 𝗣𝗔.standardProvability.mono h₁

/-- If `𝗣𝗔` proves `φ 🡒 ψ` from `∼χ` for a `Σ₁` sentence `ψ`, then `𝗛𝗔` proves that `φⁱ 🡒 ψⁱ` is
provable in `𝗛𝗔` if `∼χⁱ` is. -/
@[grind .]
theorem provable_standardProvability_imp_of_peano_neg_imp {φ ψ χ : ArithmeticSentence}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (h : 𝗣𝗔 ⊢ ∼χ 🡒 φ 🡒 ψ) :
    𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (∼χⁱ) 🡒 𝗛𝗔.standardProvability (φⁱ 🡒 ψⁱ) := by
  apply C_trans <| K_right (provable_standardProvability_peano_neg_iff χ)
  apply C_trans _ <| provable_standardProvability_imp_of_peano hψ
  exact provable_imp_of_peano (k := 0) (by simp [standardProvability_def]) <|
    weakening inferInstance <| 𝗣𝗔.standardProvability.mono h

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
