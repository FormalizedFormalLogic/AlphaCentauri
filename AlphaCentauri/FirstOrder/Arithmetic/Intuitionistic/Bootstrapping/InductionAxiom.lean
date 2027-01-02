module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.FefermanEquivalence
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.FvSubst
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Proof.Closure

/-!
# The induction axioms of coded formulas

Inside a model of `𝗜𝚺₁`, the induction axioms of `𝗛𝗔` for coded formulas, standard or not.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m p : V}

private noncomputable def zeroCode : V := ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝

private noncomputable def succCode : V := ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝

private lemma isSemiterm_zeroCode (n : V) : IsSemiterm ℒₒᵣ n (zeroCode : V) := by
  have h : IsTerm ℒₒᵣ (zeroCode : V) := Semiterm.quote_isSemiterm₀ _
  exact ⟨h.isUTerm, h.bv.trans zero_le⟩

private lemma isSemiterm_succCode (n : V) : IsSemiterm ℒₒᵣ (n + 1) (succCode : V) := by
  have h : IsSemiterm ℒₒᵣ 1 (succCode : V) := Semiterm.quote_isSemiterm₁ _
  exact ⟨h.isUTerm, h.bv.trans (by simp)⟩

private lemma termShift_quote {k : ℕ} {t : ArithmeticSemiterm ℕ k} (h : Rew.shift t = t) :
    termShift ℒₒᵣ (⌜t⌝ : V) = ⌜t⌝ := by
  have h' := congrArg Semiterm.val (Semiterm.typed_quote_shift (V := V) t)
  rw [h] at h'
  exact h'.symm

private lemma termShift_zeroCode : termShift ℒₒᵣ (zeroCode : V) = zeroCode :=
  termShift_quote (by simp)

private lemma termShift_succCode : termShift ℒₒᵣ (succCode : V) = succCode :=
  termShift_quote (by simp)

private lemma exists_substᵢ_fvarVec_eq_qqSuccIndᵢ (hp : IsSemiformulaᵢ ℒₒᵣ (m + 1) p)
    (hsh : shiftᵢ ℒₒᵣ p = p) :
    ∃ r, IsSemiformulaᵢ ℒₒᵣ m r ∧ shiftᵢ ℒₒᵣ r = r ∧
      substᵢ ℒₒᵣ (fvarVec m) r = qqSuccIndᵢ (substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) p) := by
  have hf := isSemitermVec_fvarVec (L := ℒₒᵣ) m 0
  have hfq : IsSemitermVec ℒₒᵣ (m + 1) 1 (qVec ℒₒᵣ (fvarVec m)) := by simpa using hf.qVec
  have hz := isSemiterm_zeroCode m
  have ht := isSemiterm_succCode m
  have hb₀ : IsSemitermVec ℒₒᵣ m m (bvarVec 0 m) := .bvarVec (by simp)
  have hb₁ : IsSemitermVec ℒₒᵣ m (m + 1) (bvarVec 1 m) := .bvarVec (by rw [add_comm])
  set p₀ := substᵢ ℒₒᵣ (zeroCode ∷ bvarVec 0 m) p with hp₀'
  set p₁ := substᵢ ℒₒᵣ (succCode ∷ bvarVec 1 m) p with hp₁'
  have hp₀ : IsSemiformulaᵢ ℒₒᵣ m p₀ := hp.subst (hb₀.adjoin hz)
  have hp₁ : IsSemiformulaᵢ ℒₒᵣ (m + 1) p₁ := hp.subst (hb₁.adjoin ht)
  have e₀ : substᵢ ℒₒᵣ (fvarVec m) p₀ =
      substs1ᵢ ℒₒᵣ zeroCode (substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) p) := by
    rw [hp₀', substs1ᵢ_substᵢ_qVec hp hf (isSemiterm_zeroCode 0),
      substᵢ_substᵢ hp hf (hb₀.adjoin hz), termSubstVec_cons hz.isUTerm hb₀.isUTerm,
      termSubst_eq_self (isSemiterm_zeroCode 0) (by simp), termSubstVec_bvarVec_zero hf]
  have e₁ : substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) p₁ =
      substs1ᵢ ℒₒᵣ succCode (substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) p) := by
    have h₀ : IsSemiterm ℒₒᵣ 1 (succCode : V) := by simpa using isSemiterm_succCode (0 : V)
    have h₁ : termSubstVec ℒₒᵣ m (qVec ℒₒᵣ (fvarVec m)) (bvarVec 1 m) = fvarVec m := by
      apply nth_ext' m (by simp [hb₁.isUTerm]) (by simp)
      intro i hi
      rw [nth_termSubstVec hb₁.isUTerm hi, nth_bvarVec _ _ _ hi, termSubst_bvar, add_comm,
        nth_qVec_succ hf.isUTerm hi, nth_fvarVec _ i hi, termBShift_fvar]
    rw [hp₁', substs1ᵢ_substᵢ_qVec hp hf h₀, substᵢ_substᵢ hp hfq (hb₁.adjoin ht),
      termSubstVec_cons ht.isUTerm hb₁.isUTerm, termSubst_eq_self h₀ (by simp [qVec]), h₁]
  have hs₀ : shiftᵢ ℒₒᵣ p₀ = p₀ := by
    rw [hp₀', shiftᵢ_substᵢ hp (hb₀.adjoin hz), termShiftVec_cons hz.isUTerm hb₀.isUTerm,
      termShiftVec_bvarVec, termShift_zeroCode, hsh]
  have hs₁ : shiftᵢ ℒₒᵣ p₁ = p₁ := by
    rw [hp₁', shiftᵢ_substᵢ hp (hb₁.adjoin ht), termShiftVec_cons ht.isUTerm hb₁.isUTerm,
      termShiftVec_bvarVec, termShift_succCode, hsh]
  have hu := hp.isUFormulaᵢ
  have hu₀ := hp₀.isUFormulaᵢ
  have hu₁ := hp₁.isUFormulaᵢ
  use (p₀ ^⋏ ^∀ (p ^🡒 p₁)) ^🡒 ^∀ p, by simp [hp, hp₀, hp₁],
    by simp [hu, hu₀, hu₁, hsh, hs₀, hs₁]
  simp [hu, hu₀, hu₁, e₀, e₁, qqSuccIndᵢ, zeroCode, succCode]

/-- The induction axiom of an instance of `p` at free variables is provable in `𝗛𝗔`, for a formula
`p` with no free variables. -/
theorem fefermanProvableᵢ_qqSuccIndᵢ (hp : IsSemiformulaᵢ ℒₒᵣ (m + 1) p)
    (hsh : shiftᵢ ℒₒᵣ p = p) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val
      (qqSuccIndᵢ (substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) p)) := by
  obtain ⟨r, hr, hsr, er⟩ := exists_substᵢ_fvarVec_eq_qqSuccIndᵢ hp hsh
  have hf := isSemitermVec_fvarVec (L := ℒₒᵣ) m 0
  have hfq : IsSemitermVec ℒₒᵣ (m + 1) 1 (qVec ℒₒᵣ (fvarVec m)) := by simpa using hf.qVec
  -- The number of quantifiers in the code of an induction axiom is `bvᵢ ℒₒᵣ r + 1`.
  have hk : IsSemiformulaᵢ ℒₒᵣ (bvᵢ ℒₒᵣ r + 1) r := ⟨hr.isUFormulaᵢ, le_self_add⟩
  have hfk := isSemitermVec_fvarVec (L := ℒₒᵣ) (bvᵢ ℒₒᵣ r + 1) 0
  have er' : substᵢ ℒₒᵣ (fvarVec (bvᵢ ℒₒᵣ r + 1)) r = substᵢ ℒₒᵣ (fvarVec m) r := by
    apply substᵢ_congr hr.isUFormulaᵢ.isSemiformulaᵢ hfk hf le_self_add hr.bv_le
    intro i hi
    rw [nth_fvarVec _ _ (hi.trans_le le_self_add), nth_fvarVec _ _ (hi.trans_le hr.bv_le)]
  have hc : IsFormulaᵢ ℒₒᵣ (qqAlls r (bvᵢ ℒₒᵣ r + 1)) := .qqAlls (by simpa using hk)
  have hc' : IsSentenceᵢ ℒₒᵣ (qqAlls r (bvᵢ ℒₒᵣ r + 1)) := by
    use hc
    rw [freeVariablesᵢ_qqAlls hr.isUFormulaᵢ]
    exact (shiftᵢ_eq_self_iff hr.isUFormulaᵢ).mp hsr
  obtain ⟨a, ha, d⟩ : FefermanProvableᵢ HeytingArithmetic.isAxiom.val
      (qqAlls r (bvᵢ ℒₒᵣ r + 1)) := by
    apply FefermanProvableᵢ.of_axiom hc'
    have h : HeytingArithmetic.IsAxiom (qqAlls r (bvᵢ ℒₒᵣ r + 1)) :=
      .inr ⟨r, _, rfl, hr.isUFormulaᵢ, hp.subst hfq, er'.trans er⟩
    simpa using h
  use a, ha
  rw [← er, ← er']
  exact substᵢ_of_qqAlls (by definability) (fun _ _ _ ht d ↦ d.specialize ht) hk hfk d

/-- Equivalent formulas have equivalent induction axioms. -/
@[grind .]
lemma FefermanEquivᵢ.qqSuccIndᵢ {τ : ArithmeticSemisentence 1} {q : V}
    (h : FefermanEquivᵢ τ 1 p q) : FefermanEquivᵢ τ 0 (qqSuccIndᵢ p) (qqSuccIndᵢ q) := by
  have h₀ := h.subst (w := ?[zeroCode]) (by simpa using isSemiterm_zeroCode (0 : V))
  have h₁ := h.subst (w := ?[succCode]) (by simpa using isSemiterm_succCode (0 : V))
  have h₂ : FefermanEquivᵢ τ 0 (^∀ (p ^🡒 substᵢ ℒₒᵣ ?[succCode] p))
      (^∀ (q ^🡒 substᵢ ℒₒᵣ ?[succCode] q)) := .all (by simpa using h.imp h₁)
  exact (h₀.and h₂).imp (.all (by simpa using h))

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {c : V}

/-- The shape of a sentence that is an induction axiom of `L`. -/
lemma IsInductionAxiomInᵢ.exists_eq_qqAlls {L : Language} [L.ORing] [L.Encodable]
    [L.LORDefinable]
    (h : IsInductionAxiomInᵢ L c) (hc : IsSentenceᵢ L c) :
    ∃ n r p, c = qqAlls r n ∧ IsSemiformulaᵢ L n r ∧ shiftᵢ L r = r ∧
      IsSemiformulaᵢ L (n + 1) p ∧ shiftᵢ L p = p ∧
      substᵢ L (fvarVec n) r = qqSuccIndInᵢ L (substᵢ L (qVec L (fvarVec n)) p) := by
  obtain ⟨r, q, rfl, hr, -, e⟩ := h
  have hr' : IsSemiformulaᵢ L (bvᵢ L r + 1) r := ⟨hr, le_self_add⟩
  have hsr : shiftᵢ L r = r := by
    apply (shiftᵢ_eq_self_iff hr).mpr
    rw [← freeVariablesᵢ_qqAlls hr, hc.freeVariablesᵢ_eq]
  obtain ⟨r₁, r₂, rfl, -, e'⟩ := exists_eq_imp_of_substᵢ_eq hr e
  obtain ⟨hr₁, hr₂⟩ := IsSemiformulaᵢ.imp.mp hr'
  obtain ⟨p, rfl, rfl⟩ := exists_eq_all_of_substᵢ_eq hr₂.isUFormulaᵢ e'
  have hp := IsSemiformulaᵢ.all.mp hr₂
  have hsp : shiftᵢ L p = p := by
    have h := hsr
    rw [shiftᵢ_imp hr₁.isUFormulaᵢ hr₂.isUFormulaᵢ, shiftᵢ_all hp.isUFormulaᵢ, qqImp_inj,
      qqAll_inj] at h
    exact h.2
  exact ⟨_, _, p, rfl, hr', hsr, hp, hsp, e⟩

/-- The shape of a sentence that is an induction axiom. -/
lemma IsInductionAxiomᵢ.exists_eq_qqAlls (h : IsInductionAxiomᵢ c) (hc : IsSentenceᵢ ℒₒᵣ c) :
    ∃ m r p, c = qqAlls r m ∧ IsSemiformulaᵢ ℒₒᵣ m r ∧ shiftᵢ ℒₒᵣ r = r ∧
      IsSemiformulaᵢ ℒₒᵣ (m + 1) p ∧ shiftᵢ ℒₒᵣ p = p ∧
      substᵢ ℒₒᵣ (fvarVec m) r = qqSuccIndᵢ (substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) p) :=
  IsInductionAxiomInᵢ.exists_eq_qqAlls (L := ℒₒᵣ) h hc

end FFL.FirstOrder.Arithmetic
