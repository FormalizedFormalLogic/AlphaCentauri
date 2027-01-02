module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InternalTSchema
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.FormalizedSlash.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.InductionAxiom

/-!
# Slash translations of induction axioms

Inside a model of `𝗜𝚺₁`, a slash translation on codes maps the induction axioms of `𝗛𝗔` to theorems
of `𝗛𝗔`.

- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {E : SlashConjunctᵢ V ℒₒᵣ} {τ : 𝚺ᴬ₁.Semisentence 1} {N : V} {g l m p s u : V}

private lemma equiv_nil_of_equiv_adjoin {Φ : V → V} (hΦ : 𝚺ᴬ₁-Function₁ Φ)
    (h₀ : IsFormulaᵢ ℒₒᵣ (Φ 0)) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (h : ∀ x g, IsTerm ℒₒᵣ x → IsSemitermVec ℒₒᵣ (len g) 0 g →
      FefermanEquivᵢ τ.val 0 (Φ (x ∷ g)) (Φ g)) : FefermanEquivᵢ τ.val 0 (Φ g) (Φ 0) := by
  revert hg
  induction g using adjoin_ISigma1.sigma1_succ_induction with
  | hP => definability
  | nil => exact fun _ ↦ .refl h₀
  | adjoin x g ih =>
    intro hg
    obtain ⟨hx, hg⟩ : IsTerm ℒₒᵣ x ∧ IsSemitermVec ℒₒᵣ (len g) 0 g := by simpa using hg
    exact (h x g hx hg).trans (ih hg)

private lemma lt_of_mem_termFreeVariables_nth_fvarVec (m : V) :
    ∀ i < m, ∀ x ∈ termFreeVariables ℒₒᵣ (fvarVec m).[i], x < m := by
  intro i hi x hx
  rw [nth_fvarVec _ i hi] at hx
  obtain rfl : x = i := by simpa using hx
  exact hi

private lemma isSemiterm_zero : IsTerm ℒₒᵣ (⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ : V) :=
  Semiterm.quote_isSemiterm₀ _

private lemma isSemiterm_succ : IsSemiterm ℒₒᵣ 1 (⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ : V) :=
  Semiterm.quote_isSemiterm₁ _

private lemma depthᵢ_le_depthᵢ_qqSuccIndᵢ (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) :
    depthᵢ ℒₒᵣ p ≤ depthᵢ ℒₒᵣ (qqSuccIndᵢ p) := by
  have h₀ := (hp.substs1 isSemiterm_zero).isUFormulaᵢ
  have h₁ := (hp.substs1 isSemiterm_succ).isUFormulaᵢ
  rw [qqSuccIndᵢ, depthᵢ_imp (by simp [hp.isUFormulaᵢ, h₀, h₁]) (by simp [hp.isUFormulaᵢ]),
    depthᵢ_all hp.isUFormulaᵢ]
  exact (le_self_add.trans (le_max_right _ _)).trans le_self_add

private lemma termFreeVariables_quote {k : ℕ} {t : ArithmeticSemiterm ℕ k} (h : Rew.shift t = t) :
    termFreeVariables ℒₒᵣ (⌜t⌝ : V) = ∅ := by
  have h' := congrArg Semiterm.val (Semiterm.typed_quote_shift (V := V) t)
  rw [h] at h'
  exact (termShift_eq_self_iff (Semiterm.quote_isSemiterm t).isUTerm).mp h'.symm

private lemma derivable_all_of_and {a b : V} (h : FefermanDerivableᵢ τ.val s (^∀ (a ^⋏ b))) :
    FefermanDerivableᵢ τ.val s (^∀ a) := by
  obtain ⟨ha, hb⟩ : IsSemiformulaᵢ ℒₒᵣ 1 a ∧ IsSemiformulaᵢ ℒₒᵣ 1 b := by
    simpa using h.isFormulaᵢ
  apply FefermanDerivableᵢ.allRight ha
  have h := h.shift
  rw [shiftᵢ_all (by simp [ha.isUFormulaᵢ, hb.isUFormulaᵢ]),
    shiftᵢ_and ha.isUFormulaᵢ hb.isUFormulaᵢ] at h
  have h := h.specialize (u := ^&0) (by simp)
  rw [substs1ᵢ, substᵢ_and ha.shift.isUFormulaᵢ hb.shift.isUFormulaᵢ] at h
  exact h.and_left

private lemma termFreeVariables_qVec_fvarVec :
    ∀ i < m + 1, ∀ x ∈ termFreeVariables ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)).[i],
      x < len (fvarVec m) := by
  have hv := isSemitermVec_fvarVec (L := ℒₒᵣ) m 0
  intro i hi x hx
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp [qVec] at hx
  · have hi : i < m := by simpa using hi
    simp_all [nth_qVec_succ hv.isUTerm hi, nth_fvarVec _ i hi]

namespace SlashConjunctᵢ.IsSound

/-! ### Formulas without free variables -/

section

variable (hE : E.IsSound τ N)

include hE

lemma slashᵢ_nil (hu : IsSemitermVec ℒₒᵣ (len u) 0 u) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (hp : IsSemiformulaᵢ ℒₒᵣ (len u) p) (hs : shiftᵢ ℒₒᵣ p = p) (hN : depthᵢ ℒₒᵣ p ≤ N) :
    FefermanEquivᵢ τ.val 0 (slashᵢ E u g p) (slashᵢ E u 0 p) := by
  have hf : freeVariablesᵢ ℒₒᵣ p = ∅ := (shiftᵢ_eq_self_iff hp.isUFormulaᵢ).mp hs
  apply equiv_nil_of_equiv_adjoin (Φ := fun g ↦ slashᵢ E u g p) (by definability)
    (hp.slash (by simp) hu) hg
  intro x g hx hg
  simpa [hs] using hE.slashᵢ_shiftᵢ hu hg hx hp (by simp [hf]) hN

lemma conjunct_nil (hu : IsSemitermVec ℒₒᵣ (len u) 0 u) (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (hp : IsSemiformulaᵢ ℒₒᵣ (len u) p) (hs : shiftᵢ ℒₒᵣ p = p) (hN : depthᵢ ℒₒᵣ p ≤ N) :
    FefermanEquivᵢ τ.val 0 (E u g p) (E u 0 p) := by
  have hf : freeVariablesᵢ ℒₒᵣ p = ∅ := (shiftᵢ_eq_self_iff hp.isUFormulaᵢ).mp hs
  apply equiv_nil_of_equiv_adjoin (Φ := fun g ↦ E u g p) (by definability)
    (E.isSemiformulaᵢ hu (by simp) hp) hg
  intro x g hx hg
  simpa [hs] using hE.equiv_shiftᵢ hu hg hx hp (by simp [hf]) hN

section

variable (hu : IsSemitermVec ℒₒᵣ m 0 u) (hl : ∀ i < m, ∀ x ∈ termFreeVariables ℒₒᵣ u.[i], x < l)
  (hp : IsSemiformulaᵢ ℒₒᵣ m p) (hs : shiftᵢ ℒₒᵣ p = p) (hN : depthᵢ ℒₒᵣ p ≤ N)

include hu hl hp hs hN

lemma slashᵢ_fvarVec_substᵢ :
    FefermanEquivᵢ τ.val 0 (slashᵢ E 0 (fvarVec l) (substᵢ ℒₒᵣ u p)) (slashᵢ E u 0 p) := by
  obtain rfl := hu.lh
  have hf : freeVariablesᵢ ℒₒᵣ p = ∅ := (shiftᵢ_eq_self_iff hp.isUFormulaᵢ).mp hs
  have hv : IsSemitermVec ℒₒᵣ (len (fvarVec l : V)) 0 (fvarVec l) := by
    simpa using isSemitermVec_fvarVec l 0
  have h := hE.slashᵢ_substᵢ (u := 0) (by simp) hv (by simpa using hu) (by simpa using hl) hp
    (by simp [hf]) hN
  rw [termFvSubstVec_fvarVec hu.isUTerm, termSubstVec_eq_self hu] at h
  exact h.trans <| hE.slashᵢ_nil hu hv hp hs hN

lemma conjunct_fvarVec_substᵢ :
    FefermanEquivᵢ τ.val 0 (E 0 (fvarVec l) (substᵢ ℒₒᵣ u p)) (E u 0 p) := by
  obtain rfl := hu.lh
  have hf : freeVariablesᵢ ℒₒᵣ p = ∅ := (shiftᵢ_eq_self_iff hp.isUFormulaᵢ).mp hs
  have hv : IsSemitermVec ℒₒᵣ (len (fvarVec l : V)) 0 (fvarVec l) := by
    simpa using isSemitermVec_fvarVec l 0
  have h := hE.equiv_substᵢ (u := 0) (by simp) hv (by simpa using hu) (by simpa using hl) hp
    (by simp [hf]) hN
  rw [termFvSubstVec_fvarVec hu.isUTerm, termSubstVec_eq_self hu] at h
  exact h.trans <| hE.conjunct_nil hu hv hp hs hN

end

/-! ### Universal closures -/

private lemma conjunct_of_qqAlls (hp : IsSemiformulaᵢ ℒₒᵣ m p) (hs : shiftᵢ ℒₒᵣ p = p)
    (hN : depthᵢ ℒₒᵣ (qqAlls p m) ≤ N) (h : FefermanDerivableᵢ τ.val ∅ (E 0 0 (qqAlls p m))) :
    FefermanDerivableᵢ τ.val ∅ (E (fvarVec m) 0 p) := by
  have hx : IsFormulaᵢ ℒₒᵣ (qqAlls p m) := .qqAlls (by simpa using hp)
  have hpN : depthᵢ ℒₒᵣ p ≤ N := by
    rw [depthᵢ_qqAlls hp.isUFormulaᵢ] at hN
    exact le_self_add.trans hN
  have hv := isSemitermVec_fvarVec (L := ℒₒᵣ) m 0
  apply (hE.conjunct_fvarVec_substᵢ hv (lt_of_mem_termFreeVariables_nth_fvarVec m) hp hs
    hpN).derivable_iff_zero.mp
  apply hE.of_boundedDerivableᵢ (t := insert (qqAlls p m) ∅) (by simp) (by simpa using hv)
    (substᵢ_of_qqAlls (by definability) (fun _ _ _ ht d ↦ d.specialize ht) hp hv <|
      BoundedDerivableᵢ.initial (by simp [hx]) (by simpa using hN) (by simp))
  intro q hq
  obtain rfl : q = qqAlls p m := by simpa using hq
  have hs' : shiftᵢ ℒₒᵣ (qqAlls p m) = qqAlls p m := by rw [shiftᵢ_qqAlls hp.isUFormulaᵢ, hs]
  exact (hE.conjunct_nil (by simp) (by simpa using hv) (by simpa using hx) hs'
    hN).derivable_iff_zero.mpr h

lemma slashᵢ_qqAlls (hp : IsSemiformulaᵢ ℒₒᵣ m p) (hs : shiftᵢ ℒₒᵣ p = p)
    (hN : depthᵢ ℒₒᵣ (qqAlls p m) ≤ N) (h : FefermanDerivableᵢ τ.val ∅ (E 0 0 (qqAlls p m)))
    (h' : FefermanDerivableᵢ τ.val ∅ (slashᵢ E (fvarVec m) 0 p)) :
    FefermanDerivableᵢ τ.val ∅ (slashᵢ E 0 0 (qqAlls p m)) := by
  have key : ∀ j ≤ m,
      FefermanDerivableᵢ τ.val ∅ (slashᵢ E (fvarVec (m - j)) 0 (qqAlls p j)) := by
    intro j
    induction j using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => exact fun _ ↦ by simpa using h'
    | succ j ih =>
      intro hj
      obtain ⟨k, rfl⟩ := exists_add_of_le hj
      have d := ih (le_self_add.trans hj)
      have e₁ : j + 1 + k - j = k + 1 := by rw [add_assoc, add_tsub_cancel_left, add_comm]
      have e₂ : j + 1 + k - (j + 1) = k := add_tsub_cancel_left _ _
      rw [e₁] at d
      rw [e₂]
      have hq : IsSemiformulaᵢ ℒₒᵣ (k + 1) (qqAlls p j) :=
        .qqAlls (by simpa [add_comm, add_left_comm] using hp)
      have hv := isSemitermVec_fvarVec (L := ℒₒᵣ) k 0
      have hf : freeVariablesᵢ ℒₒᵣ p = ∅ := (shiftᵢ_eq_self_iff hp.isUFormulaᵢ).mp hs
      have hE' := hE.conjunct_of_qqAlls (m := k) (p := qqAlls p (j + 1))
        (.qqAlls (by simpa [add_comm] using hp)) (by rw [shiftᵢ_qqAlls hp.isUFormulaᵢ, hs])
        (by rwa [qqAlls_qqAlls]) (by rwa [qqAlls_qqAlls])
      rw [qqAlls_succ] at hE' ⊢
      rw [slashᵢ_all hq.isUFormulaᵢ]
      apply FefermanDerivableᵢ.andRight _ hE'
      apply FefermanDerivableᵢ.allRight (by simpa using hq.slash (by simp) hv.qVec)
      have e := freeᵢ_slashᵢ_qVec (E := E) (g := 0) (by simp) hq
        (by simp [freeVariablesᵢ_qqAlls hp.isUFormulaᵢ, hf]) hv
      rw [adjoin_termShiftVec_fvarVec, len_nil, termShiftVec_nil] at e
      rwa [e, setShiftᵢ_eq_self (by simp)]
  simpa using key m le_rfl

/-! ### Induction axioms -/

private lemma slashᵢ_substs1ᵢ_bvar {t : V} (hg : IsSemitermVec ℒₒᵣ (len g) 0 g)
    (ht : IsSemiterm ℒₒᵣ 1 t) (hft : termFreeVariables ℒₒᵣ t = ∅) (hp : IsSemiformulaᵢ ℒₒᵣ 1 p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) (hN : depthᵢ ℒₒᵣ p ≤ N) :
    FefermanEquivᵢ τ.val 1 (slashᵢ E (qVec ℒₒᵣ 0) g (substs1ᵢ ℒₒᵣ t p))
      (substs1ᵢ ℒₒᵣ t (slashᵢ E (qVec ℒₒᵣ 0) g p)) := by
  have hq : IsSemitermVec ℒₒᵣ 1 1 (qVec ℒₒᵣ (0 : V)) := by
    simpa using (IsSemitermVec.nil (L := ℒₒᵣ) (0 : V)).qVec
  have hw : IsSemitermVec ℒₒᵣ 1 1 (?[t] : V) := by simpa using ht
  have hpw : IsSemiformulaᵢ ℒₒᵣ 1 (substᵢ ℒₒᵣ ?[t] p) := hp.subst hw
  have hS := isSemiformulaᵢ_slashᵢ_qVec (E := E) hg hp
  apply FefermanEquivᵢ.intro (hpw.slash hg hq) (hS.subst hw)
  intro v s hv _
  obtain ⟨a, rfl⟩ : ∃ a, v = ?[a] := eq_singleton_iff_len_eq_one.mp hv.lh
  have ha : IsTerm ℒₒᵣ a := by simpa using hv
  have e (b : V) : termSubstVec ℒₒᵣ 1 ?[b] (qVec ℒₒᵣ 0) = (?[b] : V) := by
    simpa using termSubstVec_singleton_qVec (IsSemitermVec.nil (L := ℒₒᵣ) (0 : V)) b
  have e₁ : termFvSubstVec ℒₒᵣ 1 g ?[t] = (?[t] : V) := by
    have h := termFvSubstVec_cons (L := ℒₒᵣ) (k := 0) (w := g) (v := 0) ht.isUTerm (by simp)
    rw [zero_add] at h
    rw [h, termFvSubstVec_nil, termFvSubst_eq_self' ht.isUTerm (by simp [hft])]
  have h := hE.slashᵢ_substᵢ (u := ?[a]) (w := ?[t]) (n := 1) (by simpa using ha) hg
    (by simpa using hw) (fun i hi x hx ↦ by
      obtain rfl : i = 0 := by simpa using hi
      simp [hft] at hx) hp hf hN
  have hwv := hv.termSubstVec hw
  rw [termSubstVec_cons₁ ht.isUTerm] at hwv
  rw [e₁, termSubstVec_cons₁ ht.isUTerm] at h
  rw [substᵢ_slashᵢ hg hpw hq hv, e, substᵢ_substᵢ hS hv hw,
    termSubstVec_cons₁ ht.isUTerm, substᵢ_slashᵢ hg hp hq hwv, e]
  exact h.derivable_iff_zero

lemma slashᵢ_qqSuccIndᵢ (hg : IsSemitermVec ℒₒᵣ (len g) 0 g) (hp : IsSemiformulaᵢ ℒₒᵣ 1 p)
    (hf : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < len g) (hN : depthᵢ ℒₒᵣ (qqSuccIndᵢ p) ≤ N)
    (h : FefermanDerivableᵢ τ.val ∅ (E 0 g (qqSuccIndᵢ p)))
    (h' : FefermanDerivableᵢ τ.val ∅ (qqSuccIndᵢ (slashᵢ E (qVec ℒₒᵣ 0) g p))) :
    FefermanDerivableᵢ τ.val ∅ (slashᵢ E 0 g (qqSuccIndᵢ p)) := by
  have hz := isSemiterm_zero (V := V)
  have hs := isSemiterm_succ (V := V)
  have hz' : termFreeVariables ℒₒᵣ (⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ : V) = ∅ :=
    termFreeVariables_quote (by simp)
  have hs' : termFreeVariables ℒₒᵣ (⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ : V) = ∅ :=
    termFreeVariables_quote (by simp)
  have hpN := (depthᵢ_le_depthᵢ_qqSuccIndᵢ hp).trans hN
  unfold qqSuccIndᵢ at hN h h' ⊢
  set z : V := ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝
  set t : V := ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝
  have hp₀ : IsFormulaᵢ ℒₒᵣ (substs1ᵢ ℒₒᵣ z p) := hp.substs1 hz
  have hp₁ : IsSemiformulaᵢ ℒₒᵣ 1 (substs1ᵢ ℒₒᵣ t p) := hp.substs1 hs
  have hpp₁ : IsSemiformulaᵢ ℒₒᵣ 1 (p ^🡒 substs1ᵢ ℒₒᵣ t p) := by simp [hp, hp₁]
  set a := substs1ᵢ ℒₒᵣ z p ^⋏ ^∀ (p ^🡒 substs1ᵢ ℒₒᵣ t p) with ha
  have haf : IsFormulaᵢ ℒₒᵣ a := by simp [a, hp, hp₀, hp₁]
  have hpf : IsFormulaᵢ ℒₒᵣ (^∀ p) := by simp [hp]
  have haN : depthᵢ ℒₒᵣ a ≤ N := by
    apply le_trans _ hN
    simp [haf.isUFormulaᵢ, hpf.isUFormulaᵢ, le_add_right]
  have hfa : ∀ x ∈ freeVariablesᵢ ℒₒᵣ a, x < len g := by
    have h₁ {n t : V} (ht : IsSemiterm ℒₒᵣ n t) (hft : termFreeVariables ℒₒᵣ t = ∅) :
        ∀ x ∈ freeVariablesᵢ ℒₒᵣ (substs1ᵢ ℒₒᵣ t p), x < len g := by
      intro x hx
      rcases mem_freeVariablesᵢ_substᵢ hp (by simpa using ht) x hx with hx | ⟨i, hi, hx⟩
      · exact hf x hx
      · obtain rfl : i = 0 := by simpa using hi
        simp [hft] at hx
    have h₀ := h₁ hz hz'
    have h₁ := h₁ hs hs'
    intro x hx
    simp only [a, freeVariablesᵢ_and, freeVariablesᵢ_all, freeVariablesᵢ_imp, hp₀.isUFormulaᵢ,
      hp.isUFormulaᵢ, hp₁.isUFormulaᵢ, hpp₁.isUFormulaᵢ, IsUFormulaᵢ.all, mem_cup_iff] at hx
    grind
  rw [slashᵢ_imp haf.isUFormulaᵢ hpf.isUFormulaᵢ]
  apply FefermanDerivableᵢ.andRight _ h
  apply FefermanDerivableᵢ.impRight
  have hs₀ : IsFormulaSetᵢ ℒₒᵣ (insert (slashᵢ E 0 g a) (∅ : V)) := by
    simp [haf.slash hg (.nil (L := ℒₒᵣ) 0)]
  have d : FefermanDerivableᵢ τ.val (insert (slashᵢ E 0 g a) ∅) (slashᵢ E 0 g a) :=
    .initial hs₀ (by simp)
  have d₀ : FefermanDerivableᵢ τ.val (insert (slashᵢ E 0 g a) ∅) (E 0 g (^∀ p)) := by
    have ht : IsFormulaSetᵢ ℒₒᵣ (insert (a ^🡒 ^∀ p) (insert a (∅ : V))) := by simp [haf, hpf]
    have htN : ∀ x ∈ insert (a ^🡒 ^∀ p) (insert a (∅ : V)), depthᵢ ℒₒᵣ x ≤ N := by
      simp [hN, haN]
    apply hE.of_boundedDerivableᵢ hs₀ hg (t := insert (a ^🡒 ^∀ p) (insert a ∅))
      (.mp (p := a) (.initial ht htN (by simp)) (.initial ht htN (by simp)))
    intro x hx
    obtain rfl | rfl : x = a ^🡒 ^∀ p ∨ x = a := by simpa using hx
    · exact h.weakening hs₀ (by simp)
    · exact hE.of_slashᵢ hg haf hfa haN d
  rw [slashᵢ_all hp.isUFormulaᵢ]
  apply FefermanDerivableᵢ.andRight _ d₀
  apply (h'.weakening hs₀ (by simp)).mp
  have hq := isSemiformulaᵢ_slashᵢ_qVec (E := E) hg hp
  have hall : IsUFormulaᵢ ℒₒᵣ (^∀ (p ^🡒 substs1ᵢ ℒₒᵣ t p)) := by simp [hpp₁.isUFormulaᵢ]
  have e : slashᵢ E 0 g a = slashᵢ E 0 g (substs1ᵢ ℒₒᵣ z p) ^⋏
      (^∀ ((slashᵢ E (qVec ℒₒᵣ 0) g p ^🡒 slashᵢ E (qVec ℒₒᵣ 0) g (substs1ᵢ ℒₒᵣ t p)) ^⋏
        E (qVec ℒₒᵣ 0) g (p ^🡒 substs1ᵢ ℒₒᵣ t p))) ^⋏ E 0 g (^∀ (p ^🡒 substs1ᵢ ℒₒᵣ t p)) := by
    rw [ha, slashᵢ_and hp₀.isUFormulaᵢ hall, slashᵢ_all hpp₁.isUFormulaᵢ,
      slashᵢ_imp hp.isUFormulaᵢ hp₁.isUFormulaᵢ]
  have d' := d
  rw (occs := .pos [2]) [e] at d'
  apply FefermanDerivableᵢ.andRight
  · have h := hE.slashᵢ_substs1ᵢ hg hz (by simp [hz']) hp hf hpN
    rw [termFvSubst_eq_self' hz.isUTerm (by simp [hz'])] at h
    exact h.derivable_iff_zero.mp d'.and_left
  · have h := (FefermanEquivᵢ.refl hq).imp (hE.slashᵢ_substs1ᵢ_bvar hg hs hs' hp hf hpN)
    exact (FefermanEquivᵢ.all (by simpa using h)).derivable_iff_zero.mp <|
      derivable_all_of_and d'.and_right.and_left

end

private lemma qqSuccIndᵢ_slashᵢ (hE : E.IsSound HeytingArithmetic.isAxiom N)
    (hp : IsSemiformulaᵢ ℒₒᵣ (m + 1) p) (hs : shiftᵢ ℒₒᵣ p = p) (hN : depthᵢ ℒₒᵣ p ≤ N) :
    FefermanDerivableᵢ HeytingArithmetic.isAxiom.val ∅ (qqSuccIndᵢ
      (slashᵢ E (qVec ℒₒᵣ 0) (fvarVec m) (substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) p))) := by
  have hv := isSemitermVec_fvarVec (L := ℒₒᵣ) m 0
  have hg : IsSemitermVec ℒₒᵣ (len (fvarVec m : V)) 0 (fvarVec m) := by simpa using hv
  have hqv : IsSemitermVec ℒₒᵣ (m + 1) 1 (qVec ℒₒᵣ (fvarVec m)) := by simpa using hv.qVec
  have hpf : freeVariablesᵢ ℒₒᵣ p = ∅ := (shiftᵢ_eq_self_iff hp.isUFormulaᵢ).mp hs
  have hq : IsSemiformulaᵢ ℒₒᵣ 1 (substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) p) := hp.subst hqv
  -- The translation of `p` is also a formula without free variables.
  have hbv : IsSemitermVec ℒₒᵣ (m + 1) (m + 1) (bvarVec 0 (m + 1) : V) := .bvarVec (by simp)
  have hsb : shiftᵢ ℒₒᵣ (slashᵢ E (bvarVec 0 (m + 1)) 0 p) = slashᵢ E (bvarVec 0 (m + 1)) 0 p := by
    have h := shiftᵢ_slashᵢ (E := E) (g := 0) (by simp) hp (by simp [hpf]) hbv
    rwa [termShiftVec_bvarVec, len_nil, termShiftVec_nil] at h
  have d := fefermanProvableᵢ_qqSuccIndᵢ (hp.slash (E := E) (by simp) hbv) hsb
  rw [substᵢ_slashᵢ (by simp) hp hbv hqv, termSubstVec_bvarVec_zero hqv,
    ← fefermanDerivableᵢ_empty_iff] at d
  apply (FefermanEquivᵢ.qqSuccIndᵢ _).derivable_iff_zero.mp d
  apply FefermanEquivᵢ.intro (hp.slash (by simp) hqv) (isSemiformulaᵢ_slashᵢ_qVec hg hq)
  intro v s hv₁ _
  obtain ⟨t, rfl⟩ : ∃ t, v = ?[t] := eq_singleton_iff_len_eq_one.mp hv₁.lh
  have ht : IsTerm ℒₒᵣ t := by simpa using hv₁
  have hq₀ : IsSemitermVec ℒₒᵣ 1 1 (qVec ℒₒᵣ (0 : V)) := by
    simpa using (IsSemitermVec.nil (L := ℒₒᵣ) (0 : V)).qVec
  have e₀ : termSubstVec ℒₒᵣ 1 ?[t] (qVec ℒₒᵣ 0) = (?[t] : V) := by
    simpa using termSubstVec_singleton_qVec (IsSemitermVec.nil (L := ℒₒᵣ) (0 : V)) t
  have htv : IsSemitermVec ℒₒᵣ (len (t ∷ fvarVec m)) 0 (t ∷ fvarVec m) := by simp [ht, hv]
  have h₁ := hE.slashᵢ_substᵢ (u := ?[t]) (by simpa using ht) hg (by simpa using hqv)
    termFreeVariables_qVec_fvarVec hp (by simp [hpf]) hN
  rw [termFvSubstVec_fvarVec hqv.isUTerm, termSubstVec_singleton_qVec hv] at h₁
  have h₂ := hE.slashᵢ_nil htv hg (by simpa using hp) hs hN
  rw [substᵢ_slashᵢ (by simp) hp hqv hv₁, substᵢ_slashᵢ hg hq hq₀ hv₁, e₀,
    termSubstVec_singleton_qVec hv]
  exact (h₁.trans h₂).symm.derivable_iff_zero

/-- The translation of an induction axiom is provable in `𝗛𝗔` if its conjunct is. -/
theorem slash_of_isInductionAxiomᵢ (hE : E.IsSound HeytingArithmetic.isAxiom N)
    (hp : IsSentenceᵢ ℒₒᵣ p) (h : IsInductionAxiomᵢ p) (hN : depthᵢ ℒₒᵣ p ≤ N)
    (hc : FefermanDerivableᵢ HeytingArithmetic.isAxiom.val ∅ (E 0 0 p)) :
    FefermanDerivableᵢ HeytingArithmetic.isAxiom.val ∅ (slashᵢ E 0 0 p) := by
  obtain ⟨m, r, p, rfl, hr, hsr, hp, hsp, e⟩ := h.exists_eq_qqAlls hp
  have hv := isSemitermVec_fvarVec (L := ℒₒᵣ) m 0
  have hg : IsSemitermVec ℒₒᵣ (len (fvarVec m : V)) 0 (fvarVec m) := by simpa using hv
  have hqv : IsSemitermVec ℒₒᵣ (m + 1) 1 (qVec ℒₒᵣ (fvarVec m)) := by simpa using hv.qVec
  have hl := lt_of_mem_termFreeVariables_nth_fvarVec m
  have hrN : depthᵢ ℒₒᵣ r ≤ N := by
    rw [depthᵢ_qqAlls hr.isUFormulaᵢ] at hN
    exact le_self_add.trans hN
  have hpf : freeVariablesᵢ ℒₒᵣ p = ∅ := (shiftᵢ_eq_self_iff hp.isUFormulaᵢ).mp hsp
  have hq : IsSemiformulaᵢ ℒₒᵣ 1 (substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) p) := hp.subst hqv
  have hpN : depthᵢ ℒₒᵣ p ≤ N := by
    have h := depthᵢ_le_depthᵢ_qqSuccIndᵢ hq
    rw [depthᵢ_substᵢ hp hqv, ← e, depthᵢ_substᵢ hr hv] at h
    exact h.trans hrN
  apply hE.slashᵢ_qqAlls hr hsr hN hc
  apply (hE.slashᵢ_fvarVec_substᵢ hv hl hr hsr hrN).derivable_iff_zero.mp
  have hc := (hE.conjunct_fvarVec_substᵢ hv hl hr hsr hrN).derivable_iff_zero.mpr <|
    hE.conjunct_of_qqAlls hr hsr hN hc
  rw [e] at hc ⊢
  have hfq : ∀ x ∈ freeVariablesᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) p),
      x < len (fvarVec m) := by
    intro x hx
    rcases mem_freeVariablesᵢ_substᵢ hp hqv x hx with hx | ⟨i, hi, hx⟩
    · simp [hpf] at hx
    · exact termFreeVariables_qVec_fvarVec i hi x hx
  exact hE.slashᵢ_qqSuccIndᵢ hg hq hfq (by rwa [← e, depthᵢ_substᵢ hr hv]) hc <|
    qqSuccIndᵢ_slashᵢ hE hp hsp hpN

end SlashConjunctᵢ.IsSound

end FFL.FirstOrder.Arithmetic.Bootstrapping
