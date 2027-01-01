module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvabilityAt

@[expose] public section
/-!
# The slash translation of arithmetical formulas

The translation that writes the Kleene–Aczel slash as a formula of arithmetic, and its basic
properties.

- [Vis02]
-/

namespace FFL.FirstOrder.Theoryᵢ

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Arithmetic FFL.Entailment HeytingArithmetic Kripke.Structure

/-- The slash translation of a formula: the Kleene–Aczel slash with the provability predicate
`T.standardProvabilityAt` in place of provability in `T`.

- [Vis02] -/
noncomputable def slashTranslation (T : ArithmeticTheoryᵢ) [T.Presentation 𝚺 1] :
    {n : ℕ} → Semisentenceᵢ ℒₒᵣ n → Semisentenceᵢ ℒₒᵣ n
  | _, .falsum => ⊥
  | _, .rel r v => .rel r v
  | _, .and φ ψ => slashTranslation T φ ⋏ slashTranslation T ψ
  | _, .or φ ψ => slashTranslation T φ ⋎ slashTranslation T ψ
  | _, .imp φ ψ =>
    (slashTranslation T φ 🡒 slashTranslation T ψ) ⋏ (φ 🡒 ψ) ⋏ T.standardProvabilityAt (φ 🡒 ψ)
  | _, .all φ => (∀¹ slashTranslation T φ) ⋏ T.standardProvabilityAt (∀¹ φ)
  | _, .exs φ => ∃¹ slashTranslation T φ

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] {n m : ℕ} {φ ψ : Semisentenceᵢ ℒₒᵣ n}

@[simp, grind =]
lemma slashTranslation_falsum : T.slashTranslation (⊥ : Semisentenceᵢ ℒₒᵣ n) = ⊥ := rfl

@[simp, grind =]
lemma slashTranslation_rel {k : ℕ} (r : (ℒₒᵣ).Rel k) (v : Fin k → ClosedSemiterm ℒₒᵣ n) :
    T.slashTranslation (.rel r v) = .rel r v := rfl

@[simp, grind =]
lemma slashTranslation_and :
    T.slashTranslation (φ ⋏ ψ) = T.slashTranslation φ ⋏ T.slashTranslation ψ := rfl

@[simp, grind =]
lemma slashTranslation_or :
    T.slashTranslation (φ ⋎ ψ) = T.slashTranslation φ ⋎ T.slashTranslation ψ := rfl

@[simp, grind =]
lemma slashTranslation_imp :
    T.slashTranslation (φ 🡒 ψ) = (T.slashTranslation φ 🡒 T.slashTranslation ψ) ⋏ (φ 🡒 ψ) ⋏
      T.standardProvabilityAt (φ 🡒 ψ) := rfl

@[simp, grind =]
lemma slashTranslation_all (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    T.slashTranslation (∀¹ φ) =
      (∀¹ T.slashTranslation φ) ⋏ T.standardProvabilityAt (∀¹ φ) := rfl

@[simp, grind =]
lemma slashTranslation_exs (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    T.slashTranslation (∃¹ φ) = ∃¹ T.slashTranslation φ := rfl

variable [𝗛𝗔 ⪯ T]

/-- The slash translation of a formula implies the formula and its provability. -/
@[simp, grind .]
theorem provable_slashTranslation_imp (φ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (T.slashTranslation φ 🡒 φ ⋏ T.standardProvabilityAt φ) := by
  induction φ using Semiformulaᵢ.rec' with
  | hRel r v =>
    have h := T.provable_imp_standardProvabilityAt_of_open (φ := .rel r v) (by simp)
    rw [provable_allClosure_imp_iff_kripke] at h ⊢
    exact fun K hK x bv hbv h' ↦ ⟨h', h K hK x bv hbv h'⟩
  | hFalsum => exact provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ h ↦ h.elim
  | hAnd φ ψ ihφ ihψ =>
    have h := T.provable_standardProvabilityAt_and_iff φ ψ
    rw [provable_allClosure_iff_iff_kripke] at h
    rw [provable_allClosure_imp_iff_kripke] at ihφ ihψ ⊢
    grind
  | hOr φ ψ ihφ ihψ =>
    have h := T.provable_standardProvabilityAt_or φ ψ
    rw [provable_allClosure_imp_iff_kripke] at h ihφ ihψ ⊢
    grind
  | hImp φ ψ _ _ => exact provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ h ↦ h.2
  | hAll φ ih =>
    rw [provable_allClosure_imp_iff_kripke] at ih ⊢
    intro K hK x bv hbv h
    constructor
    · intro y hy a ha
      exact (ih K hK y (a :> bv)
        (Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i)) (h.1 y hy a ha)).1
    · exact h.2
  | hExs φ ih =>
    have h₁ := T.provable_standardProvabilityAt_exs φ
    rw [provable_allClosure_imp_iff_kripke] at h₁ ih ⊢
    intro K hK x bv hbv ⟨a, ha, h⟩
    have h := ih K hK x (a :> bv) (Fin.cases ha hbv) h
    exact ⟨⟨a, ha, h.1⟩, h₁ K hK x bv hbv ⟨a, ha, h.2⟩⟩

@[simp, grind .]
lemma provable_slashTranslation_imp_zero (σ : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ T.slashTranslation σ 🡒 σ ⋏ T.standardProvability σ :=
  C_trans (T.provable_slashTranslation_imp (n := 0) σ) <|
    CKK_of_C' <| K_left <| T.provable_standardProvabilityAt_zero σ

/-- An open formula implies its slash translation. -/
@[grind .]
theorem provable_imp_slashTranslation_of_open (hφ : φ.Open) :
    𝗛𝗔 ⊢ ∀¹* (φ 🡒 T.slashTranslation φ) := by
  induction φ using Semiformulaᵢ.rec' with
  | hRel | hFalsum => exact provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ ↦ id
  | hAnd φ ψ ihφ ihψ | hOr φ ψ ihφ ihψ =>
    replace ihφ := ihφ hφ.1
    replace ihψ := ihψ hφ.2
    rw [provable_allClosure_imp_iff_kripke] at ihφ ihψ ⊢
    grind
  | hImp φ ψ _ ihψ =>
    replace ihψ := ihψ hφ.2
    have h₁ := T.provable_slashTranslation_imp φ
    have h₂ := T.provable_imp_standardProvabilityAt_of_open hφ
    rw [provable_allClosure_imp_iff_kripke] at ihψ h₁ h₂ ⊢
    intro K hK x bv hbv h
    and_intros
    · intro y hy h'
      have hbv' i := K.domain_monotone hy (hbv i)
      exact ihψ K hK y bv hbv' <| h y hy (h₁ K hK y bv hbv' h').1
    · exact h
    · exact h₂ K hK x bv hbv h
  | hAll | hExs => simp at hφ

/-- The intuitionistic reading of a `𝚺ᴬ₁` formula implies its slash translation. The class is that
of `Hierarchy`, which contains the formulas with bounded quantifiers. -/
@[grind .]
theorem provable_imp_slashTranslation {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : 𝗛𝗔 ⊢ ∀¹* (φⁱ 🡒 T.slashTranslation φⁱ) := by
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum | falsum | rel | nrel =>
    exact T.provable_imp_slashTranslation_of_open (by simp)
  | operator R hR n t =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    exact T.provable_imp_slashTranslation_of_open (by simp)
  | and n φ ψ _ _ ihφ ihψ | or n φ ψ _ _ ihφ ihψ =>
    simp only [Semiformula.toIntuitionistic_and, Semiformula.toIntuitionistic_or]
    rw [provable_allClosure_imp_iff_kripke] at ihφ ihψ ⊢
    grind
  | ball R hR n t φ hφ ih =>
    have h₁ := T.provable_imp_standardProvabilityAt (hφ.ball hR (Rew.positive_iff.mpr ⟨t, rfl⟩))
    obtain rfl := Set.mem_singleton_iff.mp hR
    have h₂ := T.provable_imp_slashTranslation_of_open
      (φ := (∼(Semiformula.Operator.LT.lt.operator ![#0, Rew.bShift t] :
        ArithmeticSemisentence (n + 1)))ⁱ) (by simp)
    rw [Semiformula.ball_eq, Semiformula.toIntuitionistic_all, Semiformula.imp_eq,
      Semiformula.toIntuitionistic_or] at h₁ ⊢
    rw [T.slashTranslation_all, T.slashTranslation_or]
    rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ ih ⊢
    intro K hK x bv hbv h
    constructor
    · intro y hy a ha
      have hbv' : ∀ i, (a :> bv) i ∈ K.Domain y :=
        Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i)
      exact (h y hy a ha).imp (h₂ K hK y _ hbv') (ih K hK y _ hbv')
    · exact h₁ K hK x bv hbv h
  | exs n φ _ ih =>
    rw [provable_allClosure_imp_iff_kripke] at ih ⊢
    intro K hK x bv hbv ⟨a, ha, h⟩
    exact ⟨a, ha, ih K hK x (a :> bv) (Fin.cases ha hbv) h⟩

/-- The slash translation commutes with substitution. -/
@[simp, grind .]
theorem provable_slashTranslation_subst (φ : Semisentenceᵢ ℒₒᵣ n)
    (s : Fin n → ClosedSemiterm ℒₒᵣ m) :
    𝗛𝗔 ⊢ ∀¹* (T.slashTranslation (φ ⇜ s) 🡘 T.slashTranslation φ ⇜ s) := by
  have hbox {n m} (φ : Semisentenceᵢ ℒₒᵣ n) (s : Fin n → ClosedSemiterm ℒₒᵣ m) :=
    provable_allClosure_iff_iff_kripke.mp <| T.provable_standardProvabilityAt_subst φ s
  apply provable_allClosure_iff_iff_kripke.mpr
  intro K hK x bv hbv
  simp only [Rewriting.subst] at hbox ⊢
  induction φ using Semiformulaᵢ.rec' generalizing m x with
  | hRel | hFalsum => simp [Semiformulaᵢ.rew_rel]
  | hAnd φ ψ ihφ ihψ | hOr φ ψ ihφ ihψ => simp [ihφ s x bv hbv, ihψ s x bv hbv]
  | hImp φ ψ ihφ ihψ =>
    have h := hbox (φ 🡒 ψ) s K hK x bv hbv
    simp only [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and,
      T.slashTranslation_imp, Forces.and, Forces.imply] at h ⊢
    rw [h]
    apply and_congr_left'
    apply forall₂_congr
    intro y hy
    have hbv' i := K.domain_monotone hy (hbv i)
    exact imp_congr (ihφ s y bv hbv') (ihψ s y bv hbv')
  | hAll φ ih =>
    have h := hbox (∀¹ φ) s K hK x bv hbv
    simp only [Rewriting.app_all, Rew.q_subst, LogicalConnective.HomClass.map_and,
      T.slashTranslation_all, Forces.and, Forces.all] at h ⊢
    rw [h]
    apply and_congr_left'
    apply forall₂_congr
    intro y hy
    apply forall₂_congr
    intro a ha
    exact ih _ y (a :> bv) <| Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i)
  | hExs φ ih =>
    simp only [Rewriting.app_exs, Rew.q_subst, T.slashTranslation_exs, Forces.ex]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    exact ih _ x (a :> bv) <| Fin.cases ha hbv

private lemma provable_and_imp_slashTranslation (hφ : φ.IsCoherentImplication) :
    𝗛𝗔 ⊢ ∀¹* (φ ⋏ T.standardProvabilityAt φ 🡒 T.slashTranslation φ) := by
  induction hφ with
  | of_isCoherent hφ =>
    obtain ⟨ψ, hψ, rfl⟩ := hφ.exists_toIntuitionistic_eq ℬ[<, ℒₒᵣ]
    have h := T.provable_imp_slashTranslation hψ
    rw [provable_allClosure_imp_iff_kripke] at h ⊢
    exact fun K hK x bv hbv h' ↦ h K hK x bv hbv h'.1
  | @and _ φ ψ _ _ ihφ ihψ =>
    have h := T.provable_standardProvabilityAt_and_iff φ ψ
    rw [provable_allClosure_iff_iff_kripke] at h
    rw [provable_allClosure_imp_iff_kripke] at ihφ ihψ ⊢
    grind
  | @imply _ φ ψ _ _ ih =>
    have h₁ := T.provable_slashTranslation_imp φ
    have h₂ := T.provable_standardProvabilityAt_imp φ ψ
    rw [provable_allClosure_imp_iff_kripke] at ih h₁ h₂ ⊢
    simp only [T.slashTranslation_imp, Forces.and, Forces.imply] at ih h₁ h₂ ⊢
    intro K hK x bv hbv ⟨h, h'⟩
    and_intros
    · intro y hy hφ
      have hbv' i := K.domain_monotone hy (hbv i)
      have hφ := h₁ K hK y bv hbv' hφ
      exact ih K hK y bv hbv' ⟨h y hy hφ.1, h₂ K hK x bv hbv h' y hy hφ.2⟩
    · exact h
    · exact h'
  | @all _ φ _ ih =>
    have h₁ := T.provable_standardProvabilityAt_all φ
    rw [provable_allClosure_imp_iff_kripke] at ih h₁ ⊢
    simp only [T.slashTranslation_all, Forces.and, Forces.all] at ih h₁ ⊢
    intro K hK x bv hbv ⟨h, h'⟩
    constructor
    · intro y hy a ha
      exact ih K hK y (a :> bv) (Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i))
        ⟨h y hy a ha, h₁ K hK x bv hbv h' y hy a ha⟩
    · exact h'

/-- `𝗛𝗔` proves the slash translations of the coherent implications it proves. -/
@[grind .]
theorem provable_slashTranslation_of_isCoherentImplication {σ : Sentenceᵢ ℒₒᵣ}
    (hσ : σ.IsCoherentImplication) (h : 𝗛𝗔 ⊢ σ) : 𝗛𝗔 ⊢ T.slashTranslation σ :=
  provable_and_imp_slashTranslation (n := 0) hσ ⨀
    K_intro h (T.provable_standardProvabilityAt (n := 0) (WeakerThan.pbl h))

/-- `𝗛𝗔` proves the slash translations of the axioms of `𝗶𝗣𝗔⁻`. -/
@[grind .]
theorem provable_slashTranslation_of_mem_iPeanoMinus {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ ∈ 𝗶𝗣𝗔⁻) :
    𝗛𝗔 ⊢ T.slashTranslation σ :=
  provable_slashTranslation_of_isCoherentImplication
    (IntuitionisticPeanoMinus.isCoherentImplication σ hσ) (by_axm (Set.mem_union_left _ hσ))

end FFL.FirstOrder.Theoryᵢ
