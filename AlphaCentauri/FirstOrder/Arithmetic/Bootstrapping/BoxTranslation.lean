module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvabilityAt

@[expose] public section
/-!
# The box translation of arithmetical formulas

The translation of arithmetical formulas under which every translated formula implies its own
provability, and its basic properties.

- [Vis82]
- [VZ19]
-/

namespace FFL.FirstOrder.Theoryᵢ

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Arithmetic FFL.Entailment HeytingArithmetic Kripke.Structure

/-- The box translation of a formula: implications and universal formulas are joined with their
provability in `T`, after their subformulas are translated.

- [Vis82]
- [VZ19] -/
noncomputable def boxTranslation (T : ArithmeticTheoryᵢ) [T.Presentation 𝚺 1] :
    {n : ℕ} → Semisentenceᵢ ℒₒᵣ n → Semisentenceᵢ ℒₒᵣ n
  | _, .falsum => ⊥
  | _, .rel r v => .rel r v
  | _, .and φ ψ => boxTranslation T φ ⋏ boxTranslation T ψ
  | _, .or φ ψ => boxTranslation T φ ⋎ boxTranslation T ψ
  | _, .imp φ ψ => (boxTranslation T φ 🡒 boxTranslation T ψ) ⋏
      T.standardProvabilityAt (boxTranslation T φ 🡒 boxTranslation T ψ)
  | _, .all φ => (∀¹ boxTranslation T φ) ⋏ T.standardProvabilityAt (∀¹ boxTranslation T φ)
  | _, .exs φ => ∃¹ boxTranslation T φ

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] {n m : ℕ} {φ ψ : Semisentenceᵢ ℒₒᵣ n}

@[simp, grind =]
lemma boxTranslation_falsum : T.boxTranslation (⊥ : Semisentenceᵢ ℒₒᵣ n) = ⊥ := rfl

@[simp, grind =]
lemma boxTranslation_rel {k : ℕ} (r : (ℒₒᵣ).Rel k) (v : Fin k → ClosedSemiterm ℒₒᵣ n) :
    T.boxTranslation (.rel r v) = .rel r v := rfl

@[simp, grind =]
lemma boxTranslation_and :
    T.boxTranslation (φ ⋏ ψ) = T.boxTranslation φ ⋏ T.boxTranslation ψ := rfl

@[simp, grind =]
lemma boxTranslation_or :
    T.boxTranslation (φ ⋎ ψ) = T.boxTranslation φ ⋎ T.boxTranslation ψ := rfl

@[simp, grind =]
lemma boxTranslation_imp :
    T.boxTranslation (φ 🡒 ψ) = (T.boxTranslation φ 🡒 T.boxTranslation ψ) ⋏
      T.standardProvabilityAt (T.boxTranslation φ 🡒 T.boxTranslation ψ) := rfl

@[simp, grind =]
lemma boxTranslation_all (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    T.boxTranslation (∀¹ φ) =
      (∀¹ T.boxTranslation φ) ⋏ T.standardProvabilityAt (∀¹ T.boxTranslation φ) := rfl

@[simp, grind =]
lemma boxTranslation_exs (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    T.boxTranslation (∃¹ φ) = ∃¹ T.boxTranslation φ := rfl

variable [𝗛𝗔 ⪯ T]

private lemma provable_allClosure_and_standardProvabilityAt_iff :
    𝗛𝗔 ⊢ ∀¹* (φ ⋏ T.standardProvabilityAt φ) ↔ 𝗛𝗔 ⊢ ∀¹* φ :=
  provable_allClosure_and_iff.trans <| and_iff_left_of_imp fun h ↦
    T.provable_standardProvabilityAt (WeakerThan.pbl h)

@[grind =]
lemma provable_allClosure_boxTranslation_imp_iff :
    𝗛𝗔 ⊢ ∀¹* T.boxTranslation (φ 🡒 ψ) ↔ 𝗛𝗔 ⊢ ∀¹* (T.boxTranslation φ 🡒 T.boxTranslation ψ) :=
  provable_allClosure_and_standardProvabilityAt_iff

@[simp, grind =]
lemma provable_boxTranslation_allClosure_iff :
    𝗛𝗔 ⊢ T.boxTranslation (∀¹* φ) ↔ 𝗛𝗔 ⊢ ∀¹* T.boxTranslation φ := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact ih.trans provable_allClosure_and_standardProvabilityAt_iff

private lemma provable_standardProvabilityAt_imp_and_self (φ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (T.standardProvabilityAt φ 🡒
      T.standardProvabilityAt (φ ⋏ T.standardProvabilityAt φ)) := by
  have h₁ := T.provable_standardProvabilityAt_and_iff φ (T.standardProvabilityAt φ)
  have h₂ := T.provable_standardProvabilityAt_standardProvabilityAt φ
  rw [provable_allClosure_iff_iff_kripke] at h₁
  rw [provable_allClosure_imp_iff_kripke] at h₂ ⊢
  grind

/-- The box translation of a formula implies its own provability.

- [Vis82]
- [VZ19] -/
@[simp, grind .]
theorem provable_boxTranslation_imp_standardProvabilityAt (φ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (T.boxTranslation φ 🡒 T.standardProvabilityAt (T.boxTranslation φ)) := by
  induction φ using Semiformulaᵢ.rec' with
  | hRel | hFalsum => exact T.provable_imp_standardProvabilityAt_of_open (by simp)
  | hAnd φ ψ ihφ ihψ =>
    have h := T.provable_standardProvabilityAt_and_iff (T.boxTranslation φ) (T.boxTranslation ψ)
    rw [provable_allClosure_iff_iff_kripke] at h
    rw [provable_allClosure_imp_iff_kripke] at ihφ ihψ ⊢
    grind
  | hOr φ ψ ihφ ihψ =>
    have h := T.provable_standardProvabilityAt_or (T.boxTranslation φ) (T.boxTranslation ψ)
    rw [provable_allClosure_imp_iff_kripke] at h ihφ ihψ ⊢
    grind
  | hImp φ ψ _ _ =>
    have h := provable_standardProvabilityAt_imp_and_self (T := T)
      (T.boxTranslation φ 🡒 T.boxTranslation ψ)
    rw [T.boxTranslation_imp]
    rw [provable_allClosure_imp_iff_kripke] at h ⊢
    exact fun K hK x bv hbv h' ↦ h K hK x bv hbv h'.2
  | hAll φ _ =>
    have h := provable_standardProvabilityAt_imp_and_self (T := T) (∀¹ T.boxTranslation φ)
    rw [T.boxTranslation_all]
    rw [provable_allClosure_imp_iff_kripke] at h ⊢
    exact fun K hK x bv hbv h' ↦ h K hK x bv hbv h'.2
  | hExs φ ih =>
    have h := T.provable_standardProvabilityAt_exs (T.boxTranslation φ)
    rw [provable_allClosure_imp_iff_kripke] at h ih ⊢
    intro K hK x bv hbv ⟨a, ha, h'⟩
    exact h K hK x bv hbv ⟨a, ha, ih K hK x (a :> bv) (Fin.cases ha hbv) h'⟩

private lemma provable_and_standardProvabilityAt_iff (h₁ : 𝗛𝗔 ⊢ ∀¹* (φ 🡘 ψ))
    (h₂ : 𝗛𝗔 ⊢ ∀¹* (ψ 🡒 T.standardProvabilityAt ψ)) :
    𝗛𝗔 ⊢ ∀¹* (φ ⋏ T.standardProvabilityAt φ 🡘 ψ) := by
  have h₃ := T.provable_standardProvabilityAt_congr (WeakerThan.pbl h₁)
  rw [provable_allClosure_iff_iff_kripke] at h₁ h₃ ⊢
  rw [provable_allClosure_imp_iff_kripke] at h₂
  grind

/-- An open formula is equivalent to its box translation.

- [Vis82]
- [VZ19] -/
@[grind .]
theorem provable_boxTranslation_iff_of_open (hφ : φ.Open) :
    𝗛𝗔 ⊢ ∀¹* (T.boxTranslation φ 🡘 φ) := by
  induction φ using Semiformulaᵢ.rec' with
  | hRel | hFalsum => exact provable_allClosure_iff_iff_kripke.mpr fun _ _ _ _ _ ↦ Iff.rfl
  | hAnd φ ψ ihφ ihψ | hOr φ ψ ihφ ihψ =>
    replace ihφ := ihφ hφ.1
    replace ihψ := ihψ hφ.2
    rw [provable_allClosure_iff_iff_kripke] at ihφ ihψ ⊢
    grind
  | hImp φ ψ ihφ ihψ =>
    apply provable_and_standardProvabilityAt_iff _ <|
      T.provable_imp_standardProvabilityAt_of_open hφ
    replace ihφ := ihφ hφ.1
    replace ihψ := ihψ hφ.2
    rw [provable_allClosure_iff_iff_kripke] at ihφ ihψ ⊢
    intro K hK x bv hbv
    apply forall₂_congr
    intro y hy
    have hbv' i := K.domain_monotone hy (hbv i)
    exact imp_congr (ihφ K hK y bv hbv') (ihψ K hK y bv hbv')
  | hAll | hExs => simp at hφ

/-- The intuitionistic reading of a `𝚺ᴬ₁` formula is equivalent to its box translation. The class is
that of `Hierarchy`, which contains the formulas with bounded quantifiers.

- [Vis82]
- [VZ19] -/
@[grind .]
theorem provable_boxTranslation_iff {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : 𝗛𝗔 ⊢ ∀¹* (T.boxTranslation φⁱ 🡘 φⁱ) := by
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum | falsum | rel | nrel =>
    exact T.provable_boxTranslation_iff_of_open (by simp)
  | operator R hR n t =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    exact T.provable_boxTranslation_iff_of_open (by simp)
  | and n φ ψ _ _ ihφ ihψ | or n φ ψ _ _ ihφ ihψ =>
    simp only [Semiformula.toIntuitionistic_and, Semiformula.toIntuitionistic_or]
    rw [provable_allClosure_iff_iff_kripke] at ihφ ihψ ⊢
    grind
  | ball R hR n t φ hφ ih =>
    have h₁ := T.provable_imp_standardProvabilityAt (hφ.ball hR (Rew.positive_iff.mpr ⟨t, rfl⟩))
    obtain rfl := Set.mem_singleton_iff.mp hR
    have h₂ := T.provable_boxTranslation_iff_of_open
      (φ := (∼(Semiformula.Operator.LT.lt.operator ![#0, Rew.bShift t] :
        ArithmeticSemisentence (n + 1)))ⁱ) (by simp)
    rw [Semiformula.ball_eq, Semiformula.toIntuitionistic_all, Semiformula.imp_eq,
      Semiformula.toIntuitionistic_or] at h₁ ⊢
    rw [T.boxTranslation_all, T.boxTranslation_or]
    apply provable_and_standardProvabilityAt_iff _ h₁
    rw [provable_allClosure_iff_iff_kripke] at h₂ ih ⊢
    intro K hK x bv hbv
    apply forall₂_congr
    intro y hy
    apply forall₂_congr
    intro a ha
    have hbv' : ∀ i, (a :> bv) i ∈ K.Domain y := Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i)
    exact or_congr (h₂ K hK y _ hbv') (ih K hK y _ hbv')
  | exs n φ _ ih =>
    rw [provable_allClosure_iff_iff_kripke] at ih ⊢
    intro K hK x bv hbv
    apply exists_congr
    intro a
    exact and_congr_right fun ha ↦ ih K hK x (a :> bv) <| Fin.cases ha hbv

/-- The box translation commutes with substitution.

- [Vis82]
- [VZ19] -/
@[simp, grind .]
theorem provable_boxTranslation_subst (φ : Semisentenceᵢ ℒₒᵣ n)
    (s : Fin n → ClosedSemiterm ℒₒᵣ m) :
    𝗛𝗔 ⊢ ∀¹* (T.boxTranslation (φ ⇜ s) 🡘 T.boxTranslation φ ⇜ s) := by
  have hbox {n m} {φ : Semisentenceᵢ ℒₒᵣ n} {ψ : Semisentenceᵢ ℒₒᵣ m}
      {s : Fin n → ClosedSemiterm ℒₒᵣ m} (h : 𝗛𝗔 ⊢ ∀¹* (ψ 🡘 φ ⇜ s)) :
      𝗛𝗔 ⊢ ∀¹* (ψ ⋏ T.standardProvabilityAt ψ 🡘 (φ ⋏ T.standardProvabilityAt φ) ⇜ s) := by
    have h₁ := T.provable_standardProvabilityAt_congr (WeakerThan.pbl h)
    have h₂ := T.provable_standardProvabilityAt_subst φ s
    simp only [Rewriting.subst, LogicalConnective.HomClass.map_and] at h h₁ h₂ ⊢
    rw [provable_allClosure_iff_iff_kripke] at h h₁ h₂ ⊢
    grind
  induction φ using Semiformulaᵢ.rec' generalizing m with
  | hRel | hFalsum =>
    apply provable_allClosure_iff_iff_kripke.mpr
    simp [Rewriting.subst, Semiformulaᵢ.rew_rel]
  | hAnd φ ψ ihφ ihψ | hOr φ ψ ihφ ihψ =>
    replace ihφ := ihφ s
    replace ihψ := ihψ s
    simp only [Rewriting.subst, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, T.boxTranslation_and, T.boxTranslation_or] at ihφ ihψ ⊢
    rw [provable_allClosure_iff_iff_kripke] at ihφ ihψ ⊢
    grind
  | hImp φ ψ ihφ ihψ =>
    have e : (φ 🡒 ψ) ⇜ s = φ ⇜ s 🡒 ψ ⇜ s := by simp [Rewriting.subst]
    rw [e, T.boxTranslation_imp, T.boxTranslation_imp]
    apply hbox
    replace ihφ := ihφ s
    replace ihψ := ihψ s
    simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply] at ihφ ihψ ⊢
    rw [provable_allClosure_iff_iff_kripke] at ihφ ihψ ⊢
    intro K hK x bv hbv
    apply forall₂_congr
    intro y hy
    have hbv' i := K.domain_monotone hy (hbv i)
    exact imp_congr (ihφ K hK y bv hbv') (ihψ K hK y bv hbv')
  | hAll φ ih =>
    have e : (∀¹ φ) ⇜ s = ∀¹ (φ ⇜ (#0 :> Rew.bShift ∘ s)) := by
      simp [Rewriting.subst, Rew.q_subst]
    rw [e, T.boxTranslation_all, T.boxTranslation_all]
    apply hbox
    replace ih := ih (#0 :> Rew.bShift ∘ s)
    simp only [Rewriting.subst, Rewriting.app_all, Rew.q_subst] at ih ⊢
    rw [provable_allClosure_iff_iff_kripke] at ih ⊢
    intro K hK x bv hbv
    apply forall₂_congr
    intro y hy
    apply forall₂_congr
    intro a ha
    exact ih K hK y (a :> bv) <| Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i)
  | hExs φ ih =>
    replace ih := ih (#0 :> Rew.bShift ∘ s)
    simp only [Rewriting.subst, Rewriting.app_exs, Rew.q_subst, T.boxTranslation_exs] at ih ⊢
    rw [provable_allClosure_iff_iff_kripke] at ih ⊢
    intro K hK x bv hbv
    apply exists_congr
    intro a
    exact and_congr_right fun ha ↦ ih K hK x (a :> bv) <| Fin.cases ha hbv

private lemma provable_and_imp_boxTranslation (hφ : φ.IsCoherentImplication) :
    𝗛𝗔 ⊢ ∀¹* (φ ⋏ T.standardProvabilityAt φ 🡒 T.boxTranslation φ) := by
  have hbox {n} {φ ψ : Semisentenceᵢ ℒₒᵣ n}
      (h : 𝗛𝗔 ⊢ ∀¹* (φ ⋏ T.standardProvabilityAt φ 🡒 ψ)) :
      𝗛𝗔 ⊢ ∀¹* (φ ⋏ T.standardProvabilityAt φ 🡒 ψ ⋏ T.standardProvabilityAt ψ) := by
    have h₁ := provable_standardProvabilityAt_imp_and_self (T := T) φ
    have h₂ := T.provable_standardProvabilityAt_mono (WeakerThan.pbl h)
    rw [provable_allClosure_imp_iff_kripke] at h h₁ h₂ ⊢
    grind
  induction hφ with
  | of_isCoherent hφ =>
    obtain ⟨ψ, hψ, rfl⟩ := hφ.exists_toIntuitionistic_eq ℬ[<, ℒₒᵣ]
    have h := T.provable_boxTranslation_iff hψ
    rw [provable_allClosure_iff_iff_kripke] at h
    rw [provable_allClosure_imp_iff_kripke]
    exact fun K hK x bv hbv h' ↦ (h K hK x bv hbv).mpr h'.1
  | @and _ φ ψ _ _ ihφ ihψ =>
    have h := T.provable_standardProvabilityAt_and_iff φ ψ
    rw [provable_allClosure_iff_iff_kripke] at h
    rw [provable_allClosure_imp_iff_kripke] at ihφ ihψ ⊢
    grind
  | @imply _ φ ψ hφ _ ih =>
    rw [T.boxTranslation_imp]
    apply hbox
    obtain ⟨χ, hχ, rfl⟩ := hφ.exists_toIntuitionistic_eq ℬ[<, ℒₒᵣ]
    have h₁ := T.provable_boxTranslation_iff hχ
    have h₂ := T.provable_imp_standardProvabilityAt hχ
    have h₃ := T.provable_standardProvabilityAt_imp χⁱ ψ
    rw [provable_allClosure_iff_iff_kripke] at h₁
    rw [provable_allClosure_imp_iff_kripke] at ih h₂ h₃ ⊢
    simp only [Forces.and, Forces.imply] at ih h₃ ⊢
    intro K hK x bv hbv ⟨h, h'⟩ y hy hχ
    have hbv' i := K.domain_monotone hy (hbv i)
    replace hχ := (h₁ K hK y bv hbv').mp hχ
    exact ih K hK y bv hbv'
      ⟨h y hy hχ, h₃ K hK x bv hbv h' y hy <| h₂ K hK y bv hbv' hχ⟩
  | @all _ φ _ ih =>
    rw [T.boxTranslation_all]
    apply hbox
    have h₁ := T.provable_standardProvabilityAt_all φ
    rw [provable_allClosure_imp_iff_kripke] at ih h₁ ⊢
    simp only [Forces.and, Forces.all] at ih h₁ ⊢
    intro K hK x bv hbv ⟨h, h'⟩ y hy a ha
    exact ih K hK y (a :> bv) (Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i))
      ⟨h y hy a ha, h₁ K hK x bv hbv h' y hy a ha⟩

/-- `𝗛𝗔` proves the box translations of the coherent implications it proves. -/
@[grind .]
theorem provable_boxTranslation_of_isCoherentImplication {σ : Sentenceᵢ ℒₒᵣ}
    (hσ : σ.IsCoherentImplication) (h : 𝗛𝗔 ⊢ σ) : 𝗛𝗔 ⊢ T.boxTranslation σ :=
  provable_and_imp_boxTranslation (n := 0) hσ ⨀
    K_intro h (T.provable_standardProvabilityAt (n := 0) (WeakerThan.pbl h))

/-- `𝗛𝗔` proves the box translations of the axioms of `𝗶𝗣𝗔⁻`. -/
@[grind .]
theorem provable_boxTranslation_of_mem_iPeanoMinus {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ ∈ 𝗶𝗣𝗔⁻) :
    𝗛𝗔 ⊢ T.boxTranslation σ :=
  provable_boxTranslation_of_isCoherentImplication
    (IntuitionisticPeanoMinus.isCoherentImplication σ hσ) (by_axm (Set.mem_union_left _ hσ))

end FFL.FirstOrder.Theoryᵢ
