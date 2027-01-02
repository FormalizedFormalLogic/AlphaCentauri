module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.DepthDerivabilityAt

@[expose] public section
/-!
# The slash translation with derivability of bounded depth

De Jongh's translation of the formulas of arithmetic, which relativizes the Kleene–Aczel slash to a
sentence and has the bound on the depth of derivations as a free variable, and its basic properties.

- [Vis02]
-/

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

open FFL.Entailment Theoryᵢ Kripke.Structure

/-- De Jongh's translation of a formula: the Kleene–Aczel slash with derivability from `σ` and
axioms of `𝗛𝗔` by derivations of bounded depth, `depthDerivabilityAt σ`, in place of provability.
The last variable is the bound.

- [Vis02] -/
noncomputable def depthSlashTranslation (σ : Sentenceᵢ ℒₒᵣ) :
    {n : ℕ} → Semisentenceᵢ ℒₒᵣ n → Semisentenceᵢ ℒₒᵣ (n + 1)
  | _, .falsum => ⊥
  | _, .rel r v => (.rel r v) ⇜ fun i ↦ #i.castSucc
  | _, .and φ ψ => depthSlashTranslation σ φ ⋏ depthSlashTranslation σ ψ
  | _, .or φ ψ => depthSlashTranslation σ φ ⋎ depthSlashTranslation σ ψ
  | _, .imp φ ψ =>
    (depthSlashTranslation σ φ 🡒 depthSlashTranslation σ ψ) ⋏ depthDerivabilityAt σ (φ 🡒 ψ)
  | _, .all φ => (∀¹ depthSlashTranslation σ φ) ⋏ depthDerivabilityAt σ (∀¹ φ)
  | _, .exs φ => ∃¹ depthSlashTranslation σ φ

variable {σ : Sentenceᵢ ℒₒᵣ} {k n : ℕ} {φ ψ : Semisentenceᵢ ℒₒᵣ n}

@[simp, grind =]
lemma depthSlashTranslation_falsum :
    depthSlashTranslation σ (⊥ : Semisentenceᵢ ℒₒᵣ n) = ⊥ := rfl

@[simp, grind =]
lemma depthSlashTranslation_rel (r : (ℒₒᵣ).Rel k) (v : Fin k → ClosedSemiterm ℒₒᵣ n) :
    depthSlashTranslation σ (.rel r v) = (.rel r v) ⇜ fun i ↦ #i.castSucc := rfl

@[simp, grind =]
lemma depthSlashTranslation_and : depthSlashTranslation σ (φ ⋏ ψ) =
    depthSlashTranslation σ φ ⋏ depthSlashTranslation σ ψ := rfl

@[simp, grind =]
lemma depthSlashTranslation_or : depthSlashTranslation σ (φ ⋎ ψ) =
    depthSlashTranslation σ φ ⋎ depthSlashTranslation σ ψ := rfl

@[simp, grind =]
lemma depthSlashTranslation_imp : depthSlashTranslation σ (φ 🡒 ψ) =
    (depthSlashTranslation σ φ 🡒 depthSlashTranslation σ ψ) ⋏
      depthDerivabilityAt σ (φ 🡒 ψ) := rfl

@[simp, grind =]
lemma depthSlashTranslation_all (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    depthSlashTranslation σ (∀¹ φ) =
      (∀¹ depthSlashTranslation σ φ) ⋏ depthDerivabilityAt σ (∀¹ φ) := rfl

@[simp, grind =]
lemma depthSlashTranslation_exs (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    depthSlashTranslation σ (∃¹ φ) = ∃¹ depthSlashTranslation σ φ := rfl

private lemma forces_natCast_le_last_succ_iff {K : Kripke.Structure ℒₒᵣ} {x : K.World}
    {bv : Fin (n + 1) → K.Carrier} {a : K.Carrier} {m : ℕ} :
    x ⊩[a :> bv|Empty.elim] ᵢ“↑m ≤ #(Fin.last (n + 1))” ↔
      x ⊩[bv|Empty.elim] ᵢ“↑m ≤ #(Fin.last n)” := by
  have e : (ᵢ“↑m ≤ #(Fin.last (n + 1))” : Semisentenceᵢ ℒₒᵣ (n + 2)) =
      Rew.bShift ▹ ᵢ“↑m ≤ #(Fin.last n)” := by
    simp [Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two]
  rw [e, Forces.bShift]

private lemma vecCons_castSucc {α : Type*} (a : α) (v : Fin (n + 1) → α) :
    (fun i : Fin (n + 1) ↦ (a :> v) i.castSucc) = a :> fun i ↦ v i.castSucc :=
  funext <| Fin.cases rfl fun _ ↦ rfl

/-- The translation of a formula implies its derivability from `σ`, for all sufficiently large
bounds.

- [Vis02] -/
theorem exists_provable_depthSlashTranslation_imp (σ : Sentenceᵢ ℒₒᵣ) (φ : Semisentenceᵢ ℒₒᵣ n) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” ⋏ depthSlashTranslation σ φ 🡒
      depthDerivabilityAt σ φ) := by
  induction φ using Semiformulaᵢ.rec' with
  | hRel r v => exact exists_provable_imp_depthDerivabilityAt_of_open σ (by simp)
  | hFalsum => exact ⟨0, provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ h ↦ h.2.elim⟩
  | hAnd φ ψ ihφ ihψ =>
    obtain ⟨m₁, h₁⟩ := ihφ
    obtain ⟨m₂, h₂⟩ := ihψ
    have h₃ := provable_depthDerivabilityAt_and_iff σ φ ψ
    use max m₁ m₂
    rw [provable_allClosure_iff_iff_kripke] at h₃
    rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ ⊢
    intro K hK x bv hbv ⟨hm, h, h'⟩
    have hm := forces_natCast_le_of_max hK hbv hm
    exact (h₃ K hK x bv hbv).mpr ⟨h₁ K hK x bv hbv ⟨hm.1, h⟩, h₂ K hK x bv hbv ⟨hm.2, h'⟩⟩
  | hOr φ ψ ihφ ihψ =>
    obtain ⟨m₁, h₁⟩ := ihφ
    obtain ⟨m₂, h₂⟩ := ihψ
    obtain ⟨m₃, h₃⟩ := exists_provable_depthDerivabilityAt_or σ φ ψ
    use max m₁ (max m₂ m₃)
    rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ h₃ ⊢
    intro K hK x bv hbv ⟨hm, h⟩
    obtain ⟨hm₁, hm⟩ := forces_natCast_le_of_max hK hbv hm
    obtain ⟨hm₂, hm₃⟩ := forces_natCast_le_of_max hK hbv hm
    exact h₃ K hK x bv hbv ⟨hm₃, h.imp (fun h ↦ h₁ K hK x bv hbv ⟨hm₁, h⟩)
      fun h ↦ h₂ K hK x bv hbv ⟨hm₂, h⟩⟩
  | hImp φ ψ _ _ | hAll φ _ =>
    exact ⟨0, provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ h ↦ h.2.2⟩
  | hExs φ ih =>
    obtain ⟨m₁, h₁⟩ := ih
    obtain ⟨m₂, h₂⟩ := exists_provable_depthDerivabilityAt_exs σ φ
    use max m₁ m₂
    rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ ⊢
    intro K hK x bv hbv ⟨hm, a, ha, h⟩
    have hm := forces_natCast_le_of_max hK hbv hm
    exact h₂ K hK x bv hbv ⟨hm.2, a, ha, h₁ K hK x (a :> bv) (Fin.cases ha hbv)
      ⟨forces_natCast_le_last_succ_iff.mpr hm.1, h⟩⟩

private lemma exists_provable_iff_depthSlashTranslation_of_open (σ : Sentenceᵢ ℒₒᵣ)
    (hφ : φ.Open) : ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” 🡒
      ((φ ⇜ fun i ↦ #i.castSucc) 🡘 depthSlashTranslation σ φ)) := by
  induction φ using Semiformulaᵢ.rec' with
  | hRel | hFalsum =>
    exact ⟨0, provable_allClosure_imp_iff_iff_kripke.mpr fun _ _ _ _ _ _ ↦ by simp⟩
  | hAnd φ ψ ihφ ihψ | hOr φ ψ ihφ ihψ =>
    obtain ⟨m₁, h₁⟩ := ihφ hφ.1
    obtain ⟨m₂, h₂⟩ := ihψ hφ.2
    use max m₁ m₂
    rw [provable_allClosure_imp_iff_iff_kripke] at h₁ h₂ ⊢
    intro K hK x bv hbv hm
    have hm := forces_natCast_le_of_max hK hbv hm
    simp [← h₁ K hK x bv hbv hm.1, ← h₂ K hK x bv hbv hm.2]
  | hImp φ ψ ihφ ihψ =>
    obtain ⟨m₁, h₁⟩ := ihφ hφ.1
    obtain ⟨m₂, h₂⟩ := ihψ hφ.2
    obtain ⟨m₃, h₃⟩ := exists_provable_imp_depthDerivabilityAt_of_open σ hφ
    use max m₁ (max m₂ m₃)
    rw [provable_allClosure_imp_iff_kripke] at h₃
    rw [provable_allClosure_imp_iff_iff_kripke] at h₁ h₂ ⊢
    intro K hK x bv hbv hm
    obtain ⟨hm₁, hm⟩ := forces_natCast_le_of_max hK hbv hm
    obtain ⟨hm₂, hm₃⟩ := forces_natCast_le_of_max hK hbv hm
    have h : x ⊩[bv|Empty.elim] ((φ 🡒 ψ) ⇜ fun i ↦ #i.castSucc) ↔
        x ⊩[bv|Empty.elim] (depthSlashTranslation σ φ 🡒 depthSlashTranslation σ ψ) := by
      simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply, Forces.imply]
      apply forall₂_congr
      intro y hy
      have hbv' i := K.domain_monotone hy (hbv i)
      exact imp_congr (h₁ K hK y bv hbv' (hm₁.monotone hbv (by simp) hy))
        (h₂ K hK y bv hbv' (hm₂.monotone hbv (by simp) hy))
    exact ⟨fun h' ↦ ⟨h.mp h', h₃ K hK x bv hbv ⟨hm₃, h'⟩⟩, fun h' ↦ h.mpr h'.1⟩
  | hAll | hExs => simp at hφ

/-- The intuitionistic reading of a `𝚺ᴬ₁` formula is equivalent to its translation, for all
sufficiently large bounds. The class is that of `Hierarchy`, which contains the formulas with
bounded quantifiers.

- [Vis02] -/
theorem exists_provable_iff_depthSlashTranslation (σ : Sentenceᵢ ℒₒᵣ)
    {φ : ArithmeticSemisentence n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” 🡒
      ((φⁱ ⇜ fun i ↦ #i.castSucc) 🡘 depthSlashTranslation σ φⁱ)) := by
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum | falsum | rel | nrel =>
    exact exists_provable_iff_depthSlashTranslation_of_open σ (by simp)
  | operator R hR n t =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    exact exists_provable_iff_depthSlashTranslation_of_open σ (by simp)
  | and n φ ψ _ _ ihφ ihψ | or n φ ψ _ _ ihφ ihψ =>
    obtain ⟨m₁, h₁⟩ := ihφ
    obtain ⟨m₂, h₂⟩ := ihψ
    use max m₁ m₂
    rw [provable_allClosure_imp_iff_iff_kripke] at h₁ h₂ ⊢
    intro K hK x bv hbv hm
    have hm := forces_natCast_le_of_max hK hbv hm
    simp [← h₁ K hK x bv hbv hm.1, ← h₂ K hK x bv hbv hm.2]
  | ball R hR n t φ hφ ih =>
    obtain ⟨m₁, h₁⟩ := exists_provable_imp_depthDerivabilityAt σ
      (hφ.ball hR (Rew.positive_iff.mpr ⟨t, rfl⟩))
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨m₂, h₂⟩ := exists_provable_iff_depthSlashTranslation_of_open σ
      (φ := (∼(Semiformula.Operator.LT.lt.operator ![#0, Rew.bShift t] :
        ArithmeticSemisentence (n + 1)))ⁱ) (by simp)
    obtain ⟨m₃, h₃⟩ := ih
    use max m₁ (max m₂ m₃)
    rw [Semiformula.ball_eq, Semiformula.toIntuitionistic_all, Semiformula.imp_eq,
      Semiformula.toIntuitionistic_or] at h₁ ⊢
    rw [depthSlashTranslation_all, depthSlashTranslation_or]
    rw [provable_allClosure_imp_iff_kripke] at h₁
    rw [provable_allClosure_imp_iff_iff_kripke] at h₂ h₃ ⊢
    intro K hK x bv hbv hm
    obtain ⟨hm₁, hm⟩ := forces_natCast_le_of_max hK hbv hm
    obtain ⟨hm₂, hm₃⟩ := forces_natCast_le_of_max hK hbv hm
    have h : x ⊩[bv|Empty.elim] ((∀¹ ((∼(Semiformula.Operator.LT.lt.operator
          ![#0, Rew.bShift t] : ArithmeticSemisentence (n + 1)))ⁱ ⋎ φⁱ)) ⇜ fun i ↦ #i.castSucc) ↔
        x ⊩[bv|Empty.elim] (∀¹ (depthSlashTranslation σ (∼(Semiformula.Operator.LT.lt.operator
          ![#0, Rew.bShift t] : ArithmeticSemisentence (n + 1)))ⁱ ⋎
            depthSlashTranslation σ φⁱ)) := by
      rw [Forces.rename]
      apply forall₂_congr
      intro y hy
      apply forall₂_congr
      intro a ha
      have hbv' : ∀ i, (a :> bv) i ∈ K.Domain y :=
        Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i)
      have h₂ := h₂ K hK y _ hbv' <| forces_natCast_le_last_succ_iff.mpr <|
        hm₂.monotone hbv (by simp) hy
      have h₃ := h₃ K hK y _ hbv' <| forces_natCast_le_last_succ_iff.mpr <|
        hm₃.monotone hbv (by simp) hy
      rw [Forces.rename, vecCons_castSucc] at h₂ h₃
      exact or_congr h₂ h₃
    exact ⟨fun h' ↦ ⟨h.mp h', h₁ K hK x bv hbv ⟨hm₁, h'⟩⟩, fun h' ↦ h.mpr h'.1⟩
  | exs n φ _ ih =>
    obtain ⟨m, h⟩ := ih
    use m
    rw [provable_allClosure_imp_iff_iff_kripke] at h ⊢
    intro K hK x bv hbv hm
    simp only [Semiformula.toIntuitionistic_exs, depthSlashTranslation_exs, Forces.rename,
      Forces.ex] at h ⊢
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    rw [← h K hK x (a :> bv) (Fin.cases ha hbv) (forces_natCast_le_last_succ_iff.mpr hm),
      vecCons_castSucc]

private lemma vecCons_bShift_comp_vecConsLast (s : Fin n → ClosedSemiterm ℒₒᵣ k) :
    (#0 :> Rew.bShift ∘ ((fun i ↦ Rew.subst (fun j ↦ #j.castSucc) (s i)) <: #(Fin.last k))) =
      ((fun i ↦ Rew.subst (fun j ↦ #j.castSucc) ((#0 :> Rew.bShift ∘ s) i)) <: #(Fin.last (k + 1)) :
        Fin (n + 2) → ClosedSemiterm ℒₒᵣ (k + 2)) := by
  rw [Matrix.comp_vecCons' (Rew.subst fun j ↦ #j.castSucc), ← Matrix.vecCons_assoc]
  apply congrArg₂ _ (by simp)
  ext i
  cases i using Fin.lastCases with
  | last => simp
  | cast i =>
    simp [Rew.bShift_eq_subst, ← Rew.comp_app, Rew.subst_comp_subst, Function.comp_def]

/-- The translation commutes with the substitution of terms, for all sufficiently large bounds. How
large they have to be does not depend on the terms.

- [Vis02] -/
theorem exists_provable_depthSlashTranslation_subst (σ : Sentenceᵢ ℒₒᵣ)
    (φ : Semisentenceᵢ ℒₒᵣ n) :
    ∃ m : ℕ, ∀ {k : ℕ} (s : Fin n → ClosedSemiterm ℒₒᵣ k),
      𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last k)” 🡒 (depthSlashTranslation σ (φ ⇜ s) 🡘
        depthSlashTranslation σ φ ⇜
          ((fun i ↦ Rew.subst (fun j ↦ #j.castSucc) (s i)) <: #(Fin.last k)))) := by
  simp only [provable_allClosure_imp_iff_iff_kripke]
  induction φ using Semiformulaᵢ.rec' with
  | hRel r v =>
    use 0
    intro k s K hK x bv hbv hm
    simp [Semiformulaᵢ.rew_rel, Rewriting.subst, ← Rew.comp_app, Rew.subst_comp_subst,
      Function.comp_def]
  | hFalsum => exact ⟨0, fun _ _ _ _ _ _ _ ↦ by simp [Rewriting.subst]⟩
  | hAnd φ ψ ihφ ihψ | hOr φ ψ ihφ ihψ =>
    obtain ⟨m₁, h₁⟩ := ihφ
    obtain ⟨m₂, h₂⟩ := ihψ
    use max m₁ m₂
    intro k s K hK x bv hbv hm
    have hm := forces_natCast_le_of_max hK hbv hm
    have h₁ := h₁ s K hK x bv hbv hm.1
    have h₂ := h₂ s K hK x bv hbv hm.2
    simp only [Rewriting.subst] at h₁ h₂ ⊢
    simp [h₁, h₂]
  | hImp φ ψ ihφ ihψ =>
    obtain ⟨m₁, h₁⟩ := ihφ
    obtain ⟨m₂, h₂⟩ := ihψ
    obtain ⟨m₃, h₃⟩ := exists_provable_depthDerivabilityAt_subst σ (φ 🡒 ψ)
    simp only [provable_allClosure_imp_iff_iff_kripke] at h₃
    use max m₁ (max m₂ m₃)
    intro k s K hK x bv hbv hm
    obtain ⟨hm₁, hm⟩ := forces_natCast_le_of_max hK hbv hm
    obtain ⟨hm₂, hm₃⟩ := forces_natCast_le_of_max hK hbv hm
    have h₃ := h₃ s K hK x bv hbv hm₃
    simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and, depthSlashTranslation_imp, Forces.and,
      Forces.imply] at h₁ h₂ h₃ ⊢
    rw [h₃]
    apply and_congr_left'
    apply forall₂_congr
    intro y hy
    have hbv' i := K.domain_monotone hy (hbv i)
    exact imp_congr (h₁ s K hK y bv hbv' (hm₁.monotone hbv (by simp) hy))
      (h₂ s K hK y bv hbv' (hm₂.monotone hbv (by simp) hy))
  | hAll φ ih =>
    obtain ⟨m₁, h₁⟩ := ih
    obtain ⟨m₂, h₂⟩ := exists_provable_depthDerivabilityAt_subst σ (∀¹ φ)
    simp only [provable_allClosure_imp_iff_iff_kripke] at h₂
    use max m₁ m₂
    intro k s K hK x bv hbv hm
    have hm := forces_natCast_le_of_max hK hbv hm
    have h₂ := h₂ s K hK x bv hbv hm.2
    simp only [Rewriting.subst, Rewriting.app_all, Rew.q_subst,
      LogicalConnective.HomClass.map_and, depthSlashTranslation_all, Forces.and,
      Forces.all] at h₁ h₂ ⊢
    rw [h₂]
    apply and_congr_left'
    apply forall₂_congr
    intro y hy
    apply forall₂_congr
    intro a ha
    rw [vecCons_bShift_comp_vecConsLast]
    exact h₁ _ K hK y (a :> bv) (Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i)) <|
      forces_natCast_le_last_succ_iff.mpr <| hm.1.monotone hbv (by simp) hy
  | hExs φ ih =>
    obtain ⟨m, h⟩ := ih
    use m
    intro k s K hK x bv hbv hm
    simp only [Rewriting.subst, Rewriting.app_exs, Rew.q_subst, depthSlashTranslation_exs,
      Forces.ex] at h ⊢
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    rw [vecCons_bShift_comp_vecConsLast]
    exact h _ K hK x (a :> bv) (Fin.cases ha hbv) <| forces_natCast_le_last_succ_iff.mpr hm

private lemma exists_provable_and_imp_depthSlashTranslation (σ : Sentenceᵢ ℒₒᵣ)
    (hφ : φ.IsCoherentImplication) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” ⋏ (φ ⇜ fun i ↦ #i.castSucc) ⋏
      depthDerivabilityAt σ φ 🡒 depthSlashTranslation σ φ) := by
  induction hφ with
  | of_isCoherent hφ =>
    obtain ⟨ψ, hψ, rfl⟩ := hφ.exists_toIntuitionistic_eq ℬ[<, ℒₒᵣ]
    obtain ⟨m, h⟩ := exists_provable_iff_depthSlashTranslation σ hψ
    use m
    rw [provable_allClosure_imp_iff_iff_kripke] at h
    apply provable_allClosure_imp_iff_kripke.mpr
    intro K hK x bv hbv ⟨hm, h', _⟩
    exact (h K hK x bv hbv hm).mp h'
  | @and _ φ ψ _ _ ihφ ihψ =>
    obtain ⟨m₁, h₁⟩ := ihφ
    obtain ⟨m₂, h₂⟩ := ihψ
    have h₃ := provable_depthDerivabilityAt_and_iff σ φ ψ
    use max m₁ m₂
    rw [provable_allClosure_iff_iff_kripke] at h₃
    rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ ⊢
    intro K hK x bv hbv ⟨hm, h, h'⟩
    have hm := forces_natCast_le_of_max hK hbv hm
    have h' := (h₃ K hK x bv hbv).mp h'
    exact ⟨h₁ K hK x bv hbv ⟨hm.1, h.1, h'.1⟩, h₂ K hK x bv hbv ⟨hm.2, h.2, h'.2⟩⟩
  | @imply _ φ ψ hφ _ ih =>
    obtain ⟨m₁, h₁⟩ := ih
    obtain ⟨m₂, h₂⟩ := exists_provable_depthSlashTranslation_imp σ φ
    obtain ⟨χ, hχ, rfl⟩ := hφ.exists_toIntuitionistic_eq ℬ[<, ℒₒᵣ]
    obtain ⟨m₃, h₃⟩ := exists_provable_iff_depthSlashTranslation σ hχ
    have h₄ := provable_depthDerivabilityAt_imp σ χⁱ ψ
    use max m₁ (max m₂ m₃)
    rw [provable_allClosure_imp_iff_iff_kripke] at h₃
    rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ h₄ ⊢
    intro K hK x bv hbv ⟨hm, h, h'⟩
    obtain ⟨hm₁, hm⟩ := forces_natCast_le_of_max hK hbv hm
    obtain ⟨hm₂, hm₃⟩ := forces_natCast_le_of_max hK hbv hm
    constructor
    · intro y hy hχ
      have hbv' i := K.domain_monotone hy (hbv i)
      have hχ' := h₂ K hK y bv hbv' ⟨hm₂.monotone hbv (by simp) hy, hχ⟩
      have hχ := (h₃ K hK y bv hbv' (hm₃.monotone hbv (by simp) hy)).mpr hχ
      exact h₁ K hK y bv hbv' ⟨hm₁.monotone hbv (by simp) hy, h y hy hχ,
        h₄ K hK x bv hbv h' y hy hχ'⟩
    · exact h'
  | @all _ φ _ ih =>
    obtain ⟨m, h₁⟩ := ih
    have h₂ := provable_depthDerivabilityAt_all σ φ
    use m
    rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ ⊢
    intro K hK x bv hbv ⟨hm, h, h'⟩
    rw [Forces.rename] at h
    constructor
    · intro y hy a ha
      apply h₁ K hK y (a :> bv) (Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i))
      and_intros
      · exact forces_natCast_le_last_succ_iff.mpr <| hm.monotone hbv (by simp) hy
      · rw [Forces.rename, vecCons_castSucc]
        exact h y hy a ha
      · exact h₂ K hK x bv hbv h' y hy a ha
    · exact h'

/-- `𝗛𝗔` proves the translations of the coherent implications it proves, for all sufficiently large
bounds. -/
theorem exists_provable_depthSlashTranslation_of_isCoherentImplication (σ : Sentenceᵢ ℒₒᵣ)
    {π : Sentenceᵢ ℒₒᵣ} (hπ : π.IsCoherentImplication) (h : 𝗛𝗔 ⊢ π) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹ (ᵢ“↑m ≤ #0” 🡒 depthSlashTranslation σ π) := by
  obtain ⟨m₁, h₁⟩ := exists_provable_and_imp_depthSlashTranslation σ hπ
  obtain ⟨m₂, h₂⟩ := exists_provable_depthDerivabilityAt_of_provable (n := 0) σ h
  use max m₁ m₂
  apply provable_allClosure_imp_iff_kripke (n := 1).mpr
  rw [provable_allClosure_imp_iff_kripke] at h₁ h₂
  intro K hK x bv hbv hm
  have hm := forces_natCast_le_of_max hK hbv hm
  apply h₁ K hK x bv hbv ⟨hm.1, Forces.rename.mpr _, h₂ K hK x bv hbv hm.2⟩
  rw [Matrix.empty_eq fun i : Fin 0 ↦ bv i.castSucc]
  exact K.sound_theory h hK x

/-- `𝗛𝗔` proves the translations of the axioms of `𝗶𝗣𝗔⁻`, for all sufficiently large bounds. -/
theorem exists_provable_depthSlashTranslation_of_mem_iPeanoMinus (σ : Sentenceᵢ ℒₒᵣ)
    {π : Sentenceᵢ ℒₒᵣ} (hπ : π ∈ 𝗶𝗣𝗔⁻) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹ (ᵢ“↑m ≤ #0” 🡒 depthSlashTranslation σ π) :=
  exists_provable_depthSlashTranslation_of_isCoherentImplication σ
    (IntuitionisticPeanoMinus.isCoherentImplication π hπ) (by_axm (Set.mem_union_left _ hπ))

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
