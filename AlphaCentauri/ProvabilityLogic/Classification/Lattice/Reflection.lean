module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local.Disjunction
public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Realization
public import AlphaCentauri.ProvabilityLogic.DRfn.Order

/-!
# Provability logics between `𝐃` and `𝐒`

If `U` proves local reflection for `𝚺ᴬ₁` sentences, then the provability logic of `T` relative to
`U` for realizations in a lattice class is one of six logics between `𝐃` and `𝐒`, determined by the
forms of local reflection that `U` proves for the class.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula
open Kripke Kripke.Model.World

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U]
  {C : ArithmeticSentence → Prop} [IsLatticeClass C] {α : Type u} {A : Formula α} {Γ : Polarity}

/-! ### Upper bounds -/

section

variable (hU : ∀ n, U ⊢ ∼T.standardProvability^[n] ⊥)

include hU

/-- Let the root of `M` refute `A`, which the provability logic contains, and let the root of
`M.withRoot (w Γ)` be reflexive for the boxed subformulas of `A`. If `ρ Γ` decides sentences of `C`
as `w Γ` does, `π` decides them as the root of `M` does, and `σ` implies `ρ 𝚺 ⋎ ρ 𝚷`, then `U`
refutes `π` together with the provability of `σ`. -/
lemma provable_neg_box_and_of_isReflexiveOf [DecidableEq α] {κ : Type*} [Nonempty κ]
    {M : RootedModel κ α} [Finite M.World] [M.IsGL] {w : Polarity → α → Prop}
    {θ : α → ArithmeticSentence} {ρ : Polarity → ArithmeticSentence} {σ π : ArithmeticSentence}
    (hA : A ∈ T.provabilityLogicRelativeToOn U C) (hM : M.root ⊮ A)
    (hr : ∀ Γ, (M.withRoot (w Γ)).root.IsReflexiveOf A.subfmls.prebox) (hθ : ∀ a, C (θ a))
    (hw : ∀ Γ a, Decides (ρ Γ) (θ a) (w Γ a)) (hv : ∀ a, Decides π (θ a) (M M.root a))
    (hσ : 𝗜𝚺₁ ⊢ σ 🡒 ρ 𝚺 ⋎ ρ 𝚷) : U ⊢ ∼(T.standardProvability σ ⋏ π) := by
  have : Fintype M.World := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := exists_realizationOn_provable_iff_solovayWithRoot T M hθ
  have h₁ : U ⊢ T.solovay M M.root ⋏ T.standardProvability σ ⋏ π 🡒
      ∼solovayRealizationWithRoot T M θ T A :=
    WeakerThan.pbl <| (decides_solovay_root hr hw hσ mem_subfmls_self hv).2 (by simpa using hM)
  have h₂ : U ⊢ T.solovay M M.root := WeakerThan.pbl provable_solovay_root ⨀ hU M.height
  have h₃ : U ⊢ solovayRealizationWithRoot T M θ T A := WeakerThan.pbl (K_left (hf A)) ⨀ hA f
  cl_prover [h₁, h₂, h₃]

/-- Let `U` refute every iterated provability of `⊥`, let the root of `M` refute `A`, which the
provability logic contains, and let the root of `M.withRoot v` be reflexive for the boxed
subformulas of `A`. Then `U` proves the disjunction of local reflection for `σ` and for `π`,
provided that `σ` is in `C` unless `v` is below the valuation of the root of `M`, and `∼π` is in `C`
unless it is above. -/
lemma provable_refl_or_refl_of_isReflexiveOf [DecidableEq α] {κ : Type*} [Nonempty κ]
    {M : RootedModel κ α} [Finite M.World] [M.IsGL] {v : α → Prop} {σ π : ArithmeticSentence}
    (hA : A ∈ T.provabilityLogicRelativeToOn U C) (hM : M.root ⊮ A)
    (hr : (M.withRoot v).root.IsReflexiveOf A.subfmls.prebox)
    (hσ : ¬v ≤ M M.root → C σ) (hπ : ¬M M.root ≤ v → C (∼π)) :
    U ⊢ T.standardProvability.refl σ ⋎ T.standardProvability.refl π := by
  classical
  let θ (a : α) : ArithmeticSentence :=
    if M M.root a then if v a then ⊤ else ∼π else if v a then σ else ⊥
  have h₁ : U ⊢ ∼(T.standardProvability (σ ⋏ π) ⋏ ∼σ ⋏ ∼π) := by
    apply provable_neg_box_and_of_isReflexiveOf (θ := θ) (w := fun _ ↦ v) (ρ := fun _ ↦ σ ⋏ π)
      hU hA hM (fun _ ↦ hr) _ _ _ (by cl_prover)
    · intro a
      have h₂ : v a → ¬M M.root a → C σ := fun h h' ↦ hσ fun hv ↦ h' (hv a h)
      have h₃ : M M.root a → ¬v a → C (∼π) := fun h h' ↦ hπ fun hv ↦ h' (hv a h)
      dsimp only [θ]
      split_ifs <;> simp_all [IsLatticeClass.verum, IsLatticeClass.falsum]
    all_goals
      intros
      dsimp only [θ]
      split_ifs <;> simp [*]
  have h₂ : U ⊢ T.standardProvability σ 🡒 T.standardProvability π 🡒
      T.standardProvability (σ ⋏ π) := WeakerThan.pbl <|
    C_trans (T.standardProvability.mono' and₃) T.standardProvability.D2
  dsimp only [Provability.refl]
  generalize T.standardProvability σ = σ', T.standardProvability π = π',
    T.standardProvability (σ ⋏ π) = ρ at h₁ h₂ ⊢
  cl_prover [h₁, h₂]

/-- The provability logic is contained in `𝐃` unless `U` proves the disjunction of local reflection
for `σ` and for `π` for all `σ` in `C` and all `π` with negation in `C`. -/
lemma provabilityLogicRelativeToOn_weakerThan_D
    (h : ¬U ⊢* T.disjLocalReflectionOn C (PolarClass C 𝚷)) :
    T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐃 := by
  classical
  contrapose h
  obtain ⟨A, hA, hAD⟩ := not_weakerThan_iff.mp h
  obtain ⟨κ, _, M, _, v, hr, hM⟩ := Logic.D.exists_countermodel hAD
  exact provable_disjLocalReflectionOn_iff.mpr fun σ π hσ hπ ↦
    provable_refl_or_refl_of_isReflexiveOf hU hA hM hr (fun _ ↦ hσ) fun _ ↦ hπ

lemma provabilityLogicRelativeToOn_weakerThan_DRfn (h : ¬U ⊢* 𝗥𝗳𝗻[PolarClass C Γ.alt] T) :
    T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐃𝐑 Γ := by
  classical
  contrapose h
  obtain ⟨A, hA, hAD⟩ := not_weakerThan_iff.mp h
  obtain ⟨κ, _, M, _, v, hv, hr, hM⟩ := Logic.DRfn.exists_countermodel hAD
  apply provable_localReflectionOn_iff.mpr
  intro σ hσ
  have h₁ : U ⊢ T.standardProvability.refl σ ⋎ T.standardProvability.refl σ := by
    apply provable_refl_or_refl_of_isReflexiveOf hU hA hM hr <;> cases Γ <;> simp_all
  cl_prover [h₁]

lemma provabilityLogicRelativeToOn_weakerThan_DRfnSigmaPi
    (h : ¬U ⊢* 𝗥𝗳𝗻[IsDisj C (PolarClass C 𝚷)] T) :
    T.provabilityLogicRelativeToOn U C (α := α) ⪯ 𝐃𝐑𝚺𝚷 := by
  classical
  contrapose h
  apply provable_localReflectionOn_isDisj_iff.mpr
  intro σ π hσ hπ
  replace hπ : C (∼π) := hπ
  obtain ⟨A, hA, hAD⟩ := not_weakerThan_iff.mp h
  obtain ⟨κ, _, M, _, w, hw, hr, hM⟩ := Logic.DRfnSigmaPi.exists_countermodel hAD
  have hw₁ : w 𝚺 ≤ M M.root := hw 𝚺
  have hw₂ : M M.root ≤ w 𝚷 := hw 𝚷
  let θ (a : α) : ArithmeticSentence :=
    if w 𝚺 a then ⊤ else if M M.root a then ∼π ⋎ σ else if w 𝚷 a then σ else ⊥
  have h₁ : U ⊢ ∼(T.standardProvability (σ ⋎ π) ⋏ ∼(σ ⋎ π)) := by
    have h₂ : 𝗜𝚺₁ ⊢ ∼σ ⋏ ∼π 🡒 ∼π ⋎ σ := by cl_prover
    apply provable_neg_box_and_of_isReflexiveOf (θ := θ) (w := w)
      (ρ := fun | 𝚺 => π ⋏ ∼σ | 𝚷 => σ) hU hA hM hr _ _ _ (by cl_prover)
    · intro a
      dsimp only [θ]
      split_ifs <;> simp [*, IsLatticeClass.verum, IsLatticeClass.falsum, IsLatticeClass.or]
    on_goal 1 => rintro (_ | _)
    all_goals
      intro a
      have h₃ := hw₁ a
      have h₄ := hw₂ a
      dsimp only [θ]
      split_ifs <;> simp_all
  dsimp only [Provability.refl]
  cl_prover [h₁]

end

/-! ### Lower bounds -/

omit [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U] in
lemma provable_localReflectionOn_Sigma1_of_disjLocalReflectionOn
    (h : U ⊢* T.disjLocalReflectionOn C (PolarClass C 𝚷)) : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T :=
  provable_localReflectionOn_iff.mpr fun _ hσ ↦ provable_refl_of_disjLocalReflectionOn h
    (IsLatticeClass.of_hierarchy hσ) (IsLatticeClass.of_hierarchy hσ)

theorem DRfn_weakerThan_provabilityLogicRelativeToOn (h : U ⊢* 𝗥𝗳𝗻[PolarClass C Γ] T) :
    𝐃𝐑 Γ ⪯ T.provabilityLogicRelativeToOn U C (α := α) :=
  Logic.DRfn.weakerThan_iff.mpr ⟨D_weakerThan_provabilityLogicRelativeToOn <|
    provable_localReflectionOn_Sigma1_of_isLatticeClass h, fun _ hA f ↦
      h ⟨_, polarClass_interpret T f hA, rfl⟩⟩

theorem DRfnDelta_weakerThan_provabilityLogicRelativeToOn
    (h : U ⊢* T.disjLocalReflectionOn C (PolarClass C 𝚷)) :
    𝐃𝐑𝚫 ⪯ T.provabilityLogicRelativeToOn U C (α := α) := by
  apply Logic.DRfnDelta.weakerThan_iff.mpr ⟨D_weakerThan_provabilityLogicRelativeToOn <|
    provable_localReflectionOn_Sigma1_of_disjLocalReflectionOn h, _⟩
  intro A B hA hB f
  have h₁ := provable_disjLocalReflectionOn_iff.mp h _ _ (polarClass_interpret T f hA)
    (polarClass_interpret T f hB)
  dsimp only [standardInterpret, interpret]
  cl_prover [h₁]

theorem S_weakerThan_provabilityLogicRelativeToOn (h : U ⊢* 𝗥𝗳𝗻[IsDisj C (PolarClass C 𝚷)] T) :
    𝐒 ⪯ T.provabilityLogicRelativeToOn U C (α := α) := by
  apply Logic.S.weakerThan_iff.mpr ⟨D_weakerThan_provabilityLogicRelativeToOn <|
    provable_localReflectionOn_Sigma1_of_isLatticeClass <|
      provable_localReflectionOn_of_isDisj h IsLatticeClass.falsum, _⟩
  intro A B hA hB f
  apply provable_refl_congr _ <| provable_localReflectionOn_isDisj_iff.mp h _ _
    (polarClass_interpret T f hA) (polarClass_interpret T f hB)
  dsimp only [standardInterpret, interpret]
  cl_prover

theorem DRfn_weakerThan_provabilityLogicRelativeToOn_iff [Nonempty α] :
    𝐃𝐑 Γ ⪯ T.provabilityLogicRelativeToOn U C (α := α) ↔ U ⊢* 𝗥𝗳𝗻[PolarClass C Γ] T := by
  apply Iff.intro _ DRfn_weakerThan_provabilityLogicRelativeToOn
  intro h
  have h₁ := provable_neg_iterate_standardProvability_bot <|
    D_weakerThan_provabilityLogicRelativeToOn_iff.mp <| (inferInstance : 𝐃 ⪯ 𝐃𝐑 Γ).trans h
  by_contra h₂
  rw [← Γ.alt_alt] at h₂
  exact Logic.DRfn.not_weakerThan_alt <| h.trans <|
    provabilityLogicRelativeToOn_weakerThan_DRfn h₁ h₂

theorem DRfnDelta_weakerThan_provabilityLogicRelativeToOn_iff [Nontrivial α] :
    𝐃𝐑𝚫 ⪯ T.provabilityLogicRelativeToOn U C (α := α) ↔
      U ⊢* T.disjLocalReflectionOn C (PolarClass C 𝚷) := by
  apply Iff.intro _ DRfnDelta_weakerThan_provabilityLogicRelativeToOn
  intro h
  have h₁ := provable_neg_iterate_standardProvability_bot <|
    D_weakerThan_provabilityLogicRelativeToOn_iff.mp <| (inferInstance : 𝐃 ⪯ 𝐃𝐑𝚫).trans h
  by_contra h₂
  exact (inferInstance : (𝐃 : Logic α) ⪱ 𝐃𝐑𝚫).notWT <| h.trans <|
    provabilityLogicRelativeToOn_weakerThan_D h₁ h₂

theorem S_weakerThan_provabilityLogicRelativeToOn_iff [Nontrivial α] :
    𝐒 ⪯ T.provabilityLogicRelativeToOn U C (α := α) ↔ U ⊢* 𝗥𝗳𝗻[IsDisj C (PolarClass C 𝚷)] T := by
  apply Iff.intro _ S_weakerThan_provabilityLogicRelativeToOn
  intro h
  have h₁ := provable_neg_iterate_standardProvability_bot <|
    D_weakerThan_provabilityLogicRelativeToOn_iff.mp <| (inferInstance : 𝐃 ⪯ 𝐒).trans h
  by_contra h₂
  exact (inferInstance : (𝐃𝐑𝚺𝚷 : Logic α) ⪱ 𝐒).notWT <| h.trans <|
    provabilityLogicRelativeToOn_weakerThan_DRfnSigmaPi h₁ h₂

/-! ### The six logics -/

theorem provabilityLogicRelativeToOn_eq_D (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)
    (h₁ : ¬U ⊢* T.disjLocalReflectionOn C (PolarClass C 𝚷)) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐃 :=
  Logic.weakerThan_antisymm
    (provabilityLogicRelativeToOn_weakerThan_D (provable_neg_iterate_standardProvability_bot h) h₁)
    (D_weakerThan_provabilityLogicRelativeToOn h)

theorem provabilityLogicRelativeToOn_eq_DRfnDelta
    (h₁ : U ⊢* T.disjLocalReflectionOn C (PolarClass C 𝚷)) (h₂ : ∀ Γ, ¬U ⊢* 𝗥𝗳𝗻[PolarClass C Γ] T) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐃𝐑𝚫 := by
  have h := provable_neg_iterate_standardProvability_bot <|
    provable_localReflectionOn_Sigma1_of_disjLocalReflectionOn h₁
  apply Logic.weakerThan_antisymm _ <| DRfnDelta_weakerThan_provabilityLogicRelativeToOn h₁
  constructor
  intro A hA
  apply Logic.DRfnDelta.provable_iff.mpr
  exact fun Γ ↦ (provabilityLogicRelativeToOn_weakerThan_DRfn h (h₂ _)).pbl hA

theorem provabilityLogicRelativeToOn_eq_DRfn (h₁ : U ⊢* 𝗥𝗳𝗻[PolarClass C Γ] T)
    (h₂ : ¬U ⊢* 𝗥𝗳𝗻[PolarClass C Γ.alt] T) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐃𝐑 Γ :=
  Logic.weakerThan_antisymm
    (provabilityLogicRelativeToOn_weakerThan_DRfn (provable_neg_iterate_standardProvability_bot <|
      provable_localReflectionOn_Sigma1_of_isLatticeClass h₁) h₂)
    (DRfn_weakerThan_provabilityLogicRelativeToOn h₁)

theorem provabilityLogicRelativeToOn_eq_DRfnSigmaPi (h₁ : ∀ Γ, U ⊢* 𝗥𝗳𝗻[PolarClass C Γ] T)
    (h₂ : ¬U ⊢* 𝗥𝗳𝗻[IsDisj C (PolarClass C 𝚷)] T) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐃𝐑𝚺𝚷 :=
  Logic.weakerThan_antisymm (provabilityLogicRelativeToOn_weakerThan_DRfnSigmaPi
    (provable_neg_iterate_standardProvability_bot <|
      provable_localReflectionOn_Sigma1_of_isLatticeClass <| h₁ 𝚺) h₂)
    (Logic.DRfnSigmaPi.weakerThan_iff.mpr fun Γ ↦
      DRfn_weakerThan_provabilityLogicRelativeToOn (h₁ Γ))

theorem provabilityLogicRelativeToOn_eq_S (hU : Consistent U)
    (h : U ⊢* 𝗥𝗳𝗻[IsDisj C (PolarClass C 𝚷)] T) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐒 := by
  have h₁ := S_weakerThan_provabilityLogicRelativeToOn (α := α) h
  have h₂ := Logic.trace_eq_univ_of_A_weakerThan <| (inferInstance : 𝐀 ⪯ 𝐒).trans h₁
  exact Logic.weakerThan_antisymm
    ((provabilityLogicRelativeToOn_weakerThan_S_iff_consistent h₂).mpr hU) h₁

/-- If the consistent theory `U` proves local reflection of `T` for `𝚺ᴬ₁` sentences, then the
provability logic of `T` relative to `U` for realizations in a lattice class is one of six
logics. -/
theorem provabilityLogicRelativeToOn_mem_of_localReflectionOn_Sigma1
    (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) (hU : Consistent U) :
    T.provabilityLogicRelativeToOn U C (α := α) ∈
      ({𝐃, 𝐃𝐑𝚫, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚺𝚷, 𝐒} : Set (Logic α)) := by
  by_cases h₁ : U ⊢* 𝗥𝗳𝗻[PolarClass C 𝚺] T <;> by_cases h₂ : U ⊢* 𝗥𝗳𝗻[PolarClass C 𝚷] T
  · by_cases h₃ : U ⊢* 𝗥𝗳𝗻[IsDisj C (PolarClass C 𝚷)] T
    · simp [provabilityLogicRelativeToOn_eq_S hU h₃]
    · simp [provabilityLogicRelativeToOn_eq_DRfnSigmaPi (Polarity.rec h₁ h₂ ·) h₃]
  · simp [provabilityLogicRelativeToOn_eq_DRfn (Γ := 𝚺) h₁ h₂]
  · simp [provabilityLogicRelativeToOn_eq_DRfn (Γ := 𝚷) h₂ h₁]
  · by_cases h₃ : U ⊢* T.disjLocalReflectionOn C (PolarClass C 𝚷)
    · simp [provabilityLogicRelativeToOn_eq_DRfnDelta h₃ (Polarity.rec h₁ h₂ ·)]
    · simp [provabilityLogicRelativeToOn_eq_D h h₃]

/-! ### Classes closed under negation -/

/-- If the consistent theory `U` proves local reflection of `T` for a lattice class that is closed
under negation, then the provability logic for realizations in the class is `𝐒`. -/
theorem provabilityLogicRelativeToOn_eq_S_of_neg (hU : Consistent U) (hC : ∀ σ, C σ → C (∼σ))
    (h : U ⊢* 𝗥𝗳𝗻[C] T) : T.provabilityLogicRelativeToOn U C (α := α) = 𝐒 := by
  apply provabilityLogicRelativeToOn_eq_S hU
  apply provable_localReflectionOn_isDisj_iff.mpr
  intro σ π hσ hπ
  exact h ⟨_, IsLatticeClass.or hσ (by simpa using hC _ hπ), rfl⟩

/-- If `U` proves local reflection of `T` for `𝚺ᴬ₁` sentences, but not for a lattice class that is
closed under negation, then the provability logic for realizations in the class is `𝐃`. -/
theorem provabilityLogicRelativeToOn_eq_D_of_neg (hC : ∀ σ, C σ → C (∼σ))
    (h : U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T) (h₁ : ¬U ⊢* 𝗥𝗳𝗻[C] T) :
    T.provabilityLogicRelativeToOn U C (α := α) = 𝐃 := by
  apply provabilityLogicRelativeToOn_eq_D h
  contrapose h₁
  exact provable_localReflectionOn_iff.mpr fun σ hσ ↦
    provable_refl_of_disjLocalReflectionOn h₁ hσ (hC σ hσ)

end FFL.ProvabilityLogic
