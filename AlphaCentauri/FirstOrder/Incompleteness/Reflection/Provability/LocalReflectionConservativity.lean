module

public import AlphaCentauri.FirstOrder.Incompleteness.Interpretability
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Provability.IteratedConsistency
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform
public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.FiniteLocalReflection
public import Foundation.FirstOrder.Incompleteness.Reflection.IteratedConsistency
public import Foundation.FirstOrder.Incompleteness.Reflection.Unboundedness

/-!
# Conservativity of local reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment ProvabilityAbstraction

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1]

lemma union_Conω_weakerThan_union_localReflection : T ∪ T.Conω ⪯ T ∪ 𝗥𝗳𝗻 T := by
  apply WeakerThan.ofAxm!
  rintro σ (hσ | ⟨n, rfl⟩)
  · exact by_axm <| Set.mem_union_left _ hσ
  · apply provable_neg_iterate_standardProvability_bot _ n
    rintro _ ⟨σ, -, rfl⟩
    exact by_axm <| Set.mem_union_right _ ⟨σ, trivial, rfl⟩

private lemma height_eq_top_of_consistent_union_Conω (h : Consistent (T ∪ T.Conω)) :
    T.height = ⊤ := by
  apply Provability.height_eq_top_iff.mpr
  intro n hn
  have h₁ : T ∪ T.Conω ⊢ ∼T.standardProvability^[n] ⊥ := by_axm <| Set.mem_union_right _ ⟨n, rfl⟩
  exact h.not_bot <| neg_mdp h₁ <| WeakerThan.pbl hn

variable [𝗜𝚺₁ ⪯ T] {π : ArithmeticSentence}

lemma provable_standardProvability_imp_or_iterate (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π)
    {ρ : ArithmeticSentence} {i : ℕ} (h : T ⊢ ρ 🡒 π ⋎ T.standardProvability^[i] ⊥) :
    T ⊢ T.standardProvability ρ 🡒 π ⋎ T.standardProvability^[i + 1] ⊥ := by
  rw [Function.iterate_succ_apply']
  set 𝔅 := T.standardProvability
  have h₁ : T ⊢ ∼π 🡒 𝔅 (∼π) := WeakerThan.pbl (provable_sigma_one_complete (by simpa using hπ.neg))
  have h₂ : T ⊢ 𝔅 ρ 🡒 𝔅 (∼π 🡒 𝔅^[i] ⊥) := WeakerThan.pbl (𝔅.mono (by cl_prover [h]))
  have h₃ : T ⊢ 𝔅 (∼π 🡒 𝔅^[i] ⊥) 🡒 𝔅 (∼π) 🡒 𝔅 (𝔅^[i] ⊥) := WeakerThan.pbl 𝔅.D2
  generalize 𝔅 ρ = α at *
  generalize 𝔅 (∼π 🡒 𝔅^[i] ⊥) = γ at *
  generalize 𝔅 (∼π) = δ at *
  generalize 𝔅 (𝔅^[i] ⊥) = ε at *
  cl_prover [h₁, h₂, h₃]

/-- `T` together with any `n` instances of the local reflection schema of `T` is
`𝚷ᴬ₁`-conservative over `Tₙ`.
- [AB05, Theorem 29] -/
theorem provable_iterCon_of_provable_localReflection_instances {n : ℕ}
    (φ : Fin n → ArithmeticSentence) (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) :
    T ⊢ ⋀(List.ofFn fun i ↦ T.standardProvability (φ i) 🡒 φ i) 🡒 π → T.iterCon n ⊢ π := by
  intro h
  rcases n with _ | m
  · exact h ⨀ Conj₂_intro (by simp)
  set 𝔅 := T.standardProvability
  have h₁ : T ⊢ (⩕ i : Fin (m + 1), 𝔅.refl (𝔅.collapseSeq π i)) 🡒 π := by
    apply Provability.collapse_localReflection (T₀ := 𝗜𝚺₁) 𝔅 (τ := φ)
    apply C_trans _ h
    apply right_Conj₂_intro
    intro ψ hψ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hψ
    exact left_Uconj_intro (fun i ↦ 𝔅.refl (φ i)) i
  have e (i : ℕ) : T ⊢ 𝔅.collapseSeq π i 🡒 π ⋎ 𝔅^[i] ⊥ := by
    induction i with
    | zero => exact or₁
    | succ i ih =>
      have h₃ := provable_standardProvability_imp_or_iterate hπ ih
      have h₄ : T ⊢ 𝔅^[i] ⊥ 🡒 𝔅^[i + 1] ⊥ := boxBot_monotone i.le_succ
      change T ⊢ _ ⋎ _ 🡒 _
      cl_prover [ih, h₃, h₄]
  have h₂ : T ⊢ ∼π ⋏ ∼𝔅^[m + 1] ⊥ 🡒 ⩕ i : Fin (m + 1), 𝔅.refl (𝔅.collapseSeq π i) := by
    apply right_Uconj_intro
    intro i
    have h₃ := provable_standardProvability_imp_or_iterate hπ (e i)
    have h₄ : T ⊢ 𝔅^[i + 1] ⊥ 🡒 𝔅^[m + 1] ⊥ := boxBot_monotone i.isLt
    change T ⊢ _ ⋏ _ 🡒 𝔅 (𝔅.collapseSeq π i) 🡒 𝔅.collapseSeq π i
    cl_prover [h₃, h₄]
  have h₃ : T.iterCon (m + 1) ⊢ ∼𝔅^[m + 1] ⊥ := by
    have : 𝗜𝚺₁ ⪯ T.iterCon (m + 1) := (inferInstance : 𝗜𝚺₁ ⪯ T).trans (weakerThan_iterCon _)
    exact C_of_E_mp (WeakerThan.pbl (provable_iterCon_iff_not_iterate_standardProvability_bot m))
      ⨀ by_axm (Set.mem_union_right _ rfl)
  exact (weakerThan_iterCon (m + 1)).pbl (by cl_prover [h₁, h₂] : T ⊢ ∼𝔅^[m + 1] ⊥ 🡒 π) ⨀ h₃

lemma iterCon_weakerThan_localReflection (n : ℕ) : T.iterCon n ⪯ T ∪ 𝗥𝗳𝗻 T := by
  have : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻 T :=
    (inferInstance : 𝗜𝚺₁ ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left)
  have hU : T ∪ 𝗥𝗳𝗻 T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
    rintro _ ⟨σ, -, rfl⟩
    exact by_axm (Set.mem_union_right _ ⟨σ, trivial, rfl⟩)
  induction n with
  | zero => exact WeakerThan.ofSubset Set.subset_union_left
  | succ n ih =>
    apply WeakerThan.ofAxm!
    rintro φ (hφ | rfl)
    · exact ih.pbl (by_axm hφ)
    · exact C_of_E_mpr
        (WeakerThan.pbl (provable_iterCon_iff_not_iterate_standardProvability_bot n))
        ⨀ provable_neg_iterate_standardProvability_bot hU (n + 1)

/-- `T ∪ 𝗥𝗳𝗻 T` and `⋃ₙ Tₙ` prove the same `𝚷ᴬ₁` sentences.
- [AB05, Theorem 30] -/
theorem provable_localReflection_iff_provable_iterCon (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) :
    T ∪ 𝗥𝗳𝗻 T ⊢ π ↔ ∃ n, T.iterCon n ⊢ π := by
  constructor
  · intro h
    obtain ⟨⟨s, hs⟩, hsπ⟩ := Theory.compact_add_right h
    have hl (i : Fin s.toList.length) : ∃ τ, T.standardProvability.refl τ = s.toList.get i := by
      obtain ⟨τ, -, hτ⟩ := hs (Finset.mem_toList.mp (List.get_mem _ _))
      use τ
    choose φ hφ using hl
    use s.toList.length
    apply provable_iterCon_of_provable_localReflection_instances φ hπ
    apply C_trans _ hsπ
    apply right_Fconj_intro
    intro σ hσ
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hσ)
    exact left_Conj₂_intro (List.mem_ofFn.mpr ⟨i, hφ i⟩)
  · rintro ⟨n, h⟩
    exact (iterCon_weakerThan_localReflection n).pbl h

lemma union_range_iterCon_consistent_equiv_Conω :
    T ∪ Set.range (fun n ↦ (T.iterCon n).consistent.val) ≊ T ∪ T.Conω := by
  have h (n : ℕ) {S : ArithmeticTheory} (hS : T ⪯ S) :
      S ⊢ (T.iterCon n).consistent.val 🡘 T.standardProvability.conItr (n + 1) :=
    have : 𝗜𝚺₁ ⪯ S := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hS
    WeakerThan.pbl (provable_iterCon_iff_not_iterate_standardProvability_bot n)
  apply Equiv.antisymm
  constructor
  · apply WeakerThan.ofAxm!
    rintro φ (hφ | ⟨n, rfl⟩)
    · exact by_axm (Set.mem_union_left _ hφ)
    · exact C_of_E_mpr (h n (WeakerThan.ofSubset Set.subset_union_left))
        ⨀ by_axm (Set.mem_union_right _ ⟨n + 1, rfl⟩)
  · apply WeakerThan.ofAxm!
    rintro φ (hφ | ⟨_ | n, rfl⟩)
    · exact by_axm (Set.mem_union_left _ hφ)
    · simp [ProvabilityAbstraction.Provability.conItr]
    · exact C_of_E_mp (h n (WeakerThan.ofSubset Set.subset_union_left))
        ⨀ by_axm (Set.mem_union_right _ ⟨n, rfl⟩)

/-- The `𝚷ᴬ₁` sentences provable in `T ∪ 𝗥𝗳𝗻 T` are those which follow in `𝗜𝚺₁` from an iterated
consistency statement of `T`. -/
lemma provable_localReflection_iff_provable_conItr_imp (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) :
    T ∪ 𝗥𝗳𝗻 T ⊢ π ↔ ∃ n, 𝗜𝚺₁ ⊢ T.standardProvability.conItr n 🡒 π := by
  constructor
  · intro h
    obtain ⟨n, h⟩ := (provable_localReflection_iff_provable_iterCon hπ).mp h
    have : 𝗣𝗔⁻ ⪯ T.iterCon n :=
      ((inferInstance : 𝗣𝗔⁻ ⪯ 𝗜𝚺₁).trans inferInstance : 𝗣𝗔⁻ ⪯ T).trans (weakerThan_iterCon n)
    use n + 1
    cl_prover [provable_consistent_imp_of_provable hπ h,
      provable_iterCon_iff_not_iterate_standardProvability_bot (T := T) n]
  · rintro ⟨n, h⟩
    have : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻 T := (inferInstance : 𝗜𝚺₁ ⪯ T).trans inferInstance
    exact WeakerThan.pbl h ⨀ union_Conω_weakerThan_union_localReflection.pbl
      (by_axm <| Set.mem_union_right _ ⟨n, rfl⟩)

/-- Every `𝚷ᴬ₁` sentence provable in `T ∪ 𝗥𝗳𝗻 T` is provable in `𝗜𝚺₁` together with the iterated
consistency statements of `T`.
- [Lin97] -/
theorem union_localReflection_conservative_ISigma1_union_Conω :
    T ∪ 𝗥𝗳𝗻 T ⪯[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗜𝚺₁ ∪ T.Conω := by
  intro π hπ h
  obtain ⟨n, h⟩ := (provable_localReflection_iff_provable_conItr_imp hπ.hierarchy).mp h
  exact WeakerThan.pbl h ⨀ by_axm (Set.mem_union_right _ ⟨n, rfl⟩)

/-- `T` is consistent with local reflection for all sentences if and only if it does not prove its
own `n`-times iterated inconsistency for any `n`. -/
theorem consistent_union_localReflection_iff : Consistent (T ∪ 𝗥𝗳𝗻 T) ↔ T.height = ⊤ := by
  constructor
  · intro h
    exact height_eq_top_of_consistent_union_Conω <|
      h.of_le union_Conω_weakerThan_union_localReflection
  · intro h
    by_contra hC
    obtain ⟨n, hn⟩ := (provable_localReflection_iff_provable_conItr_imp (T := T) (π := ⊥)
      (by simp)).mp <| not_consistent_iff_inconsistent.mp hC _
    apply Provability.height_eq_top_iff.mp h n
    unfold Provability.conItr at hn
    exact WeakerThan.pbl (𝓢 := 𝗜𝚺₁) <| by cl_prover [hn]

theorem consistent_union_Conω_iff : Consistent (T ∪ T.Conω) ↔ T.height = ⊤ :=
  ⟨height_eq_top_of_consistent_union_Conω, fun h ↦
    (consistent_union_localReflection_iff.mpr h).of_le union_Conω_weakerThan_union_localReflection⟩

lemma consistent_union_localReflectionOn_of_height_eq_top (hT : T.height = ⊤)
    (C : ArithmeticSentence → Prop) : Consistent (T ∪ 𝗥𝗳𝗻[C] T) :=
  (consistent_union_localReflection_iff.mpr hT).of_le <|
    union_localReflectionOn_weakerThan_union_localReflection C

lemma consistent_union_localReflectionOn_union_of_height_eq_top (hT : T.height = ⊤)
    (C₁ C₂ : ArithmeticSentence → Prop) : Consistent (T ∪ (𝗥𝗳𝗻[C₁] T ∪ 𝗥𝗳𝗻[C₂] T)) :=
  Set.image_union .. ▸ consistent_union_localReflectionOn_of_height_eq_top hT _

/-- The iterated consistency statements of `T` do not yield local reflection for `𝚺ᴬ₁` sentences. -/
lemma not_provable_localReflectionOn_Sigma1_union_Conω (hC : Consistent (T ∪ T.Conω)) :
    ¬T ∪ T.Conω ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T := by
  obtain ⟨U, _, hU, e⟩ := exists_prenex_axiomatization_turingOmega (T := T)
  exact not_provable_localReflectionOn_union (n := 0) (Γ := 𝚷) hU e hC

/-- The extension of `T` by all iterated consistency statements `Con(Tₙ)` is a proper subtheory of
`T ∪ 𝗥𝗳𝗻 T` if and only if `T` does not prove its own `n`-times iterated inconsistency for any
`n`. -/
theorem iterCon_strictlyWeakerThan_localReflection_iff :
    T ∪ Set.range (fun n ↦ (T.iterCon n).consistent.val) ⪱ T ∪ 𝗥𝗳𝗻 T ↔ T.height = ⊤ := by
  constructor
  · intro h
    apply consistent_union_Conω_iff.mp
    by_contra hC
    apply h.notWT
    have h₁ : T ∪ 𝗥𝗳𝗻 T ⪯ T ∪ T.Conω := ⟨fun φ _ ↦ not_consistent_iff_inconsistent.mp hC φ⟩
    exact h₁.trans union_range_iterCon_consistent_equiv_Conω.symm.le
  · intro hT
    apply swt_of_wt_of_swt union_range_iterCon_consistent_equiv_Conω.le
    constructor
    · exact union_Conω_weakerThan_union_localReflection
    · intro h
      apply not_provable_localReflectionOn_Sigma1_union_Conω (T := T) <|
        consistent_union_Conω_iff.mpr hT
      exact provable_localReflectionOn_iff.mpr fun σ _ ↦
        h.pbl <| by_axm <| Set.mem_union_right _ ⟨σ, trivial, rfl⟩

/-- For a `𝚺ᴬ₁`-sound `T`, the extension of `T` by all iterated consistency statements
`Con(Tₙ)` is a proper subtheory of `T ∪ 𝗥𝗳𝗻 T`.
- [Lin97, §4.1, Theorem 4(a)] -/
lemma iterCon_strictlyWeakerThan_localReflection [T.SoundOnHierarchy 𝚺 1] :
    T ∪ Set.range (fun n ↦ (T.iterCon n).consistent.val) ⪱ T ∪ 𝗥𝗳𝗻 T :=
  iterCon_strictlyWeakerThan_localReflection_iff.mpr <| height_eq_top_of_sigma1_sound T

/-- `𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔` and `⋃ₙ 𝗣𝗔ₙ` prove the same `𝚷ᴬ₁` sentences.
- [AB05, Theorem 30] -/
theorem Peano_provable_localReflection_iff_provable_iterCon (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) :
    𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔 ⊢ π ↔ ∃ n, 𝗣𝗔.iterCon n ⊢ π :=
  provable_localReflection_iff_provable_iterCon hπ

/-- The extension of `𝗣𝗔` by all iterated consistency statements `Con(𝗣𝗔ₙ)` is a proper subtheory
of `𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔`.
- [Lin97, §4.1, Theorem 4(a)] -/
theorem Peano_iterCon_strictlyWeakerThan_localReflection :
    𝗣𝗔 ∪ Set.range (fun n ↦ (𝗣𝗔.iterCon n).consistent.val) ⪱ 𝗣𝗔 ∪ 𝗥𝗳𝗻 𝗣𝗔 :=
  iterCon_strictlyWeakerThan_localReflection_iff.mpr Peano_height_eq_top

/-- Every `𝚷ᴬ₁` sentence provable in `T ∪ 𝗥𝗳𝗻 T` is provable in `𝗣𝗔` together with the iterated
consistency statements of `T`.
- [Lin97] -/
theorem union_localReflection_conservative_Peano_union_Conω :
    T ∪ 𝗥𝗳𝗻 T ⪯[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] 𝗣𝗔 ∪ T.Conω := by
  have : 𝗜𝚺₁ ∪ T.Conω ⪯ 𝗣𝗔 ∪ T.Conω := by
    simpa only [Set.union_comm] using
      Theory.weakerThan_union_right (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔) T.Conω
  intro π hπ h
  exact WeakerThan.pbl <| union_localReflection_conservative_ISigma1_union_Conω π hπ h

section Peano

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗣𝗔 ⪯ T]

/-- `𝗣𝗔` together with the iterated consistency statements of `T` interprets `T ∪ 𝗥𝗳𝗻 T`.
- [Lin97] -/
theorem Peano_union_Conω_interprets_union_localReflection : 𝗣𝗔 ∪ T.Conω ⊳ T ∪ 𝗥𝗳𝗻 T := by
  let _ := Theory.RE.sigma1_presentation (𝗥𝗳𝗻 T)
  have : 𝗜𝚺₁ ⪯ T := (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔).trans inferInstance
  have : 𝗣𝗔 ⪯ T ∪ 𝗥𝗳𝗻 T :=
    (inferInstance : 𝗣𝗔 ⪯ T).trans (WeakerThan.ofSubset Set.subset_union_left)
  exact interpretable_iff_conservative_pi1.mpr union_localReflection_conservative_Peano_union_Conω

end Peano

end FFL.FirstOrder.Arithmetic
