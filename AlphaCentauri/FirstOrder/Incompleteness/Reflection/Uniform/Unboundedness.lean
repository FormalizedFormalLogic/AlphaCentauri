module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma.Finite
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local

/-!
# Unboundedness of uniform reflection

- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment Bootstrapping

variable {S X : ArithmeticTheory} [S.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ S ∪ X] {Γ : Polarity} {n : ℕ}

/-- If `S ∪ X` extends `𝗜𝚺₁` and proves the full uniform reflection of `S`, where `X` consists of
prenex `Γ n` sentences and need not be r.e., then it is inconsistent.
- [Lin97, Theorem 4.2] -/
theorem inconsistent_of_provable_uniformReflection_union
    (hX : ∀ σ ∈ X, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n σ) (h : S ∪ X ⊢* 𝗥𝗙𝗡 S) :
    Inconsistent (S ∪ X) := by
  classical
  have eι := (ISigma.finiteAxiomatizableBy 0).equiv_singleton
  set ι := (ISigma.finiteAxiomatizableBy 0).conj
  -- `φ` says of a prenex `Γ (n + 1)` sentence that it is false if `𝗜𝚺₁` holds. The premise `ι` is
  -- there because `S` alone need not prove anything about partial truth.
  let φ : ArithmeticSemisentence 1 := (Rew.bShift ▹ ι) 🡒 ∼(partialTrue Γ n).val
  have hι : S ∪ X ⊢ ι := (eι.symm.le.trans inferInstance).pbl (by_axm rfl)
  obtain ⟨⟨F, hFX⟩, hF⟩ :=
    Theory.compact_add_right <| K_intro hι <| h ⟨1, φ, trivial, rfl⟩
  replace hF : insert F.conj S ⊢ ι ⋏ S.uniformReflectionSchema φ := deduction_iff.mpr hF
  have hle : insert F.conj S ⪯ S ∪ X := by
    apply WeakerThan.ofAxm!
    rintro σ (rfl | hσ)
    · exact FConj_iff_forall_provable.mpr fun σ hσ ↦ by_axm (Set.mem_union_right _ (hFX hσ))
    · exact by_axm (Set.mem_union_left _ hσ)
  have : 𝗜𝚺₁ ⪯ insert F.conj S := eι.le.trans <| WeakerThan.ofAxm! <| by
    rintro _ rfl
    exact K_left hF
  suffices Inconsistent (insert F.conj S) from this.of_ge hle
  apply inconsistent_insert_of_provable_refl_neg
  obtain ⟨θ, hθ⟩ := exists_prenex_models_iff_of_finite.{0} F.finite_toSet fun σ hσ ↦ hX σ (hFX hσ)
  have h₁ : 𝗜𝚺₁ ⊢ ∼(partialTrue Γ n).val/[⌜θ.succ.val⌝] 🡘 ∼F.conj := by
    have h : 𝗜𝚺₁ ⊢ θ.succ.val 🡘 F.conj := Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
      simpa [models_iff, Semantics.modelsSet_iff, Bounding.Prenex.models_succ] using hθ V
    cl_prover [h, ISigma1.provable_partialTrue_iff θ.succ]
  have e : φ/[⌜θ.succ.val⌝] = ι 🡒 ∼(partialTrue Γ n).val/[⌜θ.succ.val⌝] := by
    have h : (Rew.subst ![(⌜θ.succ.val⌝ : ClosedSemiterm ℒₒᵣ 0)]).comp Rew.bShift = Rew.id := by
      ext x
      · exact x.elim0
      · exact x.elim
    simp [φ, ← TransitiveRewriting.comp_app, h]
  have h₂ : S ⊢ ∼F.conj 🡒 φ/[⌜θ.succ.val⌝] := by
    have hιS : 𝗜𝚺₁ ⪯ insert ι S :=
      eι.le.trans <| WeakerThan.ofSubset <| Set.singleton_subset_iff.mpr <| Set.mem_insert ι S
    have h : S ⊢ ι 🡒 _ := deduction_iff.mp (hιS.pbl h₁)
    rw [e]
    cl_prover [h]
  have h₃ : 𝗜𝚺₁ ⊢ S.uniformReflectionSchema φ 🡒 S.standardProvability.refl (φ/[⌜θ.succ.val⌝]) := by
    simpa [Matrix.constant_eq_singleton] using
      provable_uniformReflectionSchema_imp_refl (T := S) φ ![⌜θ.succ.val⌝]
  have h₄ : insert F.conj S ⊢ φ/[⌜θ.succ.val⌝] 🡒 ∼F.conj := by
    rw [e]
    cl_prover [K_left hF, WeakerThan.pbl (𝓣 := insert F.conj S) h₁]
  exact C_trans (WeakerThan.pbl <| S.standardProvability.mono h₂) <|
    C_trans (WeakerThan.pbl h₃ ⨀ K_right hF) h₄

/-- No consistent extension of `S` by prenex `Γ n` sentences that extends `𝗜𝚺₁` proves the full
uniform reflection of `S`.
- [Lin97, Corollary 4.1] -/
theorem not_provable_uniformReflection_union [Consistent (S ∪ X)]
    (hX : ∀ σ ∈ X, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n σ) : ¬S ∪ X ⊢* 𝗥𝗙𝗡 S :=
  fun h ↦ (inconsistent_of_provable_uniformReflection_union hX h).not_con inferInstance

end FFL.FirstOrder.Arithmetic
