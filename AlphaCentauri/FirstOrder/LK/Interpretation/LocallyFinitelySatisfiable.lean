module

public import AlphaCentauri.FirstOrder.LK.Interpretation.Basic
public import AlphaCentauri.FirstOrder.Axiomatizability
public import AlphaCentauri.FirstOrder.LK.Interpretation.NotInterprets
public import AlphaCentauri.FirstOrder.FiniteModel
/-!
# Locally finitely satisfiable theories
-/

@[expose] public section

namespace FFL.FirstOrder

open _root_.FFL.Entailment

namespace Theory

variable {L : Language} {T : Theory L}

/--
`T` is locally finitely satisfiable: every finite subset of `T` has a finite model.
- [Hor11, §3]
- [Hor12, §1]
-/
def LocallyFinitelySatisfiable (T : Theory L) : Prop := ∀ F ⊆ T, F.Finite → F.HasFiniteModel

lemma LocallyFinitelySatisfiable.of_eventually (V : ℕ → Type) [∀ n, Nonempty (V n)]
    [∀ n, Finite (V n)] [∀ n, Tarski.Structure L (V n)]
    (h : ∀ σ ∈ T, ∀ᶠ n in Filter.atTop, (V n)↓[L] ⊧ σ) : T.LocallyFinitelySatisfiable := by
  intro F hF hfin
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finite hfin).mpr fun σ hσ ↦ h σ (hF hσ)).exists
  use V n, inferInstance, inferInstance, inferInstance
  exact models_theory_iff.mpr hn

/--
A locally finitely satisfiable theory without finite models is not finitely axiomatizable.
- [Hor11, §3, Proposition 3.2]
-/
theorem LocallyFinitelySatisfiable.not_finiteAxiomatizable (hT : T.LocallyFinitelySatisfiable)
    (h : ¬T.HasFiniteModel) : ¬FiniteAxiomatizable T := by
  intro hfa
  obtain ⟨F, hFT, hfin, hequiv⟩ := finiteAxiomatizable_iff_exists_finite_subset.mp hfa
  obtain ⟨V, hV, hf, s, hVF⟩ := hT F hFT hfin
  exact h ⟨V, hV, hf, s, models_theory_iff.mpr fun σ hσ ↦
    models_of_provable hVF (hequiv.le.pbl <| by_axm hσ)⟩

end Theory

namespace DirectInterpretation

variable {L₁ L₂ : Language} [L₁.Eq] [L₂.Eq] [L₁.Finite] [L₂.Finite] {T : Theory L₁} [𝗘𝗤 _ ⪯ T]
  {U : Theory L₂} (π : T ⊳ U)

include π

/--
A finitely axiomatizable theory interpreted in `T` is interpreted in a finite subset of `T`.
- [Hor11, §3, Proposition 3.2]
-/
lemma exists_finite_subset (hU : FiniteAxiomatizable U) :
    ∃ F ⊆ T, F.Finite ∧ ∃ _ : 𝗘𝗤 L₁ ⪯ F, Nonempty (F ⊳ U) := by
  have : Fintype ((k : ℕ) × L₂.Func k) := Language.Finite.func
  obtain ⟨S, hS, hUS⟩ := hU
  have : S ⪯ U := hUS.symm.le
  have : U ⪯ S := hUS.le
  let thm {σ : Sentence L₁} (_ : T ⊢ σ) : Sentence L₁ := σ
  let Φ : Theory L₁ := 𝗘𝗤 L₁ ∪ (π.translate '' S ∪
    {thm π.trln.domain_nonempty, thm π.trln.preserve_eq} ∪
    Set.range fun f : (k : ℕ) × L₂.Func k ↦ thm (π.trln.func_defined f.2))
  have hΦ : Φ.Finite := Theory.Eq.finite.union <|
    ((hS.image _).union <| Set.toFinite _).union <| Set.finite_range _
  have : Φ ⪯ T := WeakerThan.ofAxm! <| by
    rintro σ (hσ | (⟨σ, hσ, rfl⟩ | rfl | rfl) | ⟨f, rfl⟩)
    · exact WeakerThan.pbl (𝓢 := 𝗘𝗤 L₁) <| by_axm hσ
    · exact π.sound <| WeakerThan.pbl (𝓢 := S) <| by_axm hσ
    · exact π.trln.domain_nonempty
    · exact π.trln.preserve_eq
    · exact π.trln.func_defined f.2
  obtain ⟨F, hFT, hfin, h⟩ := Theory.exists_finite_subset_weakerThan hΦ this
  have : F ⪯ T := Theory.Proof.weakerThan_of_le hFT
  have : 𝗘𝗤 L₁ ⪯ F := WeakerThan.trans (WeakerThan.ofSubset Set.subset_union_left) h
  let τ : DirectTranslation F L₂ := {
    domain := π.trln.domain
    rel := π.trln.rel
    func := π.trln.func
    domain_nonempty := h.pbl <| by_axm <| by simp [Φ, thm]
    func_defined f := h.pbl <| by_axm <|
      Set.mem_union_right _ <| Set.mem_union_right _ ⟨⟨_, f⟩, rfl⟩
    preserve_eq := h.pbl <| by_axm <| by simp [Φ, thm] }
  have hτ (σ : Sentence L₂) : τ.translate σ = π.translate σ :=
    (τ.ofWeakerThan_translate (T' := T) σ).symm
  let τ' : F ⊳ S :=
    ⟨τ, fun σ hσ ↦ hτ σ ▸ h.pbl (by_axm <| by simp [Φ, Set.mem_image_of_mem _ hσ])⟩
  use F
  and_intros
  · exact hFT
  · exact hfin
  · use inferInstance
    exact ⟨τ'.ofWeakerThanRight⟩

/--
A finitely axiomatizable theory interpreted in a locally finitely satisfiable theory has a finite
model.
- [Hor11, §3, Proposition 3.2]
-/
lemma hasFiniteModel (hT : T.LocallyFinitelySatisfiable) (hU : FiniteAxiomatizable U) :
    U.HasFiniteModel := by
  obtain ⟨F, hF, hfin, _, ⟨τ⟩⟩ := π.exists_finite_subset hU
  obtain ⟨V, _, _, _, _, _⟩ := (hT F hF hfin).exists_eq
  have : Finite (τ.Model V) := .of_injective _ fun _ _ ↦ DirectTranslation.Model.val_inj_iff.mp
  use τ.Model V, inferInstance, inferInstance, inferInstance
  exact τ.model_models_theory inferInstance

/--
A theory interpreted in a locally finitely satisfiable theory is locally finitely satisfiable.
- [Hor11, §3, Theorem 3.3]
-/
theorem locallyFinitelySatisfiable (hT : T.LocallyFinitelySatisfiable) :
    U.LocallyFinitelySatisfiable := by
  intro F hF hfin
  have : F ⪯ U := Theory.Proof.weakerThan_of_le hF
  exact π.ofWeakerThanRight.hasFiniteModel hT <| .of_finite hfin

omit π in
/--
A locally finitely satisfiable theory interprets no finitely axiomatizable theory without finite
models.
- [Hor11, §3, Proposition 3.2]
-/
theorem notInterprets_of_not_hasFiniteModel (hT : T.LocallyFinitelySatisfiable)
    (hU : FiniteAxiomatizable U) (h : ¬U.HasFiniteModel) : T ⋫ U :=
  ⟨fun π ↦ h <| π.hasFiniteModel hT hU⟩

end DirectInterpretation

end FFL.FirstOrder
