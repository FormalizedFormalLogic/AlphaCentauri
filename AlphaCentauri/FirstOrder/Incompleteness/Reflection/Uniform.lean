module

public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic

/-!
# Reflection

Local and uniform reflection for arithmetic theories.
-/

@[expose] public section

namespace FFL.FirstOrder
namespace Arithmetic

open scoped FFL.FirstOrder.Bounding
open FFL.Entailment ProvabilityAbstraction Bootstrapping.Arithmetic

/-- The full local reflection schema `𝗥𝗳𝗻 T`: local reflection for every sentence.
- [Bek05, §2.1] -/
noncomputable abbrev _root_.FFL.FirstOrder.Theory.fullLocalReflection (T : ArithmeticTheory)
    [T.Presentation 𝚺 1] : Set ArithmeticSentence :=
  𝗥𝗳𝗻[fun _ ↦ True] T

@[inherit_doc]
notation "𝗥𝗳𝗻 " T:max => Theory.fullLocalReflection T

/-- The full uniform reflection schema `𝗥𝗙𝗡 T`: uniform reflection for every formula.
- [Bek05, §2.1] -/
noncomputable abbrev _root_.FFL.FirstOrder.Theory.fullUniformReflection (T : ArithmeticTheory)
    [T.Presentation 𝚺 1] : Set ArithmeticSentence :=
  𝗥𝗙𝗡[fun _ ↦ True] T

@[inherit_doc]
notation "𝗥𝗙𝗡 " T:max => Theory.fullUniformReflection T

open Bootstrapping in
instance (T : ArithmeticTheory) [T.Presentation 𝚺 1] : Theory.RE (𝗥𝗳𝗻 T) := ⟨by
  have h₁ : REPred fun x : ℕ ↦ ∃ p, (ℒₒᵣ).IsSentence p ∧
      imp ℒₒᵣ (subst ℒₒᵣ ?[Arithmetic.numeral p] ⌜(provable T).val⌝) p = x :=
    rePred_iff_sigma1.mpr (by definability)
  have h₂ (σ : ArithmeticSentence) :
      imp ℒₒᵣ (subst ℒₒᵣ ?[Arithmetic.numeral (⌜σ⌝ : ℕ)] ⌜(provable T).val⌝) ⌜σ⌝ =
        ⌜T.standardProvability.refl σ⌝ := by
    simp [Provability.refl, standardProvability_def, provabilityPred, Sentence.quote_def,
      Semiformula.quote_def, Rewriting.emb_subst_eq_subst_coe₁]
  apply (h₁.comp Computable.encode).of_eq
  intro φ
  rw [← Sentence.quote_eq_encode_nat]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨σ, rfl⟩ := hp.sound
    exact ⟨σ, trivial, by simpa [h₂] using h⟩
  · rintro ⟨σ, -, rfl⟩
    exact ⟨⌜σ⌝, by simp, h₂ σ⟩⟩

variable {T S : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {Γ Γ' : Polarity} {s s' : ℕ}

omit [𝗜𝚺₁ ⪯ T] in
instance [ℕ↓[ℒₒᵣ] ⊧* T] (C : ∀ {k : ℕ}, ArithmeticSemisentence k → Prop) :
    ℕ↓[ℒₒᵣ] ⊧* 𝗥𝗙𝗡[C] T := by
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨k, φ, _, rfl⟩
  apply (models_uniformReflectionSchema_iff T φ).mpr
  intro v hv
  have h : Bootstrapping.Provable T
      (⌜(Rew.subst (fun i ↦ ↑(v i)) ▹ φ : ArithmeticSentence)⌝ : ℕ) := by
    rw [← substNumerals_app_quote]
    simpa [natCast_nat] using hv
  have := models_of_provable (M := ℕ) inferInstance (Bootstrapping.Provable.sound h)
  have e (w : Fin 0 → ℕ) (n : ℕ) : (Semiterm.Operator.numeral ℒₒᵣ n).val w = n := by
    simp [Matrix.empty_eq]
  simpa [models_iff, Semiformula.eval_substs, Function.comp_def, e] using this

omit [𝗜𝚺₁ ⪯ T] in
lemma provable_localReflectionOn_iff {C : ArithmeticSentence → Prop} :
    S ⊢* 𝗥𝗳𝗻[C] T ↔ ∀ σ, C σ → S ⊢ T.standardProvability.refl σ :=
  ⟨fun h σ hσ ↦ h ⟨σ, hσ, rfl⟩, fun h _ ⟨σ, hσ, e⟩ ↦ e ▸ h σ hσ⟩

section

omit [𝗜𝚺₁ ⪯ T]

variable [𝗜𝚺₁ ⪯ S] {σ π : ArithmeticSentence}

lemma provable_refl_iff_refl (h₁ : T ⊢ σ 🡘 π) (h₂ : S ⊢ σ 🡘 π) :
    S ⊢ T.standardProvability.refl σ 🡘 T.standardProvability.refl π := by
  have h₃ : S ⊢ T.standardProvability σ 🡘 T.standardProvability π :=
    WeakerThan.pbl <| T.standardProvability.ext h₁
  cl_prover [h₂, h₃]

lemma provable_refl_congr [𝗜𝚺₁ ⪯ T] (e : 𝗜𝚺₁ ⊢ σ 🡘 π) (h : S ⊢ T.standardProvability.refl σ) :
    S ⊢ T.standardProvability.refl π :=
  K_left (provable_refl_iff_refl (WeakerThan.pbl e) (WeakerThan.pbl e)) ⨀ h

lemma provable_refl_and (h₁ : S ⊢ T.standardProvability.refl σ)
    (h₂ : S ⊢ T.standardProvability.refl π) : S ⊢ T.standardProvability.refl (σ ⋏ π) :=
  CK_of_C_of_C (C_trans (WeakerThan.pbl <| T.standardProvability.mono and₁) h₁)
    (C_trans (WeakerThan.pbl <| T.standardProvability.mono and₂) h₂)

/-- Local reflection for `𝚺ᴬ₁` sentences yields local reflection for the implications between
them. -/
lemma provable_refl_imp_of_sigma1 [𝗜𝚺₁ ⪯ T] (h : S ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] T)
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 π) :
    S ⊢ T.standardProvability.refl (σ 🡒 π) := by
  have h₁ : S ⊢ σ 🡒 T.standardProvability σ :=
    WeakerThan.pbl <| provable_sigma_one_complete (T := T) hσ
  have h₂ : S ⊢ T.standardProvability (σ 🡒 π) 🡒 T.standardProvability σ 🡒
      T.standardProvability π := WeakerThan.pbl T.standardProvability.D2
  have h₃ : S ⊢ T.standardProvability π 🡒 π := h ⟨π, hπ, rfl⟩
  dsimp only [Provability.refl]
  generalize T.standardProvability (σ 🡒 π) = ρ, T.standardProvability σ = σ',
    T.standardProvability π = π' at h₁ h₂ h₃ ⊢
  cl_prover [h₁, h₂, h₃]

end

lemma provable_localReflectionOn_of_provable_iff {C C' : ArithmeticSentence → Prop} (hTS : T ⪯ S)
    (h : S ⊢* 𝗥𝗳𝗻[C'] T) (hC : ∀ σ, C σ → ∃ σ', C' σ' ∧ T ⊢ σ 🡘 σ') :
    S ⊢* 𝗥𝗳𝗻[C] T := by
  have : 𝗜𝚺₁ ⪯ S := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTS
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨π, hπ, e⟩ := hC σ hσ
  exact K_right (provable_refl_iff_refl e (hTS.pbl e)) ⨀ h ⟨π, hπ, rfl⟩

lemma provable_localReflectionOn_prenexHierarchy_of_le (hTS : T ⪯ S) (hs : s ≤ s')
    (h : S ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s'] T) :
    S ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s] T :=
  provable_localReflectionOn_of_provable_iff hTS h fun _ hσ ↦
    (hσ.exists_eval_iff_of_le hs).imp fun _ H ↦ ⟨H.1, by
      simpa using provable_iff_of_models_iff.{0} (T := T) (n := 0) fun V _ _ e ↦ by
        simpa [models_iff] using H.2 V e Empty.elim⟩

lemma provable_localReflectionOn_prenexHierarchy_of_lt (hTS : T ⪯ S) (hs : s < s')
    (h : S ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ' s'] T) :
    S ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s] T :=
  provable_localReflectionOn_of_provable_iff hTS h fun _ hσ ↦
    (hσ.exists_eval_iff_of_lt Γ' hs).imp fun _ H ↦ ⟨H.1, by
      simpa using provable_iff_of_models_iff.{0} (T := T) (n := 0) fun V _ _ e ↦ by
        simpa [models_iff] using H.2 V e Empty.elim⟩

lemma provable_localReflectionOn_hierarchy_of_prenexHierarchy_of_BSigma {k : ℕ} [𝗕𝚺k ⪯ T]
    (hTS : T ⪯ S) (h : S ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ k] T) :
    S ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ k] T := by
  apply provable_localReflectionOn_of_provable_iff hTS h
  intro σ hσ
  obtain ⟨σ', e⟩ := exists_prenex_of_hierarchy T hσ
  use σ'.val, ⟨σ', rfl⟩
  simpa using e

omit [𝗜𝚺₁ ⪯ T] in
/-- Local reflection for a class of sentences containing `⊥` proves the consistency of `T`. -/
theorem union_con_weakerThan_union_localReflectionOn {C : ArithmeticSentence → Prop} (hC : C ⊥) :
    T ∪ T.Con ⪯ T ∪ 𝗥𝗳𝗻[C] T :=
  WeakerThan.ofAxm! <| by
    rintro φ (hφ | rfl)
    · exact by_axm (Set.mem_union_left _ hφ)
    · exact T.standardProvability.con_of_localReflection hC

omit [𝗜𝚺₁ ⪯ T] in
lemma union_localReflectionOn_weakerThan_union_localReflection (C : ArithmeticSentence → Prop) :
    T ∪ 𝗥𝗳𝗻[C] T ⪯ T ∪ 𝗥𝗳𝗻 T :=
  WeakerThan.ofSubset <| Set.union_subset_union_right T <|
    T.standardProvability.localReflectionOn_mono fun _ _ ↦ trivial

omit [𝗜𝚺₁ ⪯ T] in
lemma provable_uniformReflectionSchema_of_models {U : ArithmeticTheory} [𝗜𝚺₁ ⪯ U] {k : ℕ}
    (φ : ArithmeticSemisentence k)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], V↓[ℒₒᵣ] ⊧* U →
      ∀ v : Fin k → V, Bootstrapping.Provable T (substNumerals (⌜φ⌝ : V) v) →
        V ⊧/v φ) :
    U ⊢ T.uniformReflectionSchema φ := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ U := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans inferInstance
  apply Arithmetic.complete.{0}
  intro V _ hV
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory hV
  exact (models_uniformReflectionSchema_iff T φ).mpr (h V hV)

lemma weakerThan_union_uniformReflectionOn {U : ArithmeticTheory} (hTU : T ⪯ U)
    {Γ : ∀ {k : ℕ}, ArithmeticSemisentence k → Prop}
    (h : ∀ {k : ℕ} (φ : ArithmeticSemisentence k), Γ φ →
      ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], V↓[ℒₒᵣ] ⊧* U →
        ∀ v : Fin k → V, Bootstrapping.Provable T (substNumerals (⌜φ⌝ : V) v) →
          V ⊧/v φ) :
    T ∪ 𝗥𝗙𝗡[Γ] T ⪯ U := by
  have : 𝗜𝚺₁ ⪯ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hTU
  apply WeakerThan.ofAxm!
  rintro _ (hσ | ⟨k, φ, hφ, rfl⟩)
  · exact hTU.pbl (by_axm hσ)
  · exact provable_uniformReflectionSchema_of_models φ (h φ hφ)

private lemma union_uniformReflectionOn_weakerThan_of_exists_eval_iff
    {C C' : ∀ {k : ℕ}, ArithmeticSemisentence k → Prop}
    (h : ∀ {k : ℕ} (φ : ArithmeticSemisentence k), C φ → ∃ ψ, C' ψ ∧
      ∀ (M : Type) [Tarski.Structure ℒₒᵣ M] [Nonempty M] (e : Fin k → M) (f : Empty → M),
        Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ) :
    T ∪ 𝗥𝗙𝗡[C] T ⪯ T ∪ 𝗥𝗙𝗡[C'] T := by
  apply weakerThan_union_uniformReflectionOn (WeakerThan.ofSubset Set.subset_union_left)
  intro k φ hφ V _ _ hV v hv
  obtain ⟨ψ, hψ, H⟩ := h φ hφ
  have himp : T ⊢ ∀¹* (φ 🡒 ψ) := Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq]
    intro e
    exact (H V e _).mp
  apply (H V v Empty.elim).mpr
  apply (models_uniformReflectionSchema_iff T ψ).mp
    (hV.models_set (Set.mem_union_right _ ⟨k, ψ, hψ, rfl⟩)) v
  exact Bootstrapping.provable_substNumerals_of_provable_imp himp hv

/-- Uniform reflection for prenex `Γ`-formulas of level `s'` proves it for every level `s ≤ s'`. -/
theorem union_uniformReflectionOn_prenexHierarchy_weakerThan_of_le (hs : s ≤ s') :
    T ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s] T ⪯ T ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s'] T :=
  union_uniformReflectionOn_weakerThan_of_exists_eval_iff fun _ hφ ↦ hφ.exists_eval_iff_of_le hs

/-- Uniform reflection for prenex `Γ'`-formulas of level `s'` proves it for prenex `Γ`-formulas
of every level `s < s'`. -/
theorem union_uniformReflectionOn_prenexHierarchy_weakerThan_of_lt (hs : s < s') :
    T ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s] T ⪯ T ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ' s'] T :=
  union_uniformReflectionOn_weakerThan_of_exists_eval_iff fun _ hφ ↦
    hφ.exists_eval_iff_of_lt Γ' hs

end Arithmetic
end FFL.FirstOrder
