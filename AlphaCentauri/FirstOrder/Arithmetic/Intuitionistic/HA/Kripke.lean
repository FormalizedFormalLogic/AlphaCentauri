module

public import AlphaCentauri.FirstOrder.Tarski.Elementary
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Conservativity
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Decidable
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.NegativeTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.iPeanoMinus.Kripke
public import AlphaCentauri.FirstOrder.Kripke.DirectedSystem
public import AlphaCentauri.FirstOrder.Kripke.WeaklyClassical
public import Foundation.FirstOrder.Arithmetic.Prenex

@[expose] public section
/-!
# Kripke models of `𝗛𝗔`

The classical structure on the domain of any world of a Kripke model of `𝗛𝗔` satisfies every `Π₂`
theorem of `𝗣𝗔`. A world forces a bounded formula exactly when the formula is true in the classical
structure on its domain, and this structure is an elementary substructure, for bounded formulas, of
the one of every later world. The classical structure of a weakly classical world is a model of
`𝗣𝗔`.
-/

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.KripkeStructure

/-- In a Kripke model of `𝗛𝗔`, the classical structure on the domain of every world satisfies every
`Π₂` sentence provable in `𝗣𝗔`.

- [Kha22]
- [Weh96] -/
theorem domainStructure_models_of_peano_pi2 {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗛𝗔)
    (x : K.World) {k : ℕ} {ψ : ArithmeticSemisentence k} (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : 𝗣𝗔 ⊢ ∀¹* ψ) : (K.domainStructure x).toStruc ⊧ ∀¹* ψ := by
  apply Kripke.Structure.domainStructure_models_of_models_toIntuitionistic
  rw [Semiformula.toIntuitionistic_allClosure]
  exact Kripke.Structure.sound_theory (provable_of_peano_pi2 hψ h) hK

/-- In a Kripke model of `𝗛𝗔`, a world forces a bounded formula if and only if the formula is true
in the classical structure on the domain of the world.

- [Kha22]
- [Mar93]
- [vDMKV86] -/
theorem forces_toIntuitionistic_iff_eval {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗛𝗔)
    {x : K.World} {Γ : Polarity} {n : ℕ} {δ : ArithmeticSemisentence n}
    (hδ : ℬ[<, ℒₒᵣ].Hierarchy Γ 0 δ) {bv : Fin n → K.Domain x} :
    x ⊩[fun i ↦ bv i|Empty.elim] δⁱ ↔ δ.Eval (s := K.domainStructure x) bv Empty.elim := by
  have e : (fun i ↦ ((Empty.elim i : K.Domain x) : K.Carrier)) = Empty.elim :=
    Subsingleton.elim _ _
  constructor
  · intro h
    exact Kripke.Structure.Forces.eval_of_toIntuitionistic (by rwa [e])
  · intro h
    rcases Kripke.Structure.Forces.of_allClosure
      (K.sound_theory (provable_toIntuitionistic_or_neg hδ) hK x)
      (bv := fun i ↦ bv i) (fun i ↦ (bv i).property) with h' | h'
    · exact h'
    · have h₁ := Kripke.Structure.Forces.eval_of_toIntuitionistic (φ := ∼δ) (bv := bv)
        (fv := Empty.elim) (by rwa [e])
      rw [LogicalConnective.HomClass.map_neg] at h₁
      exact (h₁ h).elim

/-- In a Kripke model of `𝗛𝗔`, a world forces `∀¹ ∼δ` with `δ` bounded if and only if it forces
the negation of `∃¹ δ`. -/
lemma forces_toIntuitionistic_all_neg_iff {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗛𝗔)
    {x : K.World} {Γ : Polarity} {δ : ArithmeticSemisentence 1} (hδ : ℬ[<, ℒₒᵣ].Hierarchy Γ 0 δ) :
    x ⊩ (∀¹ ∼δ)ⁱ ↔ x ⊩ ∼(∃¹ δ)ⁱ := by
  have h : ∀ y : K.World, ∀ a ∈ K.Domain y,
      y ⊩[![a]|Empty.elim] (∼δ)ⁱ ↔ y ⊮[![a]|Empty.elim] δⁱ := by
    intro y a ha
    have e : (fun i ↦ ((![⟨a, ha⟩] : Fin 1 → K.Domain y) i : K.Carrier)) = ![a] := by
      simp [Matrix.constant_eq_singleton]
    rw [← e, forces_toIntuitionistic_iff_eval hK (by simpa using hδ),
      forces_toIntuitionistic_iff_eval hK hδ, LogicalConnective.HomClass.map_neg]
    rfl
  rw [Semiformula.toIntuitionistic_all, Semiformula.toIntuitionistic_exs,
    Kripke.Structure.Forces.not]
  simp only [Kripke.Structure.Forces.all, Kripke.Structure.Forces.ex, not_exists, not_and]
  exact forall₂_congr fun y _ ↦ forall₂_congr fun a ha ↦ by
    simpa [Matrix.empty_eq, Matrix.constant_eq_singleton] using h y a ha

section

attribute [local instance] Kripke.Structure.domainStructure

variable {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗛𝗔) {x y : K.World} (h : x ≼ y)

include hK h

lemma isElementary_domainEmbedding :
    IsElementary ℬ[<, ℒₒᵣ].Closure (IntuitionisticPeanoMinus.domainEmbedding
      (hK.of_subset Set.subset_union_left) h) := by
  have h₁ : ∀ {k : ℕ} {δ : ArithmeticSemisentence k}, ℬ[<, ℒₒᵣ].Closure δ →
      ∀ u : Fin k → K.Domain x, δ.Eval u Empty.elim →
        δ.Eval (IntuitionisticPeanoMinus.domainEmbedding
          (hK.of_subset Set.subset_union_left) h ∘ u) Empty.elim := by
    intro k δ hδ u h₂
    have hδ' : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 δ := .bounded _ _ _ hδ
    apply (forces_toIntuitionistic_iff_eval hK hδ').mp
    exact ((forces_toIntuitionistic_iff_eval hK hδ').mpr h₂).monotone
      (fun i ↦ (u i).property) (fun i ↦ i.elim) h
  apply IsElementary.of_rew
  intro n k φ hφ ω u
  constructor
  · intro h₂
    by_contra h₃
    have h₄ := h₁ (hφ.rew ω).neg u (by simpa using h₃)
    exact (by simpa using h₄ : ¬_) h₂
  · exact h₁ (hφ.rew ω) u

/-- In a Kripke model of `𝗛𝗔`, the classical structure on the domain of a world is an elementary
substructure, for bounded formulas, of the one of every later world. -/
def domainElementarySubstructure : K.Domain x ≼ₑ[ℒₒᵣ; ℬ[<, ℒₒᵣ].Closure] K.Domain y where
  emb := IntuitionisticPeanoMinus.domainEmbedding (hK.of_subset Set.subset_union_left) h
  isElementary := isElementary_domainEmbedding hK h

end

/-- In a Kripke model of `𝗛𝗔`, a world forces a bounded formula preceded by existential quantifiers
if and only if the formula is true in the classical structure on the domain of the world. -/
theorem forces_toIntuitionistic_exsItr_iff_eval {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗛𝗔)
    {x : K.World} {Γ : Polarity} {n k : ℕ} {δ : ArithmeticSemisentence (n + k)}
    (hδ : ℬ[<, ℒₒᵣ].Hierarchy Γ 0 δ) {bv : Fin n → K.Domain x} :
    x ⊩[fun i ↦ bv i|Empty.elim] (∃¹^[k] δ)ⁱ ↔
      (∃¹^[k] δ).Eval (s := K.domainStructure x) bv Empty.elim := by
  have h₁ : ∀ b : Fin (n + k) → K.Domain x, x ⊩[fun i ↦ b i|Empty.elim] δⁱ ↔
      δ.Eval (s := K.domainStructure x) b Empty.elim :=
    fun _ ↦ forces_toIntuitionistic_iff_eval hK hδ
  clear hδ
  induction k with
  | zero => exact h₁ bv
  | succ k ih =>
    apply ih (δ := ∃¹ δ)
    intro b
    have h₂ : ∀ a : K.Domain x, (fun i : Fin (n + (k + 1)) ↦ ((a :> b) i : K.Carrier)) =
        (a : K.Carrier) :> fun i ↦ (b i : K.Carrier) :=
      fun _ ↦ funext <| Fin.cases rfl fun _ ↦ rfl
    simp [← h₁, h₂]

/-- In a Kripke model of `𝗛𝗔`, a world whose classical structure is a model of `𝗣𝗔` forces a
`𝚺ᴬ₁` formula if and only if the formula is true in this structure. -/
theorem forces_toIntuitionistic_sigma1_iff_eval {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗛𝗔)
    {x : K.World} (hx : (K.domainStructure x).toStruc ⊧* 𝗣𝗔) {n : ℕ} {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {bv : Fin n → K.Domain x} :
    x ⊩[fun i ↦ bv i|Empty.elim] φⁱ ↔ φ.Eval (s := K.domainStructure x) bv Empty.elim := by
  constructor
  · intro h
    apply Kripke.Structure.Forces.eval_of_toIntuitionistic
    rwa [Subsingleton.elim (fun i ↦ ((Empty.elim i : K.Domain x) : K.Carrier)) Empty.elim]
  · intro h
    obtain ⟨ψ, hψ, e⟩ := exists_prenexHierarchy_of_hierarchy 𝗣𝗔 hφ
    obtain ⟨δ, hδ, rfl⟩ := Bounding.PrenexHierarchy.sigma_succ_iff.mp hψ
    have h₁ : 𝗣𝗔 ⊢ ∀¹* ((∃¹ δ) 🡒 φ) := by
      apply Theory.Proof.small_complete
      apply consequence_iff.mpr
      intro M _ _ hM
      have h₂ := models_of_provable hM e
      simp only [models_iff, Semiformula.eval_allClosure] at h₂ ⊢
      intro v
      exact (h₂ v).2
    have h₂ : (∃¹ δ).Eval (s := K.domainStructure x) bv Empty.elim := by
      let _ := K.domainStructure x
      have h₃ := Semiformula.eval_allClosure.mp (models_of_provable hx e) bv
      rw [LogicalConnective.HomClass.map_iff] at h₃
      exact h₃.1 h
    have h₃ := Kripke.Structure.Forces.of_allClosure
      (K.sound_theory (provable_imp_of_peano hφ h₁) hK x)
      (bv := fun i ↦ bv i) (fun i ↦ (bv i).property)
    apply Kripke.Structure.Forces.imply.mp h₃ x (K.rel_refl x)
    exact (forces_toIntuitionistic_exsItr_iff_eval (k := 1) hK hδ.hierarchy).mpr h₂

/-- In a Kripke model of `𝗛𝗔` given by a directed system of structures, the world of a model of `𝗣𝗔`
forces a `𝚺ᴬ₁` sentence if and only if the sentence is true in this model. -/
theorem forces_ofDirectedSystem_sigma1_iff {P : Type*} [Preorder P] [Nonempty P] {M : P → Type*}
    [∀ x, ORingStructure (M x)] {e : ∀ x y, x ≤ y → M x →ₛ[ℒₒᵣ] M y} [DirectedSystem M (e · · ·)]
    (h : Kripke.Structure.ofDirectedSystem e ⊧* 𝗛𝗔)
    {x : (Kripke.Structure.ofDirectedSystem e).World} (hx : (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔)
    {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) : x ⊩ σⁱ ↔ (M x)↓[ℒₒᵣ] ⊧ σ := by
  have h₁ {π : ArithmeticSentence} := Kripke.Structure.ofDirectedSystem.domainStructure_models_iff
    (e := e) (x := x) (σ := π)
  have h₂ := forces_toIntuitionistic_sigma1_iff_eval h (x := x) (bv := ![])
    ⟨fun π hπ ↦ h₁.mpr <| hx.models_set hπ⟩ hσ
  rw [Matrix.empty_eq fun i : Fin 0 ↦ _] at h₂
  exact h₂.trans h₁

/-- In a Kripke model of `𝗛𝗔`, the classical structure on the domain of a weakly classical world is
a model of `𝗣𝗔`.

- [AH02] -/
theorem domainStructure_models_peano_of_isWeaklyClassical {K : Kripke.Structure ℒₒᵣ}
    (hK : K ⊧* 𝗛𝗔) {x : K.World} (hx : K.IsWeaklyClassical x) :
    (K.domainStructure x).toStruc ⊧* 𝗣𝗔 := by
  constructor
  intro σ hσ
  have h : x ⊩ σᴺ := K.sound_theory
    (Peano.provable_iff_doubleNegation_heytingArithmetic.mp (Entailment.by_axm hσ)) hK x
  apply (hx.forces_doubleNegation_iff_eval σ ![]).mp
  rwa [Matrix.empty_eq fun i : Fin 0 ↦ ((![] : Fin 0 → K.Domain x) i : K.Carrier)]

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
