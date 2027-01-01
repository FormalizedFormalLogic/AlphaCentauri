module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.DepthReflection
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.SolovayFunction
public import AlphaCentauri.IntuitionisticProvabilityLogic.TNNIL

/-!
# The Solovay function is constant

In the standard model the Solovay function never leaves the root, and `𝗛𝗔` proves that
`boxConj K Γ x` is provable under the realization of the function once the function has reached `x`.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.SolovayFunction

open Entailment FirstOrder FirstOrder.Arithmetic FirstOrder.Arithmetic.Bootstrapping
  FirstOrder.Arithmetic.Bootstrapping.Arithmetic FirstOrder.Arithmetic.HeytingArithmetic
  FirstOrder.ProvabilityAbstraction Kripke Kripke.Model
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {κ α : Type*} {K : Model κ α} [K.IsFiniteTree] [DecidableEq α] {Γ : FormulaFinset α}
  {x y : K.World}

/-! ### Refuted worlds in a model of `𝗜𝚺₁` -/

section walk

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n m : V}

lemma IsLimit.exists_walk_eq (h : IsLimit Γ V x) : ∃ n : V, walk K Γ n = x :=
  h.imp fun n hn ↦ hn n le_rfl

lemma exists_movesTo (h : n ≤ m) (hn : walk K Γ n ≠ x) (hm : walk K Γ m = x) :
    ∃ k, n ≤ k ∧ MovesTo Γ k x := by
  have hd : 𝚺ᴬ₁-Predicate fun m : V ↦ n ≤ m ∧ (code K (walk K Γ m) : V) = code K x := by
    simp only [← walkAt_refutations]
    definability
  obtain ⟨m, ⟨hnm, hm⟩, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 hd
    ⟨h, by rw [hm]⟩
  replace hm : walk K Γ m = x := by simpa using hm
  rcases zero_or_succ m with rfl | ⟨k, rfl⟩
  · obtain rfl : n = 0 := by simpa using hnm
    exact (hn hm).elim
  have hnk : n ≤ k := by
    apply lt_succ_iff_le.mp
    apply lt_of_le_of_ne hnm
    rintro rfl
    exact hn hm
  use k, hnk
  rcases walk_succ_eq_or (K := K) (Γ := Γ) k with h' | h'
  · exact (hmin k (by simp) ⟨hnk, by simp [← h', hm]⟩).elim
  · exact hm ▸ h'

@[grind →]
lemma MovesTo.worldRank_le (h : MovesTo Γ n x) : worldRank K Γ x (n + 1) ≤ n + 1 := by
  rcases h with ⟨-, -, h⟩ | ⟨-, -, -, -, h, -⟩
  · exact h
  · exact h.trans le_self_add

/-- If the Solovay function reaches a world `x` other than the root, `∼(world K Γ x)ⁱ` is provable
in `𝗛𝗔`.

- [AM18] -/
theorem fefermanProvableᵢ_neg_world_of_walk_eq (hx : x ≠ K.root) (hn : walk K Γ n = x) :
    FefermanProvableᵢ isAxiom.val (⌜∼(world K Γ x)ⁱ⌝ : V) := by
  obtain ⟨k, -, hk⟩ := exists_movesTo (n := 0) (by simp) (by simpa using hx.symm) hn
  have h := fefermanProvableAtᵢ_iff_exists_depthDerivableAtᵢ (φ := ∼(world K Γ x)ⁱ)
    (v := (![] : Fin 0 → V))
  simp only [FefermanProvableAtᵢ.zero_iff, DepthDerivableAtᵢ.zero_iff] at h
  exact h.mpr ⟨_, depthDerivableᵢ_worldRank hk.worldRank_le⟩

variable [K.IsPerfect]

private lemma depthDerivableᵢ_neg_world_of_isLimit (hn : walk K Γ n = x) (hxy : x ≠ y)
    (h : ¬x ⊏ y) (hy : IsLimit Γ V y) :
    DepthDerivableᵢ n {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜∼(world K Γ y)ⁱ⌝ := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨k, hk, hk'⟩ :=
    exists_movesTo (le_max_left n m) (hn.trans_ne hxy) (hm _ (le_max_right n m))
  apply (depthDerivableᵢ_worldRank hk'.worldRank_le).mono
  rcases hk' with ⟨-, h', -⟩ | ⟨-, -, -, -, -, h'⟩
  · exact (h <| K.mRel_of_iRel_mRel (hn ▸ walk_iRel_walk hk) h').elim
  · by_contra! hr
    exact h <| K.mRel_of_iRel_mRel (hn ▸ walk_iRel_walk hr.le) h'

private lemma provable_imp_imp_of_and {n : ℕ} {φ ψ χ ρ : Semisentenceᵢ ℒₒᵣ n}
    (h : 𝗛𝗔 ⊢ ∀¹* (φ ⋏ ψ 🡒 χ)) : 𝗛𝗔 ⊢ ∀¹* ((χ 🡒 ρ) 🡒 φ 🡒 ψ 🡒 ρ) := by
  rw [Theoryᵢ.provable_allClosure_imp_iff_kripke] at h ⊢
  intro K hK x bv hbv h₁ y hy h₂ z hz h₃
  exact h₁ z (K.rel_trans hy hz) <|
    h K hK z bv (fun i ↦ K.domain_monotone (K.rel_trans hy hz) (hbv i))
      ⟨h₂.monotone (fun i ↦ K.domain_monotone hy (hbv i)) (by simp) hz, h₃⟩

/-- If the Solovay function reaches `x` and not `x ⊏ y` for another world `y`, then
`∼(world K Γ y)ⁱ` is provable in `𝗛𝗔`.

- [AM18] -/
theorem fefermanProvableᵢ_neg_world_of_not_mRel (hn : walk K Γ n = x) (hxy : x ≠ y)
    (h : ¬x ⊏ y) : FefermanProvableᵢ isAxiom.val (⌜∼(world K Γ y)ⁱ⌝ : V) := by
  have h₁ : 𝗛𝗔 ⊢ ∀¹* ((walkEq K Γ x).valⁱ ⋏
      (Rew.bShift ▹ limit K Γ y : ArithmeticSemisentence 1)ⁱ 🡒
        depthDerivabilityAt ⊤ (∼(world K Γ y)ⁱ)) :=
    provable_imp_of_models (k := 1) (φ := (walkEq K Γ x).val ⋏ Rew.bShift ▹ limit K Γ y)
      hierarchy_depthDerivableAtᵢ fun M _ _ v h' ↦ by
        have h' : walk K Γ (v 0) = x ∧ IsLimit Γ M y := by
          simpa [Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq] using h'
        rw [models_depthDerivableAtᵢ_iff, DepthDerivableAtᵢ.zero_iff]
        exact depthDerivableᵢ_neg_world_of_isLimit h'.1 hxy h h'.2
  have h₂ := (FefermanProvableAtᵢ.of_allClosure
    (.of_presentation <| provable_imp_imp_of_and h₁) ![n]).mp <|
      fefermanProvableAtᵢ_depthDerivabilityAt_top_imply _ ![n]
  have h₃ := h₂.mp <| FefermanProvableAtᵢ.of_models_sigma1
    (fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔)) (walkEq K Γ x).sigma_prop ![n] <| by
      simpa using hn
  rw [Semiformula.toIntuitionistic_rew, ← LogicalConnective.HomClass.map_imply] at h₃
  have h₄ : 𝗛𝗔 ⊢ ((limit K Γ y)ⁱ 🡒 ∼(world K Γ y)ⁱ) 🡒 ∼(world K Γ y)ⁱ := by
    rw [world, toIntuitionistic_worldOf]
    int_prover
  exact (fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔) _ h₄).mp <|
    FefermanProvableAtᵢ.bShift_iff.mp h₃

end walk

/-! ### Reaching a world, in `𝗛𝗔` -/

section visit

private lemma provable_limit_imp_visit (x : K.World) : 𝗛𝗔 ⊢ (limit K Γ x)ⁱ 🡒 (visit K Γ x)ⁱ :=
  provable_imp_of_models (k := 0) (by simp [visitOf]) fun _ _ _ _ h ↦
    (models_visit_iff K Γ).mpr ((models_limit_iff K Γ).mp h).exists_walk_eq

private lemma provable_visit_imp_standardProvability_visit (x : K.World) :
    𝗛𝗔 ⊢ (visit K Γ x)ⁱ 🡒 𝗛𝗔.standardProvability (visit K Γ x)ⁱ :=
  provable_imp_fefermanProvability _ (by simp [visitOf])

/-- If `x` is not the root, then `𝗛𝗔` proves from `visit K Γ x` that it refutes `world K Γ x`.

- [AM18] -/
theorem provable_visit_imp_standardProvability_neg_world (hx : x ≠ K.root) :
    𝗛𝗔 ⊢ (visit K Γ x)ⁱ 🡒 𝗛𝗔.standardProvability (∼(world K Γ x)ⁱ) := by
  rw [fefermanProvability_apply]
  exact provable_imp_of_models (k := 0) (ψ := fefermanProvabilityPredᵢ isAxiom.val _)
    (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 _) fun M _ _ v h ↦ by
      obtain ⟨n, hn⟩ := (models_visit_iff K Γ).mp h
      simpa using fefermanProvableᵢ_neg_world_of_walk_eq hx hn

variable [K.IsPerfect]

/-- If `x ≠ y` and not `x ⊏ y`, then `𝗛𝗔` proves from `visit K Γ x` that it refutes `world K Γ y`.

- [AM18] -/
theorem provable_visit_imp_standardProvability_neg_world_of_not_mRel (hxy : x ≠ y)
    (h : ¬x ⊏ y) : 𝗛𝗔 ⊢ (visit K Γ x)ⁱ 🡒 𝗛𝗔.standardProvability (∼(world K Γ y)ⁱ) := by
  rw [fefermanProvability_apply]
  exact provable_imp_of_models (k := 0) (ψ := fefermanProvabilityPredᵢ isAxiom.val _)
    (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 _) fun M _ _ v h' ↦ by
      obtain ⟨n, hn⟩ := (models_visit_iff K Γ).mp h'
      simpa using fefermanProvableᵢ_neg_world_of_not_mRel hn hxy h

private lemma provable_imp_standardProvability_visit_imp {σ : Sentenceᵢ ℒₒᵣ}
    (h₁ : 𝗛𝗔 ⊢ σ 🡒 𝗛𝗔.standardProvability (∼(world K Γ x)ⁱ))
    (h₂ : ∀ y, x ≼ y → x ≠ y → ¬x ⊏ y → 𝗛𝗔 ⊢ σ 🡒 𝗛𝗔.standardProvability (∼(limit K Γ y)ⁱ))
    (h₃ : ∀ y, x ⊏ y → 𝗛𝗔 ⊢ (visit K Γ y)ⁱ 🡒
      (boxConj K Γ x).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability) :
    𝗛𝗔 ⊢ σ 🡒 𝗛𝗔.standardProvability ((visit K Γ x)ⁱ 🡒 𝗛𝗔.standardProvability
      ((boxConj K Γ x).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability) 🡒
        (boxConj K Γ x).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability) := by
  classical
  obtain ⟨π, hπ, eπ⟩ : ∃ π, world K Γ x = limit K Γ x ⋏ π ∧ πⁱ = 𝗛𝗔.standardProvability
      ((boxConj K Γ x).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability) :=
    ⟨_, rfl, (fefermanProvability_apply _).symm⟩
  rw [← eπ]
  generalize (boxConj K Γ x).interpret (realization K Γ).toRealization
    𝗛𝗔.standardProvability = ρ at *
  let s : Finset K.World := (Set.toFinite {y | x ≼ y ∧ x ≠ y ∧ ¬x ⊏ y}).toFinset
  let t : Finset K.World := (Set.toFinite {y | x ⊏ y}).toFinset
  have h₄ : 𝗣𝗔 ⊢ ∼(world K Γ x ⋎ ⩖ y ∈ s, limit K Γ y) 🡒 visit K Γ x ⋏ π 🡒
      ⩖ y ∈ t, visit K Γ y :=
    weakening inferInstance <| complete 𝗜𝚺₁ _ fun (M : Type) _ _ ↦ by
      rw [hπ]
      suffices (¬IsLimit Γ M x ∨ ¬M↓[ℒₒᵣ] ⊧ π) →
          (∀ y, x ≼ y → x ≠ y → ¬x ⊏ y → ¬IsLimit Γ M y) →
            ∀ n : M, walk K Γ n = x → M↓[ℒₒᵣ] ⊧ π → ∃ n : M, x ⊏ walk K Γ n by
        simpa [models_iff, s, t]
      intro h₁ h₂ n hn hπ
      obtain ⟨y, hy, h⟩ := exists_isLimit (K := K) (Γ := Γ) n
      by_cases h₃ : x ⊏ y
      · obtain ⟨m, rfl⟩ := h.exists_walk_eq
        exact ⟨m, h₃⟩
      · grind
  have h₅ : 𝗛𝗔 ⊢ σ 🡒 𝗛𝗔.standardProvability (∼(world K Γ x ⋎ ⩖ y ∈ s, limit K Γ y)ⁱ) := by
    rw [Semiformula.toIntuitionistic_or, Semiformula.toIntuitionistic_disj']
    apply Provabilityᵢ.provable_imp_pr_neg_or h₁
    apply Provabilityᵢ.provable_imp_pr_neg_disj'
    intro y hy
    obtain ⟨h₅, h₆, h₇⟩ : x ≼ y ∧ x ≠ y ∧ ¬x ⊏ y := by simpa [s] using hy
    exact h₂ y h₅ h₆ h₇
  have h₆ : 𝗛𝗔 ⊢ (⩖ y ∈ t, visit K Γ y)ⁱ 🡒 ρ := by
    rw [Semiformula.toIntuitionistic_disj']
    exact left_Fdisj'_intro _ _ fun y hy ↦ h₃ y (by simpa [t] using hy)
  apply C_trans h₅
  apply C_trans <| provable_standardProvability_imp_of_peano_neg_imp (by simp [visitOf]) h₄
  apply 𝗛𝗔.standardProvability.mono
  rw [Semiformula.toIntuitionistic_and]
  exact C_trans (CCC_of_C_right h₆) (K_left ECKCC)

private lemma provable_visit_imp_imp_of_limit_imp_neg {σ : ArithmeticSentence} {ρ : Sentenceᵢ ℒₒᵣ}
    (h₁ : 𝗛𝗔 ⊢ (limit K Γ x)ⁱ 🡒 ∼σⁱ)
    (h₂ : ∀ y, x ≼ y → x ≠ y → 𝗛𝗔 ⊢ (visit K Γ y)ⁱ 🡒 σⁱ 🡒 ρ) :
    𝗛𝗔 ⊢ (visit K Γ x)ⁱ 🡒 σⁱ 🡒 ρ := by
  classical
  let s : Finset K.World := (Set.toFinite {y | x ≼ y ∧ x ≠ y}).toFinset
  have h₃ : 𝗛𝗔 ⊢ (visit K Γ x ⋏ σ)ⁱ 🡒 (⩖ y ∈ s, visit K Γ y)ⁱ := by
    apply provable_imp_of_peano (k := 0) (by simp [visitOf])
    apply complete 𝗣𝗔
    intro (M : Type) _ hM
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁ 𝗣𝗔 inferInstance
    have h₄ : IsLimit Γ M x → ¬M↓[ℒₒᵣ] ⊧ σ := by
      simpa [FirstOrder.models_iff] using HeytingArithmetic.models_toClassical_of_provable h₁ hM
    suffices ∀ n : M, walk K Γ n = x → M↓[ℒₒᵣ] ⊧ σ →
        ∃ n : M, x ≼ walk K Γ n ∧ x ≠ walk K Γ n by
      simpa [FirstOrder.models_iff, s]
    intro n hn hσ
    obtain ⟨y, hy, hl⟩ := exists_isLimit (K := K) (Γ := Γ) n
    obtain ⟨m, rfl⟩ := hl.exists_walk_eq
    use m, hn ▸ hy
    intro h
    exact h₄ (h ▸ hl) hσ
  have h₄ : 𝗛𝗔 ⊢ (⩖ y ∈ s, visit K Γ y)ⁱ 🡒 σⁱ 🡒 ρ := by
    rw [Semiformula.toIntuitionistic_disj']
    apply left_Fdisj'_intro
    intro y hy
    obtain ⟨h₄, h₅⟩ : x ≼ y ∧ x ≠ y := by simpa [s] using hy
    exact h₂ y h₄ h₅
  have h₅ := C_trans h₃ h₄
  rw [Semiformula.toIntuitionistic_and] at h₅
  int_prover [h₅]

section

variable [K.IsNeat] (h : ∀ y, x ≼ y → ∀ z, y ⊏ z → 𝗛𝗔 ⊢ (visit K Γ z)ⁱ 🡒
  (boxConj K Γ y).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability)

include h

private lemma provable_visit_imp_standardProvability_neg_limit (h₁ : x ≼ y) (h₂ : x ≠ y)
    (h₃ : ¬x ⊏ y) : 𝗛𝗔 ⊢ (visit K Γ x)ⁱ 🡒 𝗛𝗔.standardProvability (∼(limit K Γ y)ⁱ) := by
  induction y using (wellFounded_iRel_ne (K := K)).induction with
  | h y ih =>
    have h₄ := provable_visit_imp_standardProvability_neg_world_of_not_mRel (Γ := Γ) h₂ h₃
    have h₅ := by
      apply provable_imp_standardProvability_visit_imp h₄ _ (h y h₁)
      intro z h₅ h₆ h₇
      apply ih z ⟨h₅, h₆⟩ (K.iRel_trans h₁ h₅)
      · rintro rfl
        exact h₂ <| Std.Antisymm.antisymm (r := K.IRel) _ _ h₁ h₅
      · grind
    have h₆ := C_trans (C_trans h₅ 𝗛𝗔.standardProvability.D3) <| 𝗛𝗔.standardProvability.mono <|
      Provabilityᵢ.formalized_löb_theorem_of_imp_pr <|
        provable_visit_imp_standardProvability_visit (Γ := Γ) y
    have h₇ := provable_limit_imp_visit (Γ := Γ) y
    rw [world, toIntuitionistic_worldOf] at h₄
    generalize 𝗛𝗔.standardProvability ((boxConj K Γ y).interpret (realization K Γ).toRealization
      𝗛𝗔.standardProvability) = ψ at *
    generalize (visit K Γ y)ⁱ = φ at *
    generalize (limit K Γ y)ⁱ = χ at *
    have h₈ : 𝗛𝗔 ⊢ (φ 🡒 ψ) 🡒 ∼(χ ⋏ ψ) 🡒 ∼χ := by int_prover [h₇]
    exact mdp₁ (C_trans h₆ <| C_trans (𝗛𝗔.standardProvability.mono h₈)
      𝗛𝗔.standardProvability.D2) h₄

private lemma provable_visit_imp_standardProvability_boxConj_of_forall (hx : x ≠ K.root) :
    𝗛𝗔 ⊢ (visit K Γ x)ⁱ 🡒 𝗛𝗔.standardProvability
      ((boxConj K Γ x).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability) := by
  have h₁ := provable_imp_standardProvability_visit_imp
    (provable_visit_imp_standardProvability_neg_world hx)
    (fun y ↦ provable_visit_imp_standardProvability_neg_limit h) (h x (K.iRel_refl x))
  exact mdp₁ (C_trans h₁ <| Provabilityᵢ.formalized_löb_theorem_of_imp_pr <|
    provable_visit_imp_standardProvability_visit x) C_id

end

end visit

/-! ### The interpretations of the subformulas -/

section main

variable [K.IsPerfect] [K.IsNeat]
  (h₁ : ∀ {x : K.World} {B : Formula α}, B ∈ Γ.subfmls → B.IsTNNIL → ¬World.Forces K x (□B) →
    𝗛𝗔 ⊢ (limit K Γ x)ⁱ 🡒 ∼𝗛𝗔.standardProvability
      (B.interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability))

include h₁

omit [K.IsNeat] in
/-- If all implications of `A` are inside boxes and `x` does not force `A`, then `𝗛𝗔` refutes the
interpretation of `A` from `limit K Γ x`.

- [AM18] -/
theorem provable_limit_imp_not_interpret {A : Formula α} (hA : A ∈ Γ.subfmls) (hT : A.IsTNNIL)
    (hm : A.ImpModalized) (h : ¬World.Forces K x A) :
    𝗛𝗔 ⊢ (limit K Γ x)ⁱ 🡒
      ∼A.interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability := by
  classical
  induction A with
  | atom a =>
    exact CK_iff_CC.mp <| provable_imp_of_models (k := 0) (φ := limit K Γ x ⋏
      ⩖ y ∈ (Set.toFinite {y : K.World | K y a}).toFinset, visit K Γ y) (ψ := ⊥) (by simp)
        fun M _ _ v h' ↦ by
          obtain ⟨⟨n, hn⟩, y, hy, m, rfl⟩ :
              IsLimit Γ M x ∧ ∃ y, K y a ∧ ∃ n : M, walk K Γ n = y := by
            simpa using h'
          have h₂ := walk_iRel_walk (K := K) (Γ := Γ) (le_max_right n m)
          exact h <| K.val_persistent (hn _ (le_max_left n m) ▸ h₂) hy
  | falsum => exact dhyp C_id
  | and A B ihA ihB =>
    have h₂ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_and_left
    have h₃ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_and_right
    by_cases h' : World.Forces K x A
    · exact C_trans (ihB h₃ hT.2 hm.2 fun h'' ↦ h ⟨h', h''⟩) (contra and₂)
    · exact C_trans (ihA h₂ hT.1 hm.1 h') (contra and₁)
  | or A B ihA ihB =>
    have h₂ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_or_left
    have h₃ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_or_right
    exact mdp₁ (C_trans (ihA h₂ hT.1 hm.1 fun h' ↦ h <| .inl h') or₃)
      (ihB h₃ hT.2 hm.2 fun h' ↦ h <| .inr h')
  | imp A B => exact (Formula.not_impModalized_imp hm).elim
  | box A => exact h₁ (FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_box) hT h

private lemma provable_visit_imp_interpret_of_forall
    (h : ∀ y, x ≼ y → ∀ z, y ⊏ z → 𝗛𝗔 ⊢ (visit K Γ z)ⁱ 🡒
      (boxConj K Γ y).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability)
    (hx : x ≠ K.root) {A : Formula α} (hA : A ∈ Γ.subfmls) (hT : A.IsTNNIL)
    (hf : World.Forces K x A) :
    𝗛𝗔 ⊢ (visit K Γ x)ⁱ 🡒
      A.interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability := by
  induction x using (wellFounded_iRel_ne (K := K)).induction generalizing A with
  | h x ihx =>
  induction A with
  | atom a =>
    exact provable_imp_of_models (k := 0) (φ := visit K Γ x) (by simp [visitOf])
      fun M _ _ v h' ↦ by
        obtain ⟨n, hn⟩ := (models_visit_iff K Γ).mp h'
        suffices ∃ y, K y a ∧ ∃ n : M, walk K Γ n = y by simpa
        exact ⟨x, hf, n, hn⟩
  | falsum => exact (World.not_forces_bot hf).elim
  | and A B ihA ihB =>
    have h₂ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_and_left
    have h₃ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_and_right
    exact CK_of_C_of_C (ihA h₂ hT.1 hf.1) (ihB h₃ hT.2 hf.2)
  | or A B ihA ihB =>
    have h₂ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_or_left
    have h₃ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_or_right
    rcases hf with hf | hf
    · exact C_trans (ihA h₂ hT.1 hf) or₁
    · exact C_trans (ihB h₃ hT.2 hf) or₂
  | imp A B _ ihB =>
    have h₂ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_imp_left
    have h₃ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_imp_right
    by_cases h' : World.Forces K x A
    · exact C_trans (ihB h₃ hT.2.2 (hf x (K.iRel_refl x) h')) implyK
    · obtain ⟨σ, -, e⟩ := Formula.exists_sigma1_interpret_eq (T := 𝗛𝗔) (realization K Γ) hT.1
      have h₄ := provable_limit_imp_not_interpret h₁ h₂ hT.2.1 hT.1 h'
      change 𝗛𝗔 ⊢ _ 🡒 A.interpret _ _ 🡒 _
      rw [e] at h₄ ⊢
      apply provable_visit_imp_imp_of_limit_imp_neg h₄
      intro y hy hn
      rw [← e]
      apply ihx y ⟨hy, hn⟩ (fun z hz ↦ h z <| K.iRel_trans hy hz) _ hA hT (hf.mono hy)
      rintro rfl
      exact hx <| Std.Antisymm.antisymm (r := K.IRel) _ _ hy (root_iRel x)
  | box A =>
    have h₂ : 𝐢𝐆𝐋 ⊢ boxConj K Γ x 🡒 A := by
      classical
      exact left_Fconj_intro <| Finset.mem_filter.mpr ⟨FormulaFinset.mem_prebox.mpr hA, hf⟩
    exact C_trans (provable_visit_imp_standardProvability_boxConj_of_forall h hx) <|
      𝗛𝗔.standardProvability.mono <| Logic.iGL.arithmetical_soundness h₂

variable (hΓ : ∀ A ∈ Γ, A.IsTNNILBox)

include hΓ

private lemma provable_visit_imp_interpret_boxConj_of_mRel (hxy : x ⊏ y) :
    𝗛𝗔 ⊢ (visit K Γ y)ⁱ 🡒
      (boxConj K Γ x).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability := by
  induction x using (wellFounded_iRel_ne (K := K)).induction generalizing y with
  | h x ih =>
    have h₂ : x ≼ y := IsPerfect.iRel_of_mRel hxy
    have h₃ {z} (hz : y ≼ z) : x ≠ z := by
      rintro rfl
      exact (ConverseWellFounded.irrefl (r := K.MRel)).irrefl y <| K.mRel_of_iRel_mRel hz hxy
    rw [boxConj, Formula.interpret_conj]
    apply right_Fconj'_intro
    intro B hB
    simp only [Finset.mem_filter, FormulaFinset.mem_prebox] at hB
    obtain ⟨A, hA, hBA⟩ := Finset.mem_biUnion.mp hB.1
    apply provable_visit_imp_interpret_of_forall h₁ (fun z hz _ ↦ ih z ⟨K.iRel_trans h₂ hz, h₃ hz⟩)
      _ (FormulaFinset.mem_subfmls_subfmls hB.1 Formula.mem_subfmls_box)
      ((hΓ A hA).of_mem_subfmls hBA) (hB.2 y hxy)
    rintro rfl
    exact h₃ (K.iRel_refl _) <| Std.Antisymm.antisymm (r := K.IRel) _ _ h₂ (root_iRel x)

open Classical in
/-- `𝗛𝗔` proves the interpretation of `boxConj K Γ x` from the disjunction of `visit K Γ y` for the
worlds `y` with `x ⊏ y`.

- [AM18] -/
theorem provable_disj_visit_imp_interpret_boxConj (x : K.World) :
    𝗛𝗔 ⊢ (⩖ y ∈ (Set.toFinite {y | x ⊏ y}).toFinset, visit K Γ y)ⁱ 🡒
      (boxConj K Γ x).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability := by
  rw [Semiformula.toIntuitionistic_disj']
  exact left_Fdisj'_intro _ _ fun y hy ↦
    provable_visit_imp_interpret_boxConj_of_mRel h₁ hΓ (by simpa using hy)

/-- If `x` is not the root, then `𝗛𝗔` proves from `visit K Γ x` that the interpretation of
`boxConj K Γ x` is provable in `𝗛𝗔`.

- [AM18] -/
theorem provable_visit_imp_standardProvability_boxConj (hx : x ≠ K.root) :
    𝗛𝗔 ⊢ (visit K Γ x)ⁱ 🡒 𝗛𝗔.standardProvability
      ((boxConj K Γ x).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability) :=
  provable_visit_imp_standardProvability_boxConj_of_forall
    (fun _ _ _ ↦ provable_visit_imp_interpret_boxConj_of_mRel h₁ hΓ) hx

/-- If `x` is not the root and forces `B`, then `𝗛𝗔` proves the interpretation of `B` from
`visit K Γ x`.

- [AM18] -/
theorem provable_visit_imp_interpret (hx : x ≠ K.root) {B : Formula α} (hB : B ∈ Γ.subfmls)
    (hT : B.IsTNNIL) (h : World.Forces K x B) :
    𝗛𝗔 ⊢ (visit K Γ x)ⁱ 🡒
      B.interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability :=
  provable_visit_imp_interpret_of_forall h₁
    (fun _ _ _ ↦ provable_visit_imp_interpret_boxConj_of_mRel h₁ hΓ) hx hB hT h

/-- In the standard model the Solovay function never leaves the root.

- [AM18] -/
theorem walk_eq_root (n : ℕ) : walk K Γ n = K.root := by
  obtain ⟨x, hnx, hl⟩ := exists_isLimit (K := K) (Γ := Γ) n
  obtain ⟨m, hm⟩ := hl.exists_walk_eq
  suffices x = K.root from Std.Antisymm.antisymm (r := K.IRel) _ _ (this ▸ hnx) (root_iRel _)
  by_contra hx
  have h₂ : 𝗛𝗔 ⊢ (visit K Γ x)ⁱ :=
    provable_of_models_sigma1 (by simp [visitOf]) <| (models_visit_iff K Γ).mpr ⟨m, hm⟩
  have h₃ : 𝗛𝗔 ⊢ ∼(world K Γ x)ⁱ :=
    fefermanProvableᵢ_formula_iff.mp <| fefermanProvableᵢ_neg_world_of_walk_eq hx hm
  have h₄ := provable_visit_imp_standardProvability_boxConj h₁ hΓ hx ⨀ h₂
  have h₅ : 𝗛𝗔 ⊢ ∼(limit K Γ x)ⁱ := by
    rw [world, toIntuitionistic_worldOf] at h₃
    exact C_trans (CK_of_C_of_C C_id (dhyp h₄)) h₃
  have h₆ : ¬IsLimit Γ ℕ x := by
    simpa [FirstOrder.models_iff] using
      HeytingArithmetic.models_toClassical_of_provable (M := ℕ) h₅ inferInstance
  exact h₆ hl

end main

end FFL.IntuitionisticProvabilityLogic.SolovayFunction

end
