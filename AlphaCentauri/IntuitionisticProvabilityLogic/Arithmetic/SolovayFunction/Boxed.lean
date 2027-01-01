module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.FormalizedSlash.DepthSlashTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.HA.DepthReflection
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.SolovayFunction
public import AlphaCentauri.IntuitionisticProvabilityLogic.TNNIL

/-!
# The Solovay function decides the boxed formulas

`𝗛𝗔` proves from `limit K Γ x` that it does not prove the interpretation of a formula `B` in `TNNIL`
with `□B` not forced at `x`.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.SolovayFunction

/-! ### Refutations at the numerals of a level and a bound -/

section refutation

open FirstOrder FirstOrder.Arithmetic FirstOrder.Arithmetic.Bootstrapping
  FirstOrder.Arithmetic.Bootstrapping.Arithmetic FirstOrder.Arithmetic.HeytingArithmetic Theoryᵢ
  FirstOrder.Kripke.Structure
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

/-- The formula saying of `n` and `t` that `θ` at `n` and `ρ` at `t` refute `τ`. -/
private def refutation (θ ρ : Semisentenceᵢ ℒₒᵣ 1) (τ : Sentenceᵢ ℒₒᵣ) : Semisentenceᵢ ℒₒᵣ 2 :=
  θ ⇜ ![#0] ⋏ ρ ⇜ ![#1] 🡒 (∼τ) ⇜ ![]

variable {k : ℕ} {φ θ θ₁ θ₂ ρ : Semisentenceᵢ ℒₒᵣ 1} {ψ : ArithmeticSemisentence 1}
  {σ τ : Sentenceᵢ ℒₒᵣ}

section kripke

variable {K : FirstOrder.Kripke.Structure ℒₒᵣ} {x : K.World}

private lemma forces_subst_bvar_iff {v : Fin k → K.Carrier} {i : Fin k} :
    x ⊩[v|Empty.elim] (φ ⇜ ![#i]) ↔ x ⊩[![v i]|Empty.elim] φ := by
  simpa using Forces.subst₁ (φ := φ) (x := x) (bv := v) (fv := Empty.elim) (t := #i) (by simp)

private lemma forces_subst_nil_iff {v : Fin k → K.Carrier} :
    x ⊩[v|Empty.elim] (σ ⇜ ![]) ↔ x ⊩ σ := by
  have h := Forces.rename (x := x) (bv := v) (fv := Empty.elim) (φ := σ) (f := Fin.elim0)
  rwa [Matrix.empty_eq fun i : Fin 0 ↦ v i.elim0,
    Matrix.empty_eq fun i : Fin 0 ↦ (#i.elim0 : ClosedSemiterm ℒₒᵣ k)] at h

private lemma forces_refutation_iff {v : Fin 2 → K.Carrier} (hv : ∀ i, v i ∈ K.Domain x) :
    x ⊩[v|Empty.elim] refutation θ ρ τ ↔
      ∀ y, x ≼ y → y ⊩[![v 0]|Empty.elim] θ → y ⊩[![v 1]|Empty.elim] ρ → y ⊮ τ := by
  rw [refutation, Forces.imply]
  simp only [Forces.and, forces_subst_bvar_iff, forces_subst_nil_iff, and_imp, Forces.not]
  constructor
  · exact fun h y hy h₁ h₂ ↦ h y hy h₁ h₂ y (K.rel_refl y)
  · intro h y hy h₁ h₂ z hz
    have h₁ := h₁.monotone (by simpa using K.domain_monotone hy (hv 0)) (by simp) hz
    have h₂ := h₂.monotone (by simpa using K.domain_monotone hy (hv 1)) (by simp) hz
    exact h z (K.rel_trans hy hz) h₁ h₂

end kripke

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n m t t₁ t₂ : V}

private lemma fefermanProvableAtᵢ_subst_bvar_iff {v : Fin k → V} {i : Fin k} :
    FefermanProvableAtᵢ isAxiom.val (φ ⇜ ![#i]) v ↔ FefermanProvableAtᵢ isAxiom.val φ ![v i] := by
  have h := provableAtᵢ_rename_iff (P := FefermanProvableᵢ isAxiom.val) φ (fun _ ↦ i) (w := v)
    (v := ![v i]) (by simp)
  rwa [Matrix.fun_eq_vec_one fun _ : Fin 1 ↦ (#i : ClosedSemiterm ℒₒᵣ k)] at h

private lemma refutation_of_or (h : 𝗛𝗔 ⊢ ∀¹ (θ ⋏ Rew.bShift ▹ τ 🡒 θ₁ ⋎ θ₂))
    (h₁ : FefermanProvableAtᵢ isAxiom.val (refutation θ₁ ρ τ) ![n, t])
    (h₂ : FefermanProvableAtᵢ isAxiom.val (refutation θ₂ ρ τ) ![n, t]) :
    FefermanProvableAtᵢ isAxiom.val (refutation θ ρ τ) ![n, t] := by
  have h₃ : 𝗛𝗔 ⊢ ∀¹* (refutation θ₁ ρ τ ⋏ refutation θ₂ ρ τ 🡒 refutation θ ρ τ) := by
    apply provable_allClosure_imp_iff_kripke.mpr
    intro K hK x v hv ⟨h₁, h₂⟩
    rw [forces_refutation_iff hv] at h₁ h₂ ⊢
    intro y hy hθ hρ hτ
    exact ((provable_allClosure_imp_iff_kripke (n := 1)).mp h K hK y ![v 0]
      (by simpa using K.domain_monotone hy (hv 0)) ⟨hθ, Forces.bShift.mpr hτ⟩).elim
        (h₁ y hy · hρ hτ) (h₂ y hy · hρ hτ)
  exact (FefermanProvableAtᵢ.of_allClosure (.of_presentation h₃) _).mp (h₁.and h₂)

private lemma refutation_of_le (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b : M), a ≤ b →
      M ⊧/![b] ψ → M ⊧/![a] ψ)
    (ht : t₁ ≤ t) (h₁ : FefermanProvableAtᵢ isAxiom.val (refutation θ ψⁱ τ) ![n, t₁]) :
    FefermanProvableAtᵢ isAxiom.val (refutation θ ψⁱ τ) ![n, t] := by
  have h₂ := provable_imp_of_models.{0} (k := 2) (φ := “#0 ≤ #1” ⋏ ψ ⇜ ![#1])
    (ψ := ψ ⇜ ![#0]) (hψ.rew _) fun M _ _ v hv ↦ by
      have hv : v 0 ≤ v 1 ∧ M ⊧/![v 1] ψ := by
        simpa [Semiformula.eval_substs, Matrix.constant_eq_singleton] using hv
      simpa [Semiformula.eval_substs, Matrix.constant_eq_singleton] using h M _ _ hv.1 hv.2
  have h₃ : FefermanProvableAtᵢ isAxiom.val (“#0 ≤ #1” : ArithmeticSemisentence 2)ⁱ ![t₁, t] :=
    .of_models_sigma1 (fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔)) (by simp) _ (by simpa)
  have h₄ : 𝗛𝗔 ⊢ ∀¹* (refutation θ ψⁱ τ ⇜ (fun i ↦ #(![0, 1] i)) ⋏
      (“#0 ≤ #1” : ArithmeticSemisentence 2)ⁱ ⇜ (fun i ↦ #(![1, 2] i)) 🡒
        refutation θ ψⁱ τ ⇜ (fun i ↦ #(![0, 2] i)) : Semisentenceᵢ ℒₒᵣ 3) := by
    apply provable_allClosure_imp_iff_kripke.mpr
    intro K hK x v hv ⟨h', hle⟩
    rw [Forces.rename, Matrix.fun_eq_vec_two fun i : Fin 2 ↦ v _] at h' hle ⊢
    rw [forces_refutation_iff (Fin.forall_fin_two.mpr ⟨hv _, hv _⟩)] at h' ⊢
    intro y hy hθ hρ
    apply h' y hy hθ
    have hv' i := K.domain_monotone hy (hv i)
    have h₅ := provable_allClosure_imp_iff_kripke.mp h₂ K hK y ![v 1, v 2]
      (Fin.forall_fin_two.mpr ⟨hv' 1, hv' 2⟩)
    simp only [Semiformula.toIntuitionistic_and, Rewriting.subst,
      Semiformula.toIntuitionistic_rew] at h₅
    have h₆ := h₅ ⟨hle.monotone (Fin.forall_fin_two.mpr ⟨hv 1, hv 2⟩) (by simp) hy,
      forces_subst_bvar_iff.mpr hρ⟩
    exact (forces_subst_bvar_iff (v := ![v 1, v 2])).mp h₆
  have h₅ := (FefermanProvableAtᵢ.of_allClosure (.of_presentation h₄) ![n, t₁, t]).mp <|
    .and ((provableAtᵢ_rename_iff _ _ (by simp [Fin.forall_fin_two])).mpr h₁)
      ((provableAtᵢ_rename_iff _ _ (by simp [Fin.forall_fin_two])).mpr h₃)
  exact (provableAtᵢ_rename_iff _ _ (by simp [Fin.forall_fin_two])).mp h₅

private lemma refutation_of_imp {l : ℕ} (hm : ↑l ≤ m)
    (h : FefermanProvableAtᵢ isAxiom.val (φ/[#0] 🡒 θ/[#1]) ![n, m])
    (h₁ : FefermanProvableAtᵢ isAxiom.val (refutation (ᵢ“↑l ≤ #0” ⋏ θ) ρ τ) ![m, t]) :
    FefermanProvableAtᵢ isAxiom.val (refutation φ ρ τ) ![n, t] := by
  have h₂ : 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑l ≤ #(Fin.last 2)” ⋏ ((φ/[#0] 🡒 θ/[#1]) ⇜ (fun i ↦ #(![0, 2] i)) ⋏
      refutation (ᵢ“↑l ≤ #0” ⋏ θ) ρ τ ⇜ (fun i ↦ #(![2, 1] i))) 🡒
        refutation φ ρ τ ⇜ (fun i ↦ #(![0, 1] i)) : Semisentenceᵢ ℒₒᵣ 3) := by
    apply provable_allClosure_imp_iff_kripke.mpr
    intro K hK x v hv ⟨hl, h, h'⟩
    rw [Forces.rename] at h h' ⊢
    rw [forces_refutation_iff fun i ↦ hv _] at h' ⊢
    intro y hy hθ hρ
    have e : (ᵢ“↑l ≤ #(Fin.last 2)” : Semisentenceᵢ ℒₒᵣ 3) = ᵢ“↑l ≤ #0” ⇜ ![#2] := by
      simp [Semiformulaᵢ.rew_rel, Rewriting.subst, Matrix.fun_eq_vec_two]
    rw [e] at hl
    have h₁ := forces_subst_bvar_iff.mp <| h y hy <| forces_subst_bvar_iff.mpr hθ
    exact h' y hy ⟨forces_subst_bvar_iff.mp <| hl.monotone hv (by simp) hy, h₁⟩ hρ
  exact (provableAtᵢ_rename_iff _ _ (by simp [Fin.forall_fin_two])).mp <|
    FefermanProvableAtᵢ.mp_of_natCast_le (v := ![n, t, m]) h₂ hm <|
      .and ((provableAtᵢ_rename_iff _ _ (by simp [Fin.forall_fin_two])).mpr h)
        ((provableAtᵢ_rename_iff _ _ (by simp [Fin.forall_fin_two])).mpr h₁)

private lemma models_depthDerivableAtᵢ_subst_iff {v : Fin k → V} {i : Fin k} :
    V ⊧/v (depthDerivableAtᵢ ⊤ σ ⇜ ![#i]) ↔
      DepthDerivableᵢ (v i) {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜σ⌝ := by
  rw [Semiformula.eval_substs, models_depthDerivableAtᵢ_iff, DepthDerivableAtᵢ.zero_iff]
  simp

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma models_subst_bvar_iff {v : Fin k → V} {i : Fin k} :
    V ⊧/v (ψ ⇜ ![#i]) ↔ V ⊧/![v i] ψ := by
  simp [Semiformula.eval_substs]

private lemma exists_forall_depthDerivableᵢ_neg (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (σ τ : Sentenceᵢ ℒₒᵣ) :
    ∃ m : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n t d : V), ↑m ≤ d →
      DepthDerivableAtᵢ ⊤ d (refutation (depthDerivabilityAt ⊤ σ) ψⁱ τ) ![n, t] →
        DepthDerivableᵢ n {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜σ⌝ → V ⊧/![t] ψ →
          DepthDerivableᵢ d {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜∼τ⌝ := by
  obtain ⟨m, hm⟩ := DepthDerivableAtᵢ.exists_forall_of_models_sigma1.{0} ⊤
    (φ := depthDerivableAtᵢ ⊤ σ ⇜ ![#0] ⋏ ψ ⇜ ![#1]) (n := 2)
    (by simp [hψ.rew, hierarchy_depthDerivableAtᵢ.rew])
  use m
  intro V _ _ n t d hd h hσ ht
  have h₁ := hm V d hd ![n, t] <| by
    rw [LogicalConnective.HomClass.map_and]
    exact ⟨models_depthDerivableAtᵢ_subst_iff.mpr hσ, models_subst_bvar_iff.mpr ht⟩
  simp only [Semiformula.toIntuitionistic_and, Rewriting.subst,
    Semiformula.toIntuitionistic_rew] at h₁
  have h₂ := DepthDerivableAtᵢ.rename_iff (σ := ⊤) (d := d) (w := ![n, t]) (v := ![]) (∼τ)
    Fin.elim0 (by simp)
  rw [Matrix.empty_eq fun i : Fin 0 ↦ (#i.elim0 : ClosedSemiterm ℒₒᵣ 2)] at h₂
  exact DepthDerivableAtᵢ.zero_iff.mp <| h₂.mp <| h.mp h₁

private lemma refutation_of_reflection {φ : ArithmeticSemisentence 2} {π : ArithmeticSentence}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
    (h₁ : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n t : M), M ⊧/![n, t] φ →
      DepthDerivableᵢ n {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} (⌜σ⌝ : M) → M ⊧/![t] ψ → M ⊧/![] π →
        DepthDerivableᵢ t {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} (⌜∼πⁱ⌝ : M))
    (h₂ : 𝗛𝗔 ⊢ ∀¹ (θ 🡒 depthDerivabilityAt ⊤ σ)) (h : V ⊧/![n, t] φ) :
    FefermanProvableAtᵢ isAxiom.val (refutation θ ψⁱ πⁱ) ![n, t] := by
  have h₃ := provable_imp_of_models.{0} (k := 2)
    (φ := φ ⋏ depthDerivableAtᵢ ⊤ σ ⇜ ![#0] ⋏ ψ ⇜ ![#1] ⋏ π ⇜ ![])
    (ψ := depthDerivableAtᵢ ⊤ (∼πⁱ) ⇜ ![#1]) (hierarchy_depthDerivableAtᵢ.rew _) fun M _ _ v hv ↦ by
      obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, Matrix.fun_eq_vec_two v⟩
      simp only [LogicalConnective.HomClass.map_and] at hv
      obtain ⟨hφ, hσ, hψ, hπ⟩ := hv
      exact models_depthDerivableAtᵢ_subst_iff.mpr <| h₁ M a b hφ
        (models_depthDerivableAtᵢ_subst_iff.mp hσ) (models_subst_bvar_iff.mp hψ)
        (by simpa [Semiformula.eval_substs, Matrix.empty_eq] using hπ)
  have h₄ : 𝗛𝗔 ⊢ ∀¹* (φⁱ ⋏ (depthDerivabilityAt ⊤ (∼πⁱ) 🡒 Rew.bShift ▹ ∼πⁱ) ⇜ ![#1] 🡒
      refutation θ ψⁱ πⁱ) := by
    apply provable_allClosure_imp_iff_kripke.mpr
    intro K hK x v hv ⟨hφ, hr⟩
    rw [forces_subst_bvar_iff] at hr
    rw [forces_refutation_iff hv]
    intro y hy hθ hψ hπ
    have hv' i := K.domain_monotone hy (hv i)
    have hσ := (provable_allClosure_imp_iff_kripke (n := 1)).mp h₂ K hK y ![v 0]
      (by simpa using hv' 0) hθ
    have h₅ := provable_allClosure_imp_iff_kripke.mp h₃ K hK y v hv'
    simp only [Semiformula.toIntuitionistic_and, Rewriting.subst,
      Semiformula.toIntuitionistic_rew] at h₅
    have h₆ := h₅ ⟨hφ.monotone hv (by simp) hy, forces_subst_bvar_iff.mpr hσ,
      forces_subst_bvar_iff.mpr hψ, forces_subst_nil_iff.mpr hπ⟩
    exact Forces.bShift.mp (hr y hy <| forces_subst_bvar_iff.mp h₆) y (K.rel_refl y) hπ
  apply (FefermanProvableAtᵢ.of_allClosure (.of_presentation h₄) _).mp
  apply FefermanProvableAtᵢ.and
  · exact .of_models_sigma1 (fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔)) hφ _ h
  · exact fefermanProvableAtᵢ_subst_bvar_iff.mpr <|
      fefermanProvableAtᵢ_depthDerivabilityAt_top_imply (∼πⁱ) ![t]

private lemma exists_provable_depthSlashTranslation_imp_bot {ρ : ArithmeticSentence}
    (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ) (h : 𝗛𝗔 ⊢ τ 🡒 ∼ρⁱ) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹ ((ᵢ“↑m ≤ #0” ⋏ depthSlashTranslation ⊤ ρⁱ) ⋏ Rew.bShift ▹ τ 🡒 ⊥) := by
  obtain ⟨m, hm⟩ := exists_provable_iff_depthSlashTranslation ⊤ hρ
  use m
  apply (provable_allClosure_imp_iff_kripke (n := 1)).mpr
  intro K hK x v hv ⟨⟨hl, hs⟩, hτ⟩
  obtain ⟨a, rfl⟩ : ∃ a, v = ![a] := ⟨v 0, Matrix.fun_eq_vec_one v⟩
  have h₁ := ((provable_allClosure_imp_iff_iff_kripke (n := 1)).mp hm K hK x _ hv hl).mpr hs
  rw [Forces.rename, Matrix.empty_eq fun i : Fin 0 ↦ ![a] _] at h₁
  exact (K.sound_theory h hK x x (K.rel_refl x) (Forces.bShift.mp hτ) x (K.rel_refl x) h₁).elim

private lemma exists_provable_depthSlashTranslation_imp_imp {ρ : ArithmeticSentence}
    (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ) (h : 𝗛𝗔 ⊢ τ 🡒 ρⁱ) (l : ℕ) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹ ((ᵢ“↑m ≤ #0” ⋏ depthSlashTranslation ⊤ (ρⁱ 🡒 σ)) ⋏ Rew.bShift ▹ τ 🡒
      ᵢ“↑l ≤ #0” ⋏ depthSlashTranslation ⊤ σ) := by
  obtain ⟨m, hm⟩ := exists_provable_iff_depthSlashTranslation ⊤ hρ
  use max l m
  apply (provable_allClosure_imp_iff_kripke (n := 1)).mpr
  intro K hK x v hv ⟨⟨hl, hs, _⟩, hτ⟩
  obtain ⟨a, rfl⟩ : ∃ a, v = ![a] := ⟨v 0, Matrix.fun_eq_vec_one v⟩
  obtain ⟨hl, hl'⟩ := forces_natCast_le_of_max hK hv hl
  use hl
  apply hs x (K.rel_refl x)
  apply ((provable_allClosure_imp_iff_iff_kripke (n := 1)).mp hm K hK x _ hv hl').mp
  rw [Forces.rename, Matrix.empty_eq fun i : Fin 0 ↦ ![a] _]
  exact K.sound_theory h hK x x (K.rel_refl x) (Forces.bShift.mp hτ)

end refutation

open Entailment FirstOrder FirstOrder.Arithmetic FirstOrder.Arithmetic.Bootstrapping
  FirstOrder.Arithmetic.Bootstrapping.Arithmetic FirstOrder.Arithmetic.HeytingArithmetic Kripke
  Kripke.Model
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {κ α : Type*} {K : Model κ α} [K.IsFiniteTree] [DecidableEq α] {Γ : FormulaFinset α}

section

variable [K.IsPerfect] {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {x y : K.World} {k : V}

@[grind .]
lemma IsLimit.walk_iRel (hx : IsLimit Γ V x) (n : V) : walk K Γ n ≼ x := by
  obtain ⟨m, hm⟩ := hx
  exact hm _ (le_max_left m n) ▸ walk_iRel_walk (le_max_right m n)

lemma IsLimit.depthDerivableᵢ_of_iRel (hx : IsLimit Γ V x) (hxy : x ≼ y)
    (hk : walk K Γ k ⊏ y) (h : DepthDerivableᵢ k {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜∼(world K Γ y)ⁱ⌝) :
    DepthDerivableᵢ k {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜∼(world K Γ x)ⁱ⌝ := by
  by_contra hn
  have hxy' : ¬x ⊏ y := fun h' ↦ hx.not_depthDerivableᵢ h' k h
  obtain ⟨n, hw⟩ := hx
  obtain ⟨d, hd⟩ := exists_forall_worldRank_le h
  obtain ⟨m, hm, ht⟩ := exists_isTag (n + d + k) 2 y
  have hnm : n ≤ m := le_trans (le_trans le_self_add le_self_add) hm
  have hkm : k ≤ m := le_trans le_add_self hm
  have h₁ : worldRank K Γ y (m + 1) ≤ k :=
    hd _ <| (le_trans (le_trans le_add_self le_self_add) hm).trans le_self_add
  have h₂ : k < worldRank K Γ x (m + 1) := by
    by_contra! h₂
    exact hn <| (depthDerivableᵢ_worldRank <| (h₂.trans hkm).trans le_self_add).mono h₂
  have h₃ : walk K Γ (m + 1) = y := walk_succ_of_movesTo <| .inr <| by
    rw [hw m hnm]
    exact ⟨ht, hxy, hxy', h₁.trans_lt h₂, h₁.trans hkm, K.mRel_of_iRel_mRel (walk_iRel_walk h₁) hk⟩
  rw [hw _ (hnm.trans le_self_add)] at h₃
  exact hn <| h₃ ▸ h

end

/-! ### Refutations from the derivability of a sentence -/

section refutes

open Theoryᵢ

variable (K Γ) in
/-- Inside every model of `𝗜𝚺₁` and for every `n` there is a bound `t` such that `𝗛𝗔` proves that
`θ` at `n` refutes `world K Γ x` if the value of the Solovay function at `t` sees `x`. -/
private def Refutes (θ : Semisentenceᵢ ℒₒᵣ 1) (x : K.World) : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : V), ∃ t, FefermanProvableAtᵢ isAxiom.val
    (refutation θ (walkMRel K Γ x).valⁱ (world K Γ x)ⁱ) ![n, t]

variable {x y : K.World} {θ θ₁ θ₂ : Semisentenceᵢ ℒₒᵣ 1} {σ : Sentenceᵢ ℒₒᵣ}

private lemma Refutes.of_or [K.IsPerfect] (h₁ : Refutes K Γ θ₁ x) (h₂ : Refutes K Γ θ₂ x)
    (h : 𝗛𝗔 ⊢ ∀¹ (θ ⋏ Rew.bShift ▹ (world K Γ x)ⁱ 🡒 θ₁ ⋎ θ₂)) : Refutes K Γ θ x := by
  intro V _ _ n
  obtain ⟨t₁, h₁⟩ := h₁ V n
  obtain ⟨t₂, h₂⟩ := h₂ V n
  have hle {t : V} {θ : Semisentenceᵢ ℒₒᵣ 1} (ht : t ≤ max t₁ t₂) (h : FefermanProvableAtᵢ
      isAxiom.val (refutation θ (walkMRel K Γ x).valⁱ (world K Γ x)ⁱ) ![n, t]) :=
    refutation_of_le (walkMRel K Γ x).sigma_prop (fun M _ _ a b hab h ↦ by
      rw [models_walkMRel_iff] at h ⊢
      exact K.mRel_of_iRel_mRel (walk_iRel_walk hab) h) ht h
  exact ⟨_, refutation_of_or h (hle (le_max_left _ _) h₁) (hle (le_max_right _ _) h₂)⟩

private lemma Refutes.mono [K.IsPerfect] (h₁ : Refutes K Γ θ₁ x)
    (h : 𝗛𝗔 ⊢ ∀¹ (θ ⋏ Rew.bShift ▹ (world K Γ x)ⁱ 🡒 θ₁)) : Refutes K Γ θ x := by
  apply h₁.of_or h₁
  apply (provable_allClosure_imp_iff_kripke (n := 1)).mpr
  intro _ hK w v hv h'
  exact .inl <| (provable_allClosure_imp_iff_kripke (n := 1)).mp h _ hK w v hv h'

private lemma Refutes.of_depthSlashTranslation {m : ℕ}
    (h : Refutes K Γ (ᵢ“↑m ≤ #0” ⋏ depthSlashTranslation ⊤ σ) x) :
    Refutes K Γ (depthDerivabilityAt ⊤ σ) x := by
  intro V _ _ n
  obtain ⟨N, hN, h'⟩ := exists_fefermanProvableAtᵢ_imp_depthSlashTranslation ⊤ σ
    hierarchy_depthDerivableAtᵢ m <| fefermanProvableAtᵢ_depthDerivabilityAt_top_imply σ ![n]
  obtain ⟨t, ht⟩ := h V N
  exact ⟨t, refutation_of_imp hN h' ht⟩

private lemma Refutes.exists_sigma1 [K.IsPerfect] (h : Refutes K Γ (depthDerivabilityAt ⊤ σ) x) :
    ∃ φ : ArithmeticSemisentence 2, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ ∧
      ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : V), (∃ t, V ⊧/![n, t] φ) ∧
        ∀ t, V ⊧/![n, t] φ → DepthDerivableᵢ n {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} (⌜σ⌝ : V) →
          walk K Γ t ⊏ x → DepthDerivableᵢ t {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} (⌜∼(world K Γ x)ⁱ⌝ : V) := by
  obtain ⟨m, hm⟩ := exists_forall_depthDerivableᵢ_neg (walkMRel K Γ x).sigma_prop σ (world K Γ x)ⁱ
  let χ := refutation (depthDerivabilityAt ⊤ σ) (walkMRel K Γ x).valⁱ (world K Γ x)ⁱ
  have hχ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n t : V) :
      V ⊧/![n, t] (“↑m ≤ #1” ⋏ (∃¹ (“#0 ≤ #2” ⋏ depthDerivableAtᵢ ⊤ χ ⇜ ![#1, #0, #2]))) ↔
        ↑m ≤ t ∧ ∃ s ≤ t, DepthDerivableAtᵢ ⊤ t χ ![n, s] := by
    have e (s : V) : (fun i : Fin 2 ↦ ![n, s, t] i.castSucc) = ![n, s] := Matrix.fun_eq_vec_two _
    simp [Semiformula.eval_substs, e]
  use “↑m ≤ #1” ⋏ (∃¹ (“#0 ≤ #2” ⋏ depthDerivableAtᵢ ⊤ χ ⇜ ![#1, #0, #2]))
  constructor
  · simp [hierarchy_depthDerivableAtᵢ.rew]
  intro V _ _ n
  simp only [hχ]
  constructor
  · obtain ⟨s, hs⟩ := h V n
    obtain ⟨d, hd⟩ := fefermanProvableAtᵢ_iff_exists_depthDerivableAtᵢ.mp hs
    exact ⟨max m (max s d), le_max_left _ _, s, by simp, hd.mono (by simp)⟩
  · intro t ⟨hmt, s, hst, hs⟩ hσ hx
    apply hm V n s t hmt hs hσ
    rw [models_walkMRel_iff]
    exact K.mRel_of_iRel_mRel (walk_iRel_walk hst) hx

private lemma Refutes.of_iRel [K.IsPerfect] (h : Refutes K Γ (depthDerivabilityAt ⊤ σ) y)
    (hxy : x ≼ y) : ∃ m : ℕ, Refutes K Γ (ᵢ“↑m ≤ #0” ⋏ depthSlashTranslation ⊤ σ) x := by
  obtain ⟨φ, hφ, h'⟩ := h.exists_sigma1
  obtain ⟨m, hm⟩ := exists_provable_depthSlashTranslation_imp ⊤ σ
  use m
  intro V _ _ n
  obtain ⟨t, ht⟩ := (h' V n).1
  use t
  apply refutation_of_reflection hφ _ hm ht
  intro M _ _ a b hφ hσ hw hx
  rw [models_walkMRel_iff] at hw
  have hw := IsBrilliant.mRel_of_mRel_iRel hw hxy
  have hx : IsLimit Γ M x := by
    rw [world, worldOf, LogicalConnective.HomClass.map_and] at hx
    exact (models_limit_iff K Γ).mp hx.1
  exact hx.depthDerivableᵢ_of_iRel hxy hw <| (h' M a).2 b hφ hσ hw

private lemma Refutes.provable_limit_imp_not_standardProvability [K.IsPerfect]
    (h : Refutes K Γ (depthDerivabilityAt ⊤ σ) y) (hxy : x ⊏ y) :
    𝗛𝗔 ⊢ (limit K Γ x)ⁱ 🡒 ∼𝗛𝗔.standardProvability σ := by
  obtain ⟨φ, -, h⟩ := h.exists_sigma1
  rw [Theoryᵢ.standardProvability, fefermanProvability_apply]
  have h₁ := provable_imp_of_models.{0} (k := 0)
    (φ := limit K Γ x ⋏ fefermanProvabilityPredᵢ isAxiom.val σ) (ψ := ⊥) (by simp)
    fun M _ _ v h' ↦ by
      obtain ⟨hx, hσ⟩ : IsLimit Γ M x ∧ FefermanProvableᵢ isAxiom.val (⌜σ⌝ : M) := by simpa using h'
      obtain ⟨d, hd⟩ := fefermanProvableᵢ_iff_exists_depthDerivableᵢ.mp hσ
      obtain ⟨t, ht⟩ := (h M (max d 1)).1
      apply hx.not_depthDerivableᵢ hxy t
      apply (h M _).2 t ht <| (DepthDerivableᵢ.singleton_quote_verum_iff (by simp)).mpr <|
        hd.mono (by simp)
      exact K.mRel_of_iRel_mRel (hx.walk_iRel t) hxy
  exact CK_iff_CC.mp h₁

private lemma refutes_bot : Refutes K Γ ⊥ x := by
  intro V _ _ n
  use 0
  have h₁ : 𝗛𝗔 ⊢ ∀¹* refutation ⊥ (walkMRel K Γ x).valⁱ (world K Γ x)ⁱ := by
    apply provable_allClosure_iff_kripke.mpr
    intro _ _ w v hv
    exact (forces_refutation_iff hv).mpr fun _ _ h ↦ h.elim
  exact .of_allClosure (.of_presentation h₁) _

private lemma exists_refutes_of_sigma1 [K.IsPerfect] {ρ : ArithmeticSentence}
    (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ) (h : 𝗛𝗔 ⊢ (world K Γ x)ⁱ 🡒 ∼ρⁱ) :
    ∃ m : ℕ, Refutes K Γ (ᵢ“↑m ≤ #0” ⋏ depthSlashTranslation ⊤ ρⁱ) x := by
  obtain ⟨m, hm⟩ := exists_provable_depthSlashTranslation_imp_bot hρ h
  exact ⟨m, refutes_bot.mono hm⟩

private lemma provable_world_imp_neg_interpret_atom [K.IsPerfect] {a : α} (h : ¬K x a) :
    𝗛𝗔 ⊢ (world K Γ x)ⁱ 🡒
      ∼(Formula.atom a).interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability := by
  classical
  rw [world, toIntuitionistic_worldOf]
  apply C_trans and₁
  apply CK_iff_CC.mp
  exact provable_imp_of_models.{0} (k := 0) (φ := limit K Γ x ⋏
    ⩖ y ∈ (Set.toFinite {y : K.World | K y a}).toFinset, visit K Γ y) (ψ := ⊥) (by simp)
    fun M _ _ v h' ↦ by
      obtain ⟨hx, y, hy, n, rfl⟩ : IsLimit Γ M x ∧ ∃ y, K y a ∧ ∃ n : M, walk K Γ n = y := by
        simpa using h'
      exact h <| K.val_persistent (hx.walk_iRel n) hy

private lemma exists_refutes_interpret [K.IsPerfect] {B : Formula α} (hB : B ∈ Γ.subfmls)
    (hT : B.IsTNNIL) (h : ¬World.Forces K x B) : ∃ m : ℕ, Refutes K Γ (ᵢ“↑m ≤ #0” ⋏
      depthSlashTranslation ⊤
        (B.interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability)) x := by
  induction B generalizing x with
  | atom a =>
    obtain ⟨ρ, hρ, e⟩ := Formula.exists_sigma1_interpret_eq (T := 𝗛𝗔) (realization K Γ)
      (A := #a) (by simp)
    rw [e]
    exact exists_refutes_of_sigma1 hρ <| e ▸ provable_world_imp_neg_interpret_atom h
  | falsum =>
    exact exists_refutes_of_sigma1 (ρ := ⊥) (by simp) <| by
      rw [Semiformula.toIntuitionistic_falsum]
      int_prover
  | and A B ihA ihB =>
    have h₁ := FormulaFinset.mem_subfmls_subfmls hB Formula.mem_subfmls_and_left
    have h₂ := FormulaFinset.mem_subfmls_subfmls hB Formula.mem_subfmls_and_right
    have h : ¬World.Forces K x A ∨ ¬World.Forces K x B := not_and_or.mp h
    rcases h with h | h
    · obtain ⟨m, hm⟩ := ihA h₁ hT.1 h
      use m
      apply hm.mono
      apply (provable_allClosure_imp_iff_kripke (n := 1)).mpr
      exact fun _ _ _ _ _ h ↦ ⟨h.1.1, h.1.2.1⟩
    · obtain ⟨m, hm⟩ := ihB h₂ hT.2 h
      use m
      apply hm.mono
      apply (provable_allClosure_imp_iff_kripke (n := 1)).mpr
      exact fun _ _ _ _ _ h ↦ ⟨h.1.1, h.1.2.2⟩
  | or A B ihA ihB =>
    have h₁ := FormulaFinset.mem_subfmls_subfmls hB Formula.mem_subfmls_or_left
    have h₂ := FormulaFinset.mem_subfmls_subfmls hB Formula.mem_subfmls_or_right
    obtain ⟨hA, hB⟩ : ¬World.Forces K x A ∧ ¬World.Forces K x B := not_or.mp h
    obtain ⟨m₁, hm₁⟩ := ihA h₁ hT.1 hA
    obtain ⟨m₂, hm₂⟩ := ihB h₂ hT.2 hB
    use max m₁ m₂
    apply hm₁.of_or hm₂
    apply (provable_allClosure_imp_iff_kripke (n := 1)).mpr
    intro _ hK w v hv ⟨⟨hm, h⟩, _⟩
    obtain ⟨hm₁, hm₂⟩ := forces_natCast_le_of_max hK hv hm
    exact h.imp (⟨hm₁, ·⟩) (⟨hm₂, ·⟩)
  | imp A B ihA ihB =>
    have h₁ := FormulaFinset.mem_subfmls_subfmls hB Formula.mem_subfmls_imp_left
    have h₂ := FormulaFinset.mem_subfmls_subfmls hB Formula.mem_subfmls_imp_right
    obtain ⟨y, hxy, hA, hB⟩ : ∃ y, x ≼ y ∧ World.Forces K y A ∧ ¬World.Forces K y B := by
      simpa [World.forces_imp] using h
    obtain ⟨l, hl⟩ := ihB h₂ hT.2.2 hB
    obtain ⟨ρ, hρ, e⟩ := Formula.exists_sigma1_interpret_eq (T := 𝗛𝗔) (realization K Γ) hT.1
    have h₃ := provable_world_imp_interpret h₁ hT.1 hA
    rw [e] at h₃
    obtain ⟨m, hm⟩ := exists_provable_depthSlashTranslation_imp_imp hρ h₃ l
    simp only [Formula.interpret, e]
    exact (hl.mono hm).of_depthSlashTranslation.of_iRel hxy
  | box A ih =>
    have h₁ := FormulaFinset.mem_subfmls_subfmls hB Formula.mem_subfmls_box
    obtain ⟨y, hxy, hA⟩ := World.not_forces_box.mp h
    obtain ⟨m, hm⟩ := ih h₁ hT hA
    have h₂ := hm.of_depthSlashTranslation.provable_limit_imp_not_standardProvability hxy
    obtain ⟨ρ, hρ, e⟩ := Formula.exists_sigma1_interpret_eq (T := 𝗛𝗔) (realization K Γ)
      (A := □A) (by simp)
    rw [e]
    apply exists_refutes_of_sigma1 hρ
    rw [← e, world, toIntuitionistic_worldOf]
    exact C_trans and₁ h₂

end refutes

/-- If `□B` is not forced at `x`, then `𝗛𝗔` proves from `limit K Γ x` that it does not prove the
interpretation of `B`.

- [AM18] -/
theorem provable_limit_imp_not_standardProvability_interpret [K.IsPerfect] {x : K.World}
    {B : Formula α} (hB : B ∈ Γ.subfmls) (hT : B.IsTNNIL) (h : ¬World.Forces K x (□B)) :
    𝗛𝗔 ⊢ (limit K Γ x)ⁱ 🡒 ∼𝗛𝗔.standardProvability
      (B.interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability) := by
  obtain ⟨y, hxy, h⟩ := World.not_forces_box.mp h
  obtain ⟨m, hm⟩ := exists_refutes_interpret hB hT h
  exact hm.of_depthSlashTranslation.provable_limit_imp_not_standardProvability hxy

end FFL.IntuitionisticProvabilityLogic.SolovayFunction

end
