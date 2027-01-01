module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.FormalizedSlash.DepthSlashTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Sigma1Preservativity
public import AlphaCentauri.FirstOrder.Arithmetic.HA.DepthReflection

/-!
# The disjunctive principle for `𝚺ᴬ₁`-preservativity of `𝗛𝗔`

`𝗛𝗔` proves that a sentence preserved by both `σ` and `τ` is preserved by `σ ⋎ τ`.

- [Iem01A]
- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

open FFL.Entailment Bootstrapping ProvabilityAbstraction Theoryᵢ Kripke.Structure

variable {σ τ χ : Sentenceᵢ ℒₒᵣ}

private lemma forces_subst {K : Kripke.Structure ℒₒᵣ} {x : K.World} {bv : Fin 2 → K.Carrier}
    {ψ : Semisentenceᵢ ℒₒᵣ 1} (i : Fin 2) :
    x ⊩[bv|Empty.elim] (ψ/[#i]) ↔ x ⊩[fun _ ↦ bv i|Empty.elim] ψ := by
  rw [← Matrix.constant_eq_singleton]
  exact Forces.rename (f := fun _ ↦ i)

private lemma forces_bShift {K : Kripke.Structure ℒₒᵣ} {x : K.World} {bv : Fin 1 → K.Carrier} :
    x ⊩[bv|Empty.elim] (Rew.bShift ▹ χ : Semisentenceᵢ ℒₒᵣ 1) ↔ x ⊩[![]|Empty.elim] χ := by
  rw [Matrix.fun_eq_vec_one bv]
  exact Forces.bShift

private lemma provable_all_imp_imp_all {φ ψ : Semisentenceᵢ ℒₒᵣ 1} (h : 𝗛𝗔 ⊢ ∀¹ φ) :
    𝗛𝗔 ⊢ ∀¹ (φ 🡒 ψ) 🡒 ∀¹ ψ := by
  apply provable_all_imply_all
  apply provable_allClosure_imp_iff_kripke (n := 1).mpr
  intro K hK x v hv h'
  exact h' x (K.rel_refl x) <| provable_allClosure_iff_kripke (n := 1).mp h K hK x v hv

private lemma provable_sigma1Preservativity_imp_all_depthDerivabilityAt :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity σ χ 🡒
      ∀¹ 𝗛𝗔.standardProvabilityAt (depthDerivabilityAt ⊤ σ 🡒 Rew.bShift ▹ χ) :=
  C_trans (provable_sigma1Preservativity_imp_all hierarchy_depthDerivableAtᵢ) <|
    provable_all_imp_imp_all <|
      provable_all_standardProvabilityAt_depthDerivabilityAt_top_imply σ

private lemma provable_and_imp_all_imp {ρ ρ' : Sentenceᵢ ℒₒᵣ} {α β β' γ : Semisentenceᵢ ℒₒᵣ 1}
    {θ : Semisentenceᵢ ℒₒᵣ 2} (h₁ : 𝗛𝗔 ⊢ ∀¹ (α 🡒 ∃¹ θ))
    (h₂ : 𝗛𝗔 ⊢ ∀¹* (θ ⋏ β/[#0] ⋏ β'/[#0] 🡒 γ/[#1])) (h₃ : 𝗛𝗔 ⊢ ρ 🡒 ∀¹ β)
    (h₄ : 𝗛𝗔 ⊢ ρ' 🡒 ∀¹ β') : 𝗛𝗔 ⊢ ρ ⋏ ρ' 🡒 ∀¹ (α 🡒 γ) := by
  replace h₁ := provable_allClosure_imp_iff_kripke (n := 1).mp h₁
  replace h₂ := provable_allClosure_imp_iff_kripke.mp h₂
  replace h₃ := provable_allClosure_imp_iff_kripke (n := 0).mp h₃
  replace h₄ := provable_allClosure_imp_iff_kripke (n := 0).mp h₄
  apply provable_allClosure_imp_iff_kripke (n := 0).mpr
  intro K hK x v hv ⟨hρ, hρ'⟩ y hy a ha z hz hα
  have ha := K.domain_monotone hz ha
  obtain ⟨n, hn, hθ⟩ := h₁ K hK z _ (by simpa using ha) hα
  have hβ := h₃ K hK x v hv hρ z (K.rel_trans hy hz) n hn
  have hβ' := h₄ K hK x v hv hρ' z (K.rel_trans hy hz) n hn
  have e (b : K.Carrier) : (fun _ : Fin 1 ↦ b) = b :> v := by simp [Matrix.fun_eq_vec_one]
  have h := h₂ K hK z (n :> a :> v) (by simp [Fin.forall_fin_succ, hn, ha])
    ⟨hθ, (forces_subst 0).mpr (e n ▸ hβ), (forces_subst 0).mpr (e n ▸ hβ')⟩
  exact e a ▸ (forces_subst 1).mp h

private lemma provable_standardProvabilityAt_imp_of_or {φ ψ ψ' : Semisentenceᵢ ℒₒᵣ 1} :
    𝗛𝗔 ⊢ ∀¹* ((𝗛𝗔.standardProvabilityAt (φ/[#0] 🡒 (ψ ⋎ ψ')/[#1]) ⇜ ![#1, #0] ⋏
      𝗛𝗔.standardProvabilityAt (ψ 🡒 Rew.bShift ▹ χ) ⇜ ![#0] ⋏
      𝗛𝗔.standardProvabilityAt (ψ' 🡒 Rew.bShift ▹ χ) ⇜ ![#0] 🡒
        𝗛𝗔.standardProvabilityAt (φ 🡒 Rew.bShift ▹ χ) ⇜ ![#1] : Semisentenceᵢ ℒₒᵣ 2)) := by
  have h₁ : 𝗛𝗔 ⊢ ∀¹* ((φ/[#0] 🡒 (ψ ⋎ ψ')/[#1]) ⋏ (ψ 🡒 Rew.bShift ▹ χ) ⇜ (fun _ ↦ #1) ⋏
      (ψ' 🡒 Rew.bShift ▹ χ) ⇜ (fun _ ↦ #1) 🡒
        (φ 🡒 Rew.bShift ▹ χ) ⇜ (fun _ ↦ #0) : Semisentenceᵢ ℒₒᵣ 2) := by
    apply provable_allClosure_imp_iff_kripke.mpr
    intro K _ x bv hbv ⟨h, h', h''⟩
    rw [Forces.rename (f := fun _ ↦ 1)] at h' h''
    rw [Forces.rename (f := fun _ ↦ 0)]
    intro y hy hφ
    apply forces_bShift.mpr
    exact ((forces_subst 1).mp <| h y hy <| (forces_subst 0).mpr hφ).elim
      (fun h ↦ forces_bShift.mp <| h' y hy h) fun h ↦ forces_bShift.mp <| h'' y hy h
  have h₂ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 2 → M)
      (h : FefermanProvableAtᵢ isAxiom.val (φ/[#0] 🡒 (ψ ⋎ ψ')/[#1]) ![v 1, v 0] ∧
        FefermanProvableAtᵢ isAxiom.val (ψ 🡒 Rew.bShift ▹ χ) ![v 0] ∧
          FefermanProvableAtᵢ isAxiom.val (ψ' 🡒 Rew.bShift ▹ χ) ![v 0]) :
      FefermanProvableAtᵢ isAxiom.val (φ 🡒 Rew.bShift ▹ χ) ![v 1] := by
    have e (θ : Semisentenceᵢ ℒₒᵣ 1) (i : Fin 2) :
        FefermanProvableAtᵢ isAxiom.val (θ ⇜ (fun _ ↦ #i)) ![v 1, v 0] ↔
          FefermanProvableAtᵢ isAxiom.val θ ![![v 1, v 0] i] :=
      provableAtᵢ_rename_iff θ _ (by simp)
    exact (e _ 0).mp <| .mp (.of_allClosure (.of_presentation (T := 𝗛𝗔) h₁) _) <|
      h.1.and <| .and ((e _ 1).mpr h.2.1) ((e _ 1).mpr h.2.2)
  generalize (φ/[#0] 🡒 (ψ ⋎ ψ')/[#1] : Semisentenceᵢ ℒₒᵣ 2) = θ₁,
    ψ 🡒 Rew.bShift ▹ χ = θ₂, ψ' 🡒 Rew.bShift ▹ χ = θ₃, φ 🡒 Rew.bShift ▹ χ = θ₄ at h₂ ⊢
  have h := provable_imp_of_models.{0} (k := 2)
    (φ := fefermanProvableAtᵢ isAxiom.val θ₁ ⇜ ![#1, #0] ⋏
      fefermanProvableAtᵢ isAxiom.val θ₂ ⇜ ![#0] ⋏ fefermanProvableAtᵢ isAxiom.val θ₃ ⇜ ![#0])
    (ψ := fefermanProvableAtᵢ isAxiom.val θ₄ ⇜ ![#1])
    ((hierarchy_fefermanProvableAtᵢ isAxiom.sigma_prop _).rew _) fun M _ _ v h ↦ by
      simpa [Semiformula.eval_substs, Matrix.comp_vecCons'', Matrix.empty_eq] using
        h₂ M v (by simpa [Semiformula.eval_substs, Matrix.comp_vecCons'', Matrix.empty_eq] using h)
  simp only [Semiformula.toIntuitionistic_and, Semiformula.toIntuitionistic_rew, Rewriting.subst]
    at h
  exact h

section

variable {φ : ArithmeticSemisentence 1} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)

include hφ

private lemma exists_fefermanProvableAtᵢ_imp_depthDerivabilityAt_or {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {x : V}
    (h : FefermanProvableAtᵢ isAxiom.val (φⁱ 🡒 Rew.bShift ▹ (σ ⋎ τ)) ![x]) :
    ∃ n, FefermanProvableAtᵢ isAxiom.val
      (φⁱ/[#0] 🡒 (depthDerivabilityAt ⊤ σ ⋎ depthDerivabilityAt ⊤ τ)/[#1]) ![x, n] := by
  obtain ⟨m₁, h₁⟩ := exists_provable_depthSlashTranslation_imp ⊤ σ
  obtain ⟨m₂, h₂⟩ := exists_provable_depthSlashTranslation_imp ⊤ τ
  have h₃ : 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑(max m₁ m₂) ≤ #(Fin.last 1)” ⋏
      (φⁱ/[#0] 🡒 (depthSlashTranslation ⊤ (σ ⋎ τ))/[#1]) 🡒
        φⁱ/[#0] 🡒 (depthDerivabilityAt ⊤ σ ⋎ depthDerivabilityAt ⊤ τ)/[#1]) := by
    rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ ⊢
    intro K hK z bv hbv ⟨hm, h⟩ y hy hy'
    have hbv' (_ : Fin 1) : bv 1 ∈ K.Domain y := K.domain_monotone hy (hbv 1)
    have h₄ (m : ℕ) (hm : z ⊩[bv|Empty.elim] ᵢ“↑m ≤ #(Fin.last 1)”) :
        y ⊩[fun _ ↦ bv 1|Empty.elim] ᵢ“↑m ≤ #(Fin.last 0)” := by
      have e : (ᵢ“↑m ≤ #(Fin.last 1)” : Semisentenceᵢ ℒₒᵣ 2) = ᵢ“↑m ≤ #(Fin.last 0)”/[#1] := by
        simp [Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two]
      exact (forces_subst 1).mp <| e ▸ hm.monotone hbv (by simp) hy
    obtain ⟨hm₁, hm₂⟩ := forces_natCast_le_of_max hK hbv hm
    exact (forces_subst 1).mpr <| ((forces_subst 1).mp (h y hy hy')).imp
      (fun h ↦ h₁ K hK y _ hbv' ⟨h₄ _ hm₁, h⟩) fun h ↦ h₂ K hK y _ hbv' ⟨h₄ _ hm₂, h⟩
  obtain ⟨n, hn, h⟩ := exists_fefermanProvableAtᵢ_imp_depthSlashTranslation ⊤ (σ ⋎ τ) hφ
    (max m₁ m₂) h
  exact ⟨n, .mp_of_natCast_le h₃ hn h⟩

private lemma provable_all_standardProvabilityAt_imp_exs :
    𝗛𝗔 ⊢ ∀¹ (𝗛𝗔.standardProvabilityAt (φⁱ 🡒 Rew.bShift ▹ (σ ⋎ τ)) 🡒
      ∃¹ 𝗛𝗔.standardProvabilityAt
        (φⁱ/[#0] 🡒 (depthDerivabilityAt ⊤ σ ⋎ depthDerivabilityAt ⊤ τ)/[#1]) ⇜ ![#1, #0]) := by
  have h := provable_imp_of_models.{0} (k := 1)
    (φ := fefermanProvableAtᵢ isAxiom.val (φⁱ 🡒 Rew.bShift ▹ (σ ⋎ τ)))
    (ψ := ∃¹ fefermanProvableAtᵢ isAxiom.val
      (φⁱ/[#0] 🡒 (depthDerivabilityAt ⊤ σ ⋎ depthDerivabilityAt ⊤ τ)/[#1]) ⇜ ![#1, #0])
    ((hierarchy_fefermanProvableAtᵢ isAxiom.sigma_prop _).rew _).exs fun M _ _ v h ↦ by
      rw [models_fefermanProvableAtᵢ_iff, Matrix.fun_eq_vec_one v] at h
      obtain ⟨n, h⟩ := exists_fefermanProvableAtᵢ_imp_depthDerivabilityAt_or hφ h
      generalize (φⁱ/[#0] 🡒 (depthDerivabilityAt ⊤ σ ⋎ depthDerivabilityAt ⊤ τ)/[#1] :
        Semisentenceᵢ ℒₒᵣ 2) = θ at h ⊢
      have e : FirstOrder.Semiterm.valb (L := ℒₒᵣ) (n :> v) ∘ ![#1, #0] = ![v 0, n] := by
        simp [Matrix.comp_vecCons'', Matrix.empty_eq]
      simpa [Semiformula.eval_substs, e] using ⟨n, h⟩
  rw [Semiformula.toIntuitionistic_exs, Rewriting.subst, Semiformula.toIntuitionistic_rew] at h
  exact h

private lemma provable_sigma1Preservativity_and_imp_all :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity σ χ ⋏ 𝗛𝗔.sigma1Preservativity τ χ 🡒
      ∀¹ (𝗛𝗔.standardProvabilityAt (φⁱ 🡒 Rew.bShift ▹ (σ ⋎ τ)) 🡒
        𝗛𝗔.standardProvabilityAt (φⁱ 🡒 Rew.bShift ▹ χ)) :=
  provable_and_imp_all_imp (provable_all_standardProvabilityAt_imp_exs hφ)
    provable_standardProvabilityAt_imp_of_or
    provable_sigma1Preservativity_imp_all_depthDerivabilityAt
    provable_sigma1Preservativity_imp_all_depthDerivabilityAt

end

/-- The disjunctive principle for `𝚺ᴬ₁`-preservativity of `𝗛𝗔`: `𝗛𝗔` proves that, if `σ` and `τ`
both preserve `χ`, then so does `σ ⋎ τ`.

- [Iem01A]
- [Vis02]
-/
instance : (sigma1Preservativity 𝗛𝗔).Disjunctive where
  disj := provable_sigma1Preservativity_and_imp_all (partialTrue 𝚺 0).sigma_prop

/-- `𝗛𝗔` proves that `σ ⋎ τ` preserves `σ ⋎ 𝗛𝗔.standardProvability τ`.

- [Iem01A]
-/
@[simp, grind .]
theorem provable_sigma1Preservativity_or_box :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (σ ⋎ τ) (σ ⋎ 𝗛𝗔.standardProvability τ) :=
  Preservativityᵢ.disj' (Preservativityᵢ.of_provable_imp or₁) <|
    Preservativityᵢ.cut' (Preservativityᵢ.preserves_box (𝔓 := 𝗛𝗔.sigma1Preservativity)) <|
      Preservativityᵢ.of_provable_imp or₂

example : 𝗛𝗔 ⊢ 𝗛𝗔.standardProvability (σ ⋎ τ) 🡒
    𝗛𝗔.standardProvability (σ ⋎ 𝗛𝗔.standardProvability τ) :=
  Preservativityᵢ.leivant (𝔓 := 𝗛𝗔.sigma1Preservativity)

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
