module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.FormalizedSlash.DepthSlashTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Friedman
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Sigma1Preservativity
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.DepthReflection
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Sigma1

/-!
# Visser's scheme for `𝚺ᴬ₁`-preservativity of `𝗛𝗔`

`𝗛𝗔` proves that an implication `β 🡒 τ`, where `β` is a conjunction of implications, preserves the
disjunction of weakenings by `β` of `τ` and of the antecedents of `β`, where `𝚺ᴬ₁` sentences need
not be weakened.

- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic Kripke.Structure
open ProvabilityAbstraction Preservativityᵢ Theoryᵢ

variable {β ε φ χ τ : Sentenceᵢ ℒₒᵣ} {G H : ArithmeticSemisentence 1} {m : ℕ}

private lemma exists_provable_depthDerivabilityAt_self (σ : Sentenceᵢ ℒₒᵣ) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” 🡒 depthDerivabilityAt (n := 0) σ σ) := by
  use (Rewriting.emb σ : Propositionᵢ ℒₒᵣ).depth
  have h := provable_natCast_le_and_imp_of_models (φ := ⊤) (ψ := depthDerivableAtᵢ (n := 0) σ σ)
    hierarchy_depthDerivableAtᵢ (Rewriting.emb σ : Propositionᵢ ℒₒᵣ).depth fun M _ _ v hv _ ↦ by
      have h : DepthDerivableᵢ (v (Fin.last 0)) {(⌜σ⌝ : M)} ⌜σ⌝ :=
        .initial (by simp) (by simpa [Sentenceᵢ.quote_def] using hv) (by simp)
      simpa [DepthDerivableAtᵢ] using h
  rw [provable_allClosure_imp_iff_kripke] at h ⊢
  exact fun K hK x bv hbv hm ↦ h K hK x bv hbv ⟨hm, fun _ _ h ↦ h⟩

/-! ### Friedman's translation of de Jongh's translation -/

private lemma friedman_of_imp (hH : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 H) {ψ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” ⋏ ψ 🡒 Hⁱ)) :
    𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” ⋏ ψ^[Hⁱ] 🡒 Hⁱ) := by
  have e : (“↑m ≤ #(Fin.last 0)” : ArithmeticSemisentence 1)ⁱ = ᵢ“↑m ≤ #(Fin.last 0)” := by
    simp [Semiformula.Operator.le_def]
  rw [← e] at h ⊢
  have h₁ := provable_allClosure_friedmanTranslation h Hⁱ
  have h₂ := provable_allClosure_friedmanTranslation_toIntuitionistic_iff
    (φ := “↑m ≤ #(Fin.last 0)”) (by simp) Hⁱ
  have h₃ := provable_allClosure_friedmanTranslation_toIntuitionistic_iff hH Hⁱ
  rw [Semiformulaᵢ.friedmanTranslation_imp, Semiformulaᵢ.friedmanTranslation_and] at h₁
  rw [provable_allClosure_iff_iff_kripke] at h₂ h₃
  rw [provable_allClosure_imp_iff_kripke] at h₁ ⊢
  intro K hK x bv hbv ⟨hm, h⟩
  replace h := (h₃ K hK x bv hbv).mp <| h₁ K hK x bv hbv
    ⟨(h₂ K hK x bv hbv).mpr <| .inl hm, h⟩
  exact h.elim id id

private lemma exists_friedman_imp (hε : 𝗛𝗔 ⊢ β 🡒 (ε 🡒 φ)) (hH : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 H)
    (h : 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” ⋏ depthSlashTranslation β ε 🡒 Hⁱ)) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” 🡒 (depthSlashTranslation β (ε 🡒 φ))^[Hⁱ]) := by
  obtain ⟨m₁, h₁⟩ := exists_provable_depthDerivabilityAt_of_provable (n := 0) β hε
  have h₂ := provable_depthDerivabilityAt_imp (n := 0) β β (ε 🡒 φ)
  obtain ⟨m₃, h₃⟩ : ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” 🡒 depthDerivabilityAt β β) :=
    exists_provable_depthDerivabilityAt_self β
  have h₄ := provable_allClosure_friedmanTranslation_toIntuitionistic_iff
    (hierarchy_depthDerivableAtᵢ (σ := β) (φ := (ε 🡒 φ : Semisentenceᵢ ℒₒᵣ 0))) Hⁱ
  have h₅ := provable_allClosure_imp_friedmanTranslation Hⁱ (depthSlashTranslation β φ)
  have h := friedman_of_imp hH h
  use max m (max m₁ m₃)
  rw [provable_allClosure_imp_iff_kripke] at h h₁ h₂ h₃ h₅ ⊢
  rw [provable_allClosure_iff_iff_kripke] at h₄
  intro K hK x bv hbv hm
  obtain ⟨hm, hm'⟩ := forces_natCast_le_of_max hK hbv hm
  obtain ⟨hm₁, hm₃⟩ := forces_natCast_le_of_max hK hbv hm'
  constructor
  · intro y hy h'
    have hbv' i := K.domain_monotone hy (hbv i)
    exact h₅ K hK y bv hbv' <| h K hK y bv hbv' ⟨hm.monotone hbv (by simp) hy, h'⟩
  · exact (h₄ K hK x bv hbv).mpr <| .inl <| h₂ K hK x bv hbv (h₁ K hK x bv hbv hm₁) x
      (K.rel_refl x) (h₃ K hK x bv hbv hm₃)

private lemma exists_friedman_conj' {ι : Type*} {s : Finset ι} {ε φ : ι → Sentenceᵢ ℒₒᵣ}
    (hβ : ∀ i ∈ s, 𝗛𝗔 ⊢ β 🡒 (ε i 🡒 φ i)) (hH : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 H)
    (h : ∀ i ∈ s, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” ⋏ depthSlashTranslation β (ε i) 🡒 Hⁱ)) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” 🡒
      (depthSlashTranslation β (⩕ i ∈ s, ε i 🡒 φ i))^[Hⁱ]) := by
  simp only [← Finset.mem_toList] at hβ h
  rw [Finset.conj']
  generalize s.toList = l at hβ h ⊢
  induction l using List.induction_with_singleton' with
  | hnil =>
    exact exists_friedman_imp (ε := ⊥) (φ := ⊥) (m := 0) (C_of_conseq C_id) hH <|
      provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ h ↦ h.2.elim
  | hsingle i => exact exists_friedman_imp (hβ i (by simp)) hH (h i (by simp))
  | hcons i j l ih =>
    obtain ⟨m₁, h₁⟩ := exists_friedman_imp (hβ i (by simp)) hH (h i (by simp))
    obtain ⟨m₂, h₂⟩ := ih (fun i hi ↦ hβ i (by simp [hi])) fun i hi ↦ h i (by simp [hi])
    use max m₁ m₂
    rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ ⊢
    intro K hK x bv hbv hm
    have hm := forces_natCast_le_of_max hK hbv hm
    exact ⟨h₁ K hK x bv hbv hm.1, h₂ K hK x bv hbv hm.2⟩

/-! ### Weakenings as `𝚺ᴬ₁` formulas in the bound -/

/-- The `𝚺ᴬ₁` formula `G` of the bound follows from the translation of `ε` if the bound is at least
`m`. -/
private def IsBound (β ε : Sentenceᵢ ℒₒᵣ) (G : ArithmeticSemisentence 1) (m : ℕ) : Prop :=
  𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” ⋏ depthSlashTranslation β ε 🡒 Gⁱ)

/-- At every number of every model of `𝗜𝚺₁`, it is provable in `𝗛𝗔` that `G` implies `χ`. -/
private def UniformlyImplies (G : ArithmeticSemisentence 1) (χ : Sentenceᵢ ℒₒᵣ) : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 1 → V),
    FefermanProvableAtᵢ isAxiom.val (Gⁱ 🡒 Rew.bShift ▹ χ) v

private lemma forces_bShift_iff {K : Kripke.Structure ℒₒᵣ} {x : K.World} {bv : Fin 1 → K.Carrier}
    {σ : Sentenceᵢ ℒₒᵣ} :
    x ⊩[bv|Empty.elim] (Rew.bShift ▹ σ) ↔ x ⊩[![]|Empty.elim] σ := by
  rw [Matrix.fun_eq_vec_one bv, Forces.bShift]

private lemma provableAt_mono {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ}
    {φ ψ : Semisentenceᵢ ℒₒᵣ n} {v : Fin n → V} (h : 𝗛𝗔 ⊢ ∀¹* (φ 🡒 ψ))
    (hφ : FefermanProvableAtᵢ isAxiom.val φ v) : FefermanProvableAtᵢ isAxiom.val ψ v :=
  (FefermanProvableAtᵢ.of_allClosure (.of_presentation (T := 𝗛𝗔) h) v).mp hφ

private lemma IsBound.mono {m' : ℕ} (h : IsBound β ε G m) : IsBound β ε G (max m m') := by
  rw [IsBound, provable_allClosure_imp_iff_kripke] at h ⊢
  exact fun K hK x bv hbv h' ↦ h K hK x bv hbv ⟨(forces_natCast_le_of_max hK hbv h'.1).1, h'.2⟩

private lemma IsBound.or_left {G' : ArithmeticSemisentence 1} {m' : ℕ} (h : IsBound β ε G m) :
    IsBound β ε (G ⋎ G') (max m m') := by
  rw [IsBound, provable_allClosure_imp_iff_kripke] at h ⊢
  intro K hK x bv hbv ⟨hm, h'⟩
  exact .inl <| h K hK x bv hbv ⟨(forces_natCast_le_of_max hK hbv hm).1, h'⟩

private lemma IsBound.or_right {G' : ArithmeticSemisentence 1} {m' : ℕ} (h : IsBound β ε G m) :
    IsBound β ε (G' ⋎ G) (max m' m) := by
  rw [IsBound, provable_allClosure_imp_iff_kripke] at h ⊢
  intro K hK x bv hbv ⟨hm, h'⟩
  exact .inr <| h K hK x bv hbv ⟨(forces_natCast_le_of_max hK hbv hm).2, h'⟩

private lemma UniformlyImplies.trans (h : UniformlyImplies G φ) (hφ : 𝗛𝗔 ⊢ φ 🡒 χ) :
    UniformlyImplies G χ := by
  intro V _ _ v
  apply provableAt_mono _ (h V v)
  replace hφ := provable_allClosure_imp_iff_kripke (n := 0).mp hφ
  apply provable_allClosure_imp_iff_kripke.mpr
  intro K hK x bv hbv h' y hy hG
  exact forces_bShift_iff.mpr <| hφ K hK y _ (fun i ↦ i.elim0) <| forces_bShift_iff.mp <|
    h' y hy hG

private lemma UniformlyImplies.or {G' : ArithmeticSemisentence 1} (h : UniformlyImplies G χ)
    (h' : UniformlyImplies G' χ) : UniformlyImplies (G ⋎ G') χ := by
  intro V _ _ v
  apply provableAt_mono _ ((h V v).and (h' V v))
  apply provable_allClosure_imp_iff_kripke.mpr
  intro K hK x bv hbv h y hy h'
  exact h'.elim (h.1 y hy) (h.2 y hy)

private lemma UniformlyImplies.and {G' : ArithmeticSemisentence 1} (h : UniformlyImplies G φ)
    (h' : UniformlyImplies G' χ) : UniformlyImplies (G ⋏ G') (φ ⋏ χ) := by
  intro V _ _ v
  apply provableAt_mono _ ((h V v).and (h' V v))
  apply provable_allClosure_imp_iff_kripke.mpr
  intro K hK x bv hbv h y hy h'
  exact ⟨h.1 y hy h'.1, h.2 y hy h'.2⟩

/-- If `φ` is a weakening of `ε` by `β`, then for a sentence `ε'` equivalent to `ε`, and every `β'`
equivalent to `β`, some `𝚺ᴬ₁` formula follows from the translation of `ε'` and implies `φ`. -/
private lemma exists_isBound_of_isWeakening (h : IsWeakening {σ | IsSigma1 σ} β ε φ) :
    ∃ ε', 𝗛𝗔 ⊢ ε 🡘 ε' ∧ ∀ β', 𝗛𝗔 ⊢ β 🡘 β' →
      ∃ G m, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 G ∧ IsBound β' ε' G m ∧ UniformlyImplies G φ := by
  induction h with
  | imp ε =>
    use ε, E_id
    intro β' hβ
    obtain ⟨m, hm⟩ := exists_provable_depthSlashTranslation_imp β' ε
    use depthDerivableAtᵢ (n := 0) β' ε, m, hierarchy_depthDerivableAtᵢ, hm
    have h : UniformlyImplies (depthDerivableAtᵢ (n := 0) β' ε) (β' 🡒 ε) :=
      fun V _ _ ↦ fefermanProvableAtᵢ_depthDerivabilityAt_imply β' ε
    exact h.trans <| CCC_of_C_left <| K_left hβ
  | @of_mem ε hε =>
    obtain ⟨ρ, hρ, hε⟩ := hε
    use ρⁱ, hε
    intro β' _
    obtain ⟨m, hm⟩ := exists_provable_iff_depthSlashTranslation (n := 0) β' hρ
    have e : ((Rew.bShift ▹ ρ : ArithmeticSemisentence 1)ⁱ : Semisentenceᵢ ℒₒᵣ 1) =
        ρⁱ ⇜ fun i ↦ #i.castSucc := by
      rw [Semiformula.toIntuitionistic_rew]
      exact congrArg (· ▹ ρⁱ) <| Rew.ext _ _ (fun x ↦ x.elim0) fun x ↦ x.elim
    use Rew.bShift ▹ ρ, m, by simpa using hρ
    constructor
    · rw [IsBound, e]
      rw [provable_allClosure_imp_iff_iff_kripke] at hm
      exact provable_allClosure_imp_iff_kripke.mpr fun K hK x bv hbv h ↦
        (hm K hK x bv hbv h.1).mpr h.2
    · apply UniformlyImplies.trans _ (K_right hε)
      intro V _ _ v
      rw [Semiformula.toIntuitionistic_rew]
      apply FefermanProvableAtᵢ.of_allClosure (.of_presentation (T := 𝗛𝗔) _) v
      exact provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ ↦ id
  | and _ _ ih₁ ih₂ =>
    obtain ⟨ε₁, h₁, ih₁⟩ := ih₁
    obtain ⟨ε₂, h₂, ih₂⟩ := ih₂
    use ε₁ ⋏ ε₂, EKK_of_E_of_E h₁ h₂
    intro β' hβ
    obtain ⟨G₁, m₁, hG₁, hm₁, hV₁⟩ := ih₁ β' hβ
    obtain ⟨G₂, m₂, hG₂, hm₂, hV₂⟩ := ih₂ β' hβ
    use G₁ ⋏ G₂, max m₁ m₂, by simp [hG₁, hG₂]
    constructor
    · rw [IsBound, provable_allClosure_imp_iff_kripke] at hm₁ hm₂ ⊢
      intro K hK x bv hbv ⟨hm, h⟩
      have hm := forces_natCast_le_of_max hK hbv hm
      exact ⟨hm₁ K hK x bv hbv ⟨hm.1, h.1⟩, hm₂ K hK x bv hbv ⟨hm.2, h.2⟩⟩
    · exact hV₁.and hV₂
  | or _ _ ih₁ ih₂ =>
    obtain ⟨ε₁, h₁, ih₁⟩ := ih₁
    obtain ⟨ε₂, h₂, ih₂⟩ := ih₂
    use ε₁ ⋎ ε₂, EAA_of_E_of_E h₁ h₂
    intro β' hβ
    obtain ⟨G₁, m₁, hG₁, hm₁, hV₁⟩ := ih₁ β' hβ
    obtain ⟨G₂, m₂, hG₂, hm₂, hV₂⟩ := ih₂ β' hβ
    use G₁ ⋎ G₂, max m₁ m₂, by simp [hG₁, hG₂]
    constructor
    · replace hm₁ : IsBound β' ε₁ (G₁ ⋎ G₂) (max m₁ m₂) := hm₁.or_left
      replace hm₂ : IsBound β' ε₂ (G₁ ⋎ G₂) (max m₁ m₂) := hm₂.or_right
      rw [IsBound, provable_allClosure_imp_iff_kripke] at hm₁ hm₂ ⊢
      intro K hK x bv hbv ⟨hm, h⟩
      exact h.elim (fun h ↦ hm₁ K hK x bv hbv ⟨hm, h⟩) fun h ↦ hm₂ K hK x bv hbv ⟨hm, h⟩
    · exact (hV₁.trans or₁).or (hV₂.trans or₂)

/-! ### Visser's scheme -/

private lemma provable_friedman_imp (hG : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 G)
    (hβ : 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” 🡒 (depthSlashTranslation β β)^[Gⁱ]))
    (hτ : 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” ⋏ depthSlashTranslation β τ 🡒 Gⁱ))
    {φ : ArithmeticSemisentence 1} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 1)” ⋏
      (φⁱ/[#0] 🡒 (depthSlashTranslation β (β 🡒 τ))/[#1])^[Gⁱ/[#1]] 🡒 φⁱ/[#0] 🡒 Gⁱ/[#1]) := by
  have hm {K : Kripke.Structure ℒₒᵣ} {x : K.World} {bv : Fin 2 → K.Carrier} :
      x ⊩[bv|Empty.elim] ᵢ“↑m ≤ #(Fin.last 1)” →
        x ⊩[![bv 1]|Empty.elim] ᵢ“↑m ≤ #(Fin.last 0)” := by
    have e : (ᵢ“↑m ≤ #(Fin.last 1)” : Semisentenceᵢ ℒₒᵣ 2) =
        ᵢ“↑m ≤ #(Fin.last 0)” ⇜ fun _ : Fin 1 ↦ #1 := by
      simp [Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two]
    rw [e, Forces.rename, Matrix.constant_eq_singleton]
    exact id
  have h₁ := provable_allClosure_friedmanTranslation_toIntuitionistic_iff
    (φ := φ/[(#0 : ClosedSemiterm ℒₒᵣ 2)]) (hφ.rew _) (Gⁱ/[#1])
  have h₂ := friedman_of_imp hG hτ
  rw [provable_allClosure_imp_iff_kripke] at hβ h₂ ⊢
  rw [Rewriting.subst, Semiformula.toIntuitionistic_rew, provable_allClosure_iff_iff_kripke] at h₁
  rw [Semiformulaᵢ.friedmanTranslation_imp, Rewriting.subst, Rewriting.subst, Rewriting.subst,
    ← Semiformulaᵢ.rew_friedmanTranslation, depthSlashTranslation_imp,
    Semiformulaᵢ.friedmanTranslation_and, Semiformulaᵢ.friedmanTranslation_imp]
  intro K hK x bv hbv ⟨hx, h⟩ y hy h'
  have hbv' i := K.domain_monotone hy (hbv i)
  have hbv₁ : ∀ i, (![bv 1] : Fin 1 → K.Carrier) i ∈ K.Domain y := by simpa using hbv' 1
  replace hx := hm (hx.monotone hbv (by simp) hy)
  replace h := (Forces.subst₁ (by simp)).mp <| h y hy <| (h₁ K hK y bv hbv').mpr <| .inl h'
  apply (Forces.subst₁ (by simp)).mpr
  exact h₂ K hK y _ hbv₁ ⟨hx, h.1 y (K.rel_refl y) <| hβ K hK y _ hbv₁ hx⟩

private lemma provable_sigma1Preservativity_of_isBound (hG : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 G)
    (hβ : 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last 0)” 🡒 (depthSlashTranslation β β)^[Gⁱ]))
    (hτ : IsBound β τ G m) (hχ : UniformlyImplies G χ) :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (β 🡒 τ) χ := by
  apply provable_imp_of_models (k := 1)
    (hierarchy_fefermanProvableAtᵢ (Presentation.formula 𝗛𝗔).sigma_prop _)
  intro V _ _ v hv
  rw [models_fefermanProvableAtᵢ_iff] at hv ⊢
  obtain ⟨x, rfl⟩ : ∃ x, v = ![x] := ⟨v 0, Matrix.fun_eq_vec_one v⟩
  obtain ⟨n, hn, h₁⟩ :=
    exists_fefermanProvableAtᵢ_imp_depthSlashTranslation β _ (partialTrue 𝚺 0).sigma_prop m hv
  have h₂ := FefermanProvableAtᵢ.mp_of_natCast_le
    (provable_friedman_imp hG hβ hτ (partialTrue 𝚺 0).sigma_prop) hn
    (h₁.friedmanTranslation (Gⁱ/[#1]))
  have h₃ := (provableAtᵢ_rename_iff _ (fun _ : Fin 1 ↦ (1 : Fin 2)) (w := ![x, n]) (by simp)).mpr
    (hχ V ![n])
  apply (provableAtᵢ_rename_iff _ (fun _ : Fin 1 ↦ (0 : Fin 2)) (w := ![x, n]) (by simp)).mp
  apply provableAt_mono _ (h₂.and h₃)
  apply provable_allClosure_imp_iff_kripke.mpr
  intro K hK x bv hbv ⟨h₁, h₂⟩
  rw [Forces.rename, Matrix.constant_eq_singleton] at h₂
  apply Forces.rename.mpr
  rw [Matrix.constant_eq_singleton]
  intro y hy hS
  have hG := h₁ y hy <| (Forces.subst₁ (by simp)).mpr <| by simpa using hS
  exact forces_bShift_iff.mpr <| forces_bShift_iff.mp <|
    h₂ y hy <| by simpa using (Forces.subst₁ (by simp)).mp hG

private lemma exists_isBound_finset {s : Finset (Sentenceᵢ ℒₒᵣ)}
    (h : ∀ ε ∈ s, ∃ G m, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 G ∧ IsBound β ε G m ∧ UniformlyImplies G χ) :
    ∃ G m, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 G ∧ (∀ ε ∈ s, IsBound β ε G m) ∧ UniformlyImplies G χ := by
  classical
  induction s using Finset.induction with
  | empty =>
    use ⊥, 0, by simp, by simp
    intro V _ _ v
    apply FefermanProvableAtᵢ.of_allClosure (.of_presentation (T := 𝗛𝗔) _) v
    exact provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ h ↦ h.elim
  | insert ε s _ ih =>
    obtain ⟨G₁, m₁, hG₁, hm₁, hV₁⟩ := h ε (by simp)
    obtain ⟨G₂, m₂, hG₂, hm₂, hV₂⟩ := ih fun ε hε ↦ h ε (by simp [hε])
    use G₁ ⋎ G₂, max m₁ m₂, by simp [hG₁, hG₂]
    exact ⟨by simpa using ⟨hm₁.or_left, fun ε hε ↦ (hm₂ ε hε).or_right⟩, hV₁.or hV₂⟩

/-- Visser's scheme for the `𝚺ᴬ₁`-preservativity of `𝗛𝗔`: if `β` is the conjunction of the
implications `ε i 🡒 φ i`, and `χ` follows from weakenings of `τ` and of every `ε i` by `β`, then
`𝗛𝗔` proves that `β 🡒 τ` preserves `χ`.

- [Vis02]
-/
theorem provable_sigma1Preservativity_of_isWeakening {ι : Type*} {s : Finset ι}
    {ε φ : ι → Sentenceᵢ ℒₒᵣ} (hβ : 𝗛𝗔 ⊢ β 🡘 ⩕ i ∈ s, ε i 🡒 φ i)
    (hε : ∀ i ∈ s, ∃ ψ, IsWeakening {σ | IsSigma1 σ} β (ε i) ψ ∧ 𝗛𝗔 ⊢ ψ 🡒 χ)
    (hτ : ∃ ψ, IsWeakening {σ | IsSigma1 σ} β τ ψ ∧ 𝗛𝗔 ⊢ ψ 🡒 χ) :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity (β 🡒 τ) χ := by
  classical
  obtain ⟨ψ, hψ, hψχ⟩ := hτ
  obtain ⟨τ', hττ', hτ⟩ := exists_isBound_of_isWeakening hψ
  have hε (i) (hi : i ∈ s) : ∃ ε', 𝗛𝗔 ⊢ ε i 🡘 ε' ∧ ∀ β', 𝗛𝗔 ⊢ β 🡘 β' →
      ∃ G m, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 G ∧ IsBound β' ε' G m ∧ UniformlyImplies G χ := by
    obtain ⟨ψ, hψ, hψχ⟩ := hε i hi
    obtain ⟨ε', hεε', hε⟩ := exists_isBound_of_isWeakening hψ
    use ε', hεε'
    intro β' hβ
    obtain ⟨G, m, hG, hm, hV⟩ := hε β' hβ
    exact ⟨G, m, hG, hm, hV.trans hψχ⟩
  choose! ε' hεε' hε using hε
  let β' : Sentenceᵢ ℒₒᵣ := ⩕ i ∈ s, ε' i 🡒 φ i
  have hββ' : 𝗛𝗔 ⊢ β 🡘 β' := by
    apply E_trans hβ
    apply E_intro <;> apply right_Fconj'_intro
    · exact fun i hi ↦ C_trans (left_Fconj'_intro _ hi) <| CCC_of_C_left <| K_right <| hεε' i hi
    · exact fun i hi ↦ C_trans (left_Fconj'_intro _ hi) <| CCC_of_C_left <| K_left <| hεε' i hi
  obtain ⟨G, m, hG, hm, hV⟩ := exists_isBound_finset (β := β') (χ := χ)
      (s := insert τ' (s.image ε')) <| by
    intro ε hε'
    rcases Finset.mem_insert.mp hε' with rfl | hε'
    · obtain ⟨G, m, hG, hm, hV⟩ := hτ β' hββ'
      exact ⟨G, m, hG, hm, hV.trans hψχ⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hε'
      exact hε i hi β' hββ'
  obtain ⟨m', hm'⟩ := exists_friedman_conj' (β := β') (φ := φ)
    (fun i hi ↦ left_Fconj'_intro _ hi) hG fun i hi ↦
      hm (ε' i) (by simp [Finset.mem_image_of_mem _ hi])
  have hβ' : 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑(max m m') ≤ #(Fin.last 0)” 🡒
      (depthSlashTranslation β' β')^[Gⁱ]) := by
    rw [provable_allClosure_imp_iff_kripke] at hm' ⊢
    exact fun K hK x bv hbv h ↦ hm' K hK x bv hbv (forces_natCast_le_of_max hK hbv h).2
  have h := provable_sigma1Preservativity_of_isBound hG hβ' (hm τ' (by simp)).mono hV
  exact Preservativityᵢ.cut' (Preservativityᵢ.of_provable_imp <| K_left <|
    ECC_of_E_of_E hββ' hττ') h

/-- Visser's scheme for the `𝚺ᴬ₁`-preservativity of `𝗛𝗔`, where every `ε i` and every `τ j` is
replaced by an arbitrary weakening of it.

- [Vis02]
-/
theorem provable_sigma1Preservativity_disj'_of_isWeakening {ι κ : Type*} {s : Finset ι}
    {t : Finset κ} {ε φ ψ : ι → Sentenceᵢ ℒₒᵣ} {τ χ : κ → Sentenceᵢ ℒₒᵣ}
    (hε : ∀ i ∈ s, IsWeakening {σ | IsSigma1 σ} (⩕ i ∈ s, ε i 🡒 φ i) (ε i) (ψ i))
    (hτ : ∀ j ∈ t, IsWeakening {σ | IsSigma1 σ} (⩕ i ∈ s, ε i 🡒 φ i) (τ j) (χ j)) :
    𝗛𝗔 ⊢ 𝗛𝗔.sigma1Preservativity ((⩕ i ∈ s, ε i 🡒 φ i) 🡒 ⩖ j ∈ t, τ j)
      ((⩖ i ∈ s, ψ i) ⋎ ⩖ j ∈ t, χ j) := by
  apply provable_sigma1Preservativity_of_isWeakening E_id
  · exact fun i hi ↦ ⟨ψ i, hε i hi, C_trans (right_Fdisj'_intro _ _ hi) or₁⟩
  · exact ⟨_, .disj' isSigma1_bot hτ, or₂⟩

/-- Visser's scheme for the `𝚺ᴬ₁`-preservativity of `𝗛𝗔` and the `𝚺ᴬ₁` sentences.

- [Vis02]
-/
instance : 𝗛𝗔.sigma1Preservativity.Visser {σ | IsSigma1 σ} where
  visser s t := by
    classical
    apply provable_sigma1Preservativity_of_isWeakening E_id
    · intro p hp
      exact ⟨_, isWeakening_guard _ _ _, right_Fdisj'_intro _ _ <| by grind⟩
    · use ⩖ ε ∈ t, guard {σ | IsSigma1 σ} (⩕ p ∈ s, p.1 🡒 p.2) ε
      constructor
      · exact .disj' isSigma1_bot fun ε _ ↦ isWeakening_guard _ _ ε
      · exact left_Fdisj'_intro _ _ fun ε hε ↦ right_Fdisj'_intro _ _ <| by grind

@[simp, grind .]
lemma isSigma1_standardProvability (T : ArithmeticTheoryᵢ) [T.Presentation 𝚺 1]
    (σ : Sentenceᵢ ℒₒᵣ) : IsSigma1 (𝔅[T] σ) := by
  rw [fefermanProvability_apply]
  exact isSigma1_toIntuitionistic <| hierarchy_fefermanProvabilityPredᵢ T σ

namespace IsSigma1

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] [𝗛𝗔 ⪯ T] {ρ σ τ : Sentenceᵢ ℒₒᵣ}

@[grind <=]
lemma provable_imp_standardProvability (hσ : IsSigma1 σ) : 𝗛𝗔 ⊢ σ 🡒 𝔅[T] σ := by
  obtain ⟨ρ, hρ, h⟩ := hσ
  have h₁ : 𝗛𝗔 ⊢ 𝔅[T] ρⁱ 🡒 𝔅[T] σ :=
    Provabilityᵢ.mono <| WeakerThan.pbl <| K_right h
  exact C_trans (K_left h) <| C_trans (provable_imp_fefermanProvability _ hρ) h₁

@[grind <=]
lemma provable_sigma1Preservativity_imp_imp (hρ : IsSigma1 ρ) :
    𝗛𝗔 ⊢ T.sigma1Preservativity σ τ 🡒 T.sigma1Preservativity (ρ 🡒 σ) (ρ 🡒 τ) := by
  obtain ⟨ρ', hρ', h⟩ := hρ
  have h₁ : 𝗛𝗔 ⊢ T.sigma1Preservativity (ρ 🡒 σ) (ρ'ⁱ 🡒 σ) :=
    of_provable_imp <| WeakerThan.pbl <| CCC_of_C_left <| K_right h
  have h₂ : 𝗛𝗔 ⊢ T.sigma1Preservativity (ρ'ⁱ 🡒 τ) (ρ 🡒 τ) :=
    of_provable_imp <| WeakerThan.pbl <| CCC_of_C_left <| K_left h
  have h₃ : 𝗛𝗔 ⊢ T.sigma1Preservativity σ τ 🡒 T.sigma1Preservativity (ρ'ⁱ 🡒 σ) (ρ'ⁱ 🡒 τ) :=
    Theoryᵢ.provable_sigma1Preservativity_imp_imp hρ'
  have h₄ : 𝗛𝗔 ⊢ T.sigma1Preservativity σ τ 🡒 T.sigma1Preservativity (ρ 🡒 σ) (ρ'ⁱ 🡒 τ) :=
    C_trans (CK_of_C_of_C (C_of_conseq h₁) h₃) cut
  exact C_trans (CK_of_C_of_C h₄ <| C_of_conseq h₂) cut

end IsSigma1

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
