module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local

/-!
# Local reflection for pairs of a `𝚺ᴬ_[n]` and a `𝚷ᴬ_[n]` sentence
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1]

section diagonal

variable (T) (φ : ArithmeticSemisentence 3) (s t : ArithmeticSemisentence 1) {n : ℕ}

/-- `T` proves `φ(k, a, c) 🡒 a ⋎ c` for some `k`, where `k` and the proof are coded below `b`. -/
private def ProvesDisjBelow {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (b a c : V) : Prop :=
  ∃ k < b, ∃ u < b, Proof T u (imp ℒₒᵣ (substNumerals ⌜φ⌝ ![k, a, c]) (a ^⋎ c))

private noncomputable def provesDisjBelow : 𝚫ᴬ₁.Semisentence 3 := .mkDelta
  (.mkSigma “b a c. ∃ k < b, ∃ u < b, ∃ p, !(ssnums (k := 3)) p ⌜φ⌝ k a c ∧ ∃ o, !qqOrDef o a c ∧
    ∃ q, !(impGraph ℒₒᵣ) q p o ∧ !(proof T).sigma u q”)
  (.mkPi “b a c. ∃ k < b, ∃ u < b, ∀ p, !(ssnums (k := 3)) p ⌜φ⌝ k a c → ∀ o, !qqOrDef o a c →
    ∀ q, !(impGraph ℒₒᵣ) q p o → !(proof T).pi u q”)

private noncomputable def leastSigma : ArithmeticSemisentence 2 :=
  “a c. ∃ b, (!(provesDisjBelow T φ).sigma.val b a c ∧
    ∀ d < b, ¬!(provesDisjBelow T φ).pi.val d a c) ∧ ¬!t b”

private noncomputable def leastPi : ArithmeticSemisentence 2 :=
  “a c. ∀ b, (!(provesDisjBelow T φ).sigma.val b a c ∧
    ∀ d < b, ¬!(provesDisjBelow T φ).pi.val d a c) → ¬!s b”

private noncomputable def pairFixedpoint (i : Fin 2) : ArithmeticSentence :=
  multifixedpoint ![leastSigma T φ t, leastPi T φ s] i

section

variable {T φ s t} {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private instance ProvesDisjBelow.defined :
    𝚫ᴬ₁-Relation₃[V] ProvesDisjBelow T φ via provesDisjBelow T φ := .mk <| by
  constructor
  · intro v
    simp [provesDisjBelow, Bounding.HierarchySymbol.Semiformula.val_sigma]
  · intro v
    simp [provesDisjBelow, ProvesDisjBelow, Bounding.HierarchySymbol.Semiformula.val_sigma]

private lemma provesDisjBelow_natCast_iff {b : ℕ} {ξ η : ArithmeticSentence} :
    ProvesDisjBelow T φ (b : V) ⌜ξ⌝ ⌜η⌝ ↔ ProvesDisjBelow T φ b (⌜ξ⌝ : ℕ) ⌜η⌝ := by
  simpa using
    (Defined.shigmaOne_absolute V (φ := provesDisjBelow T φ)
      (R := fun v ↦ ProvesDisjBelow T φ (v 0) (v 1) (v 2))
      (R' := fun v ↦ ProvesDisjBelow T φ (v 0) (v 1) (v 2))
      ProvesDisjBelow.defined ProvesDisjBelow.defined ![b, ⌜ξ⌝, ⌜η⌝]).symm

private lemma imp_substNumerals_eq_quote {k : ℕ} {ξ η : ArithmeticSentence} :
    imp ℒₒᵣ (substNumerals ⌜φ⌝ ![k, ⌜ξ⌝, ⌜η⌝]) (⌜ξ⌝ ^⋎ ⌜η⌝) =
      (⌜φ/[(k : ArithmeticSemiterm Empty 0), ⌜ξ⌝, ⌜η⌝] 🡒 ξ ⋎ η⌝ : ℕ) := by
  have h := substNumerals_app_quote (V := ℕ) φ ![k, ⌜ξ⌝, ⌜η⌝]
  have e : (fun i ↦ ((![k, ⌜ξ⌝, ⌜η⌝] i : ℕ) : ArithmeticSemiterm Empty 0)) =
      ![(k : ArithmeticSemiterm Empty 0), ⌜ξ⌝, ⌜η⌝] := by
    funext i
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  rw [e] at h
  simp only [natCast_nat] at h
  rw [show substNumerals ⌜φ⌝ ![k, ⌜ξ⌝, ⌜η⌝] = _ from h]
  simp [Sentence.quote_eq]

private lemma provesDisjBelow_nat_iff {b : ℕ} {ξ η : ArithmeticSentence} :
    ProvesDisjBelow T φ b (⌜ξ⌝ : ℕ) ⌜η⌝ ↔ ∃ k < b, ∃ u < b,
      Proof T u (⌜φ/[(k : ArithmeticSemiterm Empty 0), ⌜ξ⌝, ⌜η⌝] 🡒 ξ ⋎ η⌝ : ℕ) := by
  simp only [ProvesDisjBelow, imp_substNumerals_eq_quote]

variable (T φ) in
/-- `b` is the least bound of a proof of `φ(k, ξ, η) 🡒 ξ ⋎ η`. -/
private def IsLeastBound (ξ η : ArithmeticSentence) (b : V) : Prop :=
  ProvesDisjBelow T φ b ⌜ξ⌝ ⌜η⌝ ∧ ∀ d < b, ¬ProvesDisjBelow T φ d ⌜ξ⌝ ⌜η⌝

private lemma exists_isLeastBound {ξ η : ArithmeticSentence} {k : ℕ}
    (h : T ⊢ φ/[(k : ArithmeticSemiterm Empty 0), ⌜ξ⌝, ⌜η⌝] 🡒 ξ ⋎ η) :
    ∃ N : ℕ, IsLeastBound T φ ξ η N := by
  classical
  obtain ⟨d⟩ := h
  have h : ∃ b : ℕ, ProvesDisjBelow T φ b (⌜ξ⌝ : ℕ) ⌜η⌝ :=
    ⟨max k ⌜d⌝ + 1, provesDisjBelow_nat_iff.mpr ⟨k, by grind, ⌜d⌝, by grind, by simp⟩⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun d hd ↦ Nat.find_min h hd⟩

private lemma IsLeastBound.exists_provable {ξ η : ArithmeticSentence} {N : ℕ}
    (h : IsLeastBound T φ ξ η N) :
    ∃ k < N, T ⊢ φ/[(k : ArithmeticSemiterm Empty 0), ⌜ξ⌝, ⌜η⌝] 🡒 ξ ⋎ η := by
  obtain ⟨k, hk, u, -, hu⟩ := provesDisjBelow_nat_iff.mp h.1
  exact ⟨k, hk, provable_iff_provable.mp ⟨u, hu⟩⟩

private lemma isLeastBound_iff_eq {N : ℕ} {ξ η : ArithmeticSentence}
    (hN : IsLeastBound T φ ξ η N) {b : V} : IsLeastBound T φ ξ η b ↔ b = N := by
  have h : IsLeastBound T φ ξ η (N : V) := by
    use provesDisjBelow_natCast_iff.mpr hN.1
    intro d hd
    obtain ⟨d, rfl⟩ := eq_nat_of_lt_nat hd
    exact fun h ↦ hN.2 d (by simpa using hd) (provesDisjBelow_natCast_iff.mp h)
  constructor
  · intro hb
    exact le_antisymm (le_of_not_gt fun hlt ↦ hb.2 _ hlt h.1)
      (le_of_not_gt fun hlt ↦ h.2 _ hlt hb.1)
  · rintro rfl
    exact h

variable (T φ s t) in
private lemma models_pairFixedpoint_iff (i : Fin 2) :
    V↓[ℒₒᵣ] ⊧ pairFixedpoint T φ s t i ↔
      V ⊧/![⌜pairFixedpoint T φ s t 0⌝, ⌜pairFixedpoint T φ s t 1⌝]
        (![leastSigma T φ t, leastPi T φ s] i) := by
  have h := models_of_provable (M := V) inferInstance
    (multidiagonal (T := 𝗜𝚺₁) ![leastSigma T φ t, leastPi T φ s] (i := i))
  have e : (fun j ↦ ⌜pairFixedpoint T φ s t j⌝ : Fin 2 → V) =
      ![⌜pairFixedpoint T φ s t 0⌝, ⌜pairFixedpoint T φ s t 1⌝] :=
    Matrix.fun_eq_vec_two _
  rw [← e]
  simpa [pairFixedpoint, models_iff, Function.comp_def, Matrix.empty_eq] using h

variable (T φ s t) in
private lemma models_pairFixedpoint_zero_iff :
    V↓[ℒₒᵣ] ⊧ pairFixedpoint T φ s t 0 ↔
      ∃ b : V, IsLeastBound T φ (pairFixedpoint T φ s t 0) (pairFixedpoint T φ s t 1) b ∧
        ¬V ⊧/![b] t := by
  apply (models_pairFixedpoint_iff T φ s t 0).trans
  simp [leastSigma, IsLeastBound, Bounding.HierarchySymbol.Semiformula.val_sigma,
    (ProvesDisjBelow.defined (T := T) (φ := φ) (V := V)).proper.iff']

variable (T φ s t) in
private lemma models_pairFixedpoint_one_iff :
    V↓[ℒₒᵣ] ⊧ pairFixedpoint T φ s t 1 ↔
      ∀ b : V, IsLeastBound T φ (pairFixedpoint T φ s t 0) (pairFixedpoint T φ s t 1) b →
        ¬V ⊧/![b] s := by
  apply (models_pairFixedpoint_iff T φ s t 1).trans
  simp [leastPi, IsLeastBound, Bounding.HierarchySymbol.Semiformula.val_sigma,
    (ProvesDisjBelow.defined (T := T) (φ := φ) (V := V)).proper.iff']

end

variable {T φ s t}

private lemma hierarchy_leastSigma (ht : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 1) t) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) (leastSigma T φ t) := by
  have h : 1 ≤ n + 1 := Nat.le_add_left 1 n
  simp [leastSigma, (provesDisjBelow T φ).sigma.sigma_prop.mono h,
    (provesDisjBelow T φ).pi.pi_prop.mono h, ht]

private lemma hierarchy_leastPi (hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) s) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 1) (leastPi T φ s) := by
  have h : 1 ≤ n + 1 := Nat.le_add_left 1 n
  simp [leastPi, (provesDisjBelow T φ).sigma.sigma_prop.mono h,
    (provesDisjBelow T φ).pi.pi_prop.mono h, hs]

variable [𝗜𝚺₁ ⪯ T]

private lemma exists_sigma_iff_pairFixedpoint (ht : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 1) t) :
    ∃ σ, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) σ ∧ T ⊢ pairFixedpoint T φ s t 0 🡘 σ :=
  ⟨_, by simpa using hierarchy_leastSigma ht,
    multidiagonal (T := T) ![leastSigma T φ t, leastPi T φ s] (i := 0)⟩

private lemma exists_pi_iff_pairFixedpoint (hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) s) :
    ∃ π, ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 1) π ∧ T ⊢ pairFixedpoint T φ s t 1 🡘 π :=
  ⟨_, by simpa using hierarchy_leastPi hs,
    multidiagonal (T := T) ![leastSigma T φ t, leastPi T φ s] (i := 1)⟩

private lemma provable_pairFixedpoint_zero_iff {N : ℕ}
    (hN : IsLeastBound T φ (pairFixedpoint T φ s t 0) (pairFixedpoint T φ s t 1) N) :
    T ⊢ pairFixedpoint T φ s t 0 🡘 ∼t/[(N : ArithmeticSemiterm Empty 0)] :=
  WeakerThan.pbl (𝓢 := 𝗜𝚺₁) <| Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    have h := models_pairFixedpoint_zero_iff (V := V) T φ s t
    simp only [isLeastBound_iff_eq hN, exists_eq_left] at h
    simpa [models_iff] using h

private lemma provable_pairFixedpoint_one_iff {N : ℕ}
    (hN : IsLeastBound T φ (pairFixedpoint T φ s t 0) (pairFixedpoint T φ s t 1) N) :
    T ⊢ pairFixedpoint T φ s t 1 🡘 ∼s/[(N : ArithmeticSemiterm Empty 0)] :=
  WeakerThan.pbl (𝓢 := 𝗜𝚺₁) <| Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    have h := models_pairFixedpoint_one_iff (V := V) T φ s t
    simp only [isLeastBound_iff_eq hN, forall_eq] at h
    simpa [models_iff] using h

variable (T φ) in
/-- A diagonal pair of a `𝚺` and a `𝚷` sentence: as soon as `T` proves one of the implications
`φ(k, ξ, η) 🡒 ξ ⋎ η`, the two sentences are the negations of `t(N)` and `s(N)` for a bound `N` of
such a `k`. -/
lemma exists_pair_iff_neg_of_provable (hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) s)
    (ht : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 1) t) :
    ∃ ξ η : ArithmeticSentence, (∃ σ, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) σ ∧ T ⊢ ξ 🡘 σ) ∧
      (∃ π, ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 1) π ∧ T ⊢ η 🡘 π) ∧
      ((∃ k : ℕ, T ⊢ φ/[(k : ArithmeticSemiterm Empty 0), ⌜ξ⌝, ⌜η⌝] 🡒 ξ ⋎ η) →
        ∃ N : ℕ, ∃ k < N, T ⊢ φ/[(k : ArithmeticSemiterm Empty 0), ⌜ξ⌝, ⌜η⌝] 🡒 ξ ⋎ η ∧
          T ⊢ ξ 🡘 ∼t/[(N : ArithmeticSemiterm Empty 0)] ∧
          T ⊢ η 🡘 ∼s/[(N : ArithmeticSemiterm Empty 0)]) := by
  refine ⟨pairFixedpoint T φ s t 0, pairFixedpoint T φ s t 1, exists_sigma_iff_pairFixedpoint ht,
    exists_pi_iff_pairFixedpoint hs, ?_⟩
  rintro ⟨k, hk⟩
  obtain ⟨N, hN⟩ := exists_isLeastBound hk
  obtain ⟨k', hk', h⟩ := hN.exists_provable
  exact ⟨N, k', hk', h, provable_pairFixedpoint_zero_iff hN, provable_pairFixedpoint_one_iff hN⟩

private lemma provable_neg_of_imp_box_neg {γ : ArithmeticSentence}
    (h : T ⊢ γ 🡒 T.standardProvability (∼γ) 🡒 ∼γ) : T ⊢ ∼γ :=
  ProvabilityAbstraction.löb_theorem (𝔅 := T.standardProvability) (by cl_prover [h])

variable (T s t) in
private noncomputable def boxOr : ArithmeticSemisentence 3 :=
  “k a c. (!s k ∧ !t k) ∧ ∃ d, !qqOrDef d a c ∧ !(provable T) d”

variable (T s) in
private noncomputable def boxAndBox : ArithmeticSemisentence 3 :=
  “k a c. !s k ∧ !(provable T) a ∧ !(provable T) c”

omit [𝗜𝚺₁ ⪯ T] in
private lemma provable_boxOr_iff {k : ℕ} {ξ η : ArithmeticSentence} :
    𝗜𝚺₁ ⊢ (boxOr T s t)/[(k : ArithmeticSemiterm Empty 0), ⌜ξ⌝, ⌜η⌝] 🡘
      (s/[(k : ArithmeticSemiterm Empty 0)] ⋏ t/[(k : ArithmeticSemiterm Empty 0)]) ⋏
        T.standardProvability (ξ ⋎ η) :=
  Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    have h : V ⊧/![(k : V), ⌜ξ⌝, ⌜η⌝] (boxOr T s t) ↔
        (V ⊧/![(k : V)] s ∧ V ⊧/![(k : V)] t) ∧ Provable T (⌜ξ ⋎ η⌝ : V) := by
      simp [boxOr, Sentence.quote_eq]
    simpa [models_iff, standardProvability_def] using h

omit [𝗜𝚺₁ ⪯ T] in
private lemma provable_boxAndBox_iff {k : ℕ} {ξ η : ArithmeticSentence} :
    𝗜𝚺₁ ⊢ (boxAndBox T s)/[(k : ArithmeticSemiterm Empty 0), ⌜ξ⌝, ⌜η⌝] 🡘
      s/[(k : ArithmeticSemiterm Empty 0)] ⋏
        T.standardProvability ξ ⋏ T.standardProvability η :=
  Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    simp [models_iff, boxAndBox, standardProvability_def]

/-- If `s(k) ⋏ t(k)` is consistent with `T` for every `k`, and gets stronger with `k`, then none of
these sentences proves local reflection for every disjunction of a `𝚺` and a `𝚷` sentence. -/
theorem exists_unprovable_refl_or (hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) s)
    (ht : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 1) t)
    (hmono : ∀ {k N : ℕ}, k < N →
      T ⊢ s/[(N : ArithmeticSemiterm Empty 0)] ⋏ t/[(N : ArithmeticSemiterm Empty 0)] 🡒
        s/[(k : ArithmeticSemiterm Empty 0)] ⋏ t/[(k : ArithmeticSemiterm Empty 0)])
    (hC : ∀ k : ℕ,
      T ⊬ ∼(s/[(k : ArithmeticSemiterm Empty 0)] ⋏ t/[(k : ArithmeticSemiterm Empty 0)])) :
    ∃ σ π : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) σ ∧
      ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 1) π ∧ ∀ k : ℕ,
        T ⊬ s/[(k : ArithmeticSemiterm Empty 0)] ⋏ t/[(k : ArithmeticSemiterm Empty 0)] 🡒
          T.standardProvability.refl (σ ⋎ π) := by
  obtain ⟨ξ, η, ⟨σ, hσ, e₁⟩, ⟨π, hπ, e₂⟩, H⟩ :=
    exists_pair_iff_neg_of_provable T (boxOr T s t) hs ht
  have e₃ : T ⊢ ξ ⋎ η 🡘 σ ⋎ π := by cl_prover [e₁, e₂]
  have e₄ : T ⊢ T.standardProvability (ξ ⋎ η) 🡘 T.standardProvability (σ ⋎ π) :=
    WeakerThan.pbl <| ProvabilityAbstraction.Provability.ext (𝔅 := T.standardProvability) e₃
  have e (k : ℕ) : T ⊢ _ := WeakerThan.pbl (provable_boxOr_iff (T := T) (s := s) (t := t)
    (k := k) (ξ := ξ) (η := η))
  refine ⟨σ, π, hσ, hπ, fun k hk ↦ ?_⟩
  obtain ⟨N, k', hk', h₁, h₂, h₃⟩ := H ⟨k, C_trans (K_left (e k)) <| by
    simp only [ProvabilityAbstraction.Provability.refl] at hk
    generalize ξ ⋎ η = ψ₁, σ ⋎ π = ψ₂ at hk e₃ e₄ ⊢
    cl_prover [hk, e₃, e₄]⟩
  replace h₁ := C_trans (K_right (e k')) h₁
  have h₄ := hmono hk'
  apply hC N
  set γ := s/[(N : ArithmeticSemiterm Empty 0)] ⋏ t/[(N : ArithmeticSemiterm Empty 0)]
  have h₅ : T ⊢ ξ ⋎ η 🡘 ∼γ := by cl_prover [h₂, h₃]
  have h₆ : T ⊢ T.standardProvability (∼γ) 🡒 T.standardProvability (ξ ⋎ η) :=
    WeakerThan.pbl <| T.standardProvability.mono (K_right h₅)
  apply provable_neg_of_imp_box_neg
  generalize ξ ⋎ η = ψ₁, s/[(k' : ArithmeticSemiterm Empty 0)] ⋏
    t/[(k' : ArithmeticSemiterm Empty 0)] = ψ₂ at h₁ h₄ h₅ h₆
  clear_value γ
  cl_prover [h₁, h₄, h₅, h₆]

private lemma provable_and_box_imp_or_of_refl_or_refl {γ ξ η σ π : ArithmeticSentence}
    (e₁ : T ⊢ ξ 🡘 σ) (e₂ : T ⊢ η 🡘 π)
    (h : T ⊢ γ 🡒 T.standardProvability.refl σ ⋎ T.standardProvability.refl π) :
    T ⊢ γ ⋏ T.standardProvability ξ ⋏ T.standardProvability η 🡒 ξ ⋎ η := by
  have h₁ : T ⊢ T.standardProvability ξ 🡒 T.standardProvability σ :=
    WeakerThan.pbl <| T.standardProvability.mono (K_left e₁)
  have h₂ : T ⊢ T.standardProvability η 🡒 T.standardProvability π :=
    WeakerThan.pbl <| T.standardProvability.mono (K_left e₂)
  have h₃ : T ⊢ γ ⋏ T.standardProvability ξ ⋏ T.standardProvability η 🡒
      γ ⋏ T.standardProvability σ ⋏ T.standardProvability π :=
    CKK_of_C_of_C C_id (CKK_of_C_of_C h₁ h₂)
  have h₄ : T ⊢ σ ⋎ π 🡒 ξ ⋎ η := CAA_of_C_of_C (K_right e₁) (K_right e₂)
  refine C_trans h₃ (C_trans ?_ h₄)
  simp only [ProvabilityAbstraction.Provability.refl] at h
  cl_prover [h]

/-- If `s(k)` is consistent with `T` for every `k`, gets stronger with `k`, and is equivalent to a
`𝚷` sentence, then none of these sentences proves for every `𝚺` sentence and every `𝚷` sentence that
local reflection holds for one of them. -/
theorem exists_unprovable_refl_or_refl (hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) s)
    (hs' : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 1) s)
    (hmono : ∀ {k N : ℕ}, k < N → T ⊢ s/[(N : ArithmeticSemiterm Empty 0)] 🡒
      s/[(k : ArithmeticSemiterm Empty 0)])
    (hC : ∀ k : ℕ, T ⊬ ∼s/[(k : ArithmeticSemiterm Empty 0)]) :
    ∃ σ π : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) σ ∧
      ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 1) π ∧ ∀ k : ℕ,
        T ⊬ s/[(k : ArithmeticSemiterm Empty 0)] 🡒
          T.standardProvability.refl σ ⋎ T.standardProvability.refl π := by
  obtain ⟨ξ, η, ⟨σ, hσ, e₁⟩, ⟨π, hπ, e₂⟩, H⟩ :=
    exists_pair_iff_neg_of_provable T (boxAndBox T s) hs hs'
  have e (k : ℕ) : T ⊢ _ := WeakerThan.pbl (provable_boxAndBox_iff (T := T) (s := s)
    (k := k) (ξ := ξ) (η := η))
  refine ⟨σ, π, hσ, hπ, fun k hk ↦ ?_⟩
  obtain ⟨N, k', hk', h₁, h₂, h₃⟩ := H ⟨k, C_trans (K_left (e k)) <|
    provable_and_box_imp_or_of_refl_or_refl e₁ e₂ hk⟩
  replace h₁ := C_trans (K_right (e k')) h₁
  have h₄ := hmono hk'
  apply hC N
  set γ := s/[(N : ArithmeticSemiterm Empty 0)]
  have h₅ : T ⊢ ξ ⋎ η 🡒 ∼γ := by cl_prover [h₂, h₃]
  have h₆ : T ⊢ T.standardProvability (∼γ) 🡒 T.standardProvability ξ :=
    WeakerThan.pbl <| T.standardProvability.mono (K_right h₂)
  have h₇ : T ⊢ T.standardProvability (∼γ) 🡒 T.standardProvability η :=
    WeakerThan.pbl <| T.standardProvability.mono (K_right h₃)
  apply provable_neg_of_imp_box_neg
  generalize ξ ⋎ η = ψ₁ at h₁ h₅
  clear_value γ
  cl_prover [h₁, h₄, h₅, h₆, h₇]

end diagonal

section compact

variable {R : ArithmeticTheory} {γ : ℕ → ArithmeticSentence}

omit [T.Presentation 𝚺 1] in
/-- If every axiom of `R` follows from some member of a chain of sentences of increasing strength,
then so does every theorem of `T ∪ R`. -/
private lemma exists_provable_imp_of_union (hγ : ∀ {k N : ℕ}, k < N → T ⊢ γ N 🡒 γ k)
    (hR : ∀ ρ ∈ R, ∃ k, T ⊢ γ k 🡒 ρ) {ψ : ArithmeticSentence} (h : T ∪ R ⊢ ψ) :
    ∃ k, T ⊢ γ k 🡒 ψ := by
  classical
  obtain ⟨⟨s, hs⟩, hsψ⟩ := Theory.compact_add_right h
  choose! k hk using hR
  use s.sup k + 1
  refine C_trans (right_Fconj_intro _ _ fun ρ hρ ↦ ?_) hsψ
  exact C_trans (hγ (Nat.lt_succ_of_le (Finset.le_sup hρ))) (hk ρ (hs hρ))

end compact

section truth

variable (T) (Γ : Polarity) (n : ℕ)

/-- Local reflection of `T` for the prenex `Γ` sentences of level `n + 1` with code below `k`. -/
private noncomputable def reflBelow : ArithmeticSemisentence 1 :=
  “k. ∀ y < k, !(isSentence ℒₒᵣ).sigma.val y ∧ !(isPrenexHierarchy Γ (n + 1)).sigma.val y ∧
    !(provable T).val y → !(partialTrue Γ n).val y”

/-- Local reflection of `T` for the disjunctions of a prenex `𝚺` and a prenex `𝚷` sentence of level
`n + 1` with codes below `k`. -/
private noncomputable def reflOrBelow : ArithmeticSemisentence 1 :=
  “k. ∀ y < k, ∀ z < k, (!(isSentence ℒₒᵣ).sigma.val y ∧ !(isSentence ℒₒᵣ).sigma.val z ∧
    !(isPrenexHierarchy 𝚺 (n + 1)).sigma.val y ∧ !(isPrenexHierarchy 𝚷 (n + 1)).sigma.val z ∧
    ∃ d, !qqOrDef.val d y z ∧ !(provable T).val d) →
    !(partialTrue 𝚺 n).val y ∨ !(partialTrue 𝚷 n).val z”

variable {T Γ n}

private lemma hierarchy_reflBelow : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) (reflBelow T Γ (n + 1)) := by
  have h' : 1 < n + 2 := by omega
  have h₁ : ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 2) (isSentence ℒₒᵣ).sigma.val :=
    (isSentence ℒₒᵣ).sigma.sigma_prop.strict_mono _ h'
  have h₂ : ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 2) (isPrenexHierarchy Γ (n + 2)).sigma.val :=
    (isPrenexHierarchy Γ (n + 2)).sigma.sigma_prop.strict_mono _ h'
  have h₃ : ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 2) (provable T).val :=
    (provable T).sigma_prop.strict_mono _ h'
  have h₄ : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) (partialTrue Γ (n + 1)).val := by
    cases Γ
    · exact (partialTrue 𝚺 (n + 1)).sigma_prop
    · exact (partialTrue 𝚷 (n + 1)).pi_prop
  simp [reflBelow, h₁, h₂, h₃, h₄]

private lemma hierarchy_reflOrBelow : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) (reflOrBelow T n) := by
  have h' : 1 < n + 2 := by omega
  have h₁ : ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 2) (isSentence ℒₒᵣ).sigma.val :=
    (isSentence ℒₒᵣ).sigma.sigma_prop.strict_mono _ h'
  have h₂ (Γ' : Polarity) :
      ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 2) (isPrenexHierarchy Γ' (n + 1)).sigma.val :=
    (isPrenexHierarchy Γ' (n + 1)).sigma.sigma_prop.strict_mono _ h'
  have h₃ : ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 2)
      (“z y k. ∃ d, !qqOrDef.val d y z ∧ !(provable T).val d” : ArithmeticSemisentence 3) :=
    Bounding.Hierarchy.strict_mono (Γ := 𝚺) (s := 1)
      (by simp [(provable T).sigma_prop, qqOrDef.sigma_prop.mono (Nat.zero_le 1)]) _ h'
  have h₄ : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) (partialTrue 𝚺 n).val :=
    (partialTrue 𝚺 n).sigma_prop.strict_mono _ (by omega)
  have h₅ : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) (partialTrue 𝚷 n).val :=
    (partialTrue 𝚷 n).pi_prop.strict_mono _ (by omega)
  simpa [reflOrBelow, h₁, h₂] using ⟨h₃, h₄, h₅⟩

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k : V}

private lemma eval_partialTrue_iff {y : V} :
    V ⊧/![y] (partialTrue Γ n).val ↔ PartialTrue Γ (n + 1) y := by
  cases Γ
  · simp [(PartialTrue.sigma_defined (V := V) n).df]
  · simp [(PartialTrue.pi_defined (V := V) n).df]

private lemma eval_reflBelow_iff : V ⊧/![k] (reflBelow T Γ n) ↔
    ∀ y < k, (ℒₒᵣ).IsSentence y → IsPrenexHierarchy Γ (n + 1) y → Provable T y →
      PartialTrue Γ (n + 1) y := by
  simp [reflBelow, ← eval_partialTrue_iff, Bounding.HierarchySymbol.Semiformula.val_sigma]

private lemma eval_reflOrBelow_iff : V ⊧/![k] (reflOrBelow T n) ↔
    ∀ y < k, ∀ z < k, (ℒₒᵣ).IsSentence y → (ℒₒᵣ).IsSentence z → IsPrenexHierarchy 𝚺 (n + 1) y →
      IsPrenexHierarchy 𝚷 (n + 1) z → Provable T (y ^⋎ z) →
        PartialTrue 𝚺 (n + 1) y ∨ PartialTrue 𝚷 (n + 1) z := by
  simp [reflOrBelow, ← eval_partialTrue_iff, Bounding.HierarchySymbol.Semiformula.val_sigma]

private lemma exists_prenex_of_isPrenexHierarchy_of_lt_natCast {N : ℕ} {y : V} (hy : y < N)
    (hs : (ℒₒᵣ).IsSentence y) (hp : IsPrenexHierarchy Γ (n + 1) y) :
    ∃ φ : ℬ[<, ℒₒᵣ].Prenex Γ (n + 1) Empty 0, y = ⌜φ.val⌝ := by
  obtain ⟨i, rfl⟩ := eq_nat_of_lt_nat hy
  obtain ⟨σ, rfl⟩ := Language.IsSemisentence.sound_natCast (n := 0) (by simpa using hs)
  rw [Sentence.coe_quote_eq_quote] at hp ⊢
  obtain ⟨φ, rfl⟩ := (isPrenexHierarchy_quote_iff σ).mp hp
  exact ⟨φ, rfl⟩

end

private lemma provable_reflBelow_imp_of_lt {k N : ℕ} (h : k < N) :
    𝗜𝚺₁ ⊢ (reflBelow T Γ n)/[(N : ArithmeticSemiterm Empty 0)] 🡒
      (reflBelow T Γ n)/[(k : ArithmeticSemiterm Empty 0)] :=
  Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    suffices V ⊧/![(N : V)] (reflBelow T Γ n) → V ⊧/![(k : V)] (reflBelow T Γ n) by
      simpa [models_iff] using this
    simp only [eval_reflBelow_iff]
    exact fun H y hy ↦ H y (hy.trans (by exact_mod_cast h))

private lemma provable_reflOrBelow_imp_of_lt {k N : ℕ} (h : k < N) :
    𝗜𝚺₁ ⊢ (reflOrBelow T n)/[(N : ArithmeticSemiterm Empty 0)] 🡒
      (reflOrBelow T n)/[(k : ArithmeticSemiterm Empty 0)] :=
  Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    suffices V ⊧/![(N : V)] (reflOrBelow T n) → V ⊧/![(k : V)] (reflOrBelow T n) by
      simpa [models_iff] using this
    simp only [eval_reflOrBelow_iff]
    have h' : (k : V) < N := by exact_mod_cast h
    exact fun H y hy z hz ↦ H y (hy.trans h') z (hz.trans h')

private lemma provable_reflBelow_imp_refl (φ : ℬ[<, ℒₒᵣ].Prenex Γ (n + 1) Empty 0) :
    𝗜𝚺₁ ⊢ (reflBelow T Γ n)/[((⌜φ.val⌝ + 1 : ℕ) : ArithmeticSemiterm Empty 0)] 🡒
      T.standardProvability.refl φ.val :=
  Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    suffices V ⊧/![((⌜φ.val⌝ + 1 : ℕ) : V)] (reflBelow T Γ n) →
        Provable T (⌜φ.val⌝ : V) → V↓[ℒₒᵣ] ⊧ φ.val by
      simpa [models_iff, standardProvability_def] using this
    rw [eval_reflBelow_iff]
    exact fun H h ↦ (partialTrue_quote_iff φ).mp <| H _ (by simp) (.quote _)
      ((isPrenexHierarchy_quote_iff _).mpr ⟨φ, rfl⟩) h

private lemma provable_reflOrBelow_imp_refl (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (n + 1) Empty 0)
    (ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 1) Empty 0) :
    𝗜𝚺₁ ⊢ (reflOrBelow T n)/[((max ⌜φ.val⌝ ⌜ψ.val⌝ + 1 : ℕ) : ArithmeticSemiterm Empty 0)] 🡒
      T.standardProvability.refl (φ.val ⋎ ψ.val) :=
  Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    suffices V ⊧/![((max ⌜φ.val⌝ ⌜ψ.val⌝ + 1 : ℕ) : V)] (reflOrBelow T n) →
        Provable T (⌜φ.val ⋎ ψ.val⌝ : V) → V↓[ℒₒᵣ] ⊧ φ.val ∨ V↓[ℒₒᵣ] ⊧ ψ.val by
      simpa [models_iff, standardProvability_def] using this
    rw [eval_reflOrBelow_iff]
    intro H h
    have h₁ : (⌜φ.val⌝ : V) < ((max ⌜φ.val⌝ ⌜ψ.val⌝ + 1 : ℕ) : V) := by
      rw [← Sentence.coe_quote_eq_quote]
      exact Nat.cast_lt.mpr (by grind)
    have h₂ : (⌜ψ.val⌝ : V) < ((max ⌜φ.val⌝ ⌜ψ.val⌝ + 1 : ℕ) : V) := by
      rw [← Sentence.coe_quote_eq_quote]
      exact Nat.cast_lt.mpr (by grind)
    exact (H _ h₁ _ h₂ (.quote _) (.quote _) ((isPrenexHierarchy_quote_iff _).mpr ⟨φ, rfl⟩)
      ((isPrenexHierarchy_quote_iff _).mpr ⟨ψ, rfl⟩) (by simpa [Sentence.quote_eq] using h)).imp
      (partialTrue_quote_iff φ).mp (partialTrue_quote_iff ψ).mp

variable {S : ArithmeticTheory} [𝗜𝚺₁ ⪯ S]

private lemma provable_reflBelow
    (h : ∀ φ : ℬ[<, ℒₒᵣ].Prenex Γ (n + 1) Empty 0, S ⊢ T.standardProvability.refl φ.val) (N : ℕ) :
    S ⊢ (reflBelow T Γ n)/[(N : ArithmeticSemiterm Empty 0)] :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ S := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans inferInstance
  Arithmetic.complete.{0} _ _ fun V _ hV ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ S inferInstance
    suffices V ⊧/![(N : V)] (reflBelow T Γ n) by simpa [models_iff] using this
    rw [eval_reflBelow_iff]
    intro y hy hs hp hpr
    obtain ⟨φ, rfl⟩ := exists_prenex_of_isPrenexHierarchy_of_lt_natCast hy hs hp
    exact (partialTrue_quote_iff φ).mpr <| Semantics.Imp.models_imply.mp
      (models_of_provable hV (h φ)) (by simpa [models_iff, standardProvability_def] using hpr)

private lemma provable_reflOrBelow
    (h : ∀ (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (n + 1) Empty 0) (ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 1) Empty 0),
      S ⊢ T.standardProvability.refl (φ.val ⋎ ψ.val)) (N : ℕ) :
    S ⊢ (reflOrBelow T n)/[(N : ArithmeticSemiterm Empty 0)] :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ S := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans inferInstance
  Arithmetic.complete.{0} _ _ fun V _ hV ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ S inferInstance
    suffices V ⊧/![(N : V)] (reflOrBelow T n) by simpa [models_iff] using this
    rw [eval_reflOrBelow_iff]
    intro y hy z hz hs hs' hp hp' hpr
    obtain ⟨φ, rfl⟩ := exists_prenex_of_isPrenexHierarchy_of_lt_natCast hy hs hp
    obtain ⟨ψ, rfl⟩ := exists_prenex_of_isPrenexHierarchy_of_lt_natCast hz hs' hp'
    have h₁ : V↓[ℒₒᵣ] ⊧ φ.val ⋎ ψ.val := Semantics.Imp.models_imply.mp
      (models_of_provable hV (h φ ψ))
      (by simpa [models_iff, standardProvability_def, Sentence.quote_eq] using hpr)
    exact (Semantics.Or.models_or.mp h₁).imp (partialTrue_quote_iff φ).mpr
      (partialTrue_quote_iff ψ).mpr

end truth

/-- The disjunctions of a `𝚺ᴬ_[n]` and a `𝚷ᴬ_[n]` sentence. -/
def IsSigmaOrPi (n : ℕ) (φ : ArithmeticSentence) : Prop :=
  ∃ σ π, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n σ ∧ ℬ[<, ℒₒᵣ].Hierarchy 𝚷 n π ∧ φ = σ ⋎ π

variable {n : ℕ} [𝗜𝚺₁ ⪯ T]

private lemma provable_refl_of_iff {φ ψ : ArithmeticSentence} (h : T ⊢ φ 🡘 ψ) :
    T ⊢ T.standardProvability.refl ψ 🡒 T.standardProvability.refl φ := by
  have : T ⊢ T.standardProvability φ 🡒 T.standardProvability ψ :=
    WeakerThan.pbl <| T.standardProvability.mono (K_left h)
  cl_prover [h, this]

/-- Local reflection for `Γ` sentences of level `2 ≤ n` has a recursively enumerable axiomatization
by prenex `Γ` sentences of the same level. -/
theorem exists_prenex_axiomatization_localReflectionOn (Γ : Polarity) [𝗕𝚺(n + 2) ⪯ T] :
    ∃ (U : ArithmeticTheory) (_ : U.Presentation 𝚺 1),
      (∀ σ ∈ U, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (n + 2) σ) ∧
        T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T ≊ T ∪ U := by
  let φ := (hierarchy_reflBelow (T := T) (n := n) (Γ := Γ)).prenex
  let U : ArithmeticTheory := Set.range fun k : ℕ ↦ φ.val/[(k : ArithmeticSemiterm Empty 0)]
  have hφ (k : ℕ) : T ⊢ (reflBelow T Γ (n + 1))/[(k : ArithmeticSemiterm Empty 0)] 🡘
      φ.val/[(k : ArithmeticSemiterm Empty 0)] :=
    have : 𝗘𝗤 ℒₒᵣ ⪯ T := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₁).trans inferInstance
    Arithmetic.complete.{0} _ _ fun V _ hV ↦ by
      have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ T inferInstance
      have h := models_of_provable hV
        ((hierarchy_reflBelow (T := T) (n := n) (Γ := Γ)).provable_prenex T)
      simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
        LogicalConnective.Prop.iff_eq] at h
      simpa [models_iff, -Bounding.Prenex.val_piInv, -Bounding.Prenex.val_sigmaInv] using
        h ![(k : V)]
  have : U.RE := .range_subst_numeral _
  refine ⟨U, Theory.RE.sigma1_presentation _, ?_, Equiv.antisymm ⟨?_, ?_⟩⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨φ.rew (Rew.subst ![(k : ArithmeticSemiterm Empty 0)]),
      (Bounding.Prenex.val_rew _ _).symm⟩
  · have hT : T ⪯ T ∪ U := WeakerThan.ofSubset Set.subset_union_left
    apply WeakerThan.ofAxm!
    rintro _ (hσ | ⟨σ, hσ, rfl⟩)
    · exact by_axm (Set.mem_union_left _ hσ)
    · have h₁ : T ∪ U ⊢ φ.val/[((⌜hσ.prenex.val⌝ + 1 : ℕ) : ArithmeticSemiterm Empty 0)] :=
        by_axm (Set.mem_union_right _ ⟨_, rfl⟩)
      have h₂ : T ⊢ σ 🡘 hσ.prenex.val := hσ.provable_prenex T
      exact hT.pbl (C_trans (K_right (hφ _)) (C_trans
        (WeakerThan.pbl (provable_reflBelow_imp_refl hσ.prenex)) (provable_refl_of_iff h₂))) ⨀ h₁
  · have hT : T ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T :=
      WeakerThan.ofSubset Set.subset_union_left
    have : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T :=
      (inferInstance : 𝗜𝚺₁ ⪯ T).trans hT
    apply WeakerThan.ofAxm!
    rintro _ (hσ | ⟨k, rfl⟩)
    · exact by_axm (Set.mem_union_left _ hσ)
    · exact hT.pbl (K_left (hφ k)) ⨀ provable_reflBelow (fun ψ ↦ by
        exact by_axm (Set.mem_union_right _ ⟨_, ψ.val_hierarchy, rfl⟩)) k

/-- Local reflection for `Γ` sentences of level `2 ≤ n` does not prove it for the sentences of the
dual class. -/
theorem not_provable_localReflectionOn_alt {Γ : Polarity} [𝗕𝚺(n + 2) ⪯ T]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T)) :
    ¬T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)] T ⊢*
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 2)] T := by
  obtain ⟨U, _, hU, e⟩ := exists_prenex_axiomatization_localReflectionOn (T := T) (n := n) Γ
  exact not_provable_localReflectionOn_union hU e hC

/-- Local reflection for `𝚺ᴬ_[n]` and for `𝚷ᴬ_[n]` sentences together do not prove it for the
disjunctions of such sentences, when `2 ≤ n`. -/
theorem exists_unprovable_refl_or_of_Sigma_of_Pi [𝗕𝚺(n + 2) ⪯ T]
    (hC : Consistent (T ∪ (𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ∪
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T))) :
    ∃ σ π, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) σ ∧ ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2) π ∧
      T ∪ (𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T) ⊬
        T.standardProvability.refl (σ ⋎ π) := by
  set R := 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2)] T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2)] T with hR
  let γ (Γ : Polarity) (k : ℕ) : ArithmeticSentence :=
    (reflBelow T Γ (n + 1))/[(k : ArithmeticSemiterm Empty 0)]
  have hT : T ⪯ T ∪ R := WeakerThan.ofSubset Set.subset_union_left
  have : 𝗜𝚺₁ ⪯ T ∪ R := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hT
  have hmono (Γ) {k N : ℕ} (h : k < N) : T ⊢ γ Γ N 🡒 γ Γ k :=
    WeakerThan.pbl (provable_reflBelow_imp_of_lt h)
  have hmono' {k N : ℕ} (h : k < N) : T ⊢ γ 𝚺 N ⋏ γ 𝚷 N 🡒 γ 𝚺 k ⋏ γ 𝚷 k :=
    CKK_of_C_of_C (hmono 𝚺 h) (hmono 𝚷 h)
  have hγ (Γ) (k : ℕ) : T ∪ R ⊢ γ Γ k := by
    refine provable_reflBelow (fun φ ↦ ?_) k
    cases Γ
    · exact by_axm (Set.mem_union_right _ (.inl ⟨_, φ.val_hierarchy, rfl⟩))
    · exact by_axm (Set.mem_union_right _ (.inr ⟨_, φ.val_hierarchy, rfl⟩))
  have hR' (Γ) (σ) (hσ : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2) σ) :
      ∃ k, T ⊢ γ Γ k 🡒 T.standardProvability.refl σ :=
    ⟨_, C_trans (WeakerThan.pbl (provable_reflBelow_imp_refl hσ.prenex))
      (provable_refl_of_iff (hσ.provable_prenex T))⟩
  obtain ⟨σ, π, hσ, hπ, h⟩ := exists_unprovable_refl_or (T := T) (hierarchy_reflBelow (Γ := 𝚺))
    (hierarchy_reflBelow (Γ := 𝚷)) hmono' fun k hk ↦
      hC.not_bot <| neg_mdp (hT.pbl hk) (K_intro (hγ 𝚺 k) (hγ 𝚷 k))
  refine ⟨σ, π, hσ, hπ, fun h' ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_provable_imp_of_union (γ := fun k ↦ γ 𝚺 k ⋏ γ 𝚷 k) hmono' (by
    rintro _ (⟨σ, hσ, rfl⟩ | ⟨π, hπ, rfl⟩)
    · obtain ⟨k, hk⟩ := hR' 𝚺 σ hσ
      exact ⟨k, C_trans and₁ hk⟩
    · obtain ⟨k, hk⟩ := hR' 𝚷 π hπ
      exact ⟨k, C_trans and₂ hk⟩) h'
  exact h k hk

/-- Local reflection for the disjunctions of a `𝚺ᴬ_[n]` and a `𝚷ᴬ_[n]` sentence does not prove for
every `𝚺ᴬ_[n + 1]` and every `𝚷ᴬ_[n + 1]` sentence that local reflection holds for one of them, when
`1 ≤ n`. -/
theorem exists_unprovable_refl_or_refl_of_IsSigmaOrPi [𝗕𝚺(n + 1) ⪯ T]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T)) :
    ∃ σ π, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 2) σ ∧ ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2) π ∧
      T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T ⊬
        T.standardProvability.refl σ ⋎ T.standardProvability.refl π := by
  have hT : T ⪯ T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T := WeakerThan.ofSubset Set.subset_union_left
  have : 𝗜𝚺₁ ⪯ T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T := (inferInstance : 𝗜𝚺₁ ⪯ T).trans hT
  have hmono {k N : ℕ} (h : k < N) : T ⊢ _ :=
    WeakerThan.pbl (provable_reflOrBelow_imp_of_lt (T := T) (n := n) h)
  have hγ (k : ℕ) : T ∪ 𝗥𝗳𝗻[IsSigmaOrPi (n + 1)] T ⊢
      (reflOrBelow T n)/[(k : ArithmeticSemiterm Empty 0)] :=
    provable_reflOrBelow (fun φ ψ ↦ by
      exact by_axm (Set.mem_union_right _
        ⟨_, ⟨_, _, φ.val_hierarchy, ψ.val_hierarchy, rfl⟩, rfl⟩)) k
  obtain ⟨σ, π, hσ, hπ, h⟩ := exists_unprovable_refl_or_refl (T := T)
    (hierarchy_reflOrBelow (n := n) (Γ := 𝚺)) (hierarchy_reflOrBelow (Γ := 𝚷)) hmono fun k hk ↦
      hC.not_bot <| neg_mdp (hT.pbl hk) (hγ k)
  refine ⟨σ, π, hσ, hπ, fun h' ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_provable_imp_of_union hmono (by
    rintro _ ⟨_, ⟨σ, π, hσ, hπ, rfl⟩, rfl⟩
    refine ⟨_, C_trans (WeakerThan.pbl (provable_reflOrBelow_imp_refl hσ.prenex hπ.prenex))
      (provable_refl_of_iff ?_)⟩
    have h₁ : T ⊢ σ 🡘 hσ.prenex.val := hσ.provable_prenex T
    have h₂ : T ⊢ π 🡘 hπ.prenex.val := hπ.provable_prenex T
    cl_prover [h₁, h₂]) h'
  exact h k hk

end FFL.FirstOrder.Arithmetic
