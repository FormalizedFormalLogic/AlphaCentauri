module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.PartialTruth.Basic

/-!
# The clauses of truth for `truthStepᵢ`
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

open Kripke.Structure PeanoExtension Semiformulaᵢ Bootstrapping.Arithmetic

universe u

variable {L : Language} [L.ORing] {K : Kripke.Structure.{0, u} L} {P : PeanoExtension K}
  {x : K.World} {Ξ : Semisentenceᵢ L 2}

/-! ### Formulas at a world -/

section

variable {p : K.Carrier} (hp : p ∈ K.Domain x)

include hp

lemma exists_mem_eq (h : ∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ P.toModel x p = t ^= u) :
    ∃ t ∈ K.Domain x, ∃ u ∈ K.Domain x, IsUTerm ℒₒᵣ (P.toModel x t) ∧
      IsUTerm ℒₒᵣ (P.toModel x u) ∧ P.toModel x p = (P.toModel x t) ^= (P.toModel x u) := by
  simpa using P.exists_models₂ (v := ![p]) (φ := “t u p. !(isUTerm ℒₒᵣ).sigma t ∧
    !(isUTerm ℒₒᵣ).sigma u ∧ !qqEQDef p t u”) (by simp) (by simpa using hp) (by simpa using h)

lemma exists_mem_lt (h : ∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ P.toModel x p = t ^< u) :
    ∃ t ∈ K.Domain x, ∃ u ∈ K.Domain x, IsUTerm ℒₒᵣ (P.toModel x t) ∧
      IsUTerm ℒₒᵣ (P.toModel x u) ∧ P.toModel x p = (P.toModel x t) ^< (P.toModel x u) := by
  simpa using P.exists_models₂ (v := ![p]) (φ := “t u p. !(isUTerm ℒₒᵣ).sigma t ∧
    !(isUTerm ℒₒᵣ).sigma u ∧ !qqLTDef p t u”) (by simp) (by simpa using hp) (by simpa using h)

lemma exists_mem_and (h : ∃ q r, IsUFormulaᵢ ℒₒᵣ q ∧ IsUFormulaᵢ ℒₒᵣ r ∧ P.toModel x p = q ^⋏ r) :
    ∃ q ∈ K.Domain x, ∃ r ∈ K.Domain x, IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧
      IsUFormulaᵢ ℒₒᵣ (P.toModel x r) ∧ P.toModel x p = (P.toModel x q) ^⋏ (P.toModel x r) := by
  simpa using P.exists_models₂ (v := ![p]) (φ := “q r p. !(isUFormulaᵢ ℒₒᵣ).sigma q ∧
    !(isUFormulaᵢ ℒₒᵣ).sigma r ∧ !qqAndDef p q r”) (by simp) (by simpa using hp) (by simpa using h)

lemma exists_mem_or (h : ∃ q r, IsUFormulaᵢ ℒₒᵣ q ∧ IsUFormulaᵢ ℒₒᵣ r ∧ P.toModel x p = q ^⋎ r) :
    ∃ q ∈ K.Domain x, ∃ r ∈ K.Domain x, IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧
      IsUFormulaᵢ ℒₒᵣ (P.toModel x r) ∧ P.toModel x p = (P.toModel x q) ^⋎ (P.toModel x r) := by
  simpa using P.exists_models₂ (v := ![p]) (φ := “q r p. !(isUFormulaᵢ ℒₒᵣ).sigma q ∧
    !(isUFormulaᵢ ℒₒᵣ).sigma r ∧ !qqOrDef p q r”) (by simp) (by simpa using hp) (by simpa using h)

lemma exists_mem_imp (h : ∃ q r, IsUFormulaᵢ ℒₒᵣ q ∧ IsUFormulaᵢ ℒₒᵣ r ∧ P.toModel x p = q ^🡒 r) :
    ∃ q ∈ K.Domain x, ∃ r ∈ K.Domain x, IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧
      IsUFormulaᵢ ℒₒᵣ (P.toModel x r) ∧ P.toModel x p = (P.toModel x q) ^🡒 (P.toModel x r) := by
  simpa using P.exists_models₂ (v := ![p]) (φ := “q r p. !(isUFormulaᵢ ℒₒᵣ).sigma q ∧
    !(isUFormulaᵢ ℒₒᵣ).sigma r ∧ !qqImpDef p q r”) (by simp) (by simpa using hp) (by simpa using h)

lemma exists_mem_all (h : ∃ q, IsUFormulaᵢ ℒₒᵣ q ∧ P.toModel x p = ^∀ q) :
    ∃ q ∈ K.Domain x, IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧ P.toModel x p = ^∀ (P.toModel x q) := by
  simpa using P.exists_models (v := ![p]) (φ := “q p. !(isUFormulaᵢ ℒₒᵣ).sigma q ∧ !qqAllDef p q”)
    (by simp) (by simpa using hp) (by simpa using h)

lemma exists_mem_exs (h : ∃ q, IsUFormulaᵢ ℒₒᵣ q ∧ P.toModel x p = ^∃ q) :
    ∃ q ∈ K.Domain x, IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧ P.toModel x p = ^∃ (P.toModel x q) := by
  simpa using P.exists_models (v := ![p]) (φ := “q p. !(isUFormulaᵢ ℒₒᵣ).sigma q ∧ !qqExsDef p q”)
    (by simp) (by simpa using hp) (by simpa using h)

end

/-- The immediate subformulas of a coded formula belong to the domain of the world. -/
lemma exists_of_isUFormulaᵢ {p : K.Carrier} (hp : p ∈ K.Domain x)
    (h : IsUFormulaᵢ ℒₒᵣ (P.toModel x p)) :
    (∃ t ∈ K.Domain x, ∃ u ∈ K.Domain x, IsUTerm ℒₒᵣ (P.toModel x t) ∧
      IsUTerm ℒₒᵣ (P.toModel x u) ∧ P.toModel x p = (P.toModel x t) ^= (P.toModel x u)) ∨
    (∃ t ∈ K.Domain x, ∃ u ∈ K.Domain x, IsUTerm ℒₒᵣ (P.toModel x t) ∧
      IsUTerm ℒₒᵣ (P.toModel x u) ∧ P.toModel x p = (P.toModel x t) ^< (P.toModel x u)) ∨
    P.toModel x p = ^⊥ ∨
    (∃ q ∈ K.Domain x, ∃ r ∈ K.Domain x, IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧
      IsUFormulaᵢ ℒₒᵣ (P.toModel x r) ∧ P.toModel x p = P.toModel x q ^⋏ P.toModel x r) ∨
    (∃ q ∈ K.Domain x, ∃ r ∈ K.Domain x, IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧
      IsUFormulaᵢ ℒₒᵣ (P.toModel x r) ∧ P.toModel x p = P.toModel x q ^⋎ P.toModel x r) ∨
    (∃ q ∈ K.Domain x, ∃ r ∈ K.Domain x, IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧
      IsUFormulaᵢ ℒₒᵣ (P.toModel x r) ∧ P.toModel x p = P.toModel x q ^🡒 P.toModel x r) ∨
    (∃ q ∈ K.Domain x, IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧ P.toModel x p = ^∀ (P.toModel x q)) ∨
    ∃ q ∈ K.Domain x, IsUFormulaᵢ ℒₒᵣ (P.toModel x q) ∧ P.toModel x p = ^∃ (P.toModel x q) := by
  exact (isUFormulaᵢ_oring_iff.mp h).imp (exists_mem_eq hp) <| .imp (exists_mem_lt hp) <|
    .imp id <| .imp (exists_mem_and hp) <| .imp (exists_mem_or hp) <| .imp (exists_mem_imp hp) <|
      .imp (exists_mem_all hp) (exists_mem_exs hp)

/-- Two formulas `Ξ₁(e, p)` and `Ξ₂(e', q)` are equivalent for all `e`, `p`, `e'`, `q` in a
`𝚺ᴬ₁`-relation, by order induction on `p`. -/
lemma forces_iff_of_sigma1_relation (hInd : K ⊧* InductionSchemeᵢ L fun _ ↦ True)
    {Ξ₁ Ξ₂ : Semisentenceᵢ L 2} {k : K.Carrier} (hk : k ∈ K.Domain x)
    {ρ : ArithmeticSemisentence 5} (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ)
    {C : ∀ y, P.Model y → P.Model y → P.Model y → P.Model y → Prop}
    (hC : ∀ y e p e' q, (P.Model y) ⊧/![q, e', e, p, P.toModel y k] ρ ↔ C y e p e' q)
    (h : ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ p ∈ K.Domain y, ∀ e' ∈ K.Domain y, ∀ q ∈ K.Domain y,
      C y (P.toModel y e) (P.toModel y p) (P.toModel y e') (P.toModel y q) →
      (∀ z, y ≼ z → ∀ e₁ ∈ K.Domain z, ∀ p₁ ∈ K.Domain z, ∀ e₁' ∈ K.Domain z, ∀ q₁ ∈ K.Domain z,
        P.toModel z p₁ < P.toModel z p →
        C z (P.toModel z e₁) (P.toModel z p₁) (P.toModel z e₁') (P.toModel z q₁) →
        (z ⊩[![e₁, p₁]|Empty.elim] Ξ₁ ↔ z ⊩[![e₁', q₁]|Empty.elim] Ξ₂)) →
      (y ⊩[![e, p]|Empty.elim] Ξ₁ ↔ y ⊩[![e', q]|Empty.elim] Ξ₂)) :
    ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ p ∈ K.Domain y, ∀ e' ∈ K.Domain y, ∀ q ∈ K.Domain y,
      C y (P.toModel y e) (P.toModel y p) (P.toModel y e') (P.toModel y q) →
      (y ⊩[![e, p]|Empty.elim] Ξ₁ ↔ y ⊩[![e', q]|Empty.elim] Ξ₂) := by
  let ψ : Semisentenceᵢ L 2 :=
    ∀¹ ∀¹ ∀¹ (liftᵢ L ρ 🡒 (Ξ₁ ⇜ ![#2, #3] 🡘 Ξ₂ ⇜ ![#1, #0]))
  have hk' (y) (hy : x ≼ y) : ∀ i, ![k] i ∈ K.Domain y := by simpa using K.domain_monotone hy hk
  have hψ : ∀ y, x ≼ y → ∀ p ∈ K.Domain y, (y ⊩[p :> ![k]|Empty.elim] ψ ↔
      ∀ z, y ≼ z → ∀ e ∈ K.Domain z, ∀ e' ∈ K.Domain z, ∀ q ∈ K.Domain z,
        C z (P.toModel z e) (P.toModel z p) (P.toModel z e') (P.toModel z q) →
        (z ⊩[![e, p]|Empty.elim] Ξ₁ ↔ z ⊩[![e', q]|Empty.elim] Ξ₂)) := by
    intro y hy p hp
    exact forces_all_iff (Fin.cases hp (hk' y hy)) fun y _ e h ↦ forces_all_iff h fun y _ e' h ↦
      forces_all_iff h fun y _ q h ↦ forces_lift_imp_iff P h hρ
        (by intro z; simpa [Matrix.comp_vecCons''] using hC z _ _ _ _) fun y hy ↦
          Forces.iff.trans <| forall₂_congr fun z hz ↦ iff_congr forces_subst_iff forces_subst_iff
  intro y hy e he p hp e' he' q hq hCq
  apply (hψ y hy p hp).mp _ y (K.rel_refl y) e he e' he' q hq hCq
  apply P.order_induction hInd (hk' y hy) _ p hp
  intro y' hy' p hp ih
  have hy := K.rel_trans hy hy'
  apply (hψ y' hy p hp).mpr
  intro z hz e he e' he' q hq hCq
  apply h z (K.rel_trans hy hz) e he p (K.domain_monotone hz hp) e' he' q hq hCq
  intro w hw e₁ he₁ p₁ hp₁ e₁' he₁' q₁ hq₁ hlt hC₁
  have hzw := K.rel_trans hz hw
  exact (hψ w (K.rel_trans hy hzw) p₁ hp₁).mp (ih w hzw p₁ hp₁ hlt) w (K.rel_refl w)
    e₁ he₁ e₁' he₁' q₁ hq₁ hC₁

/-! ### Blocks -/

section

variable {e p q r : K.Carrier}

private lemma forces_blockTruthᵢ_eq (he : e ∈ K.Domain x) (hr : r ∈ K.Domain x)
    {t u : P.Model x} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) (h : P.toModel x r = t ^= u) :
    x ⊩[![e, r]|Empty.elim] (blockTruthᵢ Ξ) ↔
      evalTerm (P.toModel x e) t = evalTerm (P.toModel x e) u := by
  rw [forces_blockTruthᵢ_iff P he hr, h]
  simp [qqEQ, qqLT, qqRel, qqImp, qqAll, qqExs, Arithmetic.eqIndex_ne_ltIndex]
  grind

private lemma forces_blockTruthᵢ_lt (he : e ∈ K.Domain x) (hr : r ∈ K.Domain x)
    {t u : P.Model x} (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) (h : P.toModel x r = t ^< u) :
    x ⊩[![e, r]|Empty.elim] (blockTruthᵢ Ξ) ↔
      evalTerm (P.toModel x e) t < evalTerm (P.toModel x e) u := by
  rw [forces_blockTruthᵢ_iff P he hr, h]
  simp [qqEQ, qqLT, qqRel, qqImp, qqAll, qqExs, Arithmetic.eqIndex_ne_ltIndex.symm]
  grind

private lemma not_forces_blockTruthᵢ_falsum (he : e ∈ K.Domain x) (hr : r ∈ K.Domain x)
    (h : P.toModel x r = ^⊥) : x ⊮[![e, r]|Empty.elim] (blockTruthᵢ Ξ) := by
  rw [forces_blockTruthᵢ_iff P he hr, h]
  simp [qqEQ, qqLT, qqRel, qqFalsum, qqImp, qqAll, qqExs]

variable (hEq : K ⊧* 𝗘𝗤ᵢ L)

include hEq in
private lemma forces_congr_right (he : e ∈ K.Domain x) (hp : p ∈ K.Domain x)
    (hq : q ∈ K.Domain x) (h : P.toModel x p = P.toModel x q) {φ : Semisentenceᵢ L 2} :
    x ⊩[![e, p]|Empty.elim] φ ↔ x ⊩[![e, q]|Empty.elim] φ :=
  P.forces_congr hEq (Fin.forall_fin_two.mpr ⟨he, hp⟩) (Fin.forall_fin_two.mpr ⟨he, hq⟩)
    (Fin.forall_fin_two.mpr ⟨rfl, h⟩)

include hEq

private lemma forces_blockTruthᵢ_imp (he : e ∈ K.Domain x) (hp : p ∈ K.Domain x)
    (hq : q ∈ K.Domain x) (hr : r ∈ K.Domain x) (hp' : IsUFormulaᵢ ℒₒᵣ (P.toModel x p))
    (hq' : IsUFormulaᵢ ℒₒᵣ (P.toModel x q)) (h : P.toModel x r = P.toModel x p ^🡒 P.toModel x q) :
    x ⊩[![e, r]|Empty.elim] (blockTruthᵢ Ξ) ↔
      ∀ y, x ≼ y → y ⊩[![e, p]|Empty.elim] Ξ → y ⊩[![e, q]|Empty.elim] Ξ := by
  rw [forces_blockTruthᵢ_iff P he hr, h]
  simp only [qqEQ, qqLT, qqRel, qqImp, qqAll, qqExs]
  constructor
  · simp only [add_left_inj, pair_ext_iff]
    rintro (h | ⟨p', hp₁, q', hq₁, ⟨_, _, _, h₁, h₂⟩, h₃⟩ | h | h)
    · simp at h
    · intro y hy h
      have hpy := P.toModel_eq_mono hy hp hp₁ h₁
      have hqy := P.toModel_eq_mono hy hq hq₁ h₂
      have mono {a} (ha : a ∈ K.Domain x) := K.domain_monotone hy ha
      exact (forces_congr_right hEq (mono he) (mono hq) (mono hq₁) hqy).mpr <| h₃ y hy <|
        (forces_congr_right hEq (mono he) (mono hp) (mono hp₁) hpy).mp h
    · simp at h
    · simp at h
  · intro h
    exact .inr <| .inl ⟨p, hp, q, hq, ⟨hp', hq', rfl⟩, h⟩

private lemma forces_blockTruthᵢ_all (he : e ∈ K.Domain x) (hp : p ∈ K.Domain x)
    (hr : r ∈ K.Domain x) (hp' : IsUFormulaᵢ ℒₒᵣ (P.toModel x p))
    (h : P.toModel x r = ^∀ (P.toModel x p)) :
    x ⊩[![e, r]|Empty.elim] (blockTruthᵢ Ξ) ↔
      ∀ y, x ≼ y → ∀ a ∈ K.Domain y, ∀ e' ∈ K.Domain y,
        P.toModel y e' = consBound (P.toModel y a) (P.toModel y e) →
          y ⊩[![e', p]|Empty.elim] Ξ := by
  rw [forces_blockTruthᵢ_iff P he hr, h]
  simp only [qqEQ, qqLT, qqRel, qqImp, qqAll, qqExs]
  constructor
  · simp only [add_left_inj, pair_ext_iff]
    rintro (h | h | ⟨p', hp₁, ⟨_, _, h₁⟩, h₃⟩ | h)
    · simp at h
    · simp at h
    · intro y hy a ha e' he' h
      exact (forces_congr_right hEq he' (K.domain_monotone hy hp) (K.domain_monotone hy hp₁)
        (P.toModel_eq_mono hy hp hp₁ h₁)).mpr <| h₃ y hy a ha e' he' h
    · simp at h
  · intro h
    exact .inr <| .inr <| .inl ⟨p, hp, ⟨hp', rfl⟩, h⟩

private lemma forces_blockTruthᵢ_exs (he : e ∈ K.Domain x) (hp : p ∈ K.Domain x)
    (hr : r ∈ K.Domain x) (hp' : IsUFormulaᵢ ℒₒᵣ (P.toModel x p))
    (h : P.toModel x r = ^∃ (P.toModel x p)) :
    x ⊩[![e, r]|Empty.elim] (blockTruthᵢ Ξ) ↔
      ∃ a ∈ K.Domain x, ∃ e' ∈ K.Domain x,
        P.toModel x e' = consBound (P.toModel x a) (P.toModel x e) ∧
          x ⊩[![e', p]|Empty.elim] Ξ := by
  rw [forces_blockTruthᵢ_iff P he hr, h]
  simp only [qqEQ, qqLT, qqRel, qqImp, qqAll, qqExs]
  constructor
  · simp only [add_left_inj, pair_ext_iff]
    rintro (h | h | h | ⟨p', hp₁, ⟨_, _, h₁⟩, a, ha, e', he', h₂, h₃⟩)
    · simp at h
    · simp at h
    · simp at h
    · exact ⟨a, ha, e', he', h₂, (forces_congr_right hEq he' hp hp₁ h₁).mpr h₃⟩
  · intro h
    exact .inr <| .inr <| .inr ⟨p, hp, ⟨hp', rfl⟩, h⟩

/-! ### The truth step -/

private lemma forces_truthStepᵢ_block (he : e ∈ K.Domain x) (hr : r ∈ K.Domain x)
    (h : IsBlockᵢ (P.toModel x r)) :
    x ⊩[![e, r]|Empty.elim] (truthStepᵢ Ξ) ↔ x ⊩[![e, r]|Empty.elim] (blockTruthᵢ Ξ) := by
  rw [forces_truthStepᵢ_iff P he hr]
  constructor
  · rintro ⟨c, _, hc, h'⟩
    exact h' x (K.rel_refl x) r hr <| (BlockCoverᵢ.iff_mem_of_isBlockᵢ h).mp hc
  · intro h'
    obtain ⟨c, hc, hc'⟩ := P.exists_forall_toModel_eq (x := x) (v := ![r])
      (φ := “c r. !insertDef c r 0”) (F := fun _ w ↦ insert (w 0) 0) (by simp) (by intros; simp)
      (by simpa using hr)
    have hc' (y) (hy : x ≼ y) : P.toModel y c = {P.toModel y r} := by
      rw [singleton_eq_insert]
      exact hc' y hy
    use c, hc
    constructor
    · rw [hc' x (K.rel_refl x)]
      exact (BlockCoverᵢ.iff_mem_of_isBlockᵢ h).mpr (by simp)
    · intro y hy b hb hbc
      have hbr : P.toModel y b = P.toModel y r := by simpa [hc' y hy] using hbc
      exact (forces_congr_right hEq (K.domain_monotone hy he) hb (K.domain_monotone hy hr)
        hbr).mpr <| h'.monotone (Fin.forall_fin_two.mpr ⟨he, hr⟩) (fun i ↦ i.elim) hy

omit hEq in
private lemma forces_truthStepᵢ_or (he : e ∈ K.Domain x) (hp : p ∈ K.Domain x)
    (hq : q ∈ K.Domain x) (hr : r ∈ K.Domain x)
    (h : P.toModel x r = P.toModel x p ^⋎ P.toModel x q) :
    x ⊩[![e, r]|Empty.elim] (truthStepᵢ Ξ) ↔
      x ⊩[![e, p]|Empty.elim] (truthStepᵢ Ξ) ∨ x ⊩[![e, q]|Empty.elim] (truthStepᵢ Ξ) := by
  rw [forces_truthStepᵢ_iff P he hr, forces_truthStepᵢ_iff P he hp, forces_truthStepᵢ_iff P he hq,
    h]
  simp only [BlockCoverᵢ.or_iff]
  grind

omit hEq in
private lemma forces_truthStepᵢ_and (he : e ∈ K.Domain x) (hp : p ∈ K.Domain x)
    (hq : q ∈ K.Domain x) (hr : r ∈ K.Domain x)
    (h : P.toModel x r = P.toModel x p ^⋏ P.toModel x q) :
    x ⊩[![e, r]|Empty.elim] (truthStepᵢ Ξ) ↔
      x ⊩[![e, p]|Empty.elim] (truthStepᵢ Ξ) ∧ x ⊩[![e, q]|Empty.elim] (truthStepᵢ Ξ) := by
  rw [forces_truthStepᵢ_iff P he hr, forces_truthStepᵢ_iff P he hp, forces_truthStepᵢ_iff P he hq,
    h]
  simp only [BlockCoverᵢ.and_iff]
  constructor
  · rintro ⟨c, hc, ⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨c, hc, h₁, h₃⟩, ⟨c, hc, h₂, h₃⟩⟩
  · rintro ⟨⟨c, hc, h₁, h₂⟩, ⟨d, hd, h₃, h₄⟩⟩
    obtain ⟨u, hu, hu'⟩ := P.exists_forall_toModel_eq (x := x) (v := ![c, d])
      (φ := “u c d. !unionDef u c d”) (F := fun _ w ↦ w 0 ∪ w 1) (by simp) (by intros; simp)
      (Fin.forall_fin_two.mpr ⟨hc, hd⟩)
    have hu' (y) (hy : x ≼ y) : P.toModel y u = P.toModel y c ∪ P.toModel y d := hu' y hy
    use u, hu
    rw [hu' x (K.rel_refl x)]
    constructor
    · exact ⟨h₁.mono (by simp), h₃.mono (by simp)⟩
    · intro y hy b hb hbu
      rw [hu' y hy, mem_cup_iff] at hbu
      exact hbu.elim (h₂ y hy b hb) (h₄ y hy b hb)

end

/-! ### The clauses of truth -/

section

/-- The bound on the depth is preserved along the order. -/
private lemma depthᵢ_mono {y : K.World} (hxy : x ≼ y) {p k : K.Carrier} (hp : p ∈ K.Domain x)
    (hk : k ∈ K.Domain x) (h : IsUFormulaᵢ ℒₒᵣ (P.toModel x p))
    (h' : depthᵢ ℒₒᵣ (P.toModel x p) < P.toModel x k) :
    IsUFormulaᵢ ℒₒᵣ (P.toModel y p) ∧ depthᵢ ℒₒᵣ (P.toModel y p) < P.toModel y k := by
  simpa using P.models_mono (v := ![p, k]) (φ := “p k. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧
    ∃ d, !(depthᵢGraph ℒₒᵣ) d p ∧ d < k”) hxy (by simp) (Fin.forall_fin_two.mpr ⟨hp, hk⟩)
    (by simpa using ⟨h, h'⟩)

variable (hEq : K ⊧* 𝗘𝗤ᵢ L)

include hEq

/-- `truthStepᵢ Ξ` satisfies the clauses of truth up to a depth `k` if it agrees with `Ξ` at the
formulas of depth less than `k`. -/
private lemma isTruthAt_truthStepᵢ {k : K.Carrier} (hk : k ∈ K.Domain x)
    (h : ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ p ∈ K.Domain y,
      IsUFormulaᵢ ℒₒᵣ (P.toModel y p) ∧ depthᵢ ℒₒᵣ (P.toModel y p) < P.toModel y k →
      (y ⊩[![e, p]|Empty.elim] (truthStepᵢ Ξ) ↔ y ⊩[![e, p]|Empty.elim] Ξ)) :
    IsTruthAt P (truthStepᵢ Ξ) x k where
  eq := by
    intro y hy e he t ht u hu r hr ⟨ht', hu', h⟩
    exact (forces_truthStepᵢ_block (P := P) hEq he hr (by simp [h, qqEQ])).trans
      (forces_blockTruthᵢ_eq he hr ht' hu' h)
  lt := by
    intro y hy e he t ht u hu r hr ⟨ht', hu', h⟩
    exact (forces_truthStepᵢ_block (P := P) hEq he hr (by simp [h, qqLT])).trans
      (forces_blockTruthᵢ_lt he hr ht' hu' h)
  falsum := by
    intro y hy e he r hr h
    exact fun h' ↦ not_forces_blockTruthᵢ_falsum he hr h <|
      (forces_truthStepᵢ_block (P := P) hEq he hr (by simp [h])).mp h'
  and := by
    intro y hy e he p hp q hq r hr ⟨_, _, h, _⟩
    exact forces_truthStepᵢ_and he hp hq hr h
  or := by
    intro y hy e he p hp q hq r hr ⟨_, _, h, _⟩
    exact forces_truthStepᵢ_or he hp hq hr h
  imp := by
    intro y hy e he p hp q hq r hr ⟨hp', hq', hr', hd⟩
    have hk := K.domain_monotone hy hk
    rw [forces_truthStepᵢ_block (P := P) hEq he hr (by simp [hr']),
      forces_blockTruthᵢ_imp hEq he hp hq hr hp' hq' hr']
    simp only [hr', depthᵢ_imp hp' hq', ← lt_iff_succ_le, max_lt_iff] at hd
    apply forall₂_congr
    intro z hz
    have hyz := K.rel_trans hy hz
    have mono {a} (ha : a ∈ K.Domain y) := K.domain_monotone hz ha
    exact (imp_congr
      (h z hyz e (mono he) p (mono hp) <| depthᵢ_mono hz hp hk hp' hd.1)
      (h z hyz e (mono he) q (mono hq) <| depthᵢ_mono hz hq hk hq' hd.2)).symm
  all := by
    intro y hy e he p hp r hr ⟨hp', hr', hd⟩
    have hk := K.domain_monotone hy hk
    rw [forces_truthStepᵢ_block (P := P) hEq he hr (by simp [hr']),
      forces_blockTruthᵢ_all hEq he hp hr hp' hr']
    rw [hr', depthᵢ_all hp', ← lt_iff_succ_le] at hd
    exact forall₂_congr fun z hz ↦ forall₂_congr fun a ha ↦ forall₂_congr fun e' he' ↦
      forall_congr' fun _ ↦ (h z (K.rel_trans hy hz) e' he' p (K.domain_monotone hz hp) <|
        depthᵢ_mono hz hp hk hp' hd).symm
  exs := by
    intro y hy e he p hp r hr ⟨hp', hr', hd⟩
    rw [forces_truthStepᵢ_block (P := P) hEq he hr (by simp [hr']),
      forces_blockTruthᵢ_exs hEq he hp hr hp' hr']
    rw [hr', depthᵢ_exs hp', ← lt_iff_succ_le] at hd
    exact exists_congr fun a ↦ and_congr_right fun ha ↦ exists_congr fun e' ↦
      and_congr_right fun he' ↦ and_congr_right fun _ ↦ (h y hy e' he' p hp ⟨hp', hd⟩).symm

/-- `truthStepᵢ Ξ` satisfies the clauses of truth up to depth `0`. -/
lemma isTruthAt_truthStepᵢ_zero {k : K.Carrier} (hk : k ∈ K.Domain x)
    (h : P.toModel x k = 0) : IsTruthAt P (truthStepᵢ Ξ) x k := by
  have h (y) (hy : x ≼ y) : P.toModel y k = 0 := by
    simpa using P.models_mono (v := ![k]) (φ := “k. k = 0”) hy (by simp) (by simpa using hk)
      (by simpa using h)
  apply isTruthAt_truthStepᵢ hEq hk
  intro y hy e _ p _ hp
  simp [h y hy] at hp

variable (hInd : K ⊧* InductionSchemeᵢ L fun _ ↦ True) {k : K.Carrier} (hk : k ∈ K.Domain x)

include hInd hk

/-- `truthStepᵢ Ξ` agrees with `Ξ` at the formulas at which `Ξ` satisfies the clauses of truth. -/
lemma IsTruthAt.forces_truthStepᵢ_iff (h : IsTruthAt P Ξ x k) : ∀ y, x ≼ y → ∀ e ∈ K.Domain y,
    ∀ p ∈ K.Domain y,
      IsUFormulaᵢ ℒₒᵣ (P.toModel y p) ∧ depthᵢ ℒₒᵣ (P.toModel y p) ≤ P.toModel y k →
      (y ⊩[![e, p]|Empty.elim] (truthStepᵢ Ξ) ↔ y ⊩[![e, p]|Empty.elim] Ξ) := by
  suffices ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ p ∈ K.Domain y, ∀ e' ∈ K.Domain y, ∀ q ∈ K.Domain y,
      (P.toModel y e' = P.toModel y e ∧ P.toModel y q = P.toModel y p ∧
        IsUFormulaᵢ ℒₒᵣ (P.toModel y p) ∧ depthᵢ ℒₒᵣ (P.toModel y p) ≤ P.toModel y k) →
      (y ⊩[![e, p]|Empty.elim] (truthStepᵢ Ξ) ↔ y ⊩[![e', q]|Empty.elim] Ξ) by
    intro y hy e he p hp hp'
    exact this y hy e he p hp e he p hp ⟨rfl, rfl, hp'⟩
  apply forces_iff_of_sigma1_relation hInd hk
    (ρ := “q e' e p k. e' = e ∧ q = p ∧ !(isUFormulaᵢ ℒₒᵣ).sigma p ∧
      ∃ d, !(depthᵢGraph ℒₒᵣ) d p ∧ d ≤ k”) (by simp)
    (C := fun y e p e' q ↦ e' = e ∧ q = p ∧ IsUFormulaᵢ ℒₒᵣ p ∧ depthᵢ ℒₒᵣ p ≤ P.toModel y k)
    (by intros; simp)
  intro y hy e he p hp e' he' q hq ⟨hee, hqp, hp', hd⟩ ih
  rw [P.forces_congr hEq (v := ![e', q]) (w := ![e, p]) (Fin.forall_fin_two.mpr ⟨he', hq⟩)
    (Fin.forall_fin_two.mpr ⟨he, hp⟩) (Fin.forall_fin_two.mpr ⟨hee, hqp⟩)]
  have ih (p₁) (hp₁ : p₁ ∈ K.Domain y) (hlt : P.toModel y p₁ < P.toModel y p)
      (hp₁' : IsUFormulaᵢ ℒₒᵣ (P.toModel y p₁))
      (hd₁ : depthᵢ ℒₒᵣ (P.toModel y p₁) ≤ P.toModel y k) :=
    ih y (K.rel_refl y) e he p₁ hp₁ e he p₁ hp₁ hlt ⟨rfl, rfl, hp₁', hd₁⟩
  have hb := forces_truthStepᵢ_block (P := P) (Ξ := Ξ) hEq he hp
  rcases exists_of_isUFormulaᵢ hp hp' with
    (⟨t, ht, u, hu, ht', hu', e₁⟩ | ⟨t, ht, u, hu, ht', hu', e₁⟩ | e₁ |
      ⟨p₁, hp₁, p₂, hp₂, hp₁', hp₂', e₁⟩ | ⟨p₁, hp₁, p₂, hp₂, hp₁', hp₂', e₁⟩ |
      ⟨p₁, hp₁, p₂, hp₂, hp₁', hp₂', e₁⟩ | ⟨p₁, hp₁, hp₁', e₁⟩ | ⟨p₁, hp₁, hp₁', e₁⟩)
  · rw [hb (by simp [e₁, qqEQ]), forces_blockTruthᵢ_eq he hp ht' hu' e₁]
    exact (h.eq y hy e he t ht u hu p hp ⟨ht', hu', e₁⟩).symm
  · rw [hb (by simp [e₁, qqLT]), forces_blockTruthᵢ_lt he hp ht' hu' e₁]
    exact (h.lt y hy e he t ht u hu p hp ⟨ht', hu', e₁⟩).symm
  · rw [hb (by simp [e₁])]
    exact iff_of_false (not_forces_blockTruthᵢ_falsum he hp e₁) (h.falsum y hy e he p hp e₁)
  · have hd' : depthᵢ ℒₒᵣ (P.toModel y p₁) ≤ P.toModel y k ∧
        depthᵢ ℒₒᵣ (P.toModel y p₂) ≤ P.toModel y k := by
      simpa [e₁, hp₁', hp₂'] using hd
    rw [forces_truthStepᵢ_and he hp₁ hp₂ hp e₁,
      h.and y hy e he p₁ hp₁ p₂ hp₂ p hp ⟨hp₁', hp₂', e₁, hd⟩,
      ih p₁ hp₁ (by simp [e₁]) hp₁' hd'.1, ih p₂ hp₂ (by simp [e₁]) hp₂' hd'.2]
  · have hd' : depthᵢ ℒₒᵣ (P.toModel y p₁) ≤ P.toModel y k ∧
        depthᵢ ℒₒᵣ (P.toModel y p₂) ≤ P.toModel y k := by
      simpa [e₁, hp₁', hp₂'] using hd
    rw [forces_truthStepᵢ_or he hp₁ hp₂ hp e₁,
      h.or y hy e he p₁ hp₁ p₂ hp₂ p hp ⟨hp₁', hp₂', e₁, hd⟩,
      ih p₁ hp₁ (by simp [e₁]) hp₁' hd'.1, ih p₂ hp₂ (by simp [e₁]) hp₂' hd'.2]
  · rw [hb (by simp [e₁]), forces_blockTruthᵢ_imp hEq he hp₁ hp₂ hp hp₁' hp₂' e₁]
    exact (h.imp y hy e he p₁ hp₁ p₂ hp₂ p hp ⟨hp₁', hp₂', e₁, hd⟩).symm
  · rw [hb (by simp [e₁]), forces_blockTruthᵢ_all hEq he hp₁ hp hp₁' e₁]
    exact (h.all y hy e he p₁ hp₁ p hp ⟨hp₁', e₁, hd⟩).symm
  · rw [hb (by simp [e₁]), forces_blockTruthᵢ_exs hEq he hp₁ hp hp₁' e₁]
    exact (h.exs y hy e he p₁ hp₁ p hp ⟨hp₁', e₁, hd⟩).symm

/-- If `Ξ` satisfies the clauses of truth up to depth `k`, then `truthStepᵢ Ξ` satisfies them up to
depth `k + 1`. -/
lemma IsTruthAt.truthStepᵢ_succ (h : IsTruthAt P Ξ x k) {k' : K.Carrier} (hk' : k' ∈ K.Domain x)
    (hkk' : P.toModel x k' = P.toModel x k + 1) :
    IsTruthAt P (truthStepᵢ Ξ) x k' := by
  have hkk' (y) (hy : x ≼ y) : P.toModel y k' = P.toModel y k + 1 := by
    simpa using P.models_mono (v := ![k', k]) (φ := “k' k. k' = k + 1”) hy (by simp)
      (Fin.forall_fin_two.mpr ⟨hk', hk⟩) (by simpa using hkk')
  apply isTruthAt_truthStepᵢ hEq hk'
  intro y hy e he p hp hp'
  exact h.forces_truthStepᵢ_iff hEq hInd hk y hy e he p hp <| by simpa [hkk' y hy] using hp'

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
