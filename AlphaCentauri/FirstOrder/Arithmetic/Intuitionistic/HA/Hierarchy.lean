module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Decidable
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.BoundingHierarchy

@[expose] public section
/-!
# The arithmetical hierarchy of intuitionistic formulas in `𝗛𝗔`

Over `𝗛𝗔` the intuitionistic prenex formulas are, up to equivalence, the intuitionistic readings
`ψⁱ` of the classical ones.
-/

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open Kripke.Structure
open scoped FFL.FirstOrder.KripkeStructure

variable {Γ : Polarity} {s n : ℕ} {K : Kripke.Structure ℒₒᵣ} {w : K} {bv : Fin n → K.Carrier}

private lemma cons_mem {x : K.Carrier} (hx : x ∈ K.Domain w) (hbv : ∀ i, bv i ∈ K.Domain w) :
    ∀ i, (x :> bv) i ∈ K.Domain w :=
  Fin.cases (by simpa using hx) (by simpa using hbv)

private lemma forces_imp_iff (hK : K ⊧* 𝗛𝗔) {δ : ArithmeticSemisentence n}
    (hδ : ℬ[<, ℒₒᵣ].Closure δ) (hbv : ∀ i, bv i ∈ K.Domain w) {ψ : Semisentenceᵢ ℒₒᵣ n} :
    w ⊩[bv|Empty.elim] (δⁱ 🡒 ψ) ↔ w ⊩[bv|Empty.elim] ((∼δ)ⁱ ⋎ ψ) := by
  constructor
  · intro h
    rcases Forces.of_allClosure (K.sound_theory (provable_toIntuitionistic_or_neg (Γ := 𝚺)
      (Bounding.Hierarchy.zero_iff_bounded.mpr hδ)) hK w) hbv with h₁ | h₁
    · exact .inr <| h w le_rfl h₁
    · exact .inl h₁
  · intro h v hv h₁
    rcases h.monotone hbv (by simp) hv with h₂ | h₂
    · have h₃ := Forces.not_toIntuitionistic_neg (w := v) (φ := δ) (fv := Empty.elim)
        (bv := fun i ↦ ⟨bv i, K.domain_antimonotone hv (hbv i)⟩) (by convert h₁)
      exact (h₃ (by convert h₂)).elim
    · exact h₂

lemma forces_toClassical_iff_of_closure (hK : K ⊧* 𝗛𝗔) {δ : Semisentenceᵢ ℒₒᵣ n}
    (hδ : ℬᵢ[<, ℒₒᵣ].Closure δ) (hbv : ∀ i, bv i ∈ K.Domain w) :
    w ⊩[bv|Empty.elim] δᶜⁱ ↔ w ⊩[bv|Empty.elim] δ := by
  induction hδ generalizing w with
  | falsum => rfl
  | rel r v => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hbv) (ih₂ hbv)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hbv) (ih₂ hbv)
  | imp h₁ _ ih₁ ih₂ =>
    apply (forces_imp_iff hK h₁.toClassical hbv).symm.trans
    apply forall₂_congr
    intro v hv
    have hbv' i := K.domain_antimonotone hv (hbv i)
    exact imp_congr (ih₁ hbv') (ih₂ hbv')
  | @ball _ R t φ _ _ ih =>
    apply forall₄_congr
    intro v hv x hx
    have hbv' := cons_mem hx fun i ↦ K.domain_antimonotone hv (hbv i)
    apply (forces_imp_iff hK (.rel R ![#0, Rew.bShift t]) hbv').symm.trans
    apply forall₂_congr
    intro u hu
    exact imp_congr Iff.rfl <| ih fun i ↦ K.domain_antimonotone hu (hbv' i)
  | bexs _ _ _ ih =>
    exact exists_congr fun x ↦ and_congr_right fun hx ↦ and_congr Iff.rfl <| ih (cons_mem hx hbv)

/-- In a Kripke model of `𝗛𝗔`, a world forces a prenex formula if and only if it forces the
intuitionistic reading of its classical reading. -/
lemma forces_toClassical_iff (hK : K ⊧* 𝗛𝗔) {φ : Semisentenceᵢ ℒₒᵣ n}
    (hφ : ℬᵢ[<, ℒₒᵣ].PrenexHierarchy Γ s φ) (hbv : ∀ i, bv i ∈ K.Domain w) :
    w ⊩[bv|Empty.elim] φᶜⁱ ↔ w ⊩[bv|Empty.elim] φ := by
  induction hφ generalizing w with
  | zero Γ h => exact forces_toClassical_iff_of_closure hK h hbv
  | sigma _ ih | exs _ ih =>
    exact exists_congr fun x ↦ and_congr_right fun hx ↦ ih (cons_mem hx hbv)
  | pi _ ih | all _ ih =>
    exact forall₄_congr fun v hv x hx ↦
      ih <| cons_mem hx fun i ↦ K.domain_antimonotone hv (hbv i)

private lemma provable_iff_of_forces {φ ψ : Semisentenceᵢ ℒₒᵣ n}
    (h : ∀ (K : Kripke.Structure.{0, 0} ℒₒᵣ), K ⊧* 𝗛𝗔 → ∀ (w : K) (bv : Fin n → K.Carrier),
      (∀ i, bv i ∈ K.Domain w) → (w ⊩[bv|Empty.elim] φ ↔ w ⊩[bv|Empty.elim] ψ)) :
    𝗛𝗔 ⊢ ∀¹* (φ 🡘 ψ) := by
  apply Theoryᵢ.complete
  intro K hK w
  apply Forces.allClosure
  intro v _ bv hbv
  exact Forces.iff.mpr fun u hu ↦ h K hK u bv fun i ↦ K.domain_antimonotone hu (hbv i)

/-- `𝗛𝗔` proves that a prenex formula is equivalent to the intuitionistic reading of its classical
reading. -/
@[grind .]
theorem provable_iff_toClassical {φ : Semisentenceᵢ ℒₒᵣ n}
    (hφ : ℬᵢ[<, ℒₒᵣ].PrenexHierarchy Γ s φ) : 𝗛𝗔 ⊢ ∀¹* (φ 🡘 φᶜⁱ) :=
  provable_iff_of_forces fun _ hK _ _ hbv ↦ (forces_toClassical_iff hK hφ hbv).symm

/-- Bounded formulas are decidable in `𝗛𝗔`. -/
@[grind .]
theorem provable_or_not {δ : Semisentenceᵢ ℒₒᵣ n} (hδ : ℬᵢ[<, ℒₒᵣ].Closure δ) :
    𝗛𝗔 ⊢ ∀¹* (δ ⋎ ∼δ) := by
  apply Theoryᵢ.complete
  intro K hK w
  apply Forces.allClosure
  intro v _ bv hbv
  have h := Forces.of_allClosure (K.sound_theory (provable_toIntuitionistic_or_not (Γ := 𝚺)
    (Bounding.Hierarchy.zero_iff_bounded.mpr hδ.toClassical)) hK v) hbv
  apply h.imp (forces_toClassical_iff_of_closure hK hδ hbv).mp
  intro h₁ u hu h₂
  exact h₁ u hu <| (forces_toClassical_iff_of_closure hK hδ
    fun i ↦ K.domain_antimonotone hu (hbv i)).mpr h₂

private lemma exists_closure_forces_iff {δ : ArithmeticSemisentence n}
    (hδ : ℬ[<, ℒₒᵣ].Closure δ) :
    ∃ φ, ℬᵢ[<, ℒₒᵣ].Closure φ ∧ ∀ (K : Kripke.Structure.{0, 0} ℒₒᵣ), K ⊧* 𝗛𝗔 →
      ∀ (w : K) (bv : Fin n → K.Carrier), (∀ i, bv i ∈ K.Domain w) →
        (w ⊩[bv|Empty.elim] φ ↔ w ⊩[bv|Empty.elim] δⁱ) := by
  induction hδ with
  | verum => exact ⟨⊤, .verum, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | falsum => exact ⟨⊥, .falsum, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | rel r v => exact ⟨.rel r v, .rel r v, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | nrel r v => exact ⟨∼.rel r v, by simp, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨φ₁, h₁, H₁⟩ := ih₁
    obtain ⟨φ₂, h₂, H₂⟩ := ih₂
    exact ⟨φ₁ ⋏ φ₂, .and h₁ h₂, fun K hK w bv hbv ↦
      and_congr (H₁ K hK w bv hbv) (H₂ K hK w bv hbv)⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨φ₁, h₁, H₁⟩ := ih₁
    obtain ⟨φ₂, h₂, H₂⟩ := ih₂
    exact ⟨φ₁ ⋎ φ₂, .or h₁ h₂, fun K hK w bv hbv ↦
      or_congr (H₁ K hK w bv hbv) (H₂ K hK w bv hbv)⟩
  | ball hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨φ, hφ, H⟩ := ih
    use ∀¹[.rel Language.LT.lt ![#0, Rew.bShift t]] φ, .ball t rfl hφ
    intro K hK w bv hbv
    simp only [FirstOrder.ball, Semiformula.imp_eq, Semiformula.Operator.lt_def,
      Semiformula.toIntuitionistic_all, Semiformula.toIntuitionistic_or]
    apply forall₄_congr
    intro v hv x hx
    have hbv' := cons_mem hx fun i ↦ K.domain_antimonotone hv (hbv i)
    apply (forces_imp_iff hK (.rel Language.LT.lt ![#0, Rew.bShift t]) hbv').trans
    exact or_congr Iff.rfl <| H K hK v _ hbv'
  | bexs hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨φ, hφ, H⟩ := ih
    use ∃¹[.rel Language.LT.lt ![#0, Rew.bShift t]] φ, .bexs t rfl hφ
    intro K hK w bv hbv
    simp only [FirstOrder.bexs, Semiformula.Operator.lt_def,
      Semiformula.toIntuitionistic_exs, Semiformula.toIntuitionistic_and]
    exact exists_congr fun x ↦ and_congr_right fun hx ↦
      and_congr Iff.rfl <| H K hK w _ (cons_mem hx hbv)

private lemma exists_prenexHierarchy_forces_iff {ψ : ArithmeticSemisentence n}
    (hψ : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s ψ) :
    ∃ φ, ℬᵢ[<, ℒₒᵣ].PrenexHierarchy Γ s φ ∧ ∀ (K : Kripke.Structure.{0, 0} ℒₒᵣ), K ⊧* 𝗛𝗔 →
      ∀ (w : K) (bv : Fin n → K.Carrier), (∀ i, bv i ∈ K.Domain w) →
        (w ⊩[bv|Empty.elim] φ ↔ w ⊩[bv|Empty.elim] ψⁱ) := by
  induction s generalizing Γ n with
  | zero =>
    obtain ⟨φ, hφ, H⟩ :=
      exists_closure_forces_iff (Bounding.PrenexHierarchy.zero_iff_bounded.mp hψ)
    exact ⟨φ, .zero Γ hφ, H⟩
  | succ s ih =>
    rcases Γ with _ | _
    · obtain ⟨ψ, h, rfl⟩ := Bounding.PrenexHierarchy.sigma_succ_iff.mp hψ
      obtain ⟨φ, hφ, H⟩ := ih h
      exact ⟨∃¹ φ, .sigma hφ, fun K hK w bv hbv ↦ exists_congr fun x ↦
        and_congr_right fun hx ↦ H K hK w _ (cons_mem hx hbv)⟩
    · obtain ⟨ψ, h, rfl⟩ := Bounding.PrenexHierarchy.pi_succ_iff.mp hψ
      obtain ⟨φ, hφ, H⟩ := ih h
      exact ⟨∀¹ φ, .pi hφ, fun K hK w bv hbv ↦ forall₄_congr fun v hv x hx ↦
        H K hK v _ <| cons_mem hx fun i ↦ K.domain_antimonotone hv (hbv i)⟩

/-- The intuitionistic reading of a classical prenex formula is equivalent in `𝗛𝗔` to an
intuitionistic prenex formula of the same level. -/
theorem exists_prenexHierarchy_provable_iff {ψ : ArithmeticSemisentence n}
    (hψ : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s ψ) :
    ∃ φ, ℬᵢ[<, ℒₒᵣ].PrenexHierarchy Γ s φ ∧ 𝗛𝗔 ⊢ ∀¹* (φ 🡘 ψⁱ) := by
  obtain ⟨φ, hφ, H⟩ := exists_prenexHierarchy_forces_iff hψ
  exact ⟨φ, hφ, provable_iff_of_forces H⟩

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
