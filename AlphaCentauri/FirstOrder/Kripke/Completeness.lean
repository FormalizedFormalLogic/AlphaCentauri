module

public import AlphaCentauri.FirstOrder.LJ.Theory
public import AlphaCentauri.FirstOrder.Kripke.Completeness.CanonicalModel
public import AlphaCentauri.FirstOrder.Kripke.Soundness

@[expose] public section
/-!
# Completeness of intuitionistic first-order logic for Kripke models
-/

namespace FFL.FirstOrder

open scoped FFL.FirstOrder.KripkeStructure

universe u

open Kripke.Canonical

/-- Strong completeness of intuitionistic first-order logic over a countable language for Kripke
models.
- [TvD88]
-/
theorem Theoryᵢ.complete {L : Language.{u}} [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)]
    {T : Theoryᵢ L} {σ : Sentenceᵢ L} :
    (∀ K : Kripke.Structure.{u, u} L, K ⊧* T → K ⊧ σ) → T ⊢ σ := by
  intro h
  by_contra hσ
  rw [Theoryᵢ.provable_iff_derivable] at hσ
  have hfv : ∀ τ : Sentenceᵢ L, ∀ i ∈ (τ : Propositionᵢ L).freeVariables, i ∈ (∅ : Set ℕ) := by
    simp
  obtain ⟨x₀, -, -, hx₀⟩ := exists_world (T := T) (C := ∅)
    (by simpa using Set.infinite_univ) (Γ := Rewriting.emb '' T)
    (by rintro _ ⟨τ, -, rfl⟩; exact hfv τ) (fun τ hτ ↦ Set.mem_image_of_mem _ hτ) (hfv σ) hσ
  have : Nonempty (World T) := ⟨x₀⟩
  have key : ∀ (x : (model T).World) (τ : Sentenceᵢ L),
      x ⊩ τ ↔ (τ : Propositionᵢ L) ∈ x.theory := fun x τ ↦
    Kripke.Structure.Forces.emb.symm.trans <| truth x fun i hi ↦ (hfv τ i hi).elim
  have hT : model T ⊧* T := ⟨fun τ hτ x ↦ (key x τ).mpr (x.subset τ hτ)⟩
  exact hx₀ <| (key x₀ σ).mp <| h (model T) hT x₀

/-- A theory over a countable language proves a sentence if and only if every Kripke model of the
theory satisfies it. -/
@[grind =]
lemma Theoryᵢ.provable_iff_kripke {L : Language.{u}} [∀ k, Countable (L.Func k)]
    [∀ k, Countable (L.Rel k)] {T : Theoryᵢ L} {σ : Sentenceᵢ L} :
    T ⊢ σ ↔ ∀ K : Kripke.Structure.{u, u} L, K ⊧* T → K ⊧ σ :=
  ⟨fun b K h ↦ K.sound_theory b h, Theoryᵢ.complete⟩

/-! ### Universal closures -/

section

variable {L : Language.{u}} [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)]
  {T : Theoryᵢ L} {n : ℕ} {φ ψ χ : Semisentenceᵢ L n}

lemma Theoryᵢ.provable_allClosure_iff_kripke :
    T ⊢ ∀¹* φ ↔ ∀ K : Kripke.Structure.{u, u} L, K ⊧* T → ∀ (x : K.World) (bv : Fin n → K.Carrier),
      (∀ i, bv i ∈ K.Domain x) → x ⊩[bv|Empty.elim] φ := by
  rw [provable_iff_kripke]
  exact ⟨fun h K hK x _ hbv ↦ (h K hK x).of_allClosure hbv,
    fun h K hK _ ↦ .allClosure fun y _ bv hbv ↦ h K hK y bv hbv⟩

lemma Theoryᵢ.provable_allClosure_imp_iff_kripke :
    T ⊢ ∀¹* (φ 🡒 ψ) ↔ ∀ K : Kripke.Structure.{u, u} L, K ⊧* T →
      ∀ (x : K.World) (bv : Fin n → K.Carrier), (∀ i, bv i ∈ K.Domain x) →
        x ⊩[bv|Empty.elim] φ → x ⊩[bv|Empty.elim] ψ := by
  rw [provable_allClosure_iff_kripke]
  exact ⟨fun h K hK x bv hbv ↦ h K hK x bv hbv x (K.rel_refl x),
    fun h K hK _ bv hbv y hy ↦ h K hK y bv fun i ↦ K.domain_monotone hy (hbv i)⟩

lemma Theoryᵢ.provable_allClosure_iff_iff_kripke :
    T ⊢ ∀¹* (φ 🡘 ψ) ↔ ∀ K : Kripke.Structure.{u, u} L, K ⊧* T →
      ∀ (x : K.World) (bv : Fin n → K.Carrier), (∀ i, bv i ∈ K.Domain x) →
        (x ⊩[bv|Empty.elim] φ ↔ x ⊩[bv|Empty.elim] ψ) := by
  rw [LogicalConnective.iff, provable_allClosure_and_iff, provable_allClosure_imp_iff_kripke,
    provable_allClosure_imp_iff_kripke]
  grind

lemma Theoryᵢ.provable_allClosure_imp_congr {φ₁ φ₂ ψ₁ ψ₂ : Semisentenceᵢ L n}
    (h₁ : T ⊢ ∀¹* (φ₁ 🡘 φ₂)) (h₂ : T ⊢ ∀¹* (ψ₁ 🡘 ψ₂)) :
    T ⊢ ∀¹* ((φ₁ 🡒 ψ₁) 🡘 (φ₂ 🡒 ψ₂)) := by
  rw [provable_allClosure_iff_iff_kripke] at h₁ h₂ ⊢
  intro K hK x bv hbv
  apply forall₂_congr
  intro y hy
  have hbv' i := K.domain_monotone hy (hbv i)
  exact imp_congr (h₁ K hK y bv hbv') (h₂ K hK y bv hbv')

lemma Theoryᵢ.provable_allClosure_all_congr {φ ψ : Semisentenceᵢ L (n + 1)}
    (h : T ⊢ ∀¹* (φ 🡘 ψ)) : T ⊢ ∀¹* (∀¹ φ 🡘 ∀¹ ψ) := by
  rw [provable_allClosure_iff_iff_kripke] at h ⊢
  intro K hK x bv hbv
  apply forall₂_congr
  intro y hy
  apply forall₂_congr
  intro a ha
  exact h K hK y (a :> bv) <| Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i)

lemma Theoryᵢ.provable_allClosure_exs_congr {φ ψ : Semisentenceᵢ L (n + 1)}
    (h : T ⊢ ∀¹* (φ 🡘 ψ)) : T ⊢ ∀¹* (∃¹ φ 🡘 ∃¹ ψ) := by
  rw [provable_allClosure_iff_iff_kripke] at h ⊢
  intro K hK x bv hbv
  apply exists_congr
  intro a
  exact and_congr_right fun ha ↦ h K hK x (a :> bv) <| Fin.cases ha hbv

lemma Theoryᵢ.provable_allClosure_imp_iff_iff_kripke :
    T ⊢ ∀¹* (χ 🡒 (φ 🡘 ψ)) ↔ ∀ K : Kripke.Structure.{u, u} L, K ⊧* T →
      ∀ (x : K.World) (bv : Fin n → K.Carrier), (∀ i, bv i ∈ K.Domain x) →
        x ⊩[bv|Empty.elim] χ → (x ⊩[bv|Empty.elim] φ ↔ x ⊩[bv|Empty.elim] ψ) := by
  simp only [provable_allClosure_imp_iff_kripke, Kripke.Structure.Forces.iff]
  constructor
  · intro h K hK x bv hbv hχ
    exact h K hK x bv hbv hχ x (K.rel_refl x)
  · intro h K hK x bv hbv hχ y hy
    exact h K hK y bv (fun i ↦ K.domain_monotone hy (hbv i)) (hχ.monotone hbv (by simp) hy)

end

end FFL.FirstOrder
