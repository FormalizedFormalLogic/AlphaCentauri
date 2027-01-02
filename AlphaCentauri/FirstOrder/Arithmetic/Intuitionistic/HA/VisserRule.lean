module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Kripke.Gluing
public import AlphaCentauri.FirstOrder.Kripke.Completeness
public import AlphaCentauri.FirstOrder.Kripke.Restriction

/-!
# Visser's rules in intuitionistic arithmetic

- [AB05]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Kripke.Structure
open scoped FFL.FirstOrder.KripkeStructure

variable {D : Semiformulaᵢ ℒₒᵣ ℕ 1 → Prop} {l : List (Sentenceᵢ ℒₒᵣ × Sentenceᵢ ℒₒᵣ)}
  {φ ψ : Sentenceᵢ ℒₒᵣ}

/-- `𝗶𝗣𝗔⁻` with an induction scheme is closed under Visser's rules.

- [AB05] -/
theorem provable_imp_of_provable_conj_imp_or
    (h : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ ⋀(l.map fun p ↦ p.1 🡒 p.2) 🡒 φ ⋎ ψ) :
    (∃ p ∈ l, 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ ⋀(l.map fun p ↦ p.1 🡒 p.2) 🡒 p.1) ∨
      𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ ⋀(l.map fun p ↦ p.1 🡒 p.2) 🡒 φ ∨
      𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ ⋀(l.map fun p ↦ p.1 🡒 p.2) 🡒 ψ := by
  set T := 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D
  set χ := ⋀(l.map fun p ↦ p.1 🡒 p.2) with hχ
  by_contra! hn
  obtain ⟨hl, hφ, hψ⟩ := hn
  have h₁ : ∀ σ ∈ φ :: ψ :: l.map Prod.fst, T ⊬ χ 🡒 σ := by
    simpa using ⟨hφ, hψ, fun a b h ↦ hl (a, b) h⟩
  have h₂ : ∀ σ : {σ // σ ∈ φ :: ψ :: l.map Prod.fst}, ∃ K : Kripke.Structure.{0, 0} ℒₒᵣ,
      K ⊧* T ∧ ∃ x : K.World, x ⊩ χ ∧ x ⊮ σ.val := by
    intro σ
    by_contra! h₃
    exact h₁ σ σ.prop <| Theoryᵢ.complete fun K hK _ y _ ↦ h₃ K hK y
  choose K hK x hx hxσ using h₂
  let G := glue (fun σ ↦ (K σ).restrict (x σ)) _ fun _ ↦ restrict_root
  have hG : G ⊧* T := models_glue fun σ ↦ models_restrict (hK σ) (x σ)
  have h₃ : ∀ σ τ, (some ⟨σ, x σ, (K σ).rel_refl _⟩ : G.World) ⊩[G] τ ↔ x σ ⊩ τ :=
    fun σ _ ↦ (glueOver.forces_some_iff (i := σ)).trans forces_restrict_iff
  have hmono : ∀ {y z : G.World} {σ : Sentenceᵢ ℒₒᵣ}, y ≼ z → y ⊩ σ → z ⊩ σ :=
    fun hz h ↦ h.monotone (fun i ↦ i.elim0) (fun i ↦ i.elim) hz
  let b : G.World := none
  have hb : ∀ σ ∈ φ :: ψ :: l.map Prod.fst, b ⊮ σ :=
    fun σ hσ h ↦ hxσ ⟨σ, hσ⟩ <| (h₃ _ _).mp <| hmono (.root _) h
  have hz : ∀ z : G.World, z = b ∨ z ⊩ χ := by
    intro z
    apply (glueOver.eq_none_or_exists_rel z).imp_right
    rintro ⟨σ, hz⟩
    exact hmono hz <| (h₃ _ _).mpr <| hx σ
  have hbχ : b ⊩ χ := by
    rw [hχ, Forces.conj₂]
    intro _ h₄
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h₄
    intro z _ h₅
    rcases hz z with rfl | h₆
    · exact (hb p.1 (by grind) h₅).elim
    · exact Forces.conj₂.mp h₆ _ h₄ z (G.rel_refl z) h₅
  rcases G.sound_theory h hG b b (G.rel_refl b) hbχ with h₄ | h₄
  · exact hb φ (by simp) h₄
  · exact hb ψ (by simp) h₄

/-- `𝗛𝗔` is closed under Visser's rules.

- [AB05] -/
theorem HeytingArithmetic.provable_imp_of_provable_conj_imp_or
    (h : 𝗛𝗔 ⊢ ⋀(l.map fun p ↦ p.1 🡒 p.2) 🡒 φ ⋎ ψ) :
    (∃ p ∈ l, 𝗛𝗔 ⊢ ⋀(l.map fun p ↦ p.1 🡒 p.2) 🡒 p.1) ∨
      𝗛𝗔 ⊢ ⋀(l.map fun p ↦ p.1 🡒 p.2) 🡒 φ ∨ 𝗛𝗔 ⊢ ⋀(l.map fun p ↦ p.1 🡒 p.2) 🡒 ψ :=
  Arithmetic.provable_imp_of_provable_conj_imp_or h

end FFL.FirstOrder.Arithmetic

end
