module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Realizability.Soundness

/-!
# `𝐪`-realizability and Church's rule for `𝗛𝗔`

- [TvD88]
- [AM18]
-/

@[expose] public section

namespace FFL.FirstOrder

open Arithmetic Bootstrapping Kripke.Structure
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.KripkeStructure

/-- `x 𝐪 φ`, where `x` is the variable `#0`: the number `x` realizes `φ`, and a realized implication
is moreover true.

- [TvD88] -/
noncomputable abbrev Semiformulaᵢ.qRealizer {ξ : Type*} {n : ℕ} (φ : Semiformulaᵢ ℒₒᵣ ξ n) :
    Semiformulaᵢ ℒₒᵣ ξ (n + 1) := φ.realizer true

namespace Arithmetic.HeytingArithmetic

open Semiformulaᵢ

/-- `𝗛𝗔` proves that a `𝐪`-realized formula is true.

- [TvD88]
- [AM18] -/
theorem provable_of_qRealizer {n : ℕ} (φ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (φ.qRealizer 🡒 Rew.bShift ▹ φ) := by
  apply Theoryᵢ.provable_allClosure_imp_iff_kripke.mpr
  intro K hK x bv hbv h
  rw [← Matrix.cons_head_tail bv] at h ⊢
  exact Forces.bShift.mpr <| forces_of_forces_realizer (hbv 0) h

/-- Soundness of `𝐪`-realizability for `𝗛𝗔`.

- [TvD88]
- [AM18] -/
theorem exists_provable_qRealizer {σ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ⊢ σ) :
    ∃ n : ℕ, 𝗛𝗔 ⊢ σ.qRealizer/[↑n] :=
  exists_provable_realizer (Γ := ∅) (by simp) (by simpa using h)

-- Stated for any `χ` because unification and the kernel would unfold `kleeneApp`.
private lemma provable_all_exs_and {n : ℕ} {χ : Semisentenceᵢ ℒₒᵣ 3} {ψ : Semisentenceᵢ ℒₒᵣ 2}
    (h : ∀ (K : Kripke.Structure.{0, 0} ℒₒᵣ) (x : K.World), K ⊧* 𝗛𝗔 → ∀ a ∈ K.Domain x,
      ∃ b ∈ K.Domain x, x ⊩[![K.val x ![] Empty.elim ↑n, a, b]|Empty.elim] χ ∧
        x ⊩[![b, a]|Empty.elim] ψ) : 𝗛𝗔 ⊢ ∀¹ ∃¹ (χ/[↑n, #1, #0] ⋏ ψ) := by
  apply Theoryᵢ.complete.{0}
  intro K hK _ x _ a ha
  obtain ⟨b, hb, hχ, hψ⟩ := h K x hK a ha
  have hab : ∀ i, ![b, a] i ∈ K.Domain x := Fin.forall_fin_two.mpr ⟨hb, ha⟩
  have hχ : x ⊩[![b, a]|Empty.elim] (χ/[↑n, #1, #0]) := (Forces.subst
    (fun i ↦ stable_of_mem hab (fun i ↦ i.elim) _) <|
    Fin.cases Kripke.Structure.val_numeral <|
      Fin.cases rfl <| Fin.cases rfl fun i ↦ i.elim0).mpr hχ
  exact ⟨b, hb, hχ, hψ⟩

/-- If `𝗛𝗔` proves `∀ x, ∃ y, φ x y`, then there is an index of a function that `𝗛𝗔` proves to be
total and to give such a `y` for every `x`.

- [TvD88]
- [AM18] -/
theorem exists_provable_kleeneApp_of_provable_all_exs {φ : Semisentenceᵢ ℒₒᵣ 2}
    (h : 𝗛𝗔 ⊢ ᵢ“∀ x, ∃ y, !φ x y”) :
    ∃ n : ℕ, 𝗛𝗔 ⊢ ᵢ“∀ x, ∃ y, !kleeneApp.valⁱ ↑n x y ∧ !φ x y” := by
  obtain ⟨e, he⟩ := exists_provable_qRealizer h
  obtain ⟨n, hn⟩ : ∃ n, KleeneIndex.comp e KleeneIndex.fst = n := ⟨_, rfl⟩
  use n
  apply provable_all_exs_and
  intro K x hK a ha
  have h := (Forces.subst₁ (stable_of_mem (fun i ↦ i.elim0) (fun i ↦ i.elim) _)).mp
    (K.sound_theory he hK x)
  have hm : K.val x ![] Empty.elim ↑e ∈ K.Domain x :=
    val_mem (fun i ↦ i.elim0) (fun i ↦ i.elim) _
  obtain ⟨w, hw, h⟩ := (forces_realizer_all hm).mp h x (K.rel_refl x) a ha
  obtain ⟨b, c, hp, h⟩ := (forces_realizer_exs hw.mem_right).mp h
  have hb := ((computes_iff_applies ha).mpr hw).comp hK (hp.fst hK)
  rw [hn] at hb
  use b, hb.mem_right, ((computes_iff_applies ha).mp hb).2
  exact forces_of_forces_realizer hp.mem_right h

/-- Church's rule. -/
alias church_rule := exists_provable_kleeneApp_of_provable_all_exs

end Arithmetic.HeytingArithmetic

end FFL.FirstOrder
