module

public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.FiniteLocalReflection

/-!
# Strongly refuted local reflection instances
-/

@[expose] public section

namespace FFL.FirstOrder.ProvabilityAbstraction.Provability

open FFL.Entailment FFL.ProvabilityLogic FFL.ProvabilityLogic.FiniteLocalReflection

variable {L : Language} [L.ReferenceableBy L] {T₀ T : Theory L} (𝔅 : Provability T₀ T)
  [T₀ ⪯ T] [𝔅.HBL] [Diagonalization T₀]

/-- If the negation of `n` local reflection instances holds together with its provability, then
`𝔅^[n] ⊥` holds.
- [AB05, Lemma 26] -/
theorem iterate_bot_of_strongly_refuted_localReflection {n : ℕ} (τ : Fin n → Sentence L) :
    T ⊢ ∼⋀(List.ofFn fun i ↦ 𝔅.refl (τ i)) 🡒 𝔅 (∼⋀(List.ofFn fun i ↦ 𝔅.refl (τ i))) 🡒
      𝔅^[n] ⊥ := by
  rcases n with _ | m
  · simp only [List.ofFn_zero, List.conj₂_nil, Function.iterate_zero_apply]
    cl_prover
  let f : Realization (Option (Fin (m + 1))) L := ⟨fun o ↦ o.elim ⊥ τ⟩
  have hc : T ⊢ ⋀(List.ofFn fun i ↦ 𝔅.refl (τ i)) 🡘
      (⋀(List.ofFn fun i : Fin (m + 1) ↦ □#(some i) 🡒 #(some i))).interpret f 𝔅 := by
    apply K_intro
    · exact interpret_conj_right fun B hB ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
        exact left_Conj₂_intro <| List.mem_ofFn.mpr ⟨i, rfl⟩
    · exact right_Conj₂_intro _ _ fun B hB ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
        exact interpret_conj_left (B := □#(some i) 🡒 #(some i)) <| List.mem_ofFn.mpr ⟨i, rfl⟩
  have hb : T₀ ⊢ 𝔅 (∼⋀(List.ofFn fun i ↦ 𝔅.refl (τ i))) 🡒 𝔅 ((hyp m).interpret f 𝔅) :=
    𝔅.mono <| by simp only [hyp, Formula.interpret]; cl_prover [hc]
  have hG : T ⊢ (hyp m 🡒 □hyp m 🡒 reflection m 🡒 #none).interpret f 𝔅 :=
    WeakerThan.pbl <| Logic.GL.arithmetical_soundness (𝔅 := 𝔅) (collapse_mem m)
  have e (i : ℕ) : T ⊢ (seq (#none) i).interpret f 𝔅 🡘 𝔅^[i] ⊥ := by
    induction i with
    | zero => exact E_id
    | succ i ih =>
      have hb : T ⊢ 𝔅 ((seq (#none) i).interpret f 𝔅) 🡘 𝔅^[i + 1] ⊥ := by
        rw [Function.iterate_succ_apply']
        exact WeakerThan.pbl (𝔅.ext ih)
      simp only [seq, Formula.interpret]
      cl_prover [ih, hb, boxBot_monotone (𝔅 := 𝔅) (Nat.le_succ i)]
  have hR : T ⊢ ∼𝔅^[m + 1] ⊥ 🡒 (reflection m).interpret f 𝔅 := by
    apply interpret_conj_right
    intro B hB
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
    have e' : T ⊢ 𝔅 ((seq (#none) i).interpret f 𝔅) 🡘 𝔅^[i + 1] ⊥ := by
      rw [Function.iterate_succ_apply']
      exact WeakerThan.pbl (𝔅.ext (e i))
    simp only [Formula.interpret]
    cl_prover [e i, e', boxBot_monotone (𝔅 := 𝔅) i.isLt]
  simp only [hyp, Formula.interpret] at hG hb
  rw [show f.val none = ⊥ from rfl] at hG hb
  cl_prover [hc, WeakerThan.pbl (𝓣 := T) hb, hG, hR]

end FFL.FirstOrder.ProvabilityAbstraction.Provability

end
