module

public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.FiniteLocalReflection

/-!
# Abstract provability predicates

Formalized consistency statements and local reflection for abstract provability predicates.
-/

@[expose] public section

namespace FFL.FirstOrder
namespace ProvabilityAbstraction

open FFL.Entailment Diagonalization Provability

variable
  {L : Language} [L.ReferenceableBy L]
  {T₀ T : Theory L} [Diagonalization T₀] [T₀ ⪯ T] (𝔅 : Provability T₀ T) [𝔅.HBL]

/-- `T₀` proves that `𝔅.con` implies the unprovability of
`𝔅.con` in `𝔅`.
- [HP98, Theorem III.2.21, Corollary III.2.22] -/
theorem formalized_con_unprovable : T₀ ⊢ 𝔅.con 🡒 ∼𝔅 𝔅.con := by
  have h₁ : T₀ ⊢ gödel 𝔅 🡘 𝔅.con := gödel_iff_con
  have h₂ : T₀ ⊢ 𝔅.con 🡒 ∼𝔅 (gödel 𝔅) := formalized_unprovable_gödel
  have h₃ : T₀ ⊢ 𝔅 𝔅.con 🡒 𝔅 (gödel 𝔅) := mono' (K_right h₁)
  exact C_trans h₂ (contra h₃)

/-- `T₀` proves that `𝔅.con` implies that `∼𝔅.con`
is not refutable in `𝔅`.
- [HP98, Lemma III.4.9] -/
theorem formalized_not_con_unrefutable : T₀ ⊢ 𝔅.con 🡒 ∼𝔅 (∼𝔅.con 🡒 ⊥) := by
  have h₁ : T₀ ⊢ 𝔅 (∼𝔅.con 🡒 ⊥) 🡒 𝔅 𝔅.con := mono' <| by cl_prover
  exact C_trans (formalized_con_unprovable 𝔅) (contra h₁)

end ProvabilityAbstraction
end FFL.FirstOrder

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
  have e' {i : ℕ} (h : T ⊢ (seq (#none) i).interpret f 𝔅 🡘 𝔅^[i] ⊥) :
      T ⊢ 𝔅 ((seq (#none) i).interpret f 𝔅) 🡘 𝔅^[i + 1] ⊥ := by
    rw [Function.iterate_succ_apply']
    exact WeakerThan.pbl (𝔅.ext h)
  have e (i : ℕ) : T ⊢ (seq (#none) i).interpret f 𝔅 🡘 𝔅^[i] ⊥ := by
    induction i with
    | zero => exact E_id
    | succ i ih =>
      simp only [seq, Formula.interpret]
      cl_prover [ih, e' ih, boxBot_monotone (𝔅 := 𝔅) (Nat.le_succ i)]
  have hR : T ⊢ ∼𝔅^[m + 1] ⊥ 🡒 (reflection m).interpret f 𝔅 := by
    apply interpret_conj_right
    intro B hB
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
    simp only [Formula.interpret]
    cl_prover [e i, e' (e i), boxBot_monotone (𝔅 := 𝔅) i.isLt]
  have hf : f.val none = ⊥ := rfl
  simp only [hyp, Formula.interpret, hf] at hG hb
  cl_prover [hc, WeakerThan.pbl (𝓣 := T) hb, hG, hR]

end FFL.FirstOrder.ProvabilityAbstraction.Provability
