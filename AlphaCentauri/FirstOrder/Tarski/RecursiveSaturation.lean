module

public import AlphaCentauri.FirstOrder.Tarski.Type
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.CraigTrick

/-!
# Recursive saturation for recursively enumerable types

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder

open Encodable Semiformula

variable {L : Language} [L.Encodable]

/-- A recursively enumerable set of formulas is equivalent, formula by formula, to a recursive one.
- [Kay91] -/
lemma «Type».exists_isRecursive_padding {ξ : Type*} [Encodable ξ] {k : ℕ}
    {p : FirstOrder.Type L ξ k} (hp : REPred (· ∈ encode '' p)) :
    ∃ q : FirstOrder.Type L ξ k, q.IsRecursive ∧ (∀ ψ ∈ q, ∃ φ ∈ p, ∃ s, ψ = φ.padding s) ∧
      ∀ φ ∈ p, ∃ s, φ.padding s ∈ q := by
  obtain ⟨f, hf, hfp⟩ := REPred.iff'.mp hp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp <| Partrec.nat_iff.mp <|
    hf.map (Computable.const 0).to₂
  have hcp (m : ℕ) : (∃ s, (c.evaln s m).isSome) ↔ m ∈ encode '' p := by
    rw [hfp, ← Part.map_Dom (fun _ ↦ 0) (f m), ← congrFun hc m, Part.dom_iff_mem]
    simp only [Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists]
    exact exists_comm
  use {ψ | ∃ (φ : Semiformula L ξ k) (s : ℕ), (c.evaln s (encode φ)).isSome ∧ ψ = φ.padding s}
  and_intros
  · have h : PrimrecPred fun n ↦ ∃ s < n, ∃ m < n, (c.evaln s m).isSome ∧
        n = Nat.pair 4 (Nat.pair m (encode (weight s : Semiformula L ξ k))) + 1 := by
      have h₁ {α : Type} [Primcodable α] {s m : α → ℕ} (hs : Primrec s) (hm : Primrec m) :
          Primrec fun a ↦ c.evaln (s a) (m a) :=
        Nat.Partrec.Code.primrec_evaln.comp <| (hs.pair (.const c)).pair hm
      have h₂ {α : Type} [Primcodable α] {s : α → ℕ} (hs : Primrec s) :
          Primrec fun a ↦ encode (weight (s a) : Semiformula L ξ k) := primrec_encode_weight.comp hs
      primrec
    apply h.computablePred.of_eq
    intro n
    constructor
    · rintro ⟨s, _, m, _, hs, rfl⟩
      obtain ⟨φ, _, rfl⟩ := (hcp m).mp ⟨s, hs⟩
      exact ⟨φ.padding s, ⟨φ, s, hs, rfl⟩, encode_padding φ s⟩
    · rintro ⟨_, ⟨φ, s, hs, rfl⟩, rfl⟩
      exact ⟨s, lt_encode_padding φ s, _, encode_lt_encode_padding φ s, hs, encode_padding φ s⟩
  · rintro ψ ⟨φ, s, hs, rfl⟩
    exact ⟨φ, by simpa using (hcp _).mp ⟨s, hs⟩, s, rfl⟩
  · intro φ hφ
    obtain ⟨s, hs⟩ := (hcp _).mpr ⟨φ, hφ, rfl⟩
    exact ⟨s, φ, s, hs, rfl⟩

/-- In a recursively saturated structure every finitely satisfied recursively enumerable type with
finitely many parameters is realized.
- [Kay91] -/
theorem RecursivelySaturated.realized_of_rePred {M : Type*} [Tarski.Structure L M]
    (hM : RecursivelySaturated L M) {k m : ℕ} {p : FirstOrder.Type L (Fin m) k} {b : Fin m → M}
    (hp : REPred (· ∈ encode '' p)) (h : p.FinitelySatisfied M b) : p.Realized M b := by
  classical
  have eval_padding (φ : Semiformula L (Fin m) k) (s : ℕ) (a : Fin k → M) :
      (φ.padding s).Eval a b ↔ φ.Eval a b := by
    simp [padding]
  obtain ⟨q, hq, hqp, hpq⟩ := «Type».exists_isRecursive_padding hp
  choose! f hf t hft using hqp
  obtain ⟨a, ha⟩ := hM k m q b hq <| by
    intro s hs
    obtain ⟨a, ha⟩ := h (s.image f) (by simpa [Set.subset_def] using fun ψ hψ ↦ hf ψ (hs hψ))
    use a
    intro ψ hψ
    rw [hft ψ (hs hψ), eval_padding]
    exact ha _ (by simpa using ⟨ψ, hψ, rfl⟩)
  use a
  intro φ hφ
  obtain ⟨s, hs⟩ := hpq φ hφ
  exact (eval_padding φ s a).mp (ha _ hs)

end FFL.FirstOrder
