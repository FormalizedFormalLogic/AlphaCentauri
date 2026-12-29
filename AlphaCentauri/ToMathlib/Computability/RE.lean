module

public import AlphaCentauri.ToMathlib.Computability.Halting

/-!
# Recursively enumerable sets as ranges of recursive functions

- [Kay91]
-/

@[expose] public section

open Encodable Nat.Partrec

variable {α : Type*} [Primcodable α]

lemma Computable.rePred_range {β : Type*} [Primcodable β] {f : β → α} (hf : Computable f) :
    REPred (· ∈ Set.range f) := by
  classical
  exact ComputablePred.rePred_exists (p := fun a b ↦ f b = a) <| Computable.computablePred <|
    Primrec.eq.decide.to_comp.comp (hf.comp .snd) .fst

lemma REPred.exists_primrec_range {A : Set α} (hA : REPred (· ∈ A)) (hA' : A.Nonempty) :
    ∃ f : ℕ → α, Primrec f ∧ Set.range f = A := by
  obtain ⟨a₀, ha₀⟩ := hA'
  obtain ⟨c, hc⟩ := Code.exists_code.mp <| hA.map (Computable.fst (α := α) (β := Unit)).to₂
  have h (n x : ℕ) : x ∈ c.eval n ↔ ∃ a ∈ A, decode n = some a ∧ encode a = x := by
    simp [hc, Part.assert, and_left_comm, and_assoc, and_comm]
  use fun n ↦ ((Code.evaln n.unpair.1 c n.unpair.2).bind decode).getD a₀
  constructor
  · exact Primrec.option_getD.comp (Primrec.option_bind (Code.primrec_evaln.comp <|
      ((Primrec.fst.comp .unpair).pair (.const c)).pair (Primrec.snd.comp .unpair))
        (Primrec.decode.comp .snd)) (.const a₀)
  · ext a
    constructor
    · rintro ⟨n, rfl⟩
      rcases hx : Code.evaln n.unpair.1 c n.unpair.2 with - | x
      · simpa [hx] using ha₀
      · obtain ⟨a, ha, -, rfl⟩ := (h _ _).mp <| Code.evaln_sound hx
        simpa [hx] using ha
    · intro ha
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp <| (h _ _).mpr ⟨a, ha, encodek a, rfl⟩
      use Nat.pair k (encode a)
      simp [Option.mem_def.mp hk]

/-- A nonempty set is recursively enumerable if and only if it is the range of a recursive function
on the natural numbers.
- [Kay91]
-/
theorem rePred_iff_exists_computable_range {A : Set α} (hA : A.Nonempty) :
    REPred (· ∈ A) ↔ ∃ f : ℕ → α, Computable f ∧ Set.range f = A := by
  constructor
  · intro h
    obtain ⟨f, hf, h⟩ := h.exists_primrec_range hA
    exact ⟨f, hf.to_comp, h⟩
  · rintro ⟨f, hf, rfl⟩
    exact hf.rePred_range
