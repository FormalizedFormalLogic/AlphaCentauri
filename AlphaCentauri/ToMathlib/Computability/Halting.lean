module

public import Mathlib.Computability.Halting

/-!
# Computable and recursively enumerable predicates

Existential projections, recursively inseparable sets, and a decision criterion through an iterated
computable function.
-/

@[expose] public section

/-- No computable set contains `A` and is disjoint from `B`.
- [Kay91, §11.3] -/
def RecursivelyInseparable {α : Type*} [Primcodable α] (A B : Set α) : Prop :=
  ∀ C : Set α, A ⊆ C → Disjoint C B → ¬ComputablePred (· ∈ C)

namespace ComputablePred

open Nat.Partrec Encodable Denumerable

variable {α : Type*} [Primcodable α]

lemma rePred_exists {p : α → ℕ → Prop} (hp : ComputablePred fun x : α × ℕ ↦ p x.1 x.2) :
    REPred fun a ↦ ∃ n, p a n := by
  classical
  apply (Partrec.rfind (p := fun a n ↦ Part.some (decide (p a n))) hp.decide.partrec).dom_re.of_eq
  intro a
  exact Nat.rfind_dom.trans <| by simp

/-- There are disjoint recursively enumerable sets of natural numbers such that no computable set
contains the first and is disjoint from the second.
- [Kay91, §11.3] -/
lemma exists_recursivelyInseparable : ∃ A B : Set ℕ, REPred (· ∈ A) ∧ REPred (· ∈ B) ∧
    Disjoint A B ∧ RecursivelyInseparable A B := by
  have h (i : ℕ) : REPred fun n ↦ i ∈ (ofNat Code n).eval n := by
    have h₁ : PrimrecPred fun x : ℕ × ℕ ↦ i ∈ Code.evaln x.2 (ofNat Code x.1) x.1 :=
      Primrec.eq.comp (Code.primrec_evaln.comp (.pair (.pair .snd ((Primrec.ofNat Code).comp .fst))
        .fst)) (.const (some i))
    exact (rePred_exists h₁.computablePred).of_eq fun n ↦ Code.evaln_complete.symm
  use {n | 0 ∈ (ofNat Code n).eval n}, {n | 1 ∈ (ofNat Code n).eval n}
  and_intros
  · exact h 0
  · exact h 1
  · apply Set.disjoint_left.mpr
    intro n h₀ h₁
    exact zero_ne_one (Part.mem_unique h₀ h₁)
  · intro C hA hB ⟨_, hC⟩
    obtain ⟨c, hc⟩ := Code.exists_code.mp <| Partrec.nat_iff.mp <|
      (Computable.cond hC (Computable.const 1) (Computable.const 0)).partrec
    by_cases h₁ : encode c ∈ C
    · apply Set.disjoint_left.mp hB h₁
      simp [hc, h₁]
    · apply h₁ (hA _)
      simp [hc, h₁]

lemma of_iterate {C : Set ℕ} {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) {z u c : ℕ}
    (h₁ : ∀ n, n ∈ C ↔ ∃ x, ∃ r < 2 ^ n, c = f ((f · x)^[2 ^ (n + 1)] z) ((f · u)^[2 ^ n + r] z))
    (h₂ : ∀ n, n ∉ C ↔ ∃ x, ∃ r < 2 ^ n, c = f ((f · x)^[2 ^ (n + 1)] z) ((f · u)^[r] z)) :
    ComputablePred (· ∈ C) := by
  have hit : Computable₂ fun m x ↦ (f · x)^[m] z := by
    apply (Computable.nat_rec Computable.fst (Computable.const z)
      (hf.comp (Computable.snd.comp Computable.snd) (Computable.snd.comp Computable.fst)).to₂).of_eq
    rintro ⟨m, x⟩
    induction m with
    | zero => rfl
    | succ m ih => simp_all [Function.iterate_succ_apply']
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hre (g : ℕ → ℕ → ℕ) (hg : Computable₂ g) :
      REPred fun n ↦ ∃ x, ∃ r < 2 ^ n, c = f ((f · x)^[2 ^ (n + 1)] z) ((f · u)^[g n r] z) := by
    have hx : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp .snd)
    have hr : Primrec fun p : ℕ × ℕ ↦ p.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp .snd)
    have hn (k : ℕ) : Primrec fun p : ℕ × ℕ ↦ 2 ^ (p.1 + k) :=
      hpow.comp (.const 2) (Primrec.nat_add.comp .fst (.const k))
    apply (rePred_exists (p := fun n w ↦ w.unpair.2 < 2 ^ n ∧
      c = f ((f · w.unpair.1)^[2 ^ (n + 1)] z) ((f · u)^[g n w.unpair.2] z)) _).of_eq
    · intro n
      constructor
      · rintro ⟨w, hw⟩
        use w.unpair.1, w.unpair.2
      · rintro ⟨x, r, h⟩
        use Nat.pair x r
        simpa using h
    · apply Computable.computablePred
      apply (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.comp hr (hn 0)).to_comp
        (Primrec.eq.decide.to_comp.comp (.const c) (hf.comp (hit.comp (hn 1).to_comp hx.to_comp)
          (hit.comp (hg.comp .fst hr.to_comp) (.const u))))).of_eq
      simp
  apply computable_iff_re_compl_re'.mpr
  and_intros
  · exact (hre (fun n r ↦ 2 ^ n + r)
      (Primrec.nat_add.comp (hpow.comp (.const 2) .fst) .snd).to_comp).of_eq fun n ↦ (h₁ n).symm
  · exact (hre (fun _ r ↦ r) Computable.snd).of_eq fun n ↦ (h₂ n).symm

end ComputablePred
