/-
Released under Apache 2.0 license by its authors.

Adapted from `PaperLib/Computability/Halting/CreativeProductive.lean` in
https://github.com/google-deepmind/formal-papers at commit
8391c739c56881e15eedc60678b787bd7d558f9f, with changes.
-/
module

public import AlphaCentauri.ToMathlib.Computability.Primrec.List
public import AlphaCentauri.ToMathlib.Data.List.Basic
public import Mathlib.Computability.Reduce

/-!
# Injective choice from computable families
-/

@[expose] public section

/-- Distinct numbers can be chosen computably by following a computable rule which always gives a
number outside the given list. -/
lemma Computable₂.exists_injective_of_forall_notMem {next : ℕ → List ℕ → ℕ}
    (hnextc : Computable₂ next) (hnext : ∀ n L, next n L ∉ L) :
    ∃ u : ℕ → ℕ, Computable u ∧ u.Injective ∧ ∀ n, ∃ L : List ℕ, L.length = n ∧ u n = next n L := by
  -- the values taken before `n`
  let hist (n : ℕ) : List ℕ := Nat.rec [] (fun k L ↦ L ++ [next k L]) n
  have h₁ (n : ℕ) : (hist n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [hist] using ih
  have h₂ {m n : ℕ} (hmn : m < n) : next m (hist m) ∈ hist n := by
    induction n, hmn using Nat.le_induction with
    | base => exact List.mem_concat_self
    | succ n _ ih => exact List.mem_append_left _ ih
  have h₃ : Computable₂ fun (_ : ℕ) (a : ℕ × List ℕ) ↦ a.2 ++ [next a.1 a.2] := by
    have h : Computable fun a : ℕ × ℕ × List ℕ ↦ next a.2.1 a.2.2 :=
      hnextc.comp (Computable.fst.comp .snd) (Computable.snd.comp .snd)
    exact Computable.list_concat.comp (Computable.snd.comp .snd) h
  have hhistc : Computable hist := Computable.nat_rec .id (.const []) h₃
  refine ⟨fun n ↦ next n (hist n), hnextc.comp .id hhistc, ?_, fun n ↦ ⟨hist n, h₁ n, rfl⟩⟩
  apply Function.Injective.of_lt_imp_ne
  intro m n hmn h
  exact hnext n (hist n) (h ▸ h₂ hmn)

/-- From a computable family, distinct numbers can be chosen computably, the `n`-th one among the
first `n + 1` members of the `n`-th row whenever these are distinct. -/
lemma Computable₂.exists_injective_choice {v : ℕ → ℕ → ℕ} (hvc : Computable₂ v) :
    ∃ u : ℕ → ℕ, Computable u ∧ u.Injective ∧
      ∀ n, Set.InjOn (v n) (Set.Iic n) → ∃ k ≤ n, u n = v n k := by
  -- all the numbers follow `v n k` for `k ≤ n`, so that there is always a fresh candidate
  let cand (n k : ℕ) : ℕ := if k ≤ n then v n k else k - (n + 1)
  have hfresh (n : ℕ) (L : List ℕ) : ∃ k, cand n k ∉ L := by
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset L.toFinset
    use m + (n + 1)
    have : ¬m + (n + 1) ≤ n := by omega
    simpa [cand, this] using hm
  have hcandc : Computable₂ cand := by
    have h₁ : Computable fun a : ℕ × ℕ ↦ decide (a.2 ≤ a.1) :=
      (Primrec.nat_le.comp .snd .fst).decide.to_comp
    have h₂ : Computable fun a : ℕ × ℕ ↦ a.2 - (a.1 + 1) :=
      (Primrec.nat_sub.comp .snd (Primrec.succ.comp .fst)).to_comp
    exact (Computable.cond h₁ hvc h₂).of_eq fun a ↦ by simp [cand]
  have h₁ : ComputablePred fun a : (ℕ × List ℕ) × ℕ ↦ cand a.1.1 a.2 ∉ a.1.2 := by
    have h : Computable fun a : (ℕ × List ℕ) × ℕ ↦ (cand a.1.1 a.2, a.1.2) :=
      (hcandc.comp (Computable.fst.comp .fst) .snd).pair (Computable.snd.comp .fst)
    exact (ComputablePred.computable_of_manyOneReducible
      (p := fun a : (ℕ × List ℕ) × ℕ ↦ cand a.1.1 a.2 ∈ a.1.2)
      ⟨_, h, fun _ ↦ Iff.rfl⟩ PrimrecRel.list_mem.computablePred).not
  obtain ⟨u, huc, hui, hu⟩ := Computable₂.exists_injective_of_forall_notMem
    (next := fun n L ↦ cand n (Nat.find (hfresh n L)))
    (hcandc.comp .fst <| Computable.find h₁ fun a : ℕ × List ℕ ↦ hfresh a.1 a.2)
    fun n L ↦ Nat.find_spec (hfresh n L)
  refine ⟨u, huc, hui, ?_⟩
  intro n hn
  obtain ⟨L, rfl, h⟩ := hu n
  obtain ⟨k, hk, hkL⟩ := L.exists_le_length_notMem hn
  have h₂ : Nat.find (hfresh L.length L) ≤ L.length :=
    (Nat.find_min' _ (by simpa [cand, hk] using hkL)).trans hk
  exact ⟨_, h₂, h.trans (ite_eq_left h₂)⟩
