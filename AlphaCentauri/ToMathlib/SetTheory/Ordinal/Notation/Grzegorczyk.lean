module

public import AlphaCentauri.ToMathlib.Computability.ElementaryClosure
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing

/-!
# The extended Grzegorczyk hierarchy over `ONote`
-/

@[expose] public section

namespace ONote

/-- The family, by arity, of the fast-growing functions `F_β` for normal forms `β < o`; empty
away from arity `1`.
- [Bek99, §6] -/
def fastGrowingFamily (o : ONote) : ∀ k, Set ((Fin k → ℕ) → ℕ)
  | 1 => {f | ∃ β, β.NF ∧ β < o ∧ f = fun v : Fin 1 → ℕ ↦ fastGrowing β (v 0)}
  | _ => ∅

lemma fastGrowingFamily_mono {o o' : ONote} (h : o ≤ o') (k : ℕ) :
    fastGrowingFamily o k ⊆ fastGrowingFamily o' k := by
  rcases k with _ | _ | k
  · intro f hf
    exact hf.elim
  · rintro f ⟨β, hβ, hβo, rfl⟩
    exact ⟨β, hβ, hβo.trans_le h, rfl⟩
  · intro f hf
    exact hf.elim

/-- The extended Grzegorczyk (fast-growing) hierarchy class `𝓔^o` at arity `k`: the elementary
closure of `{F_β | β < o}`.
- [Bek99, §6] -/
def extendedGrzegorczyk (o : ONote) (k : ℕ) : Set ((Fin k → ℕ) → ℕ) :=
  Nat.elementaryClosure (fastGrowingFamily o) k

lemma extendedGrzegorczyk_mono {o o' : ONote} (h : o ≤ o') (k : ℕ) :
    extendedGrzegorczyk o k ⊆ extendedGrzegorczyk o' k :=
  Nat.elementaryClosure_mono (fastGrowingFamily_mono h) k

/-! ### Growth bounds -/

section Bound

variable {o : ONote} {s : ℕ → ONote} {k a m : ℕ}

private lemma le_mul_self_of_le (h : a ≤ m + 1) : a ≤ (m + 1) * (m + 1) :=
  h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))

private lemma le_two_pow_mul_of_le (h : a ≤ (m + 1) * (m + 1) ∨ a ≤ 2 ^ (m + 1)) :
    a ≤ 2 ^ (m + 1) * (m + 1) := by
  rcases h with h | h
  · exact h.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  · exact h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))

private lemma fundamentalSequenceProp_of_eq_inr (hs : fundamentalSequence o = Sum.inr s) :
    Order.IsSuccLimit o.repr ∧ (∀ i, s i < s (i + 1) ∧ s i < o ∧ (o.NF → (s i).NF)) ∧
      ∀ a, a < o.repr → ∃ i, a < (s i).repr := by
  have := fundamentalSequence_has_prop o
  rwa [hs] at this

variable (ho : o.NF) (hs : fundamentalSequence o = Sum.inr s)
include ho hs

private lemma exists_fastGrowing_le_of_lt {β : ONote} (hβ : β.NF) (h : β < o) :
    ∃ i, ∀ y, fastGrowing β y ≤ fastGrowing (s i) (y + norm β + 1) := by
  have hp := fundamentalSequenceProp_of_eq_inr hs
  obtain ⟨i, hi⟩ := hp.2.2 _ (lt_def.mp h)
  use i
  intro y
  calc fastGrowing β y ≤ fastGrowing β (y + norm β + 1) := fastGrowing_monotone β (by omega)
    _ ≤ fastGrowing (s i) (y + norm β + 1) :=
        fastGrowing_le_of_le hβ ((hp.2.1 i).2.2 ho) (lt_def.mpr hi).le (by omega) (by omega)

private lemma fastGrowing_fundamentalSequence_le {i j : ℕ} (hij : i ≤ j) (y : ℕ) :
    fastGrowing (s i) y ≤ fastGrowing (s j) (y + norm (s i) + 1) := by
  have hp := fundamentalSequenceProp_of_eq_inr hs
  have hmono : Monotone s := (strictMono_nat_of_lt_succ fun i ↦ (hp.2.1 i).1).monotone
  calc fastGrowing (s i) y ≤ fastGrowing (s i) (y + norm (s i) + 1) :=
        fastGrowing_monotone _ (by omega)
    _ ≤ fastGrowing (s j) (y + norm (s i) + 1) :=
        fastGrowing_le_of_le ((hp.2.1 i).2.2 ho) ((hp.2.1 j).2.2 ho) (hmono hij) (by omega)
          (by omega)

private lemma osucc_fundamentalSequence_lt (i : ℕ) : osucc (s i) < o := by
  have hp := fundamentalSequenceProp_of_eq_inr hs
  rw [lt_def, repr_osucc ((hp.2.1 i).2.2 ho), ← Order.succ_eq_add_one]
  exact hp.1.succ_lt (lt_def.mp (hp.2.1 i).2.1)

private lemma exists_bound_of_le_fastGrowing_two {f : (Fin k → ℕ) → ℕ}
    (hf : ∀ v, f v ≤ 2 ^ (Finset.univ.sup v + 1) * (Finset.univ.sup v + 1)) :
    ∃ i c, ∀ v, f v ≤ fastGrowing (s i) (Finset.univ.sup v + c) := by
  have h2 : (2 : ONote) < o := by
    rw [lt_def, show (2 : ONote) = ofNat 2 from rfl, repr_ofNat]
    exact Ordinal.natCast_lt_of_isSuccLimit (fundamentalSequenceProp_of_eq_inr hs).1 2
  obtain ⟨i, hi⟩ := exists_fastGrowing_le_of_lt ho hs (nf_ofNat 2) h2
  use i, 1 + norm 2 + 1
  intro v
  calc f v ≤ fastGrowing 2 (Finset.univ.sup v + 1) := by simpa [fastGrowing_two] using hf v
    _ ≤ fastGrowing (s i) (Finset.univ.sup v + (1 + norm 2 + 1)) := hi _

/-- Every function in `𝓔^o`, for a limit `o` with fundamental sequence `s`, is bounded by some
`F_{s i}` applied to the maximum of its arguments plus a constant. -/
theorem exists_fastGrowing_bound_of_mem_extendedGrzegorczyk {f : (Fin k → ℕ) → ℕ}
    (hf : f ∈ extendedGrzegorczyk o k) :
    ∃ i c, ∀ v, f v ≤ fastGrowing (s i) (Finset.univ.sup v + c) := by
  have hp := fundamentalSequenceProp_of_eq_inr hs
  induction hf with
  | @base k f hf =>
    rcases k with _ | _ | k
    · exact hf.elim
    · obtain ⟨β, hβ, hβo, rfl⟩ := hf
      obtain ⟨i, hi⟩ := exists_fastGrowing_le_of_lt ho hs hβ hβo
      use i, norm β + 1
      intro v
      calc fastGrowing β (v 0) ≤ fastGrowing β (Finset.univ.sup v) :=
            fastGrowing_monotone β (Finset.le_sup (Finset.mem_univ 0))
        _ ≤ _ := hi _
    · exact hf.elim
  | zero => exact exists_bound_of_le_fastGrowing_two ho hs fun _ ↦ Nat.zero_le _
  | succ =>
    apply exists_bound_of_le_fastGrowing_two ho hs
    intro v
    apply le_two_pow_mul_of_le <| Or.inl <| le_mul_self_of_le ?_
    exact Nat.succ_le_succ (Finset.le_sup (f := v) (Finset.mem_univ 0))
  | proj i =>
    apply exists_bound_of_le_fastGrowing_two ho hs
    intro v
    apply le_two_pow_mul_of_le <| Or.inl <| le_mul_self_of_le ?_
    exact (Finset.le_sup (f := v) (Finset.mem_univ i)).trans (Nat.le_succ _)
  | sub =>
    apply exists_bound_of_le_fastGrowing_two ho hs
    intro v
    apply le_two_pow_mul_of_le <| Or.inl <| le_mul_self_of_le ?_
    have := Finset.le_sup (f := v) (Finset.mem_univ 0)
    omega
  | add =>
    apply exists_bound_of_le_fastGrowing_two ho hs
    intro v
    apply le_two_pow_mul_of_le <| Or.inr ?_
    have := Finset.le_sup (f := v) (Finset.mem_univ 0)
    have := Finset.le_sup (f := v) (Finset.mem_univ 1)
    have := Nat.lt_two_pow_self (n := Finset.univ.sup v)
    rw [pow_succ]
    omega
  | mul =>
    apply exists_bound_of_le_fastGrowing_two ho hs
    intro v
    apply le_two_pow_mul_of_le <| Or.inl <| Nat.mul_le_mul ?_ ?_
    · exact (Finset.le_sup (f := v) (Finset.mem_univ 0)).trans (Nat.le_succ _)
    · exact (Finset.le_sup (f := v) (Finset.mem_univ 1)).trans (Nat.le_succ _)
  | exp =>
    apply exists_bound_of_le_fastGrowing_two ho hs
    intro v
    apply le_two_pow_mul_of_le <| Or.inr <| Nat.pow_le_pow_right (by omega) ?_
    exact (Finset.le_sup (f := v) (Finset.mem_univ 0)).trans (Nat.le_succ _)
  | @comp k l g h _ _ ihg ihh =>
    obtain ⟨ig, cg, hg⟩ := ihg
    choose I C hh using ihh
    set K := max ig (Finset.univ.sup I)
    set D := Finset.univ.sup fun j ↦ C j + norm (s (I j)) + 1
    set d := cg + norm (s ig) + 1
    have hKNF : (s K).NF := (hp.2.1 K).2.2 ho
    obtain ⟨j, hj⟩ :=
      exists_fastGrowing_le_of_lt ho hs (osucc_NF hKNF) (osucc_fundamentalSequence_lt ho hs K)
    use j, D + d + 2 + norm (osucc (s K)) + 1
    intro v
    set z := Finset.univ.sup v + D + d + 2
    set F := fastGrowing (s K)
    have hhK (i : Fin l) : h i v ≤ F z := by
      have hI : I i ≤ K := le_max_of_le_right (Finset.le_sup (f := I) (Finset.mem_univ i))
      have hC := Finset.le_sup (f := fun j ↦ C j + norm (s (I j)) + 1) (Finset.mem_univ i)
      calc h i v ≤ fastGrowing (s (I i)) (Finset.univ.sup v + C i) := hh i v
        _ ≤ F (Finset.univ.sup v + C i + norm (s (I i)) + 1) :=
            fastGrowing_fundamentalSequence_le ho hs hI _
        _ ≤ F z := fastGrowing_monotone _ (by omega)
    have hsup : Finset.univ.sup (fun i ↦ h i v) ≤ F z := Finset.sup_le fun i _ ↦ hhK i
    have hz : 1 ≤ F z := (show 1 ≤ z by omega).trans (le_fastGrowing _ _)
    calc g (fun i ↦ h i v)
        ≤ fastGrowing (s ig) (Finset.univ.sup (fun i ↦ h i v) + cg) := hg _
      _ ≤ F (Finset.univ.sup (fun i ↦ h i v) + d) :=
          (fastGrowing_fundamentalSequence_le ho hs (le_max_left _ _) _).trans_eq
            (by congr 1; omega)
      _ ≤ F (F z + d) := fastGrowing_monotone _ (by omega)
      _ ≤ F (F^[d] (F z)) := fastGrowing_monotone _ (add_le_fastGrowing_iterate _ hz d)
      _ = F^[d + 2] z := by
          rw [← Function.iterate_succ_apply' F, ← Function.iterate_succ_apply F]
      _ ≤ fastGrowing (osucc (s K)) z := fastGrowing_iterate_le_osucc hKNF (by omega)
      _ ≤ _ := (hj z).trans_eq (by congr 1; omega)
  | boundedRec _ _ _ hbound _ _ ihb =>
    obtain ⟨i, c, hb⟩ := ihb
    use i, c
    intro v
    exact (hbound v).trans (hb v)

/-- Every unary function in `𝓔^o`, for a limit `o`, is eventually bounded by `F_β` for some
`β < o`. -/
theorem exists_eventually_le_fastGrowing_of_mem_extendedGrzegorczyk {f : (Fin 1 → ℕ) → ℕ}
    (hf : f ∈ extendedGrzegorczyk o 1) :
    ∃ β, β.NF ∧ β < o ∧ ∃ N, ∀ v : Fin 1 → ℕ, N ≤ v 0 → f v ≤ fastGrowing β (v 0) := by
  have hp := fundamentalSequenceProp_of_eq_inr hs
  obtain ⟨i, c, hf⟩ := exists_fastGrowing_bound_of_mem_extendedGrzegorczyk ho hs hf
  use osucc (s i)
  and_intros
  · exact osucc_NF ((hp.2.1 i).2.2 ho)
  · exact osucc_fundamentalSequence_lt ho hs i
  use c + 1
  intro v hv
  have hsup : Finset.univ.sup v = v 0 := by simp [Finset.univ_unique]
  calc f v ≤ fastGrowing (s i) (v 0 + c) := hsup ▸ hf v
    _ ≤ fastGrowing (osucc (s i)) (v 0) := fastGrowing_add_le_osucc ((hp.2.1 i).2.2 ho) hv

theorem fastGrowing_not_mem_extendedGrzegorczyk :
    (fun v : Fin 1 → ℕ ↦ fastGrowing o (v 0)) ∉ extendedGrzegorczyk o 1 := by
  intro hf
  obtain ⟨β, hβ, hβo, N, hN⟩ := exists_eventually_le_fastGrowing_of_mem_extendedGrzegorczyk ho hs hf
  set x := max N (norm β + 2)
  have hle : fastGrowing o x ≤ fastGrowing β x := hN ![x] (by simp [x])
  have hlt := fastGrowing_lt_of_lt_of_isSuccLimit ho (fundamentalSequenceProp_of_eq_inr hs).1 hβ
    hβo (x := x) (by omega) (by omega)
  omega

theorem fastGrowingε₀_not_mem_extendedGrzegorczyk :
    (fun v : Fin 1 → ℕ ↦ fastGrowingε₀ (v 0)) ∉ extendedGrzegorczyk o 1 := by
  intro hf
  obtain ⟨β, hβ, -, N, hN⟩ := exists_eventually_le_fastGrowing_of_mem_extendedGrzegorczyk ho hs hf
  obtain ⟨M, hM⟩ := fastGrowing_lt_fastGrowingε₀ β hβ
  have hle : fastGrowingε₀ (max N M) ≤ fastGrowing β (max N M) := hN ![max N M] (by simp)
  have hlt := hM (max N M) (le_max_right _ _)
  omega

end Bound

end ONote
