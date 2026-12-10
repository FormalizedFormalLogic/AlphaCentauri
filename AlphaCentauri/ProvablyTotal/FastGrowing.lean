module

public import AlphaCentauri.ProvablyTotal.Basic
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.FastGrowing
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing

/-!
# Provable totality of the fast-growing hierarchy

The functions `ONote.fastGrowing o` with `o < ONote.omegaTower n 1` are provably total in `𝗜𝚺 n`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {n : ℕ} {o : ONote}

/-- For `1 ≤ n` and `o < ONote.omegaTower n 1`, `𝗜𝚺 n` proves the totality of `ONote.fastGrowing o`.
- [Som95, Proposition 5.1, Lemma 5.5, Theorem 4.1] -/
axiom ISigma.provable_fastGrowingTotal (hn : 1 ≤ n) (ho : o.NF) (h : o < ONote.omegaTower n 1) :
    𝗜𝚺 n ⊢ isProvablyTotal (fastGrowingGraph o)

/-- For `1 ≤ n` and `o < ONote.omegaTower n 1`, `ONote.fastGrowing o` is `𝗜𝚺 n`-provably total.
- [Som95, Proposition 5.1] -/
theorem provablyTotal_fastGrowing_ISigma (hn : 1 ≤ n) (ho : o.NF) (h : o < ONote.omegaTower n 1) :
    (𝗜𝚺 n).ProvablyTotal fun v : Fin 1 → ℕ ↦ ONote.fastGrowing o (v 0) := by
  use fastGrowingGraph o
  constructor
  · constructor
    intro v
    rw [fastGrowingGraph, Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      Semiformula.eval_substs, fastGrowing_defined.iff]
    simpa [OrdinalNotation.quote_def] using
      OrdinalNotation.fastGrowing_quote_iff (V := ℕ) o (v 1) (y := v 0)
  · exact ISigma.provable_fastGrowingTotal hn ho h

/-- `𝗣𝗔` proves the totality of `ONote.fastGrowing o` for every `o` in normal form.
- [BW87, Theorem 3] -/
theorem Peano.provable_fastGrowingTotal (ho : o.NF) :
    𝗣𝗔 ⊢ isProvablyTotal (fastGrowingGraph o) := by
  obtain ⟨k, hk⟩ := ONote.tower_cofinal o ho
  have h : o < ONote.omegaTower (k + 1) 1 :=
    lt_trans hk (ONote.tower_strictMono (show k < k + 2 by omega))
  exact (inferInstance : 𝗜𝚺 (k + 1) ⪯ 𝗣𝗔).pbl (ISigma.provable_fastGrowingTotal (by omega) ho h)

end FFL.FirstOrder.Arithmetic
