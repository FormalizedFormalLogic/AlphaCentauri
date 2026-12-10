module

public import AlphaCentauri.ProvablyTotal.Basic
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.FastGrowing
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing

/-!
# Provable totality of the fast-growing hierarchy

The functions $F_\alpha$ with $\alpha < \omega_n$ are provably total in $\mathsf{I}\Sigma_n$.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {n : ℕ} {o : ONote}

/-- For $n \ge 1$ and $o < \omega_n$, $\mathsf{I}\Sigma_n \vdash F_o\downarrow$.
- [Som95, Proposition 5.1, Lemma 5.5, Theorem 4.1] -/
axiom ISigma.provable_fastGrowingTotal (hn : 1 ≤ n) (ho : o.NF) (h : o < ONote.omegaTower n 1) :
    𝗜𝚺 n ⊢ fastGrowingTotal o

/-- The $\Sigma_1$ formula defining the graph of $F_o$. -/
def fastGrowingGraph (o : ONote) : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “y x. !fastGrowingDef y ↑(ONote.encodeONote o) x”

/-- For $n \ge 1$ and $o < \omega_n$, $F_o$ is $\mathsf{I}\Sigma_n$-provably total.
- [Som95, Proposition 5.1] -/
theorem provablyTotal_fastGrowing_ISigma (hn : 1 ≤ n) (ho : o.NF) (h : o < ONote.omegaTower n 1) :
    (𝗜𝚺 n).ProvablyTotal fun v : Fin 1 → ℕ ↦ ONote.fastGrowing o (v 0) := by
  use fastGrowingGraph o
  apply ArithmeticTheory.ProvablyTotalVia.of_models
  · constructor
    intro v
    rw [fastGrowingGraph, Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      Semiformula.eval_substs, fastGrowing_defined.iff]
    simpa [OrdinalNotation.quote_def] using
      OrdinalNotation.fastGrowing_quote_iff (V := ℕ) o (v 1) (y := v 0)
  · intro V _ _ v
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le hn
    have hT : ∀ x : V, ∃ y, OrdinalNotation.FastGrowing (⌜o⌝ : V) x y := by
      simpa [fastGrowingTotal, models_iff, OrdinalNotation.quote_def, numeral_eq_natCast] using
        consequence_iff'.mp (Theory.Proof.sound (ISigma.provable_fastGrowingTotal hn ho h)) V
    obtain ⟨y, hy⟩ := hT (v 0)
    use y
    rw [fastGrowingGraph, Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      Semiformula.eval_substs, fastGrowing_defined.iff]
    simpa [OrdinalNotation.quote_def, numeral_eq_natCast] using hy

/-- $\mathsf{PA} \vdash F_o\downarrow$ for every $o$ in normal form.
- [BW87, Theorem 3] -/
theorem Peano.provable_fastGrowingTotal (ho : o.NF) : 𝗣𝗔 ⊢ fastGrowingTotal o := by
  obtain ⟨k, hk⟩ := ONote.tower_cofinal o ho
  have h : o < ONote.omegaTower (k + 1) 1 :=
    lt_trans hk (ONote.tower_strictMono (show k < k + 2 by omega))
  exact (inferInstance : 𝗜𝚺 (k + 1) ⪯ 𝗣𝗔).pbl (ISigma.provable_fastGrowingTotal (by omega) ho h)

end FFL.FirstOrder.Arithmetic
