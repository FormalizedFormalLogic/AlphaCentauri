module

public import AlphaCentauri.ProvablyTotal.Basic
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.FastGrowing
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation.TransfiniteInduction
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing

/-!
# Provable totality of the fast-growing hierarchy

The functions $F_\alpha$ with $\alpha < \omega_n$ are provably total in $\mathsf{I}\Sigma_n$.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {n : ℕ} {o : ONote}

namespace OrdinalNotation.FastGrowing

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `Returns γ` states that the machine started from any stack `⟪γ, k⟫ ∷ r` and argument `x`
reaches the stack `r`. -/
def Returns (γ : V) : Prop := ∀ k r x : V, ∃ y, Reaches ⟪⟪γ, k⟫ ∷ r, x⟫ ⟪r, y⟫

/-- The $\Pi_2$ formula defining `Returns`. -/
def _root_.FFL.FirstOrder.Arithmetic.fastGrowingReturnsDef : 𝚷ᴬ_[2].Semisentence 1 := .mkPi
  “γ. ∀ k r x, ∃ y, ∃ p, !pairDef p γ k ∧ ∃ q, !adjoinDef q p r ∧ ∃ s, !pairDef s q x ∧
    ∃ t, !pairDef t r y ∧ ∃ n, !fastGrowingRunDef t s n” (by
    simp only [Bounding.Hierarchy.all_iff]
    exact (show ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 _ by simp).strict_mono 𝚷 (by decide))

instance returns_defined : 𝚷ᴬ_[2]-Predicate (Returns : V → Prop) via fastGrowingReturnsDef :=
  .mk fun v ↦ by simp [fastGrowingReturnsDef, Returns, Reaches, eq_comm]

lemma returns_definable : 𝚷ᴬ_[2].DefinablePred (Returns : V → Prop) :=
  returns_defined.to_definable

lemma progressive_returns : Progressive (Returns : V → Prop) := by
  intro γ hγ hb k r x
  have key (j : V) : j ≤ k → ∃ i y, i + j = k ∧ Reaches ⟪⟪γ, k⟫ ∷ r, x⟫ ⟪⟪γ, i⟫ ∷ r, y⟫ := by
    induction j using ISigma1.sigma1_succ_induction
    · unfold Reaches
      definability
    case zero =>
      intro _
      use k, x
      simpa using Reaches.refl _
    case succ j ih =>
      intro hj
      obtain ⟨i, y, hij, hy⟩ := ih (le_trans (by simp) hj)
      obtain ⟨l, rfl⟩ := (zero_or_succ i).resolve_left (by rintro rfl; simp [← hij] at hj)
      have hstep : ∃ y', Reaches ⟪⟪γ, l + 1⟫ ∷ r, y⟫ ⟪⟪γ, l⟫ ∷ r, y'⟫ := by
        rcases eq_or_ne γ 0 with (rfl | hγ₀)
        · use y + 1
          apply Reaches.of_step
          rw [step_of_zero (fundamentalSequence_zero y)]
        obtain ⟨hd, hdγ⟩ := hγ.fundamentalSequence_lt hγ₀ y
        rcases pi₁_fundamentalSequence_of_ne_zero (x := y) hγ₀ with (h₁ | h₂)
        · obtain ⟨y', hy'⟩ := hb _ hd hdγ y (⟪γ, l⟫ ∷ r) y
          use y'
          apply Reaches.of_step
          rw [step_of_succ (eq_pair_of_pi₁_eq h₁)]
          exact hy'
        · obtain ⟨y', hy'⟩ := hb _ hd hdγ 1 (⟪γ, l⟫ ∷ r) y
          use y'
          apply Reaches.of_step
          rw [step_of_limit (eq_pair_of_pi₁_eq h₂)]
          exact hy'
      obtain ⟨y', hy'⟩ := hstep
      use l, y'
      constructor
      · rw [← hij]
        grind
      · exact hy.trans hy'
  obtain ⟨i, y, hi, hy⟩ := key k le_rfl
  obtain rfl : i = 0 := by simpa using hi
  use y
  exact hy.trans (Reaches.of_step (by simpa using Reaches.refl _))

end OrdinalNotation.FastGrowing

/-- For $n \ge 1$ and $o < \omega_n$, $\mathsf{I}\Sigma_n \vdash F_o\downarrow$.
- [Som95, Proposition 5.1, Theorem 4.1(a), Lemma 4.4] -/
theorem ISigma.provable_fastGrowingTotal (hn : 1 ≤ n) (ho : o.NF) (h : o < ONote.omegaTower n 1) :
    𝗜𝚺 n ⊢ fastGrowingTotal o := by
  apply complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (V := V) hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hT : ∀ x : V, ∃ y, OrdinalNotation.FastGrowing (⌜o⌝ : V) x y :=
    OrdinalNotation.Progressive.quote_of_lt_omegaTower (n := k + 1) k (m := 1) (by omega)
      OrdinalNotation.FastGrowing.returns_definable OrdinalNotation.FastGrowing.progressive_returns
      ho h 1 0
  simpa [fastGrowingTotal, models_iff, OrdinalNotation.quote_def, numeral_eq_natCast] using hT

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
