module

public import AlphaCentauri.ProvablyTotal.Basic
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.FastGrowing
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation.TransfiniteInduction
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.FastGrowing

/-!
# Provable totality of the fast-growing hierarchy

The functions `ONote.fastGrowing o` with `o < ONote.omegaTower n 1` are provably total in `𝗜𝚺 n`.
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

/-- The `𝚷ᴬ_[2]` formula defining `Returns`. -/
def _root_.FFL.FirstOrder.Arithmetic.fastGrowingReturnsDef : 𝚷ᴬ_[2].Semisentence 1 := .mkPi
  “γ. ∀ k r x, ∃ y, ∃ p, !pairDef p γ k ∧ ∃ q, !adjoinDef q p r ∧ ∃ s, !pairDef s q x ∧
    ∃ t, !pairDef t r y ∧ ∃ n, !fastGrowingRunDef t s n” (by
    simp only [Bounding.Hierarchy.all_iff]
    exact (show ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 _ by simp).strict_mono 𝚷 (by decide))

instance returns_defined : 𝚷ᴬ_[2]-Predicate (Returns : V → Prop) via fastGrowingReturnsDef :=
  .mk fun v ↦ by simp [fastGrowingReturnsDef, Returns, Reaches, eq_comm]

lemma returns_definable : 𝚷ᴬ_[2].DefinablePred (Returns : V → Prop) :=
  returns_defined.to_definable

variable {γ x : V}

lemma exists_reaches_of_returns (l r : V) : (γ ≠ 0 → Returns (π₂ (fundamentalSequence x γ))) →
    ∃ y, Reaches ⟪⟪γ, l + 1⟫ ∷ r, x⟫ ⟪⟪γ, l⟫ ∷ r, y⟫ := by
  intro h
  rcases eq_or_ne γ 0 with (rfl | hγ)
  · use x + 1
    apply Reaches.of_step
    rw [step_of_zero (fundamentalSequence_zero x)]
  rcases pi₁_fundamentalSequence_of_ne_zero (x := x) hγ with (h₁ | h₂)
  · obtain ⟨y, hy⟩ := h hγ x (⟪γ, l⟫ ∷ r) x
    use y
    apply Reaches.of_step
    rw [step_of_succ (d := π₂ (fundamentalSequence x γ)) (by rw [← h₁, pair_unpair])]
    exact hy
  · obtain ⟨y, hy⟩ := h hγ 1 (⟪γ, l⟫ ∷ r) x
    use y
    apply Reaches.of_step
    rw [step_of_limit (d := π₂ (fundamentalSequence x γ)) (by rw [← h₂, pair_unpair])]
    exact hy

lemma progressive_returns : Progressive (Returns : V → Prop) := by
  intro γ hb k r x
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
      obtain ⟨y', hy'⟩ := exists_reaches_of_returns l r (fun hγ ↦ hb hγ y)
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

/-- For `1 ≤ n` and `o < ONote.omegaTower n 1`, `𝗜𝚺 n` proves the totality of `ONote.fastGrowing o`.
- [Som95, Proposition 5.1] -/
theorem ISigma.provable_fastGrowingTotal (hn : 1 ≤ n) (ho : o.NF) (h : o < ONote.omegaTower n 1) :
    𝗜𝚺 n ⊢ isProvablyTotal (fastGrowingGraph o) := by
  apply complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (V := V) hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hT : ∀ x : V, ∃ y, OrdinalNotation.FastGrowing (⌜o⌝ : V) x y := by
    have hR := OrdinalNotation.FastGrowing.progressive_returns (V := V)
    have := hR.appendNotation (n := k + 1) k (m := 1) (by omega)
      OrdinalNotation.FastGrowing.returns_definable ho h hR.zero
    rw [OrdinalNotation.appendNotation_zero] at this
    exact this 1 0
  apply (models_isProvablyTotal _).mpr
  intro v
  obtain ⟨y, hy⟩ := hT (v 0)
  use y
  rw [fastGrowingGraph, Bounding.HierarchySymbol.Semiformula.val_mkSigma,
    Semiformula.eval_substs, fastGrowing_defined.iff]
  simpa [OrdinalNotation.quote_def, numeral_eq_natCast] using hy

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
